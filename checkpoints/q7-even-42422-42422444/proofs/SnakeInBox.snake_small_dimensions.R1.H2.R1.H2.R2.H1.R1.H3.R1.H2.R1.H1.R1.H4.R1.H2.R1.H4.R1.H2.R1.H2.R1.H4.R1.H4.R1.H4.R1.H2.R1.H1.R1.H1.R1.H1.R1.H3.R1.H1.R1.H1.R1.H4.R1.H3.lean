import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s19187 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1107976775717404692) (lf 1138823) (lf 1138823)) (lf 67623924949019) (lf 8456634446) (lf 882783596853706760)) (node (node (lf 46732801155093) (lf 7305793441184017317910) (lf 46732801155093) (lf 46732801155093)) (lf 5772001351) (lf 140204578791643) (lf 891820483057057800)) (node (node (lf 104464276209806) (lf 9002956948562189631514) (lf 104464276209806) (lf 104464276209806)) (lf 1974479) (lf 3408225) (lf 7748326142271943819276)) (node (node (lf 96768768655502) (lf 8560199085085080240196) (lf 96768768655502) (lf 96768768655502)) (lf 137453652033738) (lf 9150512885654113337368) (lf 7305658328797149446158))) (node (node (node (lf 11208417415) (lf 1107993268392067092) (lf 11208417415) (lf 11208417415)) (lf 12685058221) (lf 68177774944308) (lf 115454224007176)) (node (node (lf 7896026205551489900678) (lf 8560199059796312801302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 13490512069) (lf 139105000063164) (lf 1062960569982205960)) (node (node (lf 100617059377319) (lf 7748515307749944885286) (lf 100617059377319) (lf 100617059377319)) (lf 8929206032956583854226) (lf 3383707) (lf 1044912086343630860)) (node (node (lf 64324987412501) (lf 8560199086184591867974) (lf 64324987412501) (lf 64324987412501)) (lf 12987084340327049003040) (lf 107760797122568) (lf 8707745986390446866446))) (node (node (node (lf 909811796654784651) (lf 1126015363751493652) (lf 909811796654784651) (lf 909811796654784651)) (lf 17114325179) (lf 69826975031351) (lf 1107967979624251400)) (node (node (lf 87421711769739) (lf 747682203894595610) (lf 87421711769739) (lf 87421711769739)) (lf 8634058124478159274122) (lf 3416479) (lf 7305550241306580729868)) (node (node (lf 10920724719606218145800) (lf 1062957271447273522) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1761367) (lf 7600770210677578252312) (lf 9002956940865608237068)) (node (node (lf 65424633159703) (lf 9076843030437243453514) (lf 65424633159703) (lf 65424633159703)) (lf 65978214719560) (lf 891803990382395425) (lf 9076861011850404134926))) (node (node (node (lf 113811198713999) (lf 7305658333195195957270) (lf 113811198713999) (lf 113811198713999)) (lf 1614019) (lf 66528440295481) (lf 909818389160312840)) (node (node (lf 12617752730) (lf 7305793443383040573466) (lf 12617752730) (lf 12617752730)) (lf 130305886822541) (lf 3424565) (lf 1107962482066096140)) (node (node (lf 11879686285) (lf 1044950569250865202) (lf 11879686285) (lf 11879686285)) (lf 5973385289) (lf 7379508360984463310872) (lf 7305586271203111387150)) (node (lf 12416639157) (lf 62129722466349) (lf 693631310173929480) (lf 891797393312530452)))) (node (node (node (node (lf 1597587) (lf 111055640870932) (lf 1597587) (lf 1597587)) (lf 138001528610971) (lf 7584194665) (lf 1044913185854963720)) (node (node (lf 47832447000599) (lf 8707745990788493377558) (lf 47832447000599) (lf 47832447000599)) (lf 8486430125394151096454) (lf 9372081034554964132026) (lf 1062957271447273480)) (node (node (lf 270353) (lf 9224416956638909235226) (lf 270353) (lf 270353)) (lf 1679505) (lf 3514795) (lf 9224065668171392303116)) (node (node (lf 11879702701) (lf 9224281871739832057924) (lf 11879702701) (lf 11879702701)) (lf 6241869909) (lf 9372062965723380514840) (lf 882783596854001678))) (node (node (node (lf 1677860873) (lf 1044943972181000212) (lf 1677860873) (lf 1677860873)) (lf 16980091053) (lf 139104664576181) (lf 135247849226248)) (node (node (lf 84628054252200188107210760) (lf 9224281846451064619030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 127556839325892) (lf 8523800671) (lf 1062964968028782600)) (node (node (lf 127005875314855) (lf 9224254833649393369126) (lf 127005875314855) (lf 127005875314855)) (lf 48933972369429) (lf 6198790635077291409424) (lf 7453367388276404027404)) (node (node (lf 16443187381) (lf 8560235114981610897478) (lf 16443187381) (lf 16443187381)) (lf 1990891) (lf 693632416597884942) (lf 7453376396575170412558))) (node (node (node (lf 774704907479523466) (lf 1126035154961088532) (lf 774704907479523466) (lf 774704907479523466)) (lf 12819226783) (lf 69277219209270) (lf 882790193923571720)) (node (node (lf 102815008776331) (lf 8560036932408750424090) (lf 102815008776331) (lf 102815008776331)) (lf 59929625469003) (lf 3383707) (lf 8707502790911056789516)) (node (node (lf 128105521160359) (lf 909835981346619442) (lf 128105521160359) (lf 128105521160359)) (lf 65426781003847) (lf 6420223625954293252120) (lf 78068681179150)) (node (node (lf 105015642742935) (lf 9224416987425234813010) (lf 105015642742935) (lf 105015642742935)) (lf 136904835670185) (lf 108856349179937) (lf 882787994900283412))) (node (node (node (lf 7600842263877932630150) (lf 8707610882799672016918) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1613893) (lf 136905775456441) (lf 1098969576328445960)) (node (node (lf 34636696838159) (lf 9002893898167406329882) (lf 34636696838159) (lf 34636696838159)) (lf 6375989323) (lf 3408193) (lf 675616913275142156)) (node (node (lf 15906218125) (lf 1108013059601662002) (lf 15906218125) (lf 15906218125)) (lf 1794139) (lf 7896026202248525037592) (lf 8707538820807587446798)) (node (lf 12416622761) (lf 61579966644268) (lf 891789696731021320) (lf 1062934181702746132)))) (node (node (node (node (lf 565257) (lf 134148203626516) (lf 565257) (lf 565257)) (lf 4094124085) (lf 16577896691) (lf 1125977980355592200)) (node (node (lf 47282624118807) (lf 7453376400973216923670) (lf 47282624118807) (lf 47282624118807)) (lf 57729259987013) (lf 68727732084845) (lf 909835981346619400)) (node (node (lf 1409192) (lf 882796790993535014) (lf 1409192) (lf 1409192)) (lf 1728595) (lf 3449251) (lf 7748380185467472363532)) (node (node (lf 16174686381) (lf 8707908145663846449220) (lf 16174686381) (lf 16174686381)) (lf 8389369933) (lf 7896134300734210031662) (lf 1044913185855258638))) (node (node (node (lf 4899282953) (lf 945866977925742612) (lf 4899282953) (lf 4899282953)) (lf 4228341807) (lf 139104664330421) (lf 82466727706632)) (node (node (lf 12349284502) (lf 9076743922658138800150) (lf 12349284502) (lf 12349284502)) (lf 5235114059) (lf 17114808566) (lf 1126027458379579400)) (node (node (lf 819750800968704134) (lf 8707755006783841157158) (lf 819750800968704134) (lf 819750800968704134)) (lf 46734814781461) (lf 7600761203478323494936) (lf 9002893890470824935436)) (node (node (lf 31339772796951) (lf 9224416980828165046342) (lf 31339772796951) (lf 31339772796951)) (lf 16577798375) (lf 945838390623084566) (lf 9224263827654508593166))) (node (node (node (lf 918828892453732493) (lf 7305604289999667413014) (lf 918828892453732493) (lf 918828892453732493)) (lf 96718788214909369626001440) (lf 9372063017957968363702) (lf 1044919782924828680)) (node (node (lf 8043618172539944263826) (lf 882790193923768346) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12249124504285601103884) (lf 3391773) (lf 747674506507747340)) (node (node (lf 3959808045) (lf 1098987168514752562) (lf 3959808045) (lf 3959808045)) (lf 135804116164807) (lf 7600833261072361553944) (lf 945833992576466958)) (node (lf 1107986675685179542) (lf 1117020816129196200) (lf 891820483057057825) (lf 1044917583901540372))) (node (node (node (lf 1187857) (lf 891795194289471510) (lf 1187857) (lf 1187857)) (lf 117111747322053) (lf 136905574121656) (lf 108856349179912)) (node (node (lf 86441664369572614550765582) (lf 7748524308352129875994) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12322848423038629232654) (lf 3457353) (lf 8559964867118130970636)) (node (node (lf 3154436111) (lf 1108019656671526962) (lf 3154436111) (lf 3154436111)) (lf 50033349713947) (lf 8855337958876459368472) (lf 693632411296284686)) (node (lf 16711622825) (lf 1135039063399415980) (lf 1098955282677071880) (lf 91262820859924)))) (node (node (node (node (lf 1170973287853948936) (lf 909834881834975252) (lf 1170973287853948936) (lf 1170973287853948936)) (lf 12685107381) (lf 16577880275) (lf 3355607048)) (node (node (lf 6715326495144419672198) (lf 9002902903167637831702) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 57730333745221) (lf 139105067180221) (lf 1107994367903711240)) (node (node (lf 29689901285415) (lf 1044926379994791974) (lf 29689901285415) (lf 29689901285415)) (lf 120410953392339) (lf 3441021) (lf 882782497342373900)) (node (node (lf 3892756531) (lf 9076861041537218084932) (lf 3892756531) (lf 3892756531)) (lf 8523604055) (lf 9372026955618059157562) (lf 7305793436785970806798))) (node (node (node (lf 13624254603) (lf 1126010965704917012) (lf 13624254603) (lf 13624254603)) (lf 4228243487) (lf 1135043461982617780) (lf 945838390622994440)) (node (node (lf 31887850700827) (lf 9076861016248450646038) (lf 31887850700827) (lf 31887850700827)) (lf 8634058124478226456770) (lf 1056893) (lf 639588114242846732)) (node (node (lf 1035927981531652230) (lf 891820483057057842) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 134704470319301) (lf 6715326495137909162008) (lf 7748524300655548481548)) (node (node (lf 65425170161715) (lf 9224471024023693590598) (lf 65425170161715) (lf 65425170161715)) (lf 16577781927) (lf 945840589646340122) (lf 8560235084195285319694))) (node (node (node (lf 43433863553039) (lf 9076491721079005593622) (lf 43433863553039) (lf 43433863553039)) (lf 1548473) (lf 9372058511608756486326) (lf 1125984577425457160)) (node (node (lf 1286173) (lf 1044919782925025306) (lf 1286173) (lf 1286173)) (lf 112713566560397) (lf 3522847) (lf 909804095509004300)) (node (node (lf 1417261) (lf 1044946171204288562) (lf 1417261) (lf 1417261)) (lf 135254360342726) (lf 7379481339386699038744) (lf 1125977980355641358)) (node (lf 3825655833) (lf 137454793089226) (lf 1126035154961088545) (lf 1125982378402168852))) (node (node (node (lf 14161207443) (lf 1062931982679687190) (lf 14161207443) (lf 14161207443)) (lf 1630279) (lf 69277555056698) (lf 129749620244488)) (node (node (lf 105014031999119) (lf 9076689881661633511450) (lf 105014031999119) (lf 105014031999119)) (lf 113813078204559) (lf 3391829) (lf 6125012663782550487052)) (node (node (lf 3154436111) (lf 8707755023276515573828) (lf 3154436111) (lf 3154436111)) (lf 138003407855819) (lf 7600977376260437671960) (lf 8559982882616152113166)) (node (lf 4228341811) (lf 8523751503) (lf 675618010907656200) (lf 945847186716147732))))) (node (node (node (node (node (lf 1204359) (lf 1125991174495322132) (lf 1204359) (lf 1204359)) (lf 8254873627) (lf 8456634414) (lf 891790796242665480)) (node (node (lf 5704491029) (lf 7453367393773962166294) (lf 5704491029) (lf 5704491029)) (lf 118210990497927) (lf 9372081034555501134042) (lf 909834881834975240)) (node (node (lf 104464276177038) (lf 9224317877447106904090) (lf 104464276177038) (lf 104464276177038)) (lf 1695889) (lf 3440993) (lf 8559982881516640485388)) (node (node (lf 104465417232526) (lf 8707773037675025088580) (lf 104465417232526) (lf 104465417232526)) (lf 120410617757850) (lf 9298086838244058185752) (lf 7748380186566983991310))) (node (node (node (lf 13355901063) (lf 1126007667169984532) (lf 13355901063) (lf 13355901063)) (lf 12685058205) (lf 65978550091828) (lf 127550328307720)) (node (node (lf 7896026205551422750854) (lf 8707773012386257649686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 128106595147973) (lf 139104597409980) (lf 1107996566926999560)) (node (node (lf 96218610196615) (lf 8560172046994641551398) (lf 96218610196615) (lf 96218610196615)) (lf 8929206034056095482002) (lf 3506559) (lf 1098955282677383180)) (node (node (lf 11363464596172608782356) (lf 8707773038774536716358) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1925351) (lf 639588115115261964) (lf 9002893891570336563214))) (node (node (node (lf 1155085) (lf 1108013059601661972) (lf 1155085) (lf 1155085)) (lf 12819292335) (lf 69277286588502) (lf 1125982378402168840)) (node (node (lf 120407194837147) (lf 7231871359099246788634) (lf 120407194837147) (lf 120407194837147)) (lf 1679437) (lf 3449251) (lf 7453124193896525578252)) (node (node (lf 11879653543) (lf 1098986069003108402) (lf 11879653543) (lf 11879653543)) (lf 48934106587207) (lf 8855148807692109463576) (lf 675618010907705358)) (node (node (lf 93696104730989123407757334) (lf 9076861044835752968266) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 65978214719528) (lf 891803994342080550) (lf 693636807732150292))) (node (node (node (lf 96217938911371) (lf 7453232285785140805654) (lf 96217938911371) (lf 96217938911371)) (lf 1630403) (lf 113643749955258445145505848) (lf 945847186716147720)) (node (node (lf 12617752716) (lf 7748515301152875118618) (lf 12617752716) (lf 12617752716)) (lf 1695823) (lf 3359031) (lf 1125976880844013580)) (node (node (lf 15906250925) (lf 1098993765584617522) (lf 15906250925) (lf 15906250925)) (lf 8120901717) (lf 7600869289869380583448) (lf 7453160223793056235534)) (node (lf 12416639145) (lf 68726792233005) (lf 747674506507681800) (lf 909811792090447892)))) (node (node (node (node (lf 106662426919046) (lf 115454224252948) (lf 106662426919046) (lf 106662426919046)) (lf 104466222637210) (lf 62129722695729) (lf 1062927584632881160)) (node (node (lf 47832447049751) (lf 9002893895968383074326) (lf 47832447049751) (lf 47832447049751)) (lf 8486466154191170060422) (lf 9298289549712696230074) (lf 1098986069003108360)) (node (node (lf 12148121769) (lf 9224434971037418749978) (lf 12148121769) (lf 12148121769)) (lf 1974473) (lf 3539297) (lf 747674507313201164)) (node (node (lf 11879702697) (lf 8560235113882099269700) (lf 11879702697) (lf 11879702697)) (lf 8389369947) (lf 6862945487022662680606) (lf 891790796242960398))) (node (node (node (lf 2751602697) (lf 1062958370958917652) (lf 2751602697) (lf 2751602697)) (lf 16980091037) (lf 134706483601589) (lf 137447140917256)) (node (node (lf 84628054252200188107194376) (lf 8560235088593331830806) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1663051) (lf 8523800639) (lf 1098993765584617480)) (node (node (lf 100617059360903) (lf 7453376409769309945894) (lf 100617059360903) (lf 100617059360903)) (lf 51132995625029) (lf 5829873772398985314328) (lf 7748515293456293724172)) (node (node (lf 16443220149) (lf 8707809067571555745862) (lf 16443220149) (lf 16443220149)) (lf 1925315) (lf 84671052595220) (lf 7748524301755060109326))) (node (node (node (lf 918820095555379338) (lf 6125012669280108625942) (lf 918820095555379338) (lf 918820095555379338)) (lf 17114325167) (lf 140204444672215) (lf 891797393312530440)) (node (node (lf 120407194820747) (lf 8707610884998695272474) (lf 120407194820747) (lf 120407194820747)) (lf 59928551710733) (lf 3375385) (lf 9076437672385918910476)) (node (node (lf 15637815465) (lf 945864778902454322) (lf 15637815465) (lf 15637815465)) (lf 47834326425623) (lf 7379454317788934766616) (lf 882783596853755918)) (node (node (lf 135802505322663) (lf 9076861049233799479378) (lf 135802505322663) (lf 135802505322663)) (lf 1117024664621465800) (lf 115454224252961) (lf 891795194289242132))) (node (node (node (lf 7600842271574581174410) (lf 9076545764274534137878) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 5704851525) (lf 136905708437736) (lf 1107976775717404680)) (node (node (lf 52228882882575) (lf 9076680874462378754074) (lf 52228882882575) (lf 52228882882575)) (lf 5302214671) (lf 3506497) (lf 7305586270103599759372)) (node (node (lf 1062952877965025420) (lf 1099008059235991602) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 51133398278219) (lf 7379535382582227583000) (lf 9076473702282449567758)) (node (lf 12416622745) (lf 68177036410924) (lf 909804095508938760) (lf 1098962979258581012)))) (node (node (node (node (lf 172045) (lf 135247849472020) (lf 172045) (lf 172045)) (lf 4094124061) (lf 16846332147) (lf 82464848642056)) (node (node (lf 100615985488019) (lf 7748524306153106620438) (lf 100615985488019) (lf 100615985488019)) (lf 40136939708425) (lf 114852675792889672658288700) (lf 945864778902454280)) (node (node (lf 1474728) (lf 891803990382493734) (lf 1474728) (lf 1474728)) (lf 5772050515) (lf 3375485) (lf 8560036924712169029644)) (node (node (lf 32439284441139) (lf 9003056050843736145988) (lf 32439284441139) (lf 32439284441139)) (lf 6241755165) (lf 9298276005921082507318) (lf 1062927584633176078))) (node (node (node (lf 40134926082057) (lf 1044946171204288532) (lf 40134926082057) (lf 40134926082057)) (lf 8523341883) (lf 1135043461982863540) (lf 882787994900283400)) (node (node (lf 1507481) (lf 9224317875248083648534) (lf 1507481) (lf 1507481)) (lf 6040420427) (lf 17114808510) (lf 1126029657402867720)) (node (node (lf 1035927981531660455) (lf 9224263840848648126502) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 64327135158293) (lf 6198817661073102192664) (lf 9076680866765797359628)) (node (node (lf 65424767508531) (lf 9003074066341757288518) (lf 65424767508531) (lf 65424767508531)) (lf 15638257863) (lf 882790193923629082) (lf 7748542316153569624078))) (node (node (node (lf 1171471) (lf 8559982887014198624278) (lf 1171471) (lf 1171471)) (lf 1564861) (lf 9372063017957968232630) (lf 1062934181702746120)) (node (node (lf 8043618172539944263818) (lf 891797393312727066) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 13758980293) (lf 3440925) (lf 76969169551372)) (node (node (lf 376876) (lf 1107994367903711282) (lf 376876) (lf 376876)) (lf 118211661586583) (lf 6641611576436974796824) (lf 1062927584632930318)) (node (lf 1107989974220062870) (lf 16846266603) (lf 891820487016497220) (lf 1062931982679457812))) (node (node (node (lf 26939175854089) (lf 909809593067388950) (lf 26939175854089) (lf 26939175854089)) (lf 112163609419970) (lf 2056315) (lf 111055640870920)) (node (node (lf 87421577519247) (lf 8560181047596826542106) (lf 87421577519247) (lf 87421577519247)) (lf 13893198023) (lf 3391821) (lf 8707538819708075819020)) (node (node (lf 385063) (lf 7453376426261984362564) (lf 385063) (lf 385063)) (lf 67626072694811) (lf 9150485864056349065240) (lf 7231817309306648477710)) (node (lf 16711622809) (lf 1080994218401956012) (lf 1107962482066030600) (lf 882796790993436692)))) (node (node (node (node (lf 10134610055) (lf 945863679390810132) (lf 10134610055) (lf 10134610055)) (lf 12685107373) (lf 16846315731) (lf 107756703088648)) (node (node (lf 7895918115861830975622) (lf 9076689879462610255894) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 57729259970569) (lf 139104664527037) (lf 1126008766681628680)) (node (node (lf 3087335463) (lf 1062940778772709414) (lf 3087335463) (lf 3087335463)) (lf 133605092925651) (lf 3506557) (lf 891789696731332620)) (node (node (lf 1482805) (lf 9224434994127162933316) (lf 1482805) (lf 1482805)) (lf 8523604047) (lf 9298276037806919712880) (lf 7453367389375915655182))) (node (node (node (lf 10403045515) (lf 1044950569250865172) (lf 10403045515) (lf 10403045515)) (lf 12819325111) (lf 2023543) (lf 1044917583901540360)) (node (node (lf 49481915793435) (lf 9224434968838395494422) (lf 49481915793435) (lf 49481915793435)) (lf 8043708269824413548682) (lf 1056889) (lf 6124958620587021942796)) (node (node (lf 1384489) (lf 909834881834975282) (lf 1384489) (lf 1384489)) (lf 14295908548) (lf 6862900447727854010392) (lf 8560181039900245147660)) (node (node (lf 30239992635415) (lf 9224480031222948347974) (lf 30239992635415) (lf 30239992635415)) (lf 15503777959) (lf 1044919782924886042) (lf 9076743918260092289038))) (node (node (node (lf 43433863667727) (lf 9224065673668950442006) (lf 43433863667727) (lf 43433863667727)) (lf 1548465) (lf 2039929) (lf 91262820859912)) (node (node (lf 15944730714125) (lf 1062934181702942746) (lf 15944730714125) (lf 15944730714125)) (lf 130305886871693) (lf 3424553) (lf 945832893064839180)) (node (node (lf 7315267629) (lf 1098989367538040882) (lf 7315267629) (lf 7315267629)) (lf 118211594469526) (lf 7600842268271616311320) (lf 6124994650483552600078)) (node (lf 8120639543) (lf 1941613) (lf 639588113840177160) (lf 747682203089190932))) (node (node (node (lf 14161240211) (lf 1098960780235522070) (lf 14161240211) (lf 14161240211)) (lf 47284235075655) (lf 68177976049722) (lf 134148203626504)) (node (node (lf 855771350710796430) (lf 9224263834251578359834) (lf 855771350710796430) (lf 855771350710796430)) (lf 113813011087502) (lf 3359067) (lf 693631311784656908)) (node (node (lf 97318524477583) (lf 9076689904751377694788) (lf 97318524477583) (lf 97318524477583)) (lf 120410684874907) (lf 7822347312344609701912) (lf 9076491716680959082510)) (node (lf 34638576115739) (lf 8523751471) (lf 693632409685573640) (lf 1044926379994693652))))) (node (node (node (node (node (lf 1597575) (lf 107756703334420) (lf 1597575) (lf 1597575)) (lf 94905178124558541550665754) (lf 7516831790) (lf 909805195020582920)) (node (node (lf 5704687637) (lf 7748515298953851863062) (lf 5704687637) (lf 5704687637)) (lf 8486466157489772093634) (lf 9372081034555501134010) (lf 945863679390810120)) (node (node (lf 270367) (lf 8707908122574102265882) (lf 270367) (lf 270367)) (lf 1679561) (lf 3473761) (lf 8707556834106585333772)) (node (node (lf 855780697969049742) (lf 9002920942854914785348) (lf 855780697969049742) (lf 855780697969049742)) (lf 137453652033690) (lf 9371873814539030609944) (lf 9076545759876487626766))) (node (node (node (lf 13356032135) (lf 909835981346619412) (lf 13356032135) (lf 13356032135)) (lf 16980091061) (lf 68177573347380) (lf 129749619998728)) (node (node (lf 13745439023113) (lf 9002920917566147346454) (lf 13745439023113) (lf 13745439023113)) (lf 15638012103) (lf 2089087) (lf 1126010965704917000)) (node (node (lf 127005338443943) (lf 8707745999584586399782) (lf 127005338443943) (lf 127005338443943)) (lf 1744981) (lf 3539327) (lf 1125976880844259340)) (node (node (lf 11363716799950764785684) (lf 9002920943954426413126) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1990887) (lf 693631310643806220) (lf 9076680867865308987406))) (node (node (node (lf 112711552835723) (lf 1126027458379579412) (lf 112711552835723) (lf 112711552835723)) (lf 12819292319) (lf 69277286588470) (lf 747682203089190920)) (node (node (lf 120407060603027) (lf 7305658335394219212826) (lf 120407060603027) (lf 120407060603027)) (lf 59928551710789) (lf 3514795) (lf 7748272099076415275020)) (node (node (lf 12416524455) (lf 1107993268392067122) (lf 12416524455) (lf 12416524455)) (lf 65426915254355) (lf 9150296712871999160344) (lf 693632409685622798)) (node (node (lf 101717107859607) (lf 9003056058540317540434) (lf 101717107859607) (lf 101717107859607)) (lf 61579698176040) (lf 107756703334433) (lf 747680004065902612))) (node (node (node (lf 6420178585566483398790) (lf 7748380190965030502422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1663171) (lf 136905775554793) (lf 1044926379994693640)) (node (node (lf 1302559) (lf 8560172040397571784730) (lf 1302559) (lf 1302559)) (lf 5302214727) (lf 3359035) (lf 5682272791614206427148)) (node (node (lf 12684992653) (lf 1126015363751493682) (lf 12684992653) (lf 12684992653)) (lf 8120901705) (lf 7379517368183718068248) (lf 7748308128972945932302)) (node (lf 12416639129) (lf 68177238007884) (lf 76969169485832) (lf 945840589646282772)))) (node (node (node (node (lf 106505) (lf 127550328553492) (lf 106505) (lf 106505)) (lf 137451571470490) (lf 132507057856689) (lf 1098956382188716040)) (node (node (lf 387339256781275159) (lf 9076680872263355498518) (lf 387339256781275159) (lf 387339256781275159)) (lf 8486466157489704943750) (lf 9372076526007534436538) (lf 1107993268392067080)) (node (node (lf 12081004712) (lf 9224470999834437779482) (lf 12081004712) (lf 12081004712)) (lf 1646737) (lf 3482023) (lf 7231871351402665394188)) (node (node (lf 16174686383) (lf 9002956971651933814852) (lf 16174686383) (lf 16174686383)) (lf 6241820749) (lf 7527109346167288709164) (lf 909805195020877838))) (node (node (node (lf 4899086345) (lf 1107994367903711252) (lf 4899086345) (lf 4899086345)) (lf 1564735) (lf 139104933028021) (lf 693636807732150280)) (node (node (lf 12349284502) (lf 8707809041183276679190) (lf 12349284502) (lf 12349284502)) (lf 50033081294923) (lf 115457138711704186634616894) (lf 1108000964973576200)) (node (node (lf 127005875364007) (lf 7748524314949199642662) (lf 127005875364007) (lf 127005875364007)) (lf 51132995624981) (lf 6420169582758764707864) (lf 8560172032700990390284)) (node (node (lf 134153036562613) (lf 9003056051943247773766) (lf 134153036562613) (lf 134153036562613)) (lf 1990851) (lf 8657453076) (lf 8560181040999756775438))) (node (node (node (lf 918828891648401546) (lf 693636809342795798) (lf 918828891648401546) (lf 918828891648401546)) (lf 17114325151) (lf 136905775308983) (lf 909811792090447880)) (node (node (lf 6862900449933387776138) (lf 9076545766473557393434) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 59928551661581) (lf 3408153) (lf 675616911396077580)) (node (node (lf 15637881001) (lf 1044943972181000242) (lf 15637881001) (lf 15637881001)) (lf 65426781003799) (lf 7600815246673852039192) (lf 891790796242714638)) (node (node (lf 135801968320663) (lf 9224480037820018114642) (lf 135801968320663) (lf 135801968320663)) (lf 1117024664621465768) (lf 115457378631730) (lf 909809593067159572))) (node (node (node (lf 7600842271574581174406) (lf 9224119716864478986262) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 5704884293) (lf 136905708437688) (lf 1125991174495322120)) (node (node (lf 86441664369572614550798358) (lf 9224254827052323602458) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6375989319) (lf 3522881) (lf 7453160222693544607756)) (node (node (lf 1433647) (lf 1108015258624950322) (lf 1433647) (lf 1433647)) (lf 52232909905995) (lf 7600896311467144855576) (lf 9224047654872394416142)) (node (lf 16711622837) (lf 139104127393965) (lf 945832893064773640) (lf 1107970178647539732)))) (node (node (node (node (lf 565261) (lf 137447141163028) (lf 565261) (lf 565261)) (lf 8389107771) (lf 16443662547) (lf 84664140333064)) (node (node (lf 118208171532435) (lf 8560181045397803286550) (lf 118208171532435) (lf 118208171532435)) (lf 57730333745223) (lf 139105067245805) (lf 1044943972181000200)) (node (node (lf 1474732) (lf 909818389160411174) (lf 1474732) (lf 1474732)) (lf 6040485971) (lf 3391869) (lf 9076545758776975998988)) (node (node (lf 3624304691) (lf 9076843027138708570180) (lf 3624304691) (lf 3624304691)) (lf 6376087631) (lf 8855355991966666555450) (lf 1107963581577969678))) (node (node (node (lf 9597722763) (lf 1098989367538040852) (lf 9597722763) (lf 9597722763)) (lf 4228309039) (lf 1117027414004367540) (lf 891795194289242120)) (node (node (lf 1269787) (lf 9076843001849941131286) (lf 1269787) (lf 1269787)) (lf 6040436811) (lf 17114775742) (lf 1126034055449444360)) (node (node (lf 1035923583082487942) (lf 9076707902657212792870) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 64327135043605) (lf 6420178589958019465240) (lf 9224254819355742208012)) (node (node (lf 65424767508503) (lf 9076861042636729712710) (lf 65424767508503) (lf 65424767508503)) (lf 15638257831) (lf 882790198017556506) (lf 8560199055398266290190))) (node (node (node (lf 25840603766799) (lf 8707556839604143472662) (lf 25840603766799) (lf 25840603766799)) (lf 1564857) (lf 9150697582724241866934) (lf 1098962979258581000)) (node (node (lf 8043618171440365453450) (lf 909811792090644506) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15906480331) (lf 3490077) (lf 882782497342128140)) (node (node (lf 475180) (lf 1126008766681628722) (lf 475180) (lf 475180)) (lf 135804116164759) (lf 6715398552731947221016) (lf 1098956382188765198)) (node (lf 1515577) (lf 15906726091) (lf 945863679390810145) (lf 1098960780235292692))) (node (node (node (lf 9731956877) (lf 945838390623223830) (lf 9731956877) (lf 9731956877)) (lf 116561655931074) (lf 69827377979451) (lf 115454224252936)) (node (node (lf 105014032031895) (lf 8707755000186771390490) (lf 105014032031895) (lf 105014032031895)) (lf 13893197967) (lf 3457357) (lf 9076473701182937939980)) (node (node (lf 516143) (lf 7748524331441874059332) (lf 516143) (lf 516143)) (lf 67626072629275) (lf 9298059816646293913624) (lf 7305604285601620901902)) (node (lf 1531963) (lf 1135037413930401964) (lf 1125976880843948040) (lf 891803990382395412)))) (node (node (node (node (lf 11208351879) (lf 1044942872669356052) (lf 11208351879) (lf 11208351879)) (lf 12685107357) (lf 2007157) (lf 108856348934152)) (node (node (lf 7896026205551489900690) (lf 9224263832052555104278) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 57730333745161) (lf 139105000128748) (lf 945866977925742600)) (node (node (lf 3624206375) (lf 1125991174495420454) (lf 3624206375) (lf 3624206375)) (lf 118211795902611) (lf 3539325) (lf 909804095509250060)) (node (node (lf 31339638579221) (lf 9076897070334237114436) (lf 31339638579221) (lf 31339638579221)) (lf 8523603999) (lf 91262015512584) (lf 7748515294555805351950))) (node (node (node (lf 13624270987) (lf 1062964968028782612) (lf 13624270987) (lf 13624270987)) (lf 12819325103) (lf 69827109511255) (lf 1062931982679457800)) (node (node (lf 49481915809819) (lf 9076897045045469675542) (lf 49481915809819) (lf 49481915809819)) (lf 8634004080183119200394) (lf 1056881) (lf 639588116256112652)) (node (node (lf 57727112241161) (lf 945863679390810162) (lf 57727112241161) (lf 57727112241161)) (lf 16376307922) (lf 7379409281792660979736) (lf 8707754992490189996044)) (node (node (lf 65424633258023) (lf 9002956974950468698186) (lf 65424633258023) (lf 65424633258023)) (lf 1108013067185733798) (lf 882796790993436705) (lf 9224317870850037137422))) (node (node (node (lf 42884040622095) (lf 747680004871340054) (lf 42884040622095) (lf 42884040622095)) (lf 1515697) (lf 66528440393833) (lf 882796790993436680)) (node (node (lf 85835946946058649289785356) (lf 1098962979258777626) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 15906480325) (lf 3375413) (lf 1044912086343385100)) (node (node (lf 7315365933) (lf 1107996566926999602) (lf 7315365933) (lf 7315365933)) (lf 135254360342678) (lf 9150368770466037219352) (lf 675618012786769934)) (node (lf 3825639449) (lf 68727060930637) (lf 76967156219912) (lf 84665750994964))) (node (node (node (lf 115459056910483) (lf 1107967979624480790) (lf 115459056910483) (lf 115459056910483)) (lf 5235081287) (lf 69277487677498) (lf 135247849472008)) (node (node (lf 87421510402190) (lf 8560235090792355086362) (lf 87421510402190) (lf 87421510402190)) (lf 1695949) (lf 3391835) (lf 7231817308207136849932)) (node (node (lf 105015105872015) (lf 9224263857341322543172) (lf 105015105872015) (lf 105015105872015)) (lf 138003407855771) (lf 7896134288639582126104) (lf 747675606824828942)) (node (lf 3959840795) (lf 7583948847) (lf 747675606019325960) (lf 1062940778772611092))))) (node (node (node (node (node (lf 1204363) (lf 108856349179924) (lf 1204363) (lf 1204363)) (lf 138001394393243) (lf 8456355886) (lf 945833992576417800)) (node (node (lf 1237015) (lf 8560172038198548529174) (lf 1237015) (lf 1237015)) (lf 7896134315035445444742) (lf 9372081034555501002938) (lf 1044942872669356040)) (node (node (lf 270361) (lf 9076843004048964386842) (lf 270361) (lf 270361)) (lf 1974477) (lf 3490145) (lf 9076491715581447454732)) (node (node (lf 104465350049934) (lf 9076707919149887209540) (lf 104465350049934) (lf 104465350049934)) (lf 137453651968154) (lf 9371909843336049639448) (lf 9224119712466432475150))) (node (node (node (lf 891803995751956615) (lf 945864778902454292) (lf 891803995751956615) (lf 891803995751956615)) (lf 12684992669) (lf 136905641320629) (lf 134148203380744)) (node (node (lf 31337759301653) (lf 9076707893861119770646) (lf 31337759301653) (lf 31337759301653)) (lf 15638012101) (lf 8523833463) (lf 1044950569250865160)) (node (node (lf 100616656707719) (lf 9076680881059448520742) (lf 100616656707719) (lf 100616656707719)) (lf 48933972369477) (lf 927851487487967304) (lf 7305793435686459179020)) (node (node (lf 11363716799950966136852) (lf 9076707920249398837318) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1892547) (lf 693632410155433998) (lf 9224254820455253835790))) (node (node (node (lf 112711552966797) (lf 1126034055449444372) (lf 112711552966797) (lf 112711552966797)) (lf 17114325175) (lf 65978684325942) (lf 84665750994952)) (node (node (lf 120407194820755) (lf 7748380193164053757978) (lf 120407194820755) (lf 120407194820755)) (lf 42336231399437) (lf 3547567) (lf 8559928838321111941132)) (node (node (lf 15637749927) (lf 1126007667169984562) (lf 15637749927) (lf 15637749927)) (lf 65427317907539) (lf 9371657641756916432920) (lf 747675606019375118)) (node (node (lf 135802102669479) (lf 9076843034835289964626) (lf 135802102669479) (lf 135802102669479)) (lf 65977744687144) (lf 107760797122610) (lf 82466727706644))) (node (node (node (lf 7600770206283894702214) (lf 8560036930209727168534) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1728707) (lf 136905775554745) (lf 1062940778772611080)) (node (node (lf 17044242358287) (lf 8707745992987516633114) (lf 17044242358287) (lf 17044242358287)) (lf 43435743043599) (lf 3391803) (lf 6124994649384040972300)) (node (node (lf 15906349229) (lf 1062977062656868402) (lf 15906349229) (lf 15906349229)) (lf 5973286937) (lf 7600878297068635340824) (lf 8559964868217642598414)) (node (lf 16711622839) (lf 68177238007852) (lf 882782497342062600) (lf 1044919782924828692)))) (node (node (node (node (lf 172041) (lf 129749620244500) (lf 172041) (lf 172041)) (lf 137451705688218) (lf 132506990739632) (lf 1107963581577674760)) (node (node (lf 47282624069655) (lf 9224254824853300346902) (lf 47282624069655) (lf 47282624069655)) (lf 1646665) (lf 2072701) (lf 1126007667169984520)) (node (node (lf 12081004712) (lf 9224480007033692536858) (lf 12081004712) (lf 12081004712)) (lf 1974417) (lf 3424633) (lf 7305658327697637818380)) (node (node (lf 11879686313) (lf 9076743947946906239044) (lf 11879686313) (lf 11879686313)) (lf 8389369941) (lf 7600878309163263246382) (lf 945833992576712718))) (node (node (node (lf 4899151881) (lf 1126008766681628692) (lf 4899151881) (lf 4899151881)) (lf 4228341815) (lf 136905641074869) (lf 747680004065902600)) (node (node (lf 1253526) (lf 9002956946363166375958) (lf 1253526) (lf 1253526)) (lf 49483258363979) (lf 140204578889919) (lf 1126015363751493640)) (node (node (lf 127005338427527) (lf 8560181054193896308774) (lf 127005338427527) (lf 127005338427527)) (lf 64327135158341) (lf 7379400274593406222360) (lf 8707745985290935238668)) (node (node (lf 1499191) (lf 9076843028238220197958) (lf 1499191) (lf 1499191)) (lf 133056612319426) (lf 115454224113684) (lf 8707754993589701623822))) (node (node (node (lf 918828892453707914) (lf 7231817313704694988822) (lf 918828892453707914) (lf 918828892453707914)) (lf 9371806279240076607646) (lf 9372063017957968363734) (lf 945840589646282760)) (node (node (lf 8043492070650799079562) (lf 9224119719063502241818) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12249052438445024641036) (lf 3375389) (lf 693631310173995020)) (node (node (lf 1044936280432255142) (lf 1062958370958917682) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 65426780905495) (lf 6420241640352802766872) (lf 909805195020632078)) (node (lf 1107989974287310998) (lf 1080992019110232232) (lf 127550328553505) (lf 945838390622994452))) (node (node (node (lf 7600842271574514024582) (lf 882787994900512790) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 46184589230149) (lf 136905708339384) (lf 107756703334408)) (node (node (lf 86441664369572614550798350) (lf 7453376403172240179226) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 5302181903) (lf 3547567) (lf 7748308127873434304524)) (node (node (lf 401455) (lf 1126029657402867762) (lf 401455) (lf 401455)) (lf 67626072694859) (lf 7600959361861928157208) (lf 6125012664882062114830)) (node (lf 12416524441) (lf 1135039063399416012) (lf 1044912086343319560) (lf 1125984577425457172)))) (node (node (node (node (lf 565269) (lf 891820483057057812) (lf 565269) (lf 565269)) (lf 4094074909) (lf 16846348531) (lf 91262015406088)) (node (node (lf 118209782145171) (lf 8707754997987748134934) (lf 118209782145171) (lf 118209782145171)) (lf 57729259986953) (lf 139105067245757) (lf 1062958370958917640)) (node (node (lf 1368103) (lf 945847186716246054) (lf 1368103) (lf 1368103)) (lf 6040502355) (lf 3416479) (lf 9224119711366920847372)) (node (node (lf 3892740147) (lf 9224416979728653418564) (lf 3892740147) (lf 3892740147)) (lf 8523604059) (lf 9298077849736501100602) (lf 1125977980355887118))) (node (node (node (lf 10403029131) (lf 1107996566926999572) (lf 10403029131) (lf 10403029131)) (lf 8523341879) (lf 1135041812513849524) (lf 909809593067159560)) (node (node (lf 50031738724379) (lf 9003074039953478221846) (lf 50031738724379) (lf 50031738724379)) (lf 113813212455051) (lf 1056895) (lf 1126035154961088520)) (node (node (lf 1035927981128999046) (lf 9224317884044176670758) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 102762974726248130400518164) (lf 6641539518842936737816) (lf 7453376395475658784780)) (node (node (lf 34638307680279) (lf 9224434995226674561094) (lf 34638307680279) (lf 34638307680279)) (lf 16577781959) (lf 891797393312587802) (lf 9224281842053018107918))) (node (node (node (lf 43432789811215) (lf 9002704744784033169430) (lf 43432789811215) (lf 43432789811215)) (lf 1564849) (lf 9372063017957162926262) (lf 1107970178647539720)) (node (node (lf 8043618172539877081226) (lf 945840589646479386) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 130305886871749) (lf 3359007) (lf 891789696731086860)) (node (node (lf 475182) (lf 945866977925742642) (lf 475182) (lf 475182)) (lf 135804116066455) (lf 6862972505321892069400) (lf 1107963581577723918)) (node (lf 3825655861) (lf 16846250187) (lf 945863682545041476) (lf 1107967979624251412))) (node (node (node (lf 10403111059) (lf 1044917583901769750) (lf 10403111059) (lf 10403111059)) (lf 116561924366530) (lf 69827243499579) (lf 127550328553480)) (node (node (lf 105014032031887) (lf 9002902905366661087258) (lf 105014032031887) (lf 105014032031887)) (lf 13893165199) (lf 3490127) (lf 9224047653772882788364)) (node (node (lf 385039) (lf 8560181070686570725444) (lf 385039) (lf 385039)) (lf 104576584825608357357895706) (lf 9371846792941266337816) (lf 7748326143371455447054)) (node (lf 4094124083) (lf 1135039063399170220) (lf 78066667864072) (lf 909818389160312852)))) (node (node (node (node (lf 13355835527) (lf 1062957271447273492) (lf 13355835527) (lf 13355835527)) (lf 16980091067) (lf 68177774944340) (lf 111055640625160)) (node (node (lf 7896026202252887867526) (lf 7748542320551616135190) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12101460469257547055112) (lf 139105000128700) (lf 1044946171204288520)) (node (node (lf 3624255527) (lf 7305793449980110340134) (lf 3624255527) (lf 3624255527)) (lf 8929188018558074372242) (lf 3359103) (lf 945832893065084940)) (node (node (lf 33538661834773) (lf 9224480030123436720196) (lf 33538661834773) (lf 33538661834773)) (lf 1056861) (lf 107756703195144) (lf 8560172033800502018062))) (node (node (node (lf 13624369291) (lf 1098993765584617492) (lf 13624369291) (lf 13624369291)) (lf 12819325087) (lf 69827109511223) (lf 1098960780235292680)) (node (node (lf 87421711769747) (lf 9224470997635414523926) (lf 87421711769747) (lf 87421711769747)) (lf 8634058123378647646346) (lf 3391749) (lf 7231763265011608305676)) (node (node (lf 57728185999369) (lf 1044942872669356082) (lf 57728185999369) (lf 57728185999369)) (lf 16376307908) (lf 7526983234382605828120) (lf 8560199054298754662412)) (node (node (lf 65424633258007) (lf 9076743951245441122378) (lf 65424633258007) (lf 65424633258007)) (lf 66528037642281) (lf 882796795087323174) (lf 9076842997451894620174))) (node (node (node (lf 42884040736783) (lf 7231871356900223533078) (lf 42884040736783) (lf 42884040736783)) (lf 104466222612656) (lf 66528440295513) (lf 891803990382395400)) (node (node (lf 85837127663781805736230924) (lf 1125984577425653786) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 13758931085) (lf 3391797) (lf 1098955282677137420)) (node (node (lf 7315234829) (lf 1126010965704917042) (lf 7315234829) (lf 7315234829)) (lf 1108003719927611542) (lf 9371729699350954491928) (lf 7231799294908138962958)) (node (lf 8120639541) (lf 68727060930605) (lf 675616911396012040) (lf 882790193923571732))) (node (node (node (lf 3556974613) (lf 1125982378402398230) (lf 3556974613) (lf 3556974613)) (lf 5771952199) (lf 139105067163867) (lf 137447141163016)) (node (node (lf 104464276209814) (lf 8707809043382299934746) (lf 104464276209814) (lf 104464276209814)) (lf 1695945) (lf 3375457) (lf 7305604284502109274124)) (node (node (lf 855780697969049742) (lf 7748542345840383574084) (lf 855780697969049742) (lf 855780697969049742)) (lf 138003407790235) (lf 8855364980474223640600) (lf 7231871352502177021966)) (node (lf 8254873651) (lf 8523472943) (lf 78068681129992) (lf 1098969576328445972))))))
set_option maxRecDepth 524288 in
private def p19187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34c22b818b04bd115e01480bf14120bfc1cf800d001e01c4061810b0aa2004436a821903560344369842706fa1b8c0ff853b00ae15b2213c261067a068a069c42703bd0346069800701a10e7e50480bf005201cc084800f001a115c268823d0486137c02b82ff073d134622b811500a613421cfc5310ac615b41cf856689bf14ac29c853b073e14da268c18f0305115e50480bf010e00a4229c42705fe077a213c05900ae28121c9c15902a5037e10d80de8427092c11e82431439077e2a080550ab5037627482508187282405f80b7005a00a40398109001e0034061822d04a6037429e80550ab206c6125823d048606c450e41d785c60ac206ec0b7001e0034367807101ba042c182805081bb0bfc06e41a5881210120d1c30504ed0376006800f00e600a450480c3016e04540ac85ab01ba04360b681528117022c2b340dd84ae08b408484df13f2085c06e84d1098213a412881d703be284451283c908de072c0a740d98316060a061ca09017e02dc0148071001e003406180d905c61b3c086804900a200e416182b10fc5064e29c80550aa90366061808700a6043406c825f0432060c0c940d98316050c3ed817101b1064e2a781a502a2036650280570ab5030e3678557022903061308274817f021c02981a3143600b4014802b08ae09241c98457049a092450d802d005202fc17f85770ab20c041fd8570817f00a450d84570492003c0848073047e06941228a11049a157c25b80d913f200b40c982570426021c029800d01fa02fc06080c30abe28440388053084e28941d68305087e133a1d6c453140211441d6841900160a0c1ad44cf8dc21326085804c884f0f24506814f08de10bc21383b902721164002828306420d6a109c4570492286c01680290056084c1c9c54b0a92016411bc2ff0a99084e22b824d048a08fc129822d143602dc016802900e60424007800d144606c417f824d0492091411f8087046e0e4a0d8c52f0aee15ac2b284b70426037426784d10992130427284e904a2076c0d88573040a11cc23a8575085a127a11bc0710abe069426f84b7042608dc08585510da528962c080590ab9288e22b824d0492091411f8a1b005a00a40398109001e003451182ff143b28742bb4a23821228440d284df13f20e7e0eb839e88af021c029810288a7114c1d2845689ab06ec40042378212157c26f8a1101ba08dc0d884d48aa300dc024454f8a9e01642a84589896e12ec2c44a2183fe066250fc4c70a15287625b85618aca158406c856a9437021c0298a090347095408140fb89aa037205bc087005200ac039810900a6003c05a80e7016e068c12a80fb015e14cc0f481e303e214dc29c85450976036405c450784e2013206cc22f01b113e6280851709f1131626285070741286611e853b045a090c12585390a8e285e25b80d88347039c01480b5016e28240d1852b142e088c0704a17805202d407380b71412068c29580e1142b089c08a42118a42147a0d1c0b5010e0e4a0c9c55900b215ba06cc21103ae064c12880d90345157e2af80590b0928462aa80590acd27e62a980590ac5137e29680590a61036626f851709d102de4fc80e7016a021c014802b00a6003c00680b701b2095407d80af0a66051436840af810e02ba2c5c25704a60f4c0b544eb87a60fd206cc029010e162c006800f005602dc4fc80d914121b4c073808703fa13aa06cc0e700a60362506c3c908e103660438a090a66036408a86d30da2050c12f821903fa14ea505c3d307e5036605a86d303fa0362504c08701590e7e10b839e8b5b105c1d7458b816a0e4a2abc18f0a7f059412f439f832608bc1cf81a289c30ed41d7410d8442037e0c7825e81b303ec506821b141502de4fc80e7016a021c01680290056014c00780b701b2095412c80fb0416037c5088145021a07ac29940d981b201c402880e7016a021c056839309c113ae29d823d02ee2812270c3050a79134e1e983ae8727014c07e41a58ada01642ab40b793f2039c05a8087005200ac029800f02ca02dc12a820b01f6037c5088145015e14ca06fc58b03de14ea05bc0e7016a021c014802b00a602dc08580ad01fa14ca05bc00f141205840b289f901ce02d4043802900e60424029800d09d6084c05b825f045a02b450889dd0a7e0e4c06f84d109a6130426184e909c207f42d6825101fa14dc0eb81a503be14e420e8545039611b229fc0fd0a7d284e173827c942307f43f844eb82ca02d401480730212014c007800d141a08b40568a1101fa14ec29f8537047609041c982170a72151c06f81d7096e135626a8251098a13aa508c2c3141f0bac1584a0d841603ec505c0ad0a75282606c80e700e2003c0088a09141a00e402582d914162012506c809141707f405e4a09816e05640aa4a0784c600940054a05816214d2501c3bb075d28061d383b9076e009c00549ff801a003c369428584c60a124fec4b9097a0f9a4fdc17102a527e601589f782e2046a1cfc4df09c2130426184e909a609441cf80de93eb0b8c15a49f3851e09f24f8c349050127be197831493db099416c827693d70d0418b49e985460f2a4f3c1fd13c127960fe819893c705e408f49e1837a06624efc1a1032d277616182b293b700d44eb49d985ca0ad24ebc01f0015275600d800a93a700d400549d185ca0a024e7c17302ad) (ReplayFast.packedGroup 6 0x3c21c8c2a305120b8c27c82b086db05dc0a9434786da0ba415a429f881204fc118815b02ba033616480cc846305d42558402827f10240aa815307ce0fa4118816f07220854066c25109b6118406683c1078604fc14f40eb82a60d241a2834d068e05dc3c0886104c203aa2b5c28f04f5159e172827a8acb0ac41fe83e881d70e7c07589128ac705c429ec1c1023d13d647087991102132427a833a8a5714ac29e80c08ac30ab418b455f858a0ac2273c4e701b915761b888c28ab304f408d4557851e155619280c08aa70a5c13f455186e2153e15983150a9b0b0c19282768a8f05642a3854b827604422a4c1af027604da2a3c2c307c209cc14783c487bb0b0c13b8273064a0a3c1ee454588ba108a2a1c2e70561150629582728a7b0c94189453b92ee23cc162853586e20aca103c2070a6914e60d48145022514de0d081948a6b082412f453385620ad4164836d04a108ae11580e28a63050c09a452f8bde14b600786dc8a570a3c13f4521833610d228fc447035e04dc09d83c707860a3c1f081d70511145e0d781388a2b13cc289c2b506820b8c02a45118452128a287c3330625143614782e30511142e1cf88868a1300dc130800a8a0f098406c450583fa140a205c21b02d508e6205815b07d103ae46285c306e207f415982b5017a055c164823901d5140e0cb81550336056408a45018fea13fe007865e87bb117420f83dd07810e7e01d839e89fb0ac427dc28f09f30b0c1394085810a0652278c26309e113de16582b089eb0da44fa44f386e20c5a278c02302fd12b617382808467112418b84a506d212320eac23303a9041e25b84ac8157041c05540a9820e02a2249c4b9092513be28484f689db143427a40198a2e0062274c51709f9139e28b84e689c7148427d43a18a160e8226dc5050741136628083a0897f13fc1d04019897e0062082c26113a503b608280ec81df0414077421784ca085a139c26104e50af613282bc84ef098413b431f84ce0c7a145c26305150a1e13182868513098c144432184ce0c82191c26706450ae613282b88583099416042bb84ca0aea15fc265057d135e28884da84a309441d08a1f09d913461b882b4899f094427784ec899301dc07980b6867700ec19d4187925e102449841818302095c0c344c786960a02261c2ef13e1130620d83ae88fb008405144758336065a137c29104dd118e1a7828088af117422344538276046a222c369062d10c6248847a8793129c23e43bf86e60c5a1d6c16d02ad0e7e03b89d4871f06bc0cc438d894e101a19dc01b01e601ba19bc15902210c76101815685a305dc0ab428d82ee0e4a11bc375056508d620183bf08890876218849e81e3006c03240eb820a016c1d080eb01e1085e01c82ba842701ec08441df88220eba0d8c4c709b1064e1018154830b0eec09a417f80ee042601b800a81f7148427140c9807a0322075c4ff01d3148426b40d784020662066c50d09e1032600e800a818700fc0054045808a002a05fc5170a2902de01d80d6815f06ec08f408b80460152038c07b00b300ec0054057847e0324080405584c60a32015c02d005202fc015805300aa097412a818280ab02bc02c81df00ae015417f855880af02bc02c81df05fe14f2015c0bf005a00a40158071141214cc02b854d05fe152a039c037009901c605b80bf005a00a4039810900e2014c0078a09011614f402a80570ab215bc061822301c2038c17e80370991030e0c5821304be084c0c5821d045615d425c80cc81170034008800f005202fc05b8a09010e05fc0c9805701d603a4084807100a603ec0c58223010e097c125823d0486030c2c4808b05fe16142b38581087e076c0c2857b06c60c1418585790afe0e341d085010a06130426184f30a1e06c4168408b85fe022a061c3c9141a10bc237841d085a0bfc21d85830b0a15b42bd84b9018508461d084f9066d064e229819305fe15020eac4b7071211dc1d082110959061611181d501c2038c01b83ad006e0c740c240c3842a11d41c780c28327088c0c5825f0496151c18581928423084427f41d5844603840718821006e09c426741a38446031407041858676042c283417f801e01cc01480bf016e28240848053034603a402b817f01f5022e2be8185011505fe0ea82ff031606142b3817f049608f42c28a170ad9075617f8562830b090c0c241b18812118a0d1c00f00e600a405f80b71412042429b80fb031628640bf4185831604840c2419387f2150a0bfca1504bd03ee0438452818712b4249851f0a42144a05bc0c304ba095405f80290056014c05b80af0a6601540c18548816f030c12e825503aa02fc05b802900e6014c007800d03d2078c0f781f101f605140bf40fb8212064c0d18055046a14ac29b80fb0a89068e29a852d0aa6157407480fb842e12ec07d405980b2015c29a40c3810e00b4014802b0186068c058854a8347030c05f8087005200ac058853300ae08da06cc413075d034e0c4816a818702fc05b802d005201cc0848053001e003450480c30a7a0154074855901b2094c0d840cd82fe04842b040c385fe0e7c006800f00e202fc061845709a22824043802901a608f406881a3019a00fc36c836909cb0bac15a41a3801e004400686d504c201ec36d81a309bf0da4192831489a3042c2a84457941202fc043802905fe)) (q (ReplayFast.packedGroup 6 0x299405f8111022605640cd8153032a159416289f500ee28c2075c147141204dc08981e101bb090c0e740bf817e03740758159022204ec0a381b5059209d452542c98aa20e4413a8215118906d607581590222051c08a819b02be098403b81b5144606540de81bf143906d60ac8111028e04ec08a819b072206d413a8913042b0d244e841b5948e065c0ca8151037e24b4172886081d705540a9816d02e6159450482c304ee09cc19282a3036a03ac18940dd817e2994130800b01ba08540ac815f022204ec0a382c904ea1c4401a8782871705cc52042c98aa209d437c80350edd0856130800b01ba29940aa815302da05cc2b28a09058609cc14782a3094603ac2a88567118903765328037007603740ac815f022204ec0a382750d7503760a9816d02e6159450482cb0d7502fe06e8215017d09d60b9811a842b0564088813b02ba056c10a85cd12c2172c2048547078608c41f282b10566118422f838b05d2094210ac159022204ec0ae815b04c20d1c0a084090ade151c1e1823107ca0a3c15882b30976118422f838b04ea0b941928251140217220a0c80d001e19da05fc4bf01ba11cc4fe815502a605cc0ba816f0aca0b0c1648273051e02fc2b98961081215bc1ee83c107ce118410a84930a32147426b84cf0282003c2d74573858609cc1478277064a15441898315055a169c46c40bf858609cc1478277064a0b244fe80770ae625842e5840907ba0f041f38461042a02fa2b9c313062a0d3415685a710ed12fe06e8a6504c2002c25f815f098a15cc3b885510f1d131601b803b0d7912fe130800b01ba054c2b282cb097e13142b9c0350a371bec2a8871e898b054c2b28a650f1e0b0c139828f04ee0c94532855106260c543bc82ad0b4d12fe0a98173006e146a06ec505098a03740ac8a69022a066c0cb819502a206f40df892d05c60b942b984bf11e60eec27c457384c2002c03b85a281bb0984262800b08e605540a981f703f205bc2b280dd00ee16a206ec1530aca0b0c139828f04ee0c94164816f02e605b40aa81f903ee27f428282690ae623f42dc840907ba0f041f38461017f124c05f80dc8ae707e40fb834706260c541a48345055a15cc2d384bf14ae16ec1dd85b08eef0d3418945b1827214cc0d7819d032916a61618273051e09dc19282c913fa16a43bb84090ade0f741e083e70276118424981130a3a066c2678195037e16c23bbc83b0e03003c35345a986260c541a682ad0b46169e20483c1087a10022d1c7d1001e18ea262c4c502a605cc2d144c5898a1414532815f14d21696363803b0e05168e262850504d227f40a9856505860b2c13b83250a361c0438185a5068e0c4c1a4813f868a04fa28dc1530aca0b2c4fe8a6504d200ec28d86c50d8e1aec2d182790776299a28dc2cb0076285436244c58a0a29942398037006a1ddc2d385a90ef20d1c2048a6902aa0fa41f381f705860b241ee827709260c9428d8313068a1312534c1590a8e04542b6819b02a2065a533c347027e0d141fd4a6585d6298e0bb8a61925a054a52fc17108a529760af8154871f0e3c09c447588ea045252dc277064a109252cc37d00f603ba52bc7e703fa20322a5c1590a95295612d825d0359294e0c7816a8427099c109407184ce01c2528c1eb03c2040404c4a4f8442062412f4a4d823e06f449e4a4b8cc6003c3fc43c788ba0f1a524c65b00222442523c1bd0329291622e84209487201c00b8938948306f408c4a3f86160c1c139445388a628f61c981109477066c0894a39837a28de08e813b146914ae1a4852a946b15d40894a09876a2822519c8c3002e1f6a518c911037e217a517c55f056a0dc447046358f96003c31a4a2d8abe1a14515c29704f928a64c58a2780221a9a512c0110cc5288e33a800f1015287e1c58250943b1c440bf886494372384008864a94331e6400b874c942f0d2413f4a15858609dc192826106260d241a686c102fe1d82508c30105110e461d983909413051c09a4a0583d2053a500c2b106260b8c4fcc341050d14561b88514835305340d4811293eb0b2c162870d13a61dfa496c2b107c2101248cc2c504f210242b783c3051e0d94144829f05c612a420048c785c60ffc02a83410891221e147856e9103180c007874c8f03007c34ac5fd001e1d1a32fc2e508c512fe25f88c8836b24b4172846310ca01dc0da44a383ea1e0c49682e508c60ad448b886506d207f426488c6843f1234241821f094516de11284a28b57079c23645898d2a003c414458580f21f420e9c2e709f907460e9825503a113f627e827c883f123c20f4583837e06622c0c1bf13c915fe09e811c8afb07c4236457b854609ca2bcc48b094615de12984b4897f07f448c41c5867209da0dac8c703fa245a077c41b064503a61478288814f0ed40a481c5026d023616483fb02b605741f0834704620c4c18b8329055a12fc128840501d206d4053817701de023228fc025077609e416283fb068e147c22f829e8aeb066c0ca457185ca0ac21fdc15302aa05b40fa8139035e112425283ff07f615c415a457391e616dc14f457186d2121c24783e68adf10241e2456d8812100c159815707ca12941b481f5091e121a27cc2a1051112ae1f28403091e1226252848789120ea4243444182e6054c1f0856108090cee220840281e700ec19d80f30606) (ReplayFast.packedGroup 6 0x8a412f40ef86f203ba1e8c147076a0f42229c225093d111e1dd828888870e8c1fa8441860e0fc221fc379057d038611380e0881f11342d541f183e228320d9c2d703650ffe11483ed094102860f980b2813b027400180a0841f0b84139420d841a094c10743fd85c60af21fdc1ff032d0f8e1e2854b07d10f8619983148723003c306433b86761652157c391055d0f7e15a839185c627ac02a438f82aa0f8c23d438b86a60c8a1b5c025026d0d96010813486c700e4005434780720b6415e433b87c20f7c2cb432786920c4a190c02505150ba60df84468593129c221429f83fe055a02cc01d00b10a7609d8a3a852b1174221427581ce017a128c29104f908ce00f807084630dbc18b422f85ca09f2102c17302a5076e1e980d883730f5401c82db057906ce1ea82bc8303079c2374175844e05aa0b7c025027105760c08183004a062c09b415b849204020a8c1ef016504fe20483e8817f106c1be807b0641023604680bf01e7051c504816d147902fe07980bf030e289205fc0f3017e24840b98a4c81e702341a380f3058a157c00b82b305ca0da409f815703ea12ac25e83f902a2114c3fa415182a605740ad8157058a0acc1b5855f05c60ecc02a8341062611242218011064e08bc0ed825108a6167209fc0f3058a0acc1b5855f05ca005c1a3808d02e605d40b7856507fa05741f284b90fea0ffc17183b3118e01541a083130886004419381db0b3a0942079c0bf01e6054c49682e5027e114c48f413f81e6054c49682e3011a02fc1d980550682054c496815703ea05740ad83470ac20acc1b4836b095612f41fc8449088608bc0ed831306c609442de81bd0b8903ce05f817301d3197400787f2811b02fc046813f01d20b14079856d145103ce2af82e5002203cc34940e9827e02fc046898b0bae17542048151080a15b417182e505d20a7c4ba845f077603a41e041518baa175c0a8897505ca28b20a8c16d077604e409a81af0276231c48c82b0827f02fc046813f058a05442b68a26827f262c2eb85d5124210240b98403080a15b425482e5053e117c09f415182e6289209fc3c3027a1a12079c3bb118e03360b68516811b02fc079808d019a04fc15882b305ca0dc450d413f827e0b141a382e5055a14ec2e885d3059104fe10a8a2e819b033409f83bb02a224b41718055068213cc0d9856d11ca005c3f341b3858a23942d985b50a3d05461dd816d026a04e409d81af118e0ac41f082c5056a10041b884b711ca16cc48c413f868e054c4fe8565058a05440d982e5055a14ec2e8813f062d06ce15a837111a105460a98565058a0eec1fd834100aa0a2c171828f056a169c1b888e4819b03340d9815102ae24b40fe82e50a762384162856c82a305640a88474836703340a9815513fa05d40b7856503ea07dc0fe82c504ea23942d988e107460e941a482e50ace08cc14a81b30a6503361a383bb019a056c0ae811902ae24b40fa81f903fa0b8c02a834106260c5c1c48369055a12ac2b684bd07f223942dd8449064e06cc12840cd8776054c0aa83fb02da15940fe8341026a0b14145813b110e2392046c0f3017e06e4046833b019a24b417282050ada2532102c2c512710336046833b02ba056c0b68175019a0ac41728a42836b005c40340cd858a03341728938819b0f840ac8347056a10041b484a5019a0e8c1d28115022212340f48143040d033609a813b042a0332046c0b508e60eec0da815b02ba02340ab892d03ea0b8c02a83410ac20acc2b68369095612f41fc8449088608bc0ed82050b9e139a046c1b502be0eec13180b514ca0f6c21d816d02a204d409c814502861314207800b00ee073c1048247011a0ac41ff83fd0b310236162886f0b8a171c402834d011906e6079834714ca02fc118833b02b2056c0ae8111022a04ec0cd8195032e06fc0dc81f502a224b417280cd056615b41b487ad09922252066c2c507c2174c4bb85d10d0215bc14e80cc867702d4532815302aa09d40b6856503ea0e8c1d283a7058a0cec17282ad09ea0d161a6831686770ad41b4848d094a100420489770f3e118c285427594ca054c0aa83fb02da15940fa8349069a0b1427a423181e6299405f843b04c60eec0da815902be0464088892d02760b8c02a8289051e15bc1ae839f09e21b1a0dac3bb04c629940a983fb02da15941a0834d026a0b14145813b051e15bc285879e823305b40a8838e81e702fc0798231036a05cc0a98159022204ec08c8275056615b41b888d884eb05cc0a983e1067611020dac1b505ca28cc1a3837109e60acc1a282c50b7a16fc14f8922846328e40da82e506ca056408881150a0a04ec0cd88c9032a065c20483c302a210fc20141b58abe157415a40f381e602fc524818782e6114a079c0bf036a28e41a383db01e604ec13a82e5125e247c2e085c3030e0d942b783c3058a0f94118815b02ba0a642308a1f056509d61a389f104e903ce5328111022605640cd8153032a05b42b282c50efe03cc51841b5817e06d409d838b04c609e41a38a6504ea0d940ac815f022a066c0ca8197037e05441c8807714620f7600b87c4872302d400589f5006e15b42d24365868e054c4fe8565058a0ab42de892305930c5c1a2829e84eb157c15885bd0b7e248c204856f07860d9414f41b5836a05cc52381530336056408741b584c6))) (q (q (ReplayFast.packedGroup 6 0x66c1438a47068217640ea83128233061c1c2811889770f5c1604385802e2a1c00b8003097629fc53b89f485770c1415d40558006001c144805506820c1454642bb870a0aea53bc0030022102453b813b0ade0a3c14482e305f216642fb49fb802e27c23bdc011055f184c03b861482330a2c0c383db0006005c3bd8a8714f6051c5438a7f00220b140018623027e0abc08c856c855f0b14157836f002218aa3bdc0170022187a292c40907c506c60d885248237046c08f813b037a04440ac89fb0ed601dc3bd48df90fe01dc46f4a9187ae16b2547c3050a152a3618b836905752a2e232844e8517005c14588f09513003c3314a8588ca0454250c4a108650a2e1458017150a0eec1d987fb0b0a28dc4064a878022185a542c01700f22a140088612950b005c00886190022005c0018a85097628dc30b4a85802e0a2c31144bb9412051c08984bb022110960d0842494eb07a45274a4388aa290c227428b802e0a2c478c0110c410a2e00b828b11e20eec03d800314ea1f7453b840902760f1414d861494eb29d453fc0110c3129d61dd8a6691e301ec543807911e229d428287c694eb0edc2828a8491e301e400484c114fe000c20488f1151220ec3e38a750fad2a26001840911e201e400484c114fe2a2409d856f051e0a241718401094e20044e788129513044c0cd85c9150b1fc44098a7d82e614f2145c01714fa0eec03c8003081223c41458113026e04d40f480dc85170eec09d856f051e0a6c144828b0c3d039e1ba820101ce02f253ec07900f6000c53e82c5150a2a1e3e787dd146e28b2542c2b105660b8c1b4837514fe106c20483e307ca0a3c247828907460edc541c48b09062a0612084b494ff20544018a370fb129f63e68809146e1fda53dc113022211ec09b813503d206240b582430a3129e609d845b078528de0dd8a3694ef044c534813694eb08044f048cd90b206ec4664a4d837e2882260c3d7098123c620c835114992146428807700f223c2428c85100f6224a539c219035905e6175817894e3004430e428b85c6157a0f8c28b03e21152537c1fd05a11436286856e949b0a2c526805482f305e40d241d7858a075a536c3110119075e189834103ae01524e7c1fd139d29ae22e834d05d129a60d7857494cf000c52bc1fd13d604640ab4a4d851e0b8c1e0840108b612942274a43848e12ca520c305088d258e43d807912c527ce43b807912c12356439807711a9213605a89f283cf079c23847e58fca01ec03c884c947b202c03c87c6947701ec3ee40bb801e1a2a041c083017520ee3e280790ff116162c2883a943b28743e24901920201e442b4a31816a01f2517c34b09e528b63fc807b0fb528a63f3807b107523f647e807b00f2214a47ec8fd00ee22aa41ec83d00f21f4a47fc8ff00f601e442a47cf94521f3c03c87c2945302d403d87ce944f1f8c03b87cc920322bc03b890091ff22b403b88fe8fcb21d403b88d68f9f1f3c03b87e48e3f1c7c03c86e8944b07f452e4a238026207a50fca1f002a004c4114a1f8e6a005c3714a1d80ee1f6a50dc6cd00ee1b3a50ac3330991138e2718376941b07fc4ef45d38342174a057c171015d280e00880170c412806204859887fb0b0c1fe827c85030bbc14049fd91da07f44a349f58022188a4f9c08700f927c63e380770fb927ae0fe815492eb1f5403b87ea925b1fa403b87d28fa31f4403b87e69243092407f4919869609fa46cc74f001e1812463c34106411eb6147834103e507b60f684708f070fdc187804c8b9b0a442e6476f844608843b7477f802e1d3a0d1c1a3009d1dc612584508edf013c18480488c1b08ec12f45d788ba0ba22eac1bf0329174e0fe81968ba30b142b8423d847a04e218fc33f063d173e12584b28b9b0a4c3044561850211161718445058110fe1bc8561087d172e1a081af08b611522e4c201032d171e1db846283ab0e5c0ea45af85fa12da299c1e30a6516561d885ae8a970f542ca438b80f20e2a265c0390a9512f601c84bc887f0f5c21f447382be054a113c0210995011e113804686430eec23941f387760c82058c1f30161029e01080a68b8b0da41a08322894308a425045c384c6280a2e0c34f04fd132e1dc81cd0271070e0f581ac81f705a408840a98152070c07d84ca8b770e8c16982bd84e60bfc15e45b9882e134a2dac3490a8116ce20c8351064516c62538448857f0f5401c82db057d16be23283cc8b530dbc159434785b212dc1a345a78692143a2d2c0c1051e159a2cec29104fd16660bb8404808f011c071459783da10bc238459585ae0afa2b9c28b05fe01522b2c2bf0ac30bf4160455d87a6104c24a848a8a970b6415d43cf87660a8c1e7453f93e609ca29dc46508650fae24883ea83d307a40f0813680db05a408a406b80d60004036420b82fa082a299c1e10225147e1b983148a3b059c0b1825e8a33058429f421d844a087228bc2d7054209ca285c03d05f20af227ac3010616111a273c3b90b59135e01081c9027113261a58312898b051c1da830f061a0f3a25fc3b5026d12f616d8169009912ee09b824303c2293a25cc14703da044a25bc2ff04e51096248842489570dbc15a44a986de0c52251c11503d20442223c025088d124e112844288f70444110811288eb051c0884473804a0152231c47108a105be1dd816e88bf) (ReplayFast.packedGroup 6 0x3c35c489f9162227c04688ac8c1b0edc1a885728927097c28e84930229086610c860c94ef0a8c1d983510b5e0a12270c1d509c1078e01c843e81bf08ec08a811303c6037a096c3b1151504ae095812d14ed2a461dd836a951f071c0e58518951b06f42bf4a8785fa111a53fc3d70826170a477c8ef00721bfa26bc0f1060601ba124c4d70392092448340cf819e29fc06a453f80460a221ccc4cb05b20b8c29f41078732041a12dc25304b6060a0c4c0d30312094c0c141b1836213543e24107887a041a53fc23f0205112e225846c94f700941dd813506d6044c0888a77848629d20d9c1b305fe27e2538c2d9057913560df84d494cf2994434439d8cde0a4433841f9852e0a6c49c41b1837606f43eb40ed83f20e740fe81ff01da06c4083472583fa07fc48740fd81fa0402384ca670e4a07f43844a67840607fc37d41e583d602b2051c09b03ca028a201c4090805291e17e82a7854e09ca518c3390795240e133841b09a5163648181ff11ad0cee19d858c82370f5c08d4a2785420b4c13941e583ca02ca508c3d309cd27ee1a88a5887df0b5c1ea83ee89a3105c22a42eb85d613424fcc2d704e527d60d7819493e30b2c0af83ea93c3051c1da813289d3000c1ef414f831e053a22fc113022a050c22f418b831604e4124825e880f0bbc203418b826e062c09c40fd848a027c07e44d98036027a061c26501850dde26c84e906ed05d60c7817481c7088c071460d83c21832298c01d077205ec2984383870615724edc1cd004204da4bac3b907760d7a483c021013123c60f58098919b0074098418d88ca10441dc801d0256048c2288595049606340c148358486063412f477b828e044a24fc3f307de08a424f43cb879603022eec30b07dd0f2e1828276854b0a9450883ca8bb30b6413945d1802a004400b85dc85770bfc15d44c184ca130221fc3d7087d13761dc84dc86630cc430b45ad8776295a29dc26313b513ae00b86d0890715d408a43fd84ca2a42195c41307a6170a179c18f045205aa102c4950905036613283b501b1075600280f282370be400f811a8193099406441a3882214ea075c01701d60bcc0d182050656289c10a81d481d703ac17981a3040a0cac00b8a270fa20946172825081d7002407585ad065608140d182f301d60f4c00b8a270ba224b2160c49509d5068e0d1832b040a27ea136c89500ee23ca135c89b00ee23e20d1c017040a0cac0d1826b1439068e195820505820e5c07580151436068c496826d14720752135c2050656002407583d709ce0754160826b072d09b61eb8009000e16b43e8829107f9081600b826d002e176400480eb040a0f5c273850504d6204a102c0170a0a0812136c50504da20220d1c0070345176628282c103690ff61fe852486570cac17945ad876216b2075c28b0bb21dec00b80ea8f9723ec03b889c8ef70cac16083450bb30a2c16080170b6227c419588068b6307fc281426b869209fc1358312897f051c25f44e3822604540a2851889bb072c0be813888c30a3c48c43978fc201dc3e54345802e20ba145c50505150cae1a5831304d62462179c017058229c216dc34b13a10b1617284d085830c4416042bf869a16c20d1c2bf05b605a40d1806c85830154145c01714fd015600b805511e109360ff89e0834f093425a40eb85161f6202ac017058201541d983bb01d60aac2ec8a37010e28c43fd81a710010b0600b805501d6176417982c502320eec19583a50746001c17c82c106d2141403b81d5125a06f4510819513de0c541a287ee85e701542ec82f3058b0eec195850503aa07dc16242f38232176402a83bb05e60cac1d283a301d6001c17c82c106d228c40ea81bd144206544f783150fb20d160cd8975064a125421b432b8a0a2872179c8691172279c49641f7837a278a0d3c34d037e1ddc5358583032a2884174832b03ee118418b8449034e0e5c27184dc80ab03ac179805481b30f5c06c40eb81d628dc1a2456d814a023a075c01701d62a1a1a2c017068914d645a8077120d0d162ec80eb03b60d14136c3710a6a09b418a434583aa28e450e41db8a0a289a075c0170bb21dec0ed83bb010e03ac4fa41db8ef60eec2ec856d03b620dc2c18a6b149a0d140fa883510720da42ae41db8022076c535862883b7002400885130c4e076c315456d802215b2075c00301d51dee00b83bb14ce1dea2ecc01711e20edc008856d001217641d784110022005400385dd02d201b4251876f8ede06b22ecc011076e15b4290862b07aa187c1db851380060dbc289456d82321892289c5130461148600485b88a1706fc46643e384060f221c2c84100f61fba162c74300ee1d12145c0770fdd046e54782888233005c08c83bb023608160c387f08237141400b811a83ab1fb403b87d682370a2c08c83bb076e0ecc1d283a303aa046c162820514fa1fc2102c11907760edc10242c5946e20041a68777064a0cbc162411b8006001c4f88a1d0fa205cc20481a502360b8c28582c105860da41f18317051e27e20eac28b02320eec1db83a50622000c0ea8205069a1ddc18b8325065e0b14404808d06de2052162ca37037e0ba43ff81950533116c2904205830e20020eac28b02320eec1db83b3000627c450e8a270fa205cc2af8205058a0acc204856d02ae0b8c0ac836f08060f8c08a828f0532)) (q (ReplayFast.packedGroup 6 0x19921f1c37507c52b463438acf801e20720a4c46d0b5605245484085869a021418944f985ee13e2523c353148d206e41380551035252e4a5807910e12b36009873693af00ec4eb4a8184c20e7a4ebc26313ad22361a4834b111915ee3448a6d0d1915e61b489d8879f003c40441018aba2a04102402380460d4c04d80a3016609540804339876629dc2bc8339079e0c1c2bd4acb90ee158c4b442d5882e0edc54342b985aa0ae2564c3b707f915861a48560958f057c09f4ac5851e0f1a2ddc0390b752b0e39d801310511456012851495830d2c1184abf83fe28840668156957b15f432947ef8fde2aee00786588fbb191c00787dc820b007408244ab8cae003c3f64235895608d41184a6186aa2aea4f4c00f0fb516a617284aa8afb0b94530454d852e08ba254c5a90a9a12a21e7c3cf0afa27a2543c26109a5296e1a48230918f008c1a9857282b7056c04c45cf950e09ca228c3b908a211542e7822706b51dc61dc837904be1dc40b7423585c6231a0c2c13b030a2a440b681af04691656192832681e303e407843eb87d612441618a5a83470d242a9414d8346053412f840d0b2911a61dc841904ce0ebc0a38469022611ec51881ac95770ee420c826700f207345318459075e12041c34a9d876a051c54e4305860a03023f1c02501e51936326800f0fc5115e1a4845685370a5c14d8726849b003c3eb40fd849a22a204dc0fd0135032e12280cb020125be4b78ab983fe07f4485496f92de080c46d44fb827e13ec2b741e7889e079c22c428780460d4c1434051835a088c0284ab780720382539c30b13f1127e1ea849e91f723ec0fe820312a923ee46981ff11f5088652a822102d5102e08a84a314e5063e0c7840a956b0bfc2ec4289807a007c034830d05112ace16f82728af30a84060421f843e2a042bc4ab1939610244e3448983ea122225bc2d3096e0ae22abc5450aae0f1a557c6d1001e178a3a5c2ef04f907ce1a881f2847f08fc3a54aad84a218cc00787c895571bf400987de8df7005437d4aa9802a1b924fec9fd040607fc46846c5801a1b1235fc601001a1afa553c2510d192a9600786ac95471fb400b88ea82e317fc0b8865a8a7f0c1429f48df8286051412f48d78286051454b84e28f5b0f1c3d68456892f104c24b843291ab0cf406047eb8fd6237c46b836f11a92a86088815905592a7e1a484ac87db00fc21f409186960242179c3ed05e511a61d1814908d22a761e68a0b86160f421b1c26506c5259624c83f092030a842ec48af84060b42283c3d70a0d10c61018430907f003c32847eb8fd625941ba89568fd70dc41b9895e8a2b06540d7850d827204dc0b6813b0a1a0692285c83f00f61faa26bc90100ee01ec457449b801e1a02165c15f059508fe007860080cb08fc0324181830210ca0a6c1a3029a052c12f447d8002001c04f439d839a11f21b5c14706d5076600d84d681530764054433587761452197c41d065d0b861708a9c83f307e41ce42e1810e142a10ec21d022904b6208812c831b0ec409b818d0265068e0d5849b0345083e10782e102d201b41858a0b043b09dc139821d06160fda184c00305470ecc15140678006001c03383090006001c501432f865e0ccc19a893c917b0c6419e4309861209ca0dec87b037a22f254ec84b037a21624b8c1c112e12a66403800f0ce1293e0b485d08497092c5274a978356097a220c49507a61102142c3b706a20a121bcc1cb038e097a15cc3d706f20ae2165c2cb027d2a560bb829e87cb10241f24a6388320c8a1eec3dd10bd27be1848921861a09ca056c1ef0159177614b85c0830b00940c24191839e097c0c88594874f008407942a3854627ba11ec4950bba09ca034c067124201a2002c005074e08ec11e46a78d0e03ac353432f901620441978804948f0bdc00f828785420a1a27ec2e509f9081620983d30409281e01e843e81c3012c070804c94070bfc186806693df291c144455592320a3c2aa84c889bb006c08240a1813e028422a44d1874a04ae09b8113026a04ac088433f803a1372190c2e714c50ab60ff815485230ee40a281c70265094600b80110c32005c00882510b6218aa128c017002209440758a0300f62a5a145c51904be09be0a1811084a30a2c00b801104d2174454a861904a209bc3118475028e0ed4079815902ca044c01281ad0c3a27ac0f084b90c2a0f442688a59051e18a450b8a0284df005c00882510c4e09a42e883210c3a0a4413e82e3067e280c19789ef04de0da416182ad042e187a19fc0170022094413480bf0a0a1852190c28b152a07ce19082ff03e509461458017002209a42e88a9504a218a419f86230a0a185452c80371406157c503861c8abf0a4450b433f952a004400b80f3004a008430e8613069e0cfa128c41305162a54008801707720ff430f825109a618942af82e305ca0c8430e4251952a005c008826303aa187412886228517004400b8a9504d2174454c802504c60eec1458a9d14050a2e00b801104d21744075800b006e0a2c30a4a9d84262a6e30a8a570c312a6600b80110682187419fc01700222a542ce862308ea03cc0ac801d06da17da187c30f06120fca05fc33f017d2a5e30a85050c312a5600b8011030e185a2e8c5d1152a186c00686d4952b004c00785e69527280c342800f10352a2e00a88b18bb6) (q (ReplayFast.packedGroup 6 0x1f5208cc3bb00460a1c0fb80b5023208ce11980228233106c1dd8023003e098c42784d310aa04644e98aa883ef0eec011828703ed0a2609d8886850f007c27c41f7816a07dc011801f00e2106c1dd8023003e098c46884d311b604644e986fa83ef02d40fb8023003e01c455141f78046007c2c181f50faa00ec03d8a5906fa084c06a834104560a1a05ac0b5051207dc152887310fa0f8c43f42a58046007c2d6428983ee0eec011801f08360a2419c8a871462295c43e887710f221ec56c850d024229ea144c1f7155902d605a83bb00460be414441498046007c5188149054907de0fb8023003e0ce42d684d483ef0b541288023003e0eec0fb42d58b021ada143c1bf0b06122422441f794ae2512057c13f0f81008e0578a27004507ce006863081fb03f41c68995034a266207ec997034a266a057c0af01fa2362080c37d020103f605783ad050e07cc43981f3075a0a1c05780fd114e0e2c4fd8a310f9a19342e988a481fb07cc1d68287015e07dc07e88630fc629ec2e78a31114204ec14783c7114907de0f983ad050e02bc16a81f710c50b5605781f3075a0a1c19c88a10836098c1dd8a7b0b9e134c09d828f0ade228a142c6a5001e20e20f9c3ad03e60e2c0578431050907ce05782a1075a10c451b80af05aa24540f9895c85ab02bc20d848104c60b5426983bb126912060578481126a14144fd864c89030ce40578a7b0b9e07cc09d828f138215bc4e144318ac610c405783ad08760ce426a8914886306fc0ca819b051a04521d6c0af06a709441a8c683001e2062150c3cf0ce50a16351800f106d09361d68ad883cf11b41e6417985422aca073c375086102be13180e7083602bc1db835102f2079c2e84179815e0d441db80e70836098c0bc86b703cf0ce43068a3100060ebc2d9848103cd05e607380af13f605e4306800105420b7c142830301c105e605783b7118e2ab42598ad4815f02bc42280af01ce0d4c0bc824c8507003c318417980460ce405784d5041e0a0c00786790cee196c0bc85fe89ab29ec2e787fb028228c433d42838e92204c2b187f0815f039c1a980af02e2039c0118353015e0a0c19c820f0eb6297c27242838672106c1dd802514f6173c543821302760a3c2828adc815f008c19c82830be613543be85fd002602bc55745fd946e17be54686d089ab29ec2e78a3102760a3c2f742838046039c3ca8283041e13542fe800f0e8d17f62fe89cf0bf5135626a800f146e2994333428394b2084c1418ab28f2b1aec01147478e8e1d5c4f3874489ab135453789e30fb5008e2e88ad50d6e008c3ca8025042629bc3ea402380f213c4011479588e228dc55640e781ce0e2c56a80e707161e5435b47d584a2192400787de8f2b0edc4638aad096707cc057847184a203a21c5c3b706a228c453b841903ce12cc521825508e1039e073828715aa0e2c073478784a21e1632e800d0e1907060fe815681cf039c0e081d18bf2003c3a141c18faa039c0e88339146e1e540e085fe8efb22c4009800d0bed07463ea81d10d770a842e745938bfe003c3a441d18faa1aec19c80e703a217f43c387850efa003c0df85928d771f5407386bb0dc2204435e80130e9120462e7828f14f604ec3f18a310bdd1b86370860e8d7717f400686ba8fab039c56a46cd8f1200442ff46bf95161afa126c631001e1f1a073ca5f01ce2ab419c8a310d9a093432046cd8c2629ec2e7813b051e168c1e3863f001e1f52309c62f001e1f120b8c171001e004c2ef41718c260034366413d8c5e003437340e781ce2044423833902e219f44b4813d13ed211e073884710912b7e128866e90932514008867c908f158c408484593fe179400986189023039c35b8339146205043fd880514f6173c33dc13b051e0f1c33d800f1021201632d8803801e1fc23fdc67d001e204a371c00f10191ade128866f001e201235ac65b001a1c2a358c00d0e3115fe006800f0dc5039e51b857f01ce0ce438b8a7b146204ec35886b7001e2122358c7fb001e1ac429e86b48ff7211429e88468e2f19b400788028e2b19b4006871681cf15fc38a820f06721fec0128a7b0b9e084c09d828f01ce2b763f3800f0ca615bc32847e78fd215bc3f347fb83a21fec526c66b001e20023fdc1bf0b26003c51885370cd1164e1078a310ff61ff424e846b0ffe124422e85928e2b1c543f18a7b0b9e28c409d828f0bde17ce37085f3002618a2370c00d001e1b822f7ca4d15ba004c2f783c70be12b7631183c70c4d2936006800f0dbe14f436e4715949a19ac00687149597191400686f8954f2abc0098a8d801a185a2bfc57f14cf094453349278d1e1eb600687348ecf249c00b88008aff15fc553800f002220822bfc1bf01ae1d9c2e882510cba15fc3244767801a003c00886d50fe61f7c2bfc025042514f60df87ac89cb1d743b58767151a17e20e0c791038215fa0a7c113029e04521c5c4e506d2231c1d2838a82eb044c0ba811482e3070404381170a7a2b2c2bf817094cf1a3c00788228eb7299c3ad441f864a107a56dc15f06d92b6601283bb027204d40d7813b0f590a1e2d7828686a70d4c03c8a5900451436012850c83e30edc0f84a8588222a1219ac025066905260a4846a95af0b4c13b42a587660a9256ac251047d0dae1da836a93b70ee44ed423d87a608f2569c7fb001e) (ReplayFast.packedGroup 6 0x51c11f80f302260e9c000819b036609ec2ea89d10ec509ee4e8878c844b0d24112879f0aa61802112c20f044a038c2db823d095608141618369056607ba112c3490b2a09dc06082d7051e08942d287b4844b117413d829507f20f020eac3d309ce0ee41fe81d504c20aa417d82250c021e6c0b282e50a4d089613082a905f6173429382e50efd081e2c981e30b62081a10fc57f0c21084e0a880e2840f1844007875883df1d3c361416585260a5c3cf415194622b52071c3910ea903560c1840d0799026e1bd803f00f628c42a5856501a9015e03c82671462002c02b821305be09cc18680e302ca07bc03c841b079628c410785110426044c27181510492026c1d188bd150507be0d6825514a1038e08a84a300a1015e03c841b146201041be8057022a102c25180e301a206b40d38225090d015e02b83d30b16144411084b5031e121a02bca83043e08ac0b18617091a081c02b81ef120d026e03c809a83c7078c00f888093ab003c30141e383c613f456a41e391b212dc0f186be82cf044c08a816711bd07ae0f780b2821f026405981eb021d273e0dc85d081e305f407849c3893206b20adc18302b6095405947c180421f024e0c2dd047907be0f581ef022523c60f088f09373066c2ea48d78a72235c25e499980261c3a3c9c0f903b1185e29981c90a3916de29c851d022204540d588de8a2314442db81148bdf17bc10785e30026185a2f7c20f001e17ba38dc77d02791c46388800d0cc51576007868e8483003c33a404d80720b642ec830d0099081610282410ab9119e3c8813f0f2506a6338800d0e35053e208811508ce053a0a5c1a90a3212f408a814b152d128624a890302d2110a233c467094126560068622821f07bc08747218bca15343904971801e19e24b4c56505b201d455b493584ce24d2468c8d1140924d603c89158036274a46dc7cd001e18da02ac0550a75234612e8a55029d231e08a8113029e0964529485786e202f23d5c13b09f5118e257846282eb05d43d545a78b4e186a340c00f10ad169e34586810b4e1a32458c45d137121ee13283d5075d216630e8857801a1b5a42ac691109f003c4124847908e21262f5800f0db11896009800d0c491d3e009874e831f04540c78112908f004c006861e90730b7428e821c8be317c4313c0130c4d17c62f886de903718ac4f886248f47004c00785e88c4f003431345f1801e17c231cc57f0be90e3e31c868285370a6c2f343758f3e1e8c52287a4846f080c1ba838f046d2046128849b102d1ce639c8013104d1fee36b80170e4d1fde56688248fc71d34532882a8fbb066c1fd4175801e003436d40d5807e0dec0ba822101c6102c06a47c180ee030a382c3d903bd123624681a701a11b2638286f3073e1b223d5c5ed002618823cac3250a3d06f60de81bb12e112f628c811087cf10241f341b983720c0c25e43e787ce0f0c247845b08651df601c875a8ecf1a5c006873c8eb70f5c53847038ca20034381474989521e32304c6c7001a18220bac115022605d40c780d48e8f07fc52e44f3869213ca1f5c1130222066c0ac83ea8c1b0084306450d87761432127c0f9049d02160df8084879300fc1e44055803e01522e4c1a10b9107160e2849f85ae29cc24f46fb8c0e1a9600787508b870f542e1429b85361cb234cc54d0f711a4e4e386ad0a9a26fa1f7ca7307dd19ee1a58349114d171617384ad0b8a0ad2330c9d10b8a276231cc2971301183611381cd02b517f640d80eb102d0afe0df82be8acb0dec55a84ca82ff00840bf437f87ae0dfc01f85648b6704ec56245ad8f5603ac3cc4599807a01c45304581803e2a622b5c00f0d25158e34e800f106113de17284f68ab303940ec453d801e1a6227cc82f001e1a6a272c00f0d5d1356455854d0c7110c61328430888b0d2c22284c689670d3c2b64437835610da127c1c902fa093a1aac07906a9028603c80a089570b5c11e4489867a09da240c2c70ae10a9e16f82a687930dec2b2403d84ce01e401e410186e608041e440bf820202fa230c267073d10c61ea81de884b099401ec03d13a90f8e1a0856a86ab0d5453140a18772106401081cd06aa028213ac2ef02ee09d2038c01d00e10f7624883e6875b0ccc212438d88c217621c5c2ef14010d5e17785988673001c0d941c585ae071217cc3b706ae15ca05ac33301690a9613183b70b7102d60d0854480470034384401f804602d403c8a47003e0a9205ac023003e183405a42d5801e20ca152c26313a6174214cc00f0cd509360df819505320ba2119c661001e1fda08cc7fd001e199a05ac119046602d419c8848823308cc08c80b5067221bc0088630823329f405a83b300460a1c08c417383fe07f442d40b5846602d44028173049a21dc2ac8630849b02d4119880514fa1fea119c023003e01c41198a39146e273c42c42338046007c03880b5046614144254233816a29342c081f793d219120a4c18710b9046608c80b514910466011801f00e2046405a814910b2273c4354149816a28e41ee4119816a008c00f807102321d9c4e78aa2823329f42c08a32816b07dc0a481190046007c05a80710fb9046608c81f71462008c00f80b5046601c4429885910b6215c0ff824c8467008c00f8071023207dc5188023003e02d453d813b09560eec55f89090a7a24320fbc233016a))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc17f8347000603cc5568895120218ec00686f0868f2ab4144889d018a1d1c3754309912622ac144c5cf051229ea12cc25d04b205ac25142ff955a07cc062812d05fe1bd429586ee85ff010c0b84185825a07cc556833910fe21e443e8149094e21d400180f310ee14ac43885cf030a221a0f9c1f3155a001c19c83d7057a0b0c1a38a2705fe225c44a8ac70dd50bfe556833903e60f5c1a382ff0de6003431e42ff955a001c1eb82bd05860d1c25b82ff0dde2b1c45542ff955a001c1eb82bd05860d1c09682ff0ac222d217fc13f0a4a057c14b85de853b061c30941f3955a061c00180f30e3504b65568339025a2ab403d8a31096e0c440f981730a0a0a0e3e789df09ad07ce1418a3c825b061c5568009025a0f5c273871a825b061c556812d077216ec42e886d10d21d1c373412d955a07cc09682ff06120a7406286e886132ab406286f685ff2ab406286f2853b061c556829d144e031437885df08121bac0018297078a152451040c5800e176402582bb05fe0314265429d955a1b9c43385d9051e0a72096c187155a000c18480f310c2219442e886d0dce07fc1a389ed05b20ea4192851f0a8228741a089df025a084a0f9c18703e60f7c436874710d10f7e0f98003157e0034321429d87f60a742b743b38a562002198c20f02e10bae0868138858f14f4416419382be064a158c0130df1052e0ac810c825b04b40a542a186960efa0ebc18708e1015600f80550cba0a8c25486650cda0ac433382cb02f2178a02ac26301d6075c08480550c8a0bac34a41d78bc60b1c0eb83b30cca0b2c33382a10565075e0eb866707be0a861b783710cda0a8432241d78662075a205c5f3108a17540b843f98aaa18c21fbc2ef14550fd613c81f90e961e221bec72312b612044a140cf830e033c1be43f1922e03ac4884307910a263c4c6821b1315033e06780710ba1033e0b480fb00da033c25183f1035a094c183837a87e305a4220437d80e211c2150c07106fa004c150437d80e20b06275870c84570074089818304aa06b20b1c4170772072c23140bf80e2099c50880be819f0b041e9806d07ea128c4e1407187de0ac41be807b083628c413083d3142201c41078a83093208ac246840b0412058c0b3825f11be060c0f081310002008406743ef830e17ba1e6c7a310b10ec64a889530a8a25321c9c39103a614ac34e439183a61a8a0c5c253048a062a158c9c105ba1222150c0150fe5086e1a785d6841712dc034850509fa193452c807106820a040f141f589720f32034c4b70b0213f4150406580d201940fa4069814201c400e82e513b20ac41b482c304e60a3c18682ff0ace01a41a0800714c507d651889d90ae20da41618273061a0bfc2888487034e12d40be806a80cb01c400e8a3103ea102c10d820b031e001c0cc81af119a237c4f78064831f102c0828221031d0dd620d826109ce28c4288837502b2102c08a84a3090a15dc0d64375883605540fa857909150d9611b897086bb007c27e89128657228414b863685fb0a3408842d7867e235a13dc1871225012e16f89210095071625b81c4847b074c34a4225803e02345328780843f299434a42138ffe003c334412d88ca0ec422a8247025907be13382650701075601284e301e6044c129825504ae072c3b885c7089607c20d9c46d07a105361ae8572814f06cc053814d0449029e05382128367094400f86bb0f3a029c071832b0d761e9c0d982350f3506ce0dc85170d7d053613c80a701c614e40d983b9086205340ea81ef0c0e1ee42a687b283df06cc05380e303de0ee4218820f0a72087c0a6c147029a072c0c641ef814e038c0d983b9086209443d385a90f3506ce0d9820f15a906ce0d983910d7e0b5c2da85f2836707bc06ac175042a17ca053c1b303c6029c30885ff03fe065c0d085f6814f035405381b315aa078c20e820f093e08f414b800d045e1b0a053c1b303c610740a380fb014e0bf423481130222066c0ac836506ea09ec156876c86eb003435e427b8baa09ea1b2c5ff0bf2175430742fd828e03ec35f40a7828e0ed401080a1014d06ce06a827903aa0bf4107836501e60e9c00081b303de0dd43cb878f15821d721bac47502b209e40ea8375055a1ef21bac3a705b612a43b64365883a083c24f821f83de087c34c8606843f12a410f42fd81aa1afc0dc816908ea0944300879b0a9a1e7a053c365014e12fc12d883503cd035620e8375044a13d406a82fd14f60e4c03686be8727114c08583f685fb0bf45204375844a035420e849f003e0dd43cb87490f1d0dd6107837487231b143034375804a0eec55f821e81ab10741e9826309ce035427a8251072205b41c9841d07e20454247819b06ea1084107860908ba1b821c8c41d07a6098c27380d502de06bc1c8820f00da15d436643918c122b64370437b828a0f4c46f851d12c9035601283bb028e0dac50485ab04860352154c757002e1e9214ac29707890a4e23d853304bd09a62e681650c0108fe2e785b314f508f600686c683ab0754112c2250f32083c360800d0c0508961348ad483ab075412882250f3a1eec11e8147074e044c3c789b90ec908f611e80e30f72117411f87b305ae0fbc20f8276847f1534303423d8b6e125410283ef06d208f44ee87b2844b089411f87a484f70034365423f841e1b82112c349044a) (ReplayFast.packedGroup 6 0x1c06b80490096018435d806680c305f43c9404b819a012406b809d017a000c0798077000e012c03080670116253413688290e7607f406d85590171022e0668077013a035c02480bd00960184003808b0dfe234c165874702be19340a487ca8117012403ac5051089019e3608775144a1e2a030c00301e601dc003816f035e024c0ec82890ef227943c8404b87b6012405e804f0d76012a027c183031209ba025c16d019a0f6c0248259017a05ec12f847b024a0484025804f082205b40668049017a16bc033809508b21294201809d000603cc561404f80f2109c46a404b88f604ec05e804f00961544078404f813a000c07980bd07b6012412c846f08f604ec0d58115092e056427d826d063a26c2025c00301e6027406b80bd01e2012c204856f034a13ec1e18403051e05641cd80c105e2045419284ef03360ec4189851f0a46055c0fd81068097000c52b894c8093035c04e80bd019a001c073807511ae138c04580490202276c46f8223009501262718003000e0eec53d8a7511be088c027804900c214fa045c0cd11ae089c08083bb02de025c17b808a8203027405e80cd00f2000c07980c501e215444d389a11292209405a89a481e30274066800301e601dc1cb88f311a609ac05a88f680eb001c03a80f081cf000c079807701ce24041448779066a1ed2073c07900ee03143ba85510f51035e06b80bd02f2035c04e80bd019a01e403b80c501ce1a442a8864a81cf299407340c5800e1d6c06240e7813a213a06bc09d017a0334073813b01ae0a3c2e7868115b617a2073c077022229ec0ac86810c9627ac33840d7813a000c07980d70ade2b0a06bc0cd000603cc03b856f0e0602f400180f3144e035c00683350e7d035e19a869e813b033406b8079013a02f407380c5036102760668079017a039c19c80d7018a07cc12c8241040205d4080809d0be509060668079017a035c07380c510890816485813f121107ce0668079017a035c07380c50362033403c80bd01ce0ce406b80c50afe19fc0fe86b314ba17d2073c0d7019a01dc07387ef0b62033403b80d700f2039c32680bd0fd6153c3f240e781ce033403c81f3048228f20f9c0e7017a07cc2a8867283e7033403c807701ae039c3f580bd001e153c40440e7819a02f406b85b100f2039c272884081cf154414240d781ce02f400380cd01ae01dc326875b0363033403b81b1055e004c2f041b1801e003450d40e78a0a039a06bc0e7019a01e406b80770362141432741f18006083c04686a8836315340668079000603cc380858481af033400180f300ee0b1406b883f0fa1035e06b82c505ca039c0668077000615341578a6d016a194c15a865502e716dc1b4820481af035c16280cd000603cc03b85350a9a195a073c0bd019a01e403b80e702e6191c2a8867482e7039c33980e7017a000c079800706721d6c33b867902e6057c2f24173817a001c0a4c3d7057a0b0c09f40e781ae039c0a4800f017a14ac4094149817a033403c8007147a255c3ad80130e3d039e00180f30a9a1b8a06bc0cd00f2000c07983b907fa039c06b896112ae153433a40d781ae039c1dc83fd02920b14339414987720ff407383cf06e2153c05e40e78a0a035e066822702da0ee40048a1107fa033403b864d157a15f4007892c817b1adc06680770a0a1f5204ec1cd06e60efc05e834101ca02cc04e40cd955a035c0668311146205240b988730fca258c073806910fd05ce06b80cd00f6061c518801f06220cc4282864d1096135c3e7885113be074c0b9806503c505260668311066221e428288fe819b061c19880d7000603340a4889f019a0cc406b80030362228c11988a701e6228414488910692154c31b41b1866206c42a881f3125906c60a480cd00060234435800301e622d4144889b0a9a19020a4c0d702920a0c06b81f10b6222a2066c0d7019a06c44318865095221b20d8c1b1053a0ee400180d7157e22a217fc19b05c30cfc271429d836207c4141c5b1116507c625481db8c86003c3ec41b181ae05264398875095221fa066c33101ae000c066887310f205240798877051218c42a68870819b184c35d80cc830b14dc0d7850f068207c2066c3310772076c0c2800301e6105c0d880cd09fa2252066c3b90aa2033444c83970666068428785370b96108a066c33100061534157863f0c7a15f40668536830b0cc400180f301ae224445188a1065622940c2856f0a9214da0edc00301e6035c0ed889106561f343a5876300260b5c37641db800603cc19885a303b61f4c0f9c00f0c79076e53282cb03b615343b082d70dd5076e2fc82d70bbd06c626a81b0837b06ac24b41b1861222b20c2c0d703b62022096c071146201f206bc283029207cc0968185037a0a0c03d81b101ae061c43641b18f860b8429b40d78402035c4ef81b0837b0a0c55681f3030a0c44518812d0426258c45f81bd01ae135a141caad030a0c44518828312c6141426b4283825a06140f98aad14620ce400180f308d60c4414e849d050621fc43e8877092211742048a3f0b350a0e0c281f300f60a0c3ec85d310b50a0e096818503e62ab4518833906220a7424882ff03fe0a0a17fc20113be11e425387d6853b22ec43c88ff107a172445b418583e62ab419c812d030a0a7445c88bb115a031408086f3002624b214ec29d030a)) (q (ReplayFast.packedGroup 6 0x25403d85530b3e16843468211037e019c040808e812b005c0248919012a0a5c03d4095802e0124263834b062e0e54189838912320d8420e80eb0b3e168410880130502024e2f382d70c01024602480170696154a03dc0170622016c353805b002e03ac5674061802e0c444268048800f005c075807900c201241a58007062e0a84263836906e224a417184bb0465018600b806100f608cc02480170696016c03880eb000e16f42df89230fe61324263844506520cb417683d509b60e8418b8377124a13b41fd8a210e8e0b3c0cf819d036e08e4267407b80920b6c00b405b8006016c151818700f6140400b8049030e01ec04882db046502460c3807b154e016c00b838d009101be274801680b701ec0c3801701d603a2019c071009206ec08f811d02da012400b834b00e206ec0758003000e09fc2638091011e0b8c072805b006601bc300408b802e1ddc024407180e2022c33b800f00e22034045c049002e01ec00186b70546155413d407b800603ca038c0710d6d01e60248555002d01c600b8061030e01c403c89130466240435a40798d76005c1888071129203140d4407180f201c4338800f00f2201c038c0170092021c254855100f6003c40a8289101e0a94038812d102608fc46e407b8cfe191c03882890cf101e60c3880480c315540244017830e022c282809300c2022c03d8017001e01e4506865480f301ec51887d480eb000c095401780c201e403a809300f62aec03d800f002e082c32440938126018403d807900ea02543f68615000603cc514808b012e0e1400686cf152a0fec17f8744812b01d4001806100f203cc0498a290116012403d834f0436167404a850a812f01ec1dc84c10c2a1534326409594621f7a049c505011501d604580750a0a28b203ac08b00c2003c04981fd002e19745188074812701ec322408b80c2022c03d88c10fe2005c00989110e160d7411984b712d2247445786948117000c079806100f6022c422800f0d6e28ec4068a3100d2083440a820f0406203c2888155046e05642a38809147e0b6419d408b80c201ec3238619108a1adc034867f041e080c1b281550ce605640264079803e2a6403c801f00f614143f040798a0a01ec00f800f0c9501860308079030e2a2203cc061030e1fe2033c5d5009101865498067000603cc08b807912c226a40308505145101e603c8067104e019c2b5404b8092021c025407980f2003c0ba808b15260314117883080f32a4c08b807881172a4c08b829700f319d4030862080cf1aec54940618012000c5448079011601841dc8095022a024c0b68139035e072c547806702ce1c1204ac3b90116000c534813902da024e007829f0d5d0186024808704f20d7c5448079011602540498111022605640f081e5039e091c03082ad13990186030804881270124043827906be051405681cf048e025c030c34f012601241a780a50bba161c2538060812f000c0798692812b0124043827906be000c0798097015a025204bc049010e09e41af811303ca025634981bf069e15a4052809393a21a72045c049010e05d404b8095015a022c1dc897502522a941a78569014a0272045c1750126235c13c80bd0396022a05ec003012614e40ba88d70316002420983af012e0124043807d041203cc2378aa5032a066c08a843308fe0344023827301730a3c2e0409d83e21a7204ac1750126235c0018113012a04dc1218134812b066c02483b90129025e02481750126235c0d781bf04f22a94045c4130115024e0ba8049010e01f4038800301e609e404980970772105c0b184e303da027429b81af009502764e289bd0a9a1aaa04bc00301e6012404b8253035a044c09d809d037e0d3c29b856d0d5502764e386ad15620a5204bc04909c6066c04ac00f032a06fc35640938006012412a814509c6066c0f481e1077204c40b68195037e272c2be89be81170ee40248087010712bc1ad845880f303140ba407785b21764001800705ea085c0638a0280cf14dc033407593be084a033c6ab001a1d02030c003126e03cc4e4404b86b61152024c187019a01e402580490cc6003c41d404b830e01840338049009624041198551030e0124066807703ed019e0c3804901d6033403c83f100ee1414461406180c2061c0758049019a01dc03c800700ce01d446183391196020c467808b05761762045c1ff0092033403b818714ba1be2041c049019a01dc0c3807501d6230c3ed80070eb60ac203ac50500cf061c02480cd00ee01e41f888c10672246c033891d0a3e0c944f681930e15019e0c38049019a01e41f887f1000e1d6c009870a80c301240c38061046601240668077030e230403c855107e101860308187009208cc066807701d6019c27e88c280cf061c075804903fa0dc42a887f301060c52030c18700ce012407580611256154448f4067809201840c387f5133203ac0c3891f000e1d6c4f687951265018602480cd00ee061c4624049819a02f404e804900c2019c03c873900ea033405e8339013a01840248067036215443fb4075819a02f404e804900c21d9c033c07900ee083c06288f5135615444d140618d7602f2024c0bd000603cc024806100ce0a2447e406780c2000c1dd8a57017a0184024800301e60a244f940618092027442885051295012e03a81b08093027405e80cd00ee) (ReplayFast.packedGroup 6 0x1b7413385b90832007c1338553068201d41c38003014e02f407540b9804e019405c85f3020f051c4dc8112817302442f98107017217444fc8273058615c442440b980ca02e4048410782f6003400a806501221a1c10d81070d1505ee006801300ca024451886270436188a0b1c5d500c9024600f83cd01220624070c03901360382048c163004e099c04b820702f606241078090831f007c53285b1136d062e518846901d1024600f8a650121062600f881082f7007c42a417982f605f412f4163803e0f3209ac419077221ea013c187004e04d40b183d502f2071400a878482f30f240c44163804e04d40b18179013606143a381898a0a1be20c2c505119505e60b181ff0582005452e892482c70aac09687170d2a12dc1f68163002a29bc37c416394de230a013c135003e012c013896908e104d609a801f029b061c2804135830e08cc09a80650186197c20c866a826b002427e800f0022061c3f94065826a019446d4149801e1f3209acaad013605c401c80e185b2176418680e0825b08cc5038716812f007404b406584a2052403281870c5e217c2d885050e2e212c007812c80cb019455640bf828e2a82032c14d00ca0e8c0a481d30a0a0dd40f180bf003a04d42a6862c80cb106c0a48a8700ca056e0e98206829b16c40ed4149803e18d209bc0e5013d04d60c3884b01e6214a096c3ed046608f454087c48257007c13d4125928e250c1ee8940823f169c342411d8336065c42240df8432037a087c3cd02ea13240b840d581aa0f32084c7610eca14ac3b5410794621742082c3cd098617ca080c261001503c6439867312b225742ee894881df1a7c28686a081d7003439b86c307ee1cfa074c067028e0ed40f3830b0365019e03384b9141501661a584ac8007000c02c40e78006063a06dc00311e1035e0018108819b000c08740c98006056a063c0031229031600184d88187000c33040bd8006171205dc0030c1902de0018424815f000c08240ad80061372052c0030739028e0018248813f000c05140458006011204ec003120d026600180c2812f000c4e94095800614ea045c00301910206001831e80fb000c077407b8006142203cc003016d01de001809e80eb000c191407180060262005c003001501be253847880cf05141da81f480c302bc3df405b8e1e0b34498405595960dc4388404b80060d8a024c25502c500ce0678382802f009417c4009830e08ca003c9d7000700240c38471030e00240258233000e012401980030ffa0b2c0bc86d08007001c00b8187001201c4001804b0466003c02a4049830e002400b83390466083c0038049076e14842548714809301240c38009149901260c38009006601c400b804914d6084c0df834d01d60ba403c844900ee0654189845b0826066c1928439022a0c5c1ff847704ee24a2004c049010e001c00b83110776000c0a6800700b600240b7405b80c2001c1dd807502860de40d5807a8013001c1dd807500660484286806f00c2104402d80070776005c0758009103e28442e1806680f704540308411000e0eec03a814300060de41148433089a15ca037c061000e0eec03a8143006601bc0d583790a1a003c030841100b6005c00383bb01d600243448a110b861a3c289868280df00cc0308411002e001c1dd8075027604540ac83e700b603ac1b6800f0c020204344406180b6005c07580610176001c0378ac900b6018400b8071034203ac1fd855c80df016c003801700de105c03083bb00ea01c40018185002e03ac05d406f80c2016c00b8007077603ac03d807d00de261203ec3e1002d01ee038801701d601ec4c28a0d131101ee00b80eb06de1572033c8190a26208a030c06100b6005c00383bb006601c4075800d0daa16c441182a5082e207c0ea819b0a29018602d801701d6186a02dc6bb000d012e5138006806700cc003805b002e03ac02586bb0d0d012e00b805b01d62b3c003800d02f2016c2964033830e016c5694007800e00cc02d85888067018403880170092012c5358033000e019c03d89b30672033c4d2855111ed01ee0338061009201c402581bf087600cc0c3800700b6021c209812d126214e4237808b064a15d421a40778092005c1a6807106260c94126406780e2012402581bf006606540cd807a8097012c030c00700ce13e2025c033000e012c03b806100fa0246415800f0d2d01f60c380070012284406788c480ef001c00b89b50672033c4d3855111f1012e00382c700e200cc03d819b032a06bc20484170096061c00385008097005c18883b900ea29e40254033800e005c03880eb062200ca033c007002e03ac03b806700fa25e400b80eb000e0c440388049057e0fec54a897b033616b4040c33f02cd01f6003801701d6019c188807700e2012415f897b07f62a543a3819b0b5a0b84393406780fa019c03887dd00f5019e00b8311000e12a40338007001a1a5a03ec339041e001c3fb84a9002d01ee08a811302b21eaa03bc017062201240438007030e03ac48f807d00e207fc2548233067224c452e8a950e1e01dc34a407980e2160c02440679346031439e4033893617f2003c067000e01e4019406780f2005c024834b00b603ac033807b0122264c50a881c80f7005c075868b06260ccc30d406780e2005c02484c706960c5c1ca8313071224641b0841d01d6))) (q (q (ReplayFast.packedGroup 6 0x56016801f002a24e400f81b4802b00b400c801f006a099c0188097002a01444bc4015805a00d41338031012e016c00f8977002a1cea02dc01f04ce025c3fd8409003e057c165874707d20b344be8a0712e500d60188027005a006400f8187125e24c448f8409126a1c3c02d815f07d100c6016803103c6061c0138019003e05dc0e080351262231453283ed046500d60f18019003e099c010803512f223d406b8051802a1cf201ac177003e099c5328473006a1cdc06b864c806b007c1f688ef087d00c60168031003e2a5450c4031803e0d144be402d80320944018802d082a106420d809d00a200c401683a50836017c0138021020213440a28abf006a030413b8ad7051e0b0c13e857105de1eda01ac0270836105418d80b3006a11f40718759035e14da02fc031005a106c20c815b00e22112016c051006200b402f8057004e01a202bc4b70142008402b405f806200b40f182ef04a202f4140834104fa01f41c7402d80a200c4128801900be02840138075146200b442240758142009c00c878912820e2c49f405f8062094400c805f1462023c0a8405f8062094404f805f05ca27642b88369058601d41f18272813f006404ec08f0f12038c15487a100ca1e9a047c17705de03f202fc051006200640388259108a02cc2f980c3004e0084080803500be038c1a0845d0aa60b24308407180a200c41338071004205fc025864d0a0a1e34457895e80e30384047405f813e01d4065847c806b05dc177828100be0d0409b403180a201c405782670062022c001809d006a009c422403580a201c408a819b022204ec51882670062000c04380a1006a14141fd890d121e155c484403580a201c408a819b022204ec0578a3104ce00c400c808b0006045c05880b902be259c01a855712d502e6390871c81630064058409d946200640ac8221022604ec04e80b182aa25bc38484fb09ee256204ec01902aa07f40ff8ab909f62422018c05100e202bc518801900d2009c01882590796039c28880b10166027406281a70632121a058c07100a201a40138a31003214440738267000600c425b81af039212d4243836913ca276432640ab94ba288a048ca230e5d01c60288267012e1742037c00d0e5d01460c38471003201bc028818700e2107448d835d046604b44b483eb11a2231a037c051030e094434a82ef02ee0064202827d06da0a3c48d832102be102411989230bb21c4a028c18704a20064013808700a21a5414082d102ee0bbc54a834103fa017c203871714b203b446188cb00de2322038c187042628c4238406f85de1d2c140840908020a3c21e827307860b0c09d8337027d019624881ff00dd00f6282864c806b00644b6891b014221e200dc08b0f0d006600d8035007a0944013801904ce1744036817f033627f40cb403d806a061c00c803c806b1adc00dc3ef0036028401380348037006c01ac20f1089006e00c8a3107de083c01380210202127c0388041003607ac04e80f502ce29540c1813902620514249401b835e07242ba8166803300d41f7803504ce284400d801900d1006e01a8267142212dc01080570016019400d408f803e0064078403584a200d425085d0806b0f4c20d81d709c2099c508801f006a00644378945127224fc2ee866e80ff23ac4a2899d0ba6208201ac1d700420f4c20d84e104ce2844067801f001601fc5038035003604ec047809111d614144a24091803e02441be893f03f20f1a048c505155501fe13383d308360ebc03f816900da128c4e18442811f2384282893880ff078c13381d70042002c1e980cf00820ae415b8301051a0fca00dc01b022211ec0898617026205e403180da80e3009c00d8a31020201fc088811308f6185c0e1813100c601c203fc2670006009c0a28065041a12c4127883880cb050c0a2801b120602cc094849301f201c2028c027030e099c06380510b620e7c0968aaf09ee0612028c02b0062007c1de8187120600f62d887168063061c013859906aa0da401e89d9046500ae0c3802b00620a9c553403183ae00ae1d38027804e02e400c802b028e11d4079847b02c22a3c4f0818d045500ae0138019017200ac0188051146200b2028c25115a100c6015802704ce024405c809700a228c4128803080a300ac00c8267004e024405c809704a200b4018cad5005f0bbc5158a010d1100b6133841907720ebc04b80e107b2012416f84e304e62954186818305221464028402b80ca009c13380910172025c053820f00320ee420c84d304a200b401581b9005e2624173817700b900be05c87dd00d900b654a868e8033094404880b900860194016834f037e058c13f808f005e077403f836700321334055402d804e094413380910172025c016868d0c1e03841c8402d804e024400780eb051e0a5c017802d0062210c0a384c507a202c429440eb804e094413380910172025c41080e1106e284c3ab40c38a5e004c4ca40b98186009c04885d1146202e4075884701160b4c139828f026a004c00686250e8e18aa09ac1350e96176a09ac00f0afe2a5435c40eb81d616c431c40eb8026003440d86268187174425b884709fa024205cc02704ce02e41dc85b9018611a405f8a1e8187009c04880b904ce0ee420c80eb0b7204d40bd80130186187a0bdc5b10be903ae0488027017204d41dc800d001e) (ReplayFast.packedGroup 6 0x11c16180df0702034408181cd002a05d406185f30afe130c09f860a80370b0c2838099033207f40ff8204802f005c18280150679005e00a8488800b07ac051400184a2006c0eb80050002005c40f802b0f92007c16d8010803f098c0128335003e1f7a015c015010e00840158011006208d4046882280570054010802b1042023452d88228057089c0b6857c802f075c002802b001e0084000802d002208d400b802e805b0004016822702da15f4344402d804200042bd868d14b61a3a015c00f03ae0014000802b004a0074008863300b21802015c1d7000a00b401f80010d1200ac343850f0d1629941658092805700ac287868a807f0004319834b0022098c19a864901ae004c2f3402d83ae0014000802d111a004411a802f8af61a3a016c1d7000a00042bd802d128e267c042888e805b075c00282310001006e00a8a928003006c000802d06a2017c017803f002a262c132804b012e0094010806d0f3d00be00a805f04ca01940258097004a0084008802f04d21e7448c875e80cb01bc03381ff00e200441dd806480e3005413c80ab00e101be53f8015002201bc038c72b0e660a6c50b406f801a1a240af89eb06fe1922033c7351336057c1b6808b0f4d017e1dc83fd00be0094025892700cb009455f405f80220ee41fe826500be00fc4cb8097152a1e7a02fc02f00be1a243d0809700dd017e1dc84110812017c2a9829706820f0422d844f08aa091c0d788d714421eb202fc6010d1e025c3a385e6803700b449f893b0cde006c008808b07e9006e012804b0d610006000802d127625044a1801b10de24fc02f83bb004a012c204871902be0db4092811b0f11017e00a893d00220cbc264401b802a24fc49e802100961c64239816d044e251456c80110692154c3374001805a000400d80210096024400a802100961f040328473144a05b4471822700bd019639886fd0ba61b5201fc9910e5a1d1c512899706fe239200dc001004200b44c089851306102400d83bb002e295c4c3864d15b213c40b684730e51006e00a898112fe0044341838f052a285c09d89db130d000600a802d0002006c4bf8981130e26145358882803700b4000801b00fe174400a8265012e00e40348011023e0c1c50b806d02c9006e00a8265007e174404b80690022047c183888d00da059413f4001800201941dc802d030e01c41328067007e006c03480110a0607fc4cb802f0f4d019e016850500cd000603283b9005a01c41eb837f002a0ee4016806714ae00040128011088a2a4a038c01512fe260440c898513060ccc0d084c90a2a0042033c8e50c9a239c204808b0ee605dc1ab847300221bf4012804a80cb0ee44448883111601941fe888e80cb00540338884805b00540a383b5005a019407489db11122214441886f11160ff44478067875a1f22032c06700ca03641a94067805a0e9c4374065817e299a016c065127611d4045802c80cb041c1da8065017e1a0c34683fd0d1d01960328147022611ec00780bf00ce09540d6881901b2208a033c14708f6019c1454065828e044c0cd847b08ea034c4fa89e0800b0014032406d802222341404065939e0d4a002c1d700ca005400288e30a0a24f2032c1d700ca293c23a406583ae001403283350fa9019603280050d6e004428288e511d60d242a9864880cb001435b806500221f541b881fd062e28bc42b8341155a03940524065800a0a9411a833511d9017e3ef88e511d602d44744005800a1742027c539152d0016067804f11ae017c053800301ee00140f7807880bf005401b8069009e03ec036816900a60194161805f152501a61318025001501962a1801080bf00540398037014e1e0c187830d060610a421683a30756111c005817f00220d6c09384ad08aa2232027c037009d016e237853908d5015e373839909be27b2019c015095600ca008c0110799013e07d806d028a1dba008c811002221540a680af041e1f8c007869714ca180a008c04f0ce2003c008404f8022061c27f808b002227544088011001e0f343be8a950d35004640381870c3a004404587f48023003436b874d0022205c3be8a95105d006e04b801a8077061c32d8671009e19cc0288057003a19f42798647007604042af866e80af061c32d801d01e619da028c0150ce9013e0c3808b0cb500d600a841704c2284401a81cb010500d612d88df0306013c12e84bc80631f2400b88208057051c4ed818d038e072c3bd81ab032211d200fc0d70ba1006600e84be802b00640c380150056196c0c58ade803300440c38019002a00ac00f8911097e11d400e802d82b20db43c4401f802a062c00f4027830e2a9a00cc18700320054015865b003f005401581871005006600a801901d211a454e8419081e020200cc015005628c435b40158032007c0168031002a061c4984015803200b400f8031129e005401382670a0a23d404d800313461ebc02b818e8063007c016801504ce00c40958027030e1414462809b073e087c1194031803e00b400a8a31006225344d68027014226bc0328505136223cc23080568063007c2048031004e141401a84b700ae1184056864d05961bfa01aca31003e009c050803502b2044408a813b03360f0c1fd88b1137500d600f826706da05540ff88fb00061ec2018c4091462007c4a8806912aa12441ee854707c9)) (q (ReplayFast.packedGroup 6 0xacc0068695000e025402a400d8006283c004400b802a061c00187f8800b00540008003030e292c0c38003000a14ac3354005830e000c00783b28007000c00c800b0a0e0ee4002400b800a005400586bb0032005c20884508017000c0058475022a165c56b4005800a002c001804d022a066c20540038026000c006820f003d004e001820f108d0036002800b00320ee4208800d05ba0872002c00b0222006408a81ab11be14e405980a30772006a001c0150d76002c0888261000a006c009800305f60084091801d00461bec35d81d30021008e00a86bb0036002c1af80190022044408a81ab11be08b429c80b3002e045c01182e7153e05dc2c8858f0ab601741a58343005202a2011c6bb0036004416d8030803b005400581110042048c35d8261000a006c009800305f60d7c008802511b219ec00e81770b210086002801b002601ec423801f802a1aec06a401b802a1aec00c85390166005c010835900ed004e35d801104c2004c04b801a80271aec0088013003e074c32682750c6d004e35d80110016044409d84750026008c13e828f052e09cc161802b0ae21ed2015c17702ae07f432683211209008e35d8011003b0bbc17288d8802700440a082970ade00ca002c00b0222006408a81ab11be09841dc80050822077c1ec800d802a1aec0058111003204540d588df002e020a005c00b0022005c0a5816e80170a34005800d00460ee40ac801d002617da00ec01504f20984001803b003a27ac327401d84f200ec1308003011600f400a82610006007400c84a90aa2196432b808d05ca194c0b982b480170054006800b04c20a342f685db0116000c01785ea801b005401183b9001605d4006800f0be6130c10a86b901161b62011c0170016008c0ac82eb004205c2011c555002a05d4005c1590032005c13080af041e002c0cd810b14f6008c147827301821764022842f07a200ac08681328057005400c80210a720a3c05982730586004400b83b912ea04bc015832b06da1d94018c2150ed500ae17d8011005605dc177858f0ab602242c8402b88ce1754030402382b20db401580230016042c53d80af003214e40088017006204cc0b6824b1232005405780190022083c00b87690afa1d8c16c89ed06b616d421584590ed500c61dc8a1712321daa015c00b02160584057801704c200840bf80c90261008e005810b033602bc0ac836d002a29ec00b878f0eca17543dd83b9026600d41fd87bc801700540578159004600ac1b686fb04e60a3c130800b004201a4008836d015e24640e8402b82b200c40154033801e1d4c3f48a6f101d00c600b810d02dd00ae00c80370072008c139828f0a7202cc057815900220db400f802b1232285c007874301761d5a015c0150d49008e0118261058609c416c80450b9e0084008802b015e15c446c402b80221dec0188543005600cc14b82d4806724640a440318022150c012c0150ac5008e16f8276803f005430386050aa217ea00cc01500320b7c2444019802e0984011801d0116000c00c802500620044548816f09ea05f400f837b0e1204740b3401f802a173c1478017152204ec1dd801f001e03bc2f6802f8aa2178200fc01f0da500960128031002100960118261000600741dd800d00262a6a011c015002e00bc018801102de05b41b583bb004605d42f88845018629ac01285f30026055c0ff80330be900961b5816f004a0eec55f8629006618aa011c00d002a00c4008800f002e0dac0b7802507761b6c36986dd0dbe2afc011857f0be600ce024815c80630054016802f802a005c0b8817500420e9c08080c30be2008c2f983b913b6089c002816d11be054c0ac80cd00c6096a011c52b047e004200fca570fcd006e00a802d02e1005e00b801b067e098429882930242073400189ef01fe00ba00dc261002e025c35d803f035e28d400a801b002e0074079801f0d7600440e4826100b6000c29981af0286237c02781bd08be10e40cc832503fa1c94193858c803f005c13080970036000c29981af039e094c12b823b006200fc02080230066007a020c01513ca18b430a864f010a195a011c023033100fe4ff803a8037006c0088031802e0eec143401b802e007407982610006022c04b81af04f200c401d801b001a005428d4031835e06641308017000600740798031012e022c02981af03fa19344fa819b022a00fc30b8041001a005432a864f0cae115c3284041802a1c24364808d0e0d00fe316800d0dc900c600b8533010e073c12280dd13de00be2d7806a805b15540ba401f82d6120a00bc6bb002d006e00a895b12b2255c22b895c802f005400b8011003600840e688450b26012c1c981d3079d006e00b8011002a006c007880b0aaa1f1a00dc3f900a1005e00880170036007c0e9801511ae072c016800f005e03cc0258833106e068c418402f835e049c51a402d91ae07240d781d3146a0054093804b0d3a00ae2aa8636803f005c00d88d70392072c0d78015002204242aa87bb0c0e12cc3a8401b835e28d400d8011002a09cc14781750b6a24642f981cd02e1006e00a80170a7229a408a801b014e14740e5810502e9006e00a8129024e06bc00b814714d204540ac801b028605ac1798011003e104c0c08437039a0c94087401f802a049c08081af022a05640cc81ff0082050c0b58253028e) (q (ReplayFast.packedGroup 3 0x4001800509fa0022005c003004d00160008a270009001e0c3800100060462002c005030e00040018aa6800b00540c380010006001c34a8005041e1df416c848900160bf4000810b0099002e542814e800f00540088007001a00042ec828f030e000c48c8a890015003600a8001030e000c02180b700ae2192003c001000602dc0c3813d002a00b40004005800a00440008a27000200140018009000e00440068003030e154425487171382005c00c800f002500660c3800309521c5c1128298802f200411287fc802719140678666801b005400181871495001e00a8001091200040028011058600540c380030012) (ReplayFast.packedGroup 0 0x800b030e0004001800d0022025434a820f000a00245328006801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19187 : (runProg 6 (evenMask 217) (s19187,get4 s19187 0) p19187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h82 h85 h89 h104 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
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
  have good : Claims4 f s19187 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z7225 u74 74),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1485,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z6738 u68 68)⟩,⟨⟨Z475,Z7353,Z475,Z475⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z3145,(R Z6839 u68 68)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7471,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u112 (R u104 Z2064 104) 112),Z3759,Z6939⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z7742,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R (R Z2342 u110 110) u111 111),Z5033,Z7098⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7255 u74 74),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1556 96),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z6757 u68 68) u74 74)⟩,⟨⟨Z563,Z7371,Z563,Z563⟩,(R u104 Z1845 104),(R (R Z3208 u110 110) u128 128),(R Z6858 u68 68)⟩,⟨⟨Z967,Z7590,Z967,Z967⟩,Z2134,Z3881,(R Z6986 u89 89)⟩,⟨⟨Z1317,Z7770,Z1317,Z1317⟩,(R u48 (R Z2471 u40 40) 48),(R Z5991 u68 68),Z7132⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z7277 u74 74),(R Z244 u85 85),(R Z244 u85 85)⟩,(R u96 Z1602 96),Z3018,(R Z6777 u68 68)⟩,⟨⟨Z646,(R Z7412 u89 89),Z646,Z646⟩,Z1923,Z3331,Z6892⟩,⟨⟨(R Z1010 u18 18),(R Z7692 u89 89),(R Z1010 u18 18),(R Z1010 u18 18)⟩,Z2189,Z4929,Z7019⟩,⟨⟨Z1380,Z7806,Z1380,Z1380⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z6413,Z7165⟩⟩,⟨⟨⟨Z336,Z7323,Z336,Z336⟩,(R u113 (R u65 Z1695 65) 113),Z3061,(R Z6810 u68 68)⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z7444,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,Z1969,Z3566,(R Z6915 u74 74)⟩,⟨⟨(R u82 Z1133 82),(R Z7712 u89 89),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u48 Z2253 48),Z4981,Z7059⟩,⟨(R u96 Z1440 96),Z2750,(R Z6716 u68 68),(R Z7193 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7240 u74 74) u89 89),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1508,(R u55 Z2841 55),(R Z6742 u68 68)⟩,⟨⟨Z522,Z7357,Z522,Z522⟩,Z1814,Z3155,(R Z6843 u68 68)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7478,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 (R u104 Z2071 104) 112),Z3763,Z6945⟩,⟨⟨(R u96 Z1229 96),Z7747,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2349 48),Z5055,(R Z7118 u89 89)⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z7259 u74 74),(R u2 Z152 2),(R u2 Z152 2)⟩,(R u96 Z1560 96),Z2979,(R (R Z6762 u68 68) u74 74)⟩,⟨⟨Z590,Z7376,Z590,Z590⟩,(R (R Z1868 u68 68) u108 108),(R u55 Z3228 55),(R Z6864 u68 68)⟩,⟨⟨Z971,Z7596,Z971,Z971⟩,Z2140,Z4735,Z6993⟩,⟨⟨(R u82 Z1348 82),Z7776,(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u113 Z2515 113),Z6111,Z7137⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7292 u74 74),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1606 96),(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6783 u68 68)⟩,⟨⟨Z658,Z7417,Z658,Z658⟩,Z1932,Z3341,Z6896⟩,⟨⟨Z1024,(R Z7697 u89 89),Z1024,Z1024⟩,Z2203,Z4938,(R (R Z7042 u74 74) u89 89)⟩,⟨⟨Z1403,Z7822,Z1403,Z1403⟩,Z2674,(R Z6497 u89 89),(R Z7178 u74 74)⟩⟩,⟨⟨⟨Z349,Z7327,Z349,Z349⟩,Z1712,Z3087,(R Z6815 u68 68)⟩,⟨⟨Z741,Z7450,Z741,Z741⟩,(R u55 Z1991 55),Z3615,(R Z6921 u89 89)⟩,⟨⟨(R u82 Z1140 82),(R Z7721 u89 89),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2295,Z4996,Z7063⟩,⟨(R u96 Z1450 96),(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6722 u68 68),(R Z7197 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R (R Z7245 u74 74) u89 89),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,(R u32 Z1520 32),(R u113 Z2921 113),(R Z6747 u68 68)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z7362,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,Z1821,Z3163,(R Z6848 u68 68)⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z7578 u89 89),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,Z2083,Z3861,Z6964⟩,⟨⟨(R u96 Z1242 96),Z7754,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2362 48),Z5560,(R Z7122 u89 89)⟩⟩,⟨⟨⟨(R u2 Z157 2),(R Z7265 u74 74),(R u2 Z157 2),(R u2 Z157 2)⟩,(R u32 Z1574 32),Z2991,(R (R Z6768 u68 68) u89 89)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z7381,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z6873 u68 68)⟩,⟨⟨(R Z983 u81 81),Z7600,(R Z983 u81 81),(R Z983 u81 81)⟩,Z2145,Z4913,Z6998⟩,⟨⟨Z1363,Z7786,Z1363,Z1363⟩,(R u113 Z2603 113),Z6265,Z7144⟩⟩,⟨⟨⟨(R Z299 u66 66),Z7298,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1642 32),Z3047,(R Z6787 u68 68)⟩,⟨⟨Z667,(R Z7434 u89 89),Z667,Z667⟩,(R Z1950 u40 40),Z3452,(R Z6904 u74 74)⟩,⟨⟨(R u21 Z1044 21),(R Z7702 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2229,Z4958,(R Z7046 u74 74)⟩,⟨(R Z1410 u89 89),(R Z2678 u114 114),Z6533,(R Z7182 u74 74)⟩⟩,⟨⟨⟨Z353,(R Z7344 u89 89),Z353,Z353⟩,Z1749,(R (R Z3104 u108 108) u128 128),(R (R Z6830 u68 68) u89 89)⟩,⟨⟨Z749,Z7454,Z749,Z749⟩,(R Z1999 u40 40),Z3656,Z6926⟩,⟨⟨(R u21 Z1160 21),(R Z7730 u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2313,Z5017,(R Z7071 u89 89)⟩,⟨(R u96 Z1457 96),(R Z2782 u114 114),(R Z6728 u68 68),(R (R Z7216 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),(R Z7249 u74 74),(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,(R u96 Z1546 96),(R u113 Z2933 113),(R (R (R Z6753 u68 68) u74 74) u89 89)⟩,⟨⟨Z559,Z7367,Z559,Z559⟩,Z1832,Z3193,(R Z6854 u68 68)⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z7582 u89 89),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,Z2110,Z3876,(R Z6982 u89 89)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7761,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2407 48),Z5749,Z7128⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7271 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1580 32),(R Z2998 u114 114),(R Z6772 u68 68)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z7390,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,Z1918,(R u48 (R u32 Z3280 32) 48),(R Z6884 u74 74)⟩,⟨⟨(R Z988 u81 81),(R Z7688 u89 89),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2170,Z4925,Z7002⟩,⟨⟨Z1373,Z7795,Z1373,Z1373⟩,(R u113 Z2616 113),Z6321,Z7152⟩⟩,⟨⟨⟨Z310,Z7305,Z310,Z310⟩,(R u96 Z1648 96),Z3051,(R Z6792 u68 68)⟩,⟨⟨Z671,(R Z7438 u89 89),Z671,Z671⟩,Z1957,Z3467,(R Z6909 u74 74)⟩,⟨⟨Z1095,(R Z7706 u89 89),Z1095,Z1095⟩,(R (R Z2236 u108 108) u111 111),Z4969,(R Z7052 u74 74)⟩,⟨(R u32 Z1419 32),(R (R Z2731 u85 85) u119 119),Z6709,(R Z7187 u74 74)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z7348 u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1765,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z6834 u68 68) u89 89)⟩,⟨⟨Z767,Z7459,Z767,Z767⟩,Z2016,Z3708,Z6933⟩,⟨⟨(R u55 Z1167 55),Z7736,(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2338,Z5021,Z7076⟩,⟨(R u21 Z1477 21),(R u55 Z2795 55),(R Z6732 u68 68),(R Z7220 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z7226 u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1486 21),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R Z6739 u68 68)⟩,⟨⟨(R u2 Z477 2),Z7354,(R u2 Z477 2),(R u2 Z477 2)⟩,Z1800,Z3152,(R Z6840 u68 68)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7473,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u112 (R u104 Z2065 104) 112),Z3760,Z6940⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z7743,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R (R Z2343 u110 110) u111 111),Z5034,Z7100⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7256 u74 74),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1557 96),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z6758 u68 68) u74 74)⟩,⟨⟨Z564,Z7372,Z564,Z564⟩,Z1847,(R (R Z3210 u110 110) u128 128),(R Z6861 u68 68)⟩,⟨⟨Z968,Z7591,Z968,Z968⟩,Z2135,Z3885,(R Z6989 u89 89)⟩,⟨⟨(R Z1328 u18 18),Z7771,(R Z1328 u18 18),(R Z1328 u18 18)⟩,(R u113 Z2511 113),Z6029,Z7134⟩⟩,⟨⟨⟨Z247,(R Z7281 u74 74),Z247,Z247⟩,(R u96 Z1603 96),(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6778 u68 68)⟩,⟨⟨Z648,Z7413,Z648,Z648⟩,Z1924,Z3333,Z6893⟩,⟨⟨(R u82 Z1016 82),(R Z7694 u89 89),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2191,Z4933,(R Z7037 u74 74)⟩,⟨⟨Z1385,Z7810,Z1385,Z1385⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z6415,(R Z7173 u74 74)⟩⟩,⟨⟨⟨Z340,Z7324,Z340,Z340⟩,(R u113 (R u65 Z1701 65) 113),Z3077,(R Z6811 u68 68)⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z7446,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,Z1977,Z3572,(R Z6916 u74 74)⟩,⟨⟨(R u82 Z1134 82),(R Z7715 u89 89),(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u48 Z2254 48),Z4983,Z7060⟩,⟨(R u96 Z1444 96),Z2754,(R Z6718 u68 68),(R Z7194 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z7241 u74 74) u89 89),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R Z1513 u85 85) u89 89),Z2853,(R Z6743 u68 68)⟩,⟨⟨Z531,Z7359,Z531,Z531⟩,Z1815,Z3156,(R Z6845 u68 68)⟩,⟨⟨(R u82 Z920 82),Z7482,(R u82 Z920 82),(R u82 Z920 82)⟩,(R u112 (R u104 Z2073 104) 112),Z3764,(R Z6960 u89 89)⟩,⟨⟨(R u96 Z1232 96),Z7748,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2351 48),Z5197,(R Z7119 u89 89)⟩⟩,⟨⟨⟨(R u2 Z153 2),(R Z7260 u74 74),(R u2 Z153 2),(R u2 Z153 2)⟩,(R u96 Z1561 96),Z2982,(R (R Z6763 u68 68) u74 74)⟩,⟨⟨Z591,Z7377,Z591,Z591⟩,Z1871,(R u55 Z3229 55),(R Z6866 u68 68)⟩,⟨⟨Z979,Z7597,Z979,Z979⟩,Z2141,Z4904,Z6994⟩,⟨⟨(R u82 Z1351 82),Z7777,(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u113 Z2516 113),(R Z6175 u74 74),Z7138⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7294,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1607 96),Z3031,(R Z6784 u68 68)⟩,⟨⟨Z659,Z7418,Z659,Z659⟩,Z1934,Z3432,Z6899⟩,⟨⟨(R u82 Z1028 82),(R Z7698 u89 89),(R u82 Z1028 82),(R u82 Z1028 82)⟩,Z2204,Z4942,(R Z7043 u74 74)⟩,⟨⟨Z1404,Z7825,Z1404,Z1404⟩,(R Z2675 u114 114),(R Z6505 u89 89),(R Z7179 u74 74)⟩⟩,⟨⟨⟨Z350,Z7330,Z350,Z350⟩,(R u2 Z1727 2),(R (R Z3099 u108 108) u128 128),(R Z6816 u68 68)⟩,⟨⟨Z742,Z7451,Z742,Z742⟩,(R u55 Z1993 55),Z3618,Z6923⟩,⟨⟨(R Z1145 u85 85),(R Z7724 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2300,Z5002,Z7066⟩,⟨(R u96 Z1451 96),(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6723 u68 68),(R Z7199 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z7246 u74 74) u89 89),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,(R u32 Z1522 32),(R u113 Z2924 113),(R (R Z6748 u68 68) u74 74)⟩,⟨⟨Z550,Z7363,Z550,Z550⟩,Z1822,Z3181,(R Z6849 u68 68)⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z7579 u89 89),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3873,Z6965⟩,⟨⟨Z1255,Z7756,Z1255,Z1255⟩,(R u48 Z2363 48),Z5705,(R Z7123 u89 89)⟩⟩,⟨⟨⟨Z161,(R Z7266 u74 74),Z161,Z161⟩,(R u32 Z1576 32),(R Z2994 u114 114),(R Z6769 u68 68)⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),Z7382,(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z6877 u68 68)⟩,⟨⟨(R Z984 u81 81),Z7604,(R Z984 u81 81),(R Z984 u81 81)⟩,Z2146,Z4921,Z6999⟩,⟨⟨Z1364,Z7788,Z1364,Z1364⟩,(R u113 Z2604 113),Z6309,Z7145⟩⟩,⟨⟨⟨Z300,Z7301,Z300,Z300⟩,(R u96 Z1643 96),Z3048,(R Z6788 u68 68)⟩,⟨⟨Z668,(R Z7435 u89 89),Z668,Z668⟩,(R u104 Z1951 104),Z3454,(R (R Z6906 u74 74) u89 89)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z7703 u89 89),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2230,Z4966,(R Z7048 u74 74)⟩,⟨(R Z1412 u89 89),(R u113 Z2712 113),Z6535,(R Z7183 u74 74)⟩⟩,⟨⟨⟨Z359,(R Z7345 u89 89),Z359,Z359⟩,(R (R Z1761 u66 66) u114 114),Z3105,(R (R Z6831 u68 68) u89 89)⟩,⟨⟨Z761,Z7455,Z761,Z761⟩,(R u104 Z2004 104),Z3672,Z6927⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z7733,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,Z2314,Z5018,Z7072⟩,⟨(R u96 Z1458 96),(R Z2783 u114 114),(R Z6729 u68 68),(R Z7217 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z7250 u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1547 96),(R u113 Z2936 113),(R (R Z6754 u68 68) u74 74)⟩,⟨⟨Z560,Z7368,Z560,Z560⟩,Z1834,Z3202,(R Z6855 u68 68)⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z7583 u89 89),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,Z2112,Z3878,(R Z6983 u89 89)⟩,⟨⟨Z1307,Z7762,Z1307,Z1307⟩,(R u48 Z2409 48),Z5869,Z7129⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7272 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1599 96),Z2999,(R Z6773 u68 68)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z7391,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,Z1919,(R u48 (R u32 Z3283 32) 48),Z6888⟩,⟨⟨Z989,(R Z7689 u89 89),Z989,Z989⟩,(R (R (R Z2184 u74 74) u108 108) u110 110),Z4926,Z7003⟩,⟨⟨Z1374,Z7796,Z1374,Z1374⟩,(R u113 Z2617 113),Z6325,Z7156⟩⟩,⟨⟨⟨Z320,Z7306,Z320,Z320⟩,(R u96 Z1649 96),Z3052,(R (R Z6807 u68 68) u89 89)⟩,⟨⟨Z676,(R Z7439 u89 89),Z676,Z676⟩,Z1960,Z3510,(R Z6910 u74 74)⟩,⟨⟨(R u21 Z1099 21),(R Z7709 u89 89),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R Z2237 u108 108) u111 111),Z4971,Z7055⟩,⟨(R u32 Z1420 32),Z2734,(R Z6713 u68 68),(R Z7189 u74 74)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z7350 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z6836 u68 68) u89 89)⟩,⟨⟨(R Z771 u80 80),Z7460,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z2029 u111 111) u119 119),Z3733,(R Z6935 u89 89)⟩,⟨⟨Z1180,Z7739,Z1180,Z1180⟩,Z2339,Z5029,Z7080⟩,⟨Z1478,(R u55 Z2796 55),(R Z6733 u68 68),(R Z7221 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7238 u74 74) u89 89),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1489,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z6740 u68 68)⟩,⟨⟨(R u2 Z479 2),Z7355,(R u2 Z479 2),(R u2 Z479 2)⟩,Z1812,Z3153,(R Z6841 u68 68)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7474,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 (R u104 Z2067 104) 112),Z3761,Z6941⟩,⟨⟨(R Z1199 u119 119),Z7745,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R (R Z2344 u110 110) u111 111),Z5035,Z7105⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7257 u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1558 96),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z6759 u68 68) u74 74)⟩,⟨⟨Z567,Z7374,Z567,Z567⟩,(R u104 Z1850 104),Z3211,(R Z6862 u68 68)⟩,⟨⟨Z969,Z7592,Z969,Z969⟩,Z2136,Z3886,(R Z6991 u89 89)⟩,⟨⟨(R Z1332 u18 18),Z7773,(R Z1332 u18 18),(R Z1332 u18 18)⟩,(R u113 Z2512 113),Z6041,Z7135⟩⟩,⟨⟨⟨Z283,(R Z7282 u74 74),Z283,Z283⟩,(R u96 Z1604 96),(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6780 u68 68)⟩,⟨⟨Z651,Z7414,Z651,Z651⟩,Z1930,Z3337,Z6894⟩,⟨⟨(R u82 Z1017 82),(R Z7695 u89 89),(R u82 Z1017 82),(R u82 Z1017 82)⟩,Z2192,Z4934,(R Z7038 u74 74)⟩,⟨⟨Z1394,Z7820,Z1394,Z1394⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6493 u89 89),(R Z7175 u74 74)⟩⟩,⟨⟨⟨Z347,Z7325,Z347,Z347⟩,(R u113 (R u65 Z1704 65) 113),Z3080,(R Z6812 u68 68)⟩,⟨⟨Z724,Z7447,Z724,Z724⟩,(R u55 Z1989 55),Z3589,Z6917⟩,⟨⟨(R u82 Z1138 82),(R Z7717 u89 89),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u48 Z2259 48),Z4992,Z7061⟩,⟨(R u96 Z1445 96),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z6720 u68 68) u89 89),(R Z7195 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R (R Z7242 u74 74) u89 89),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,(R (R Z1517 u85 85) u89 89),Z2879,(R Z6745 u68 68)⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z7360,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,Z1817,Z3157,(R Z6846 u68 68)⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z7487,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,(R u112 (R u104 Z2074 104) 112),Z3830,Z6961⟩,⟨⟨(R u96 Z1236 96),Z7751,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2359 48),Z5455,(R Z7120 u89 89)⟩⟩,⟨⟨⟨(R u2 Z154 2),(R Z7263 u74 74),(R u2 Z154 2),(R u2 Z154 2)⟩,Z1572,Z2985,(R Z6764 u68 68)⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z7378,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,Z1873,Z3234,(R Z6867 u68 68)⟩,⟨⟨Z980,Z7598,Z980,Z980⟩,Z2143,Z4907,Z6995⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7784,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u113 Z2518 113),(R (R Z6191 u74 74) u89 89),Z7139⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7296 u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1608 96),Z3035,(R Z6785 u68 68)⟩,⟨⟨Z665,Z7421,Z665,Z665⟩,Z1943,Z3433,(R Z6901 u74 74)⟩,⟨⟨(R u82 Z1030 82),(R Z7699 u89 89),(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2205,Z4944,(R Z7044 u74 74)⟩,⟨⟨Z1406,Z7832,Z1406,Z1406⟩,(R Z2676 u114 114),(R Z6507 u89 89),(R Z7180 u74 74)⟩⟩,⟨⟨⟨Z351,Z7331,Z351,Z351⟩,(R u2 Z1730 2),(R (R Z3101 u108 108) u128 128),(R Z6817 u68 68)⟩,⟨⟨Z747,Z7452,Z747,Z747⟩,(R u55 Z1994 55),Z3619,Z6924⟩,⟨⟨Z1148,(R Z7725 u89 89),Z1148,Z1148⟩,Z2306,Z5004,Z7067⟩,⟨(R u96 Z1452 96),Z2780,(R Z6724 u68 68),(R Z7200 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z7247 u74 74) u89 89),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R u32 Z1523 32),(R u113 Z2927 113),(R (R Z6749 u68 68) u74 74)⟩,⟨⟨Z551,Z7364,Z551,Z551⟩,Z1826,Z3189,(R Z6850 u68 68)⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z7580 u89 89),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3874,Z6969⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7757,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2403 48),Z5721,(R Z7126 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7269 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1577 32),(R Z2996 u114 114),(R Z6770 u68 68)⟩,⟨⟨Z618,Z7386,Z618,Z618⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z6882 u68 68)⟩,⟨⟨(R Z985 u81 81),Z7610,(R Z985 u81 81),(R Z985 u81 81)⟩,Z2156,Z4923,Z7000⟩,⟨⟨Z1370,Z7789,Z1370,Z1370⟩,(R u113 Z2605 113),Z6311,Z7146⟩⟩,⟨⟨⟨Z308,Z7302,Z308,Z308⟩,(R u96 Z1644 96),Z3049,(R Z6790 u68 68)⟩,⟨⟨Z669,(R Z7436 u89 89),Z669,Z669⟩,(R u104 Z1953 104),Z3456,(R Z6907 u74 74)⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7704 u89 89),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2231,Z4967,(R Z7050 u74 74)⟩,⟨Z1413,(R u113 Z2713 113),Z6541,(R Z7185 u74 74)⟩⟩,⟨⟨⟨(R u104 Z383 104),(R Z7346 u89 89),(R u104 Z383 104),(R u104 Z383 104)⟩,(R (R Z1762 u66 66) u114 114),Z3109,(R (R Z6832 u68 68) u89 89)⟩,⟨⟨Z762,Z7456,Z762,Z762⟩,(R u104 Z2007 104),Z3675,Z6930⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z7734,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,Z2315,Z5019,Z7073⟩,⟨Z1466,(R Z2785 u114 114),(R Z6730 u68 68),(R Z7218 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z7251 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1548 96),Z2946,(R (R Z6755 u68 68) u74 74)⟩,⟨⟨Z561,Z7369,Z561,Z561⟩,Z1838,(R (R Z3205 u110 110) u128 128),(R Z6856 u68 68)⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z7587 u89 89),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,Z2113,Z3879,(R Z6984 u89 89)⟩,⟨⟨Z1310,Z7766,Z1310,Z1310⟩,(R u48 Z2411 48),(R Z5977 u68 68),Z7130⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7273 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1600 96),Z3005,(R Z6774 u68 68)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7395,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1920,(R u48 (R u32 Z3284 32) 48),(R Z6890 u89 89)⟩,⟨⟨Z999,(R Z7690 u89 89),Z999,Z999⟩,(R (R (R Z2185 u74 74) u108 108) u110 110),Z4927,Z7004⟩,⟨⟨Z1375,Z7800,Z1375,Z1375⟩,(R Z2626 u119 119),Z6409,Z7157⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z7321 u89 89),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,(R u96 Z1652 96),Z3054,(R Z6808 u68 68)⟩,⟨⟨Z692,(R Z7441 u89 89),Z692,Z692⟩,(R u104 Z1962 104),Z3563,(R Z6911 u74 74)⟩,⟨⟨(R u21 Z1104 21),(R Z7710 u89 89),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R (R Z2238 u108 108) u111 111),Z4976,(R Z7057 u89 89)⟩,⟨(R u32 Z1425 32),Z2748,(R (R Z6714 u68 68) u74 74),(R (R Z7191 u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u89 89),(R Z7351 u89 89),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z6837 u68 68) u89 89)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7468,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u112 (R u104 Z2058 104) 112),Z3735,Z6936⟩,⟨⟨Z1191,Z7740,Z1191,Z1191⟩,Z2340,Z5030,(R Z7096 u89 89)⟩,⟨(R u21 Z1483 21),(R u55 Z2797 55),(R Z6735 u68 68),(R Z7222 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7239 u74 74) u89 89),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1502,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z6741 u68 68)⟩,⟨⟨Z512,Z7356,Z512,Z512⟩,Z1813,Z3154,(R Z6842 u68 68)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7477,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 (R u104 Z2070 104) 112),Z3762,Z6944⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z7746,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R (R Z2345 u110 110) u111 111),Z5046,Z7106⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z7258 u74 74),(R Z139 u68 68),(R Z139 u68 68)⟩,(R u96 Z1559 96),Z2976,(R (R Z6761 u68 68) u74 74)⟩,⟨⟨Z568,Z7375,Z568,Z568⟩,(R u104 Z1856 104),(R u55 Z3222 55),(R Z6863 u68 68)⟩,⟨⟨Z970,Z7595,Z970,Z970⟩,Z2138,Z4560,Z6992⟩,⟨⟨(R Z1333 u18 18),Z7774,(R Z1333 u18 18),(R Z1333 u18 18)⟩,(R u113 Z2513 113),Z6109,Z7136⟩⟩,⟨⟨⟨Z293,(R Z7291 u74 74),Z293,Z293⟩,(R u96 Z1605 96),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6782 u68 68) u89 89)⟩,⟨⟨Z657,Z7416,Z657,Z657⟩,Z1931,Z3339,Z6895⟩,⟨⟨(R u82 Z1019 82),(R Z7696 u89 89),(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z2201,Z4936,(R Z7040 u74 74)⟩,⟨⟨Z1395,Z7821,Z1395,Z1395⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6495 u89 89),(R (R Z7177 u74 74) u89 89)⟩⟩,⟨⟨⟨Z348,Z7326,Z348,Z348⟩,(R u113 (R u65 Z1705 65) 113),Z3082,(R Z6813 u68 68)⟩,⟨⟨Z735,Z7448,Z735,Z735⟩,Z1990,Z3591,Z6919⟩,⟨⟨(R u82 Z1139 82),(R Z7718 u89 89),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u48 Z2260 48),Z4994,Z7062⟩,⟨(R u96 Z1446 96),(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6721 u68 68),(R Z7196 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R (R Z7243 u74 74) u89 89),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,(R (R Z1518 u85 85) u89 89),(R (R Z2888 u119 119) u128 128),(R Z6746 u68 68)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z7361,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,Z1818,Z3158,(R Z6847 u68 68)⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z7488,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,(R u112 (R u104 Z2076 104) 112),Z3860,Z6962⟩,⟨⟨(R u96 Z1238 96),Z7752,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2360 48),Z5524,(R Z7121 u89 89)⟩⟩,⟨⟨⟨(R u2 Z156 2),(R Z7264 u74 74),(R u2 Z156 2),(R u2 Z156 2)⟩,(R u32 Z1573 32),Z2988,(R Z6766 u68 68)⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),Z7380,(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,(R (R (R Z1892 u33 33) u53 53) u165 165),Z3250,(R Z6868 u68 68)⟩,⟨⟨Z981,Z7599,Z981,Z981⟩,Z2144,Z4911,Z6996⟩,⟨⟨Z1360,Z7785,Z1360,Z1360⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z6205 u74 74),Z7140⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7297,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1624,Z3046,(R Z6786 u68 68)⟩,⟨⟨Z666,Z7422,Z666,Z666⟩,(R Z1946 u40 40),Z3451,(R Z6902 u74 74)⟩,⟨⟨(R Z1040 u68 68),(R Z7700 u89 89),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2209,Z4952,(R Z7045 u74 74)⟩,⟨(R Z1409 u89 89),(R Z2677 u114 114),(R Z6509 u89 89),(R Z7181 u74 74)⟩⟩,⟨⟨⟨Z352,(R Z7343 u89 89),Z352,Z352⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z3103 u108 108) u128 128),(R (R Z6829 u68 68) u89 89)⟩,⟨⟨Z748,Z7453,Z748,Z748⟩,(R u55 Z1996 55),Z3620,Z6925⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z7726 u89 89),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,Z2312,Z5013,Z7069⟩,⟨(R u96 Z1456 96),(R Z2781 u114 114),(R Z6725 u68 68),(R Z7201 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z7248 u74 74),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,(R u32 Z1531 32),(R u113 Z2930 113),(R (R Z6751 u68 68) u74 74)⟩,⟨⟨Z554,Z7365,Z554,Z554⟩,Z1828,Z3191,(R Z6851 u68 68)⟩,⟨⟨Z936,(R Z7581 u89 89),Z936,Z936⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3875,Z6970⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7758,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2404 48),Z5723,(R Z7127 u89 89)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7270 u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1579 32),(R Z2997 u114 114),(R Z6771 u68 68)⟩,⟨⟨Z628,Z7389,Z628,Z628⟩,Z1901,(R u48 (R u32 Z3274 32) 48),(R Z6883 u68 68)⟩,⟨⟨(R Z986 u81 81),Z7617,(R Z986 u81 81),(R Z986 u81 81)⟩,Z2162,Z4924,Z7001⟩,⟨⟨Z1372,Z7790,Z1372,Z1372⟩,(R u113 Z2615 113),Z6313,Z7151⟩⟩,⟨⟨⟨Z309,Z7304,Z309,Z309⟩,(R u96 Z1645 96),Z3050,(R Z6791 u68 68)⟩,⟨⟨Z670,(R Z7437 u89 89),Z670,Z670⟩,Z1956,Z3460,(R Z6908 u74 74)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z7705 u89 89),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2235,Z4968,(R Z7051 u74 74)⟩,⟨(R u32 Z1414 32),(R u113 Z2724 113),Z6543,(R Z7186 u74 74)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z7347 u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1763 u66 66) u114 114),Z3121,(R (R Z6833 u68 68) u89 89)⟩,⟨⟨Z764,Z7458,Z764,Z764⟩,(R u104 Z2010 104),Z3686,Z6931⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z7735,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,Z2319,Z5020,Z7075⟩,⟨(R u21 Z1471 21),(R Z2786 u114 114),(R (R Z6731 u68 68) u74 74),(R Z7219 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z7252 u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1549 96),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z6756 u68 68) u74 74)⟩,⟨⟨Z562,Z7370,Z562,Z562⟩,(R Z1840 u40 40),(R (R Z3207 u110 110) u128 128),(R Z6857 u68 68)⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z7588,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,Z2133,Z3880,(R Z6985 u89 89)⟩,⟨⟨Z1313,Z7768,Z1313,Z1313⟩,(R u48 Z2463 48),(R Z5989 u68 68),Z7131⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7275 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1601 96),Z3006,(R Z6776 u68 68)⟩,⟨⟨Z645,Z7396,Z645,Z645⟩,Z1922,Z3330,Z6891⟩,⟨⟨Z1009,(R Z7691 u89 89),Z1009,Z1009⟩,(R (R (R Z2188 u74 74) u108 108) u110 110),Z4928,Z7010⟩,⟨⟨Z1376,Z7801,Z1376,Z1376⟩,Z2646,Z6411,Z7161⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z7322,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3060,(R Z6809 u68 68)⟩,⟨⟨Z697,(R Z7443 u89 89),Z697,Z697⟩,(R u104 Z1963 104),Z3564,(R Z6914 u74 74)⟩,⟨⟨(R u21 Z1105 21),(R Z7711 u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2241 u111 111),Z4978,Z7058⟩,⟨(R u32 Z1426 32),Z2749,(R Z6715 u68 68),(R Z7192 u74 74)⟩⟩,⟨⟨⟨(R u2 Z473 2),(R Z7352 u89 89),(R u2 Z473 2),(R u2 Z473 2)⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z3139,(R (R Z6838 u68 68) u89 89)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7469,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u112 (R u104 Z2061 104) 112),Z3758,Z6937⟩,⟨⟨(R Z1195 u85 85),Z7741,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2341,Z5032,Z7097⟩,⟨(R u21 Z1484 21),(R u55 Z2807 55),(R (R Z6737 u68 68) u89 89),(R Z7224 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19187 ok19187)
