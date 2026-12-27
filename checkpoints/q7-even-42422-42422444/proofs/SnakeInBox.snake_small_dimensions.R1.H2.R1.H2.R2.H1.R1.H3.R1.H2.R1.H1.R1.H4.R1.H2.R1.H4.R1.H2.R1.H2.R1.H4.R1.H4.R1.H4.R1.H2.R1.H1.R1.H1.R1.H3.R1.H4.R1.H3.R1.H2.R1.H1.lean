import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s31086 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 3408249) (lf 319503) (lf 319503)) (node (lf 61026049810447) (lf 9371873840927309676616) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 7748434229762512535566) (lf 13893214411) (lf 13893214411)) (lf 1925323)) (node (node (lf 10035389090458612408332) (lf 7600770212876601507868) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 33538661720085) (lf 1157555955648282638) (lf 33538661720085) (lf 33538661720085)) (node (lf 5772050515) (lf 7748371185964799000602) (lf 5772050515) (lf 5772050515)) (lf 16309182643)) (node (node (lf 51129237069845) (lf 9150422816960100646942) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 1157559256062263338) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 135250937036836) (lf 1794139) (lf 1794139)) (lf 69827377979451)) (node (node (lf 57727649128485) (lf 8855355985369596788782) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819325087) (lf 7453124193896525578252) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 8781596032871411892274) (lf 14967038111) (lf 14967038111)) (lf 3440913))) (node (node (node (lf 1400975) (lf 3506559) (lf 1400975) (lf 1400975)) (node (lf 131404458745999) (lf 9298239990318203011150) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738507) (lf 9224470993237368012814) (lf 14832738507) (lf 14832738507)) (lf 16980517069)) (node (node (lf 99516339658901) (lf 8043564128240474112028) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460773) (lf 1157518573057687578) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400518164) (lf 8560090975604278968346) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905641205941)) (node (node (lf 1302559) (lf 9372080983420424912926) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 1157562555134066738) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139035) (lf 127554489745446) (lf 138003542139035) (lf 138003542139035)) (lf 9372081034554964132026)) (node (node (lf 128105521160357) (lf 8855337974269622157364) (lf 128105521160357) (lf 128105521160357)) (node (lf 1056817) (lf 6567788564747913576460) (lf 1056817) (lf 1056817)) (node (lf 2105567) (lf 137452510462026) (lf 2105567) (lf 2105567)) (lf 3424553))) (node (node (node (lf 13758505101) (lf 7600842263873569800208) (lf 13758505101) (lf 13758505101)) (node (lf 11879702701) (lf 9372081028500401651824) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 6272640663966070390804) (lf 131405532717199) (lf 131405532717199)) (lf 69826438094895)) (node (node (lf 117659959279768) (lf 9371783744745506291740) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416639155) (lf 11007172644) (lf 12416639155) (lf 12416639155)) (node (lf 9003002017000365523092) (lf 8560235090792355086362) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69277286588470)) (node (node (lf 270361) (lf 9371864816135868874792) (lf 270361) (lf 270361)) (node (lf 4094124085) (lf 15973228654) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 9224254835848416624682) (lf 8389369947) (lf 8389369947)) (lf 69827243729007)) (node (node (lf 15772115115) (lf 9371873831031705026614) (lf 15772115115) (lf 15772115115)) (node (lf 2105505) (lf 135249326424076) (lf 2105505) (lf 2105505)) (node (lf 1908965) (lf 9224444009022999085138) (lf 1908965) (lf 1908965)) (lf 3473729))) (node (node (node (lf 5301854223) (lf 9371765728147973521432) (lf 5301854223) (lf 5301854223)) (node (lf 102816619602099) (lf 17248124940) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 9224173758960495902740) (lf 5436416017) (lf 5436416017)) (lf 111225898279995991730552880)) (node (node (lf 49480036745243) (lf 6862963501421172195358) (lf 49480036745243) (lf 49480036745243)) (node (lf 3825639465) (lf 945847192018108454) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 7231889378995314442276) (lf 5973401625) (lf 5973401625)) (lf 1144050111280234678)) (node (node (lf 1026919682631073957) (lf 9371765739143089799212) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980091061) (lf 1157559258746617938) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 107764085456946) (lf 16980353181) (lf 16980353181)) (lf 1056889)) (node (node (lf 97318390243469) (lf 8855364999165921312826) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745221) (lf 8781343811501069385742) (lf 57730333745221) (lf 57730333745221)) (lf 65978214719528) (lf 3359063)))) (node (node (node (node (lf 13490266257) (lf 3506553) (lf 13490266257) (lf 13490266257)) (node (lf 131403519221931) (lf 9371873843126332932172) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388921925) (lf 9224254820455253835790) (lf 44535388921925) (lf 44535388921925)) (lf 16040943787)) (node (node (lf 14026940557) (lf 9150296715071022415900) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1157515274120101908) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605092925651) (lf 9224110711864247484442) (lf 133605092925651) (lf 133605092925651)) (lf 68727597867061)) (node (node (lf 85837127663781805736280084) (lf 7600977379558972555294) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67624193450035) (lf 882803394304573490) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232909905995) (lf 9224317882944665042980) (lf 52232909905995) (lf 52232909905995)) (lf 69277555056698)) (node (node (lf 97318121824421) (lf 8855364992568851546158) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325175) (lf 81373255860236) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 115461874925636) (lf 778333) (lf 778333)) (lf 3408153))) (node (node (node (lf 1663147) (lf 6862891436130552741904) (lf 1663147) (lf 1663147)) (node (lf 8781505959783715651726) (lf 9372026969911710318676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432077) (lf 7231817312605183361044) (lf 14027432077) (lf 14027432077)) (lf 16980418733)) (node (node (lf 98966516727957) (lf 8043591149838238384156) (lf 98966516727957) (lf 98966516727957)) (node (lf 9002857885867424759972) (lf 10335821850) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785941) (lf 9224173762259030786074) (lf 121510330785941) (lf 121510330785941)) (lf 9298276040563618513108)) (node (node (lf 10551816850933027127310) (lf 9150368779262130241576) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 138001528610987) (lf 1157559257807093828) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003676356811) (lf 137450094542886) (lf 138003676356811) (lf 138003676356811)) (lf 68727732084829)) (node (node (lf 8560118009301034123428) (lf 9298140896832749518900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1564849) (lf 93467883945996) (lf 1564849) (lf 1564849)) (node (lf 2105565) (lf 135254024044626) (lf 2105565) (lf 2105565)) (lf 3391789))) (node (node (node (lf 95118293082253) (lf 7600977371862391160848) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 141303619682337) (lf 11879686313) (lf 11879686313)) (node (lf 1071971074416656526) (lf 9002758786880050085908) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 140203907735759)) (node (node (lf 10330573028833030774804) (lf 8043708243428550230044) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 105015642841255) (lf 1157540563961659428) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907539) (lf 8781695098869074690074) (lf 65427317907539) (lf 65427317907539)) (lf 136905775538359)) (node (node (lf 1319065) (lf 9150539916047970631720) (lf 1319065) (lf 1319065)) (node (lf 4094074925) (lf 17248977012) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 130853293113386) (lf 8389369933) (lf 8389369933)) (lf 140204578889967)) (node (node (lf 26941055131661) (lf 9150566945342316298294) (lf 26941055131661) (lf 26941055131661)) (node (lf 5100863557) (lf 8560235083095773691916) (lf 5100863557) (lf 5100863557)) (lf 2007269) (lf 3375433))) (node (node (node (lf 113810124972175) (lf 9371873814539030609944) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089973376620331187) (lf 1157559254048997388) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948559) (lf 127553281785876) (lf 16174948559) (lf 16174948559)) (lf 16175145137)) (node (node (lf 102815008792731) (lf 6862999530218191224862) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 1157559255793827878) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 9002776810074652622884) (lf 8120901705) (lf 8120901705)) (lf 66528440393785)) (node (node (lf 1368103) (lf 9371873825534146887724) (lf 1368103) (lf 1368103)) (node (lf 4228341815) (lf 1157555961688080488) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 115460666966066) (lf 6376087583) (lf 6376087583)) (lf 2105593)) (node (node (lf 12684992677) (lf 8855419042361449857082) (lf 12684992677) (lf 12684992677)) (node (lf 14027399365) (lf 6567779558648170446862) (lf 14027399365) (lf 14027399365)) (lf 136905372803273) (lf 3408225)))) (node (node (node (node (lf 13423149200) (lf 3416479) (lf 13423149200) (lf 13423149200)) (node (lf 105015105904807) (lf 9372062994310682837068) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132458639373) (lf 130851414065166) (lf 51132458639373) (lf 51132458639373)) (lf 16175161549)) (node (node (lf 1220629) (lf 8043537106642709839900) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 9933168660) (lf 103915996995733) (lf 103915996995733)) (node (lf 133055538446547) (lf 6567806586843004485658) (lf 133055538446547) (lf 133055538446547)) (lf 68177774944308)) (node (node (lf 103914386186389) (lf 8043735266125826129950) (lf 103914386186389) (lf 103914386186389)) (node (lf 32439015923739) (lf 909824992068845618) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 7748398214159633039398) (lf 67626072694859) (lf 67626072694859)) (lf 140204713140411)) (node (node (lf 11879653543) (lf 9150666020136072118318) (lf 11879653543) (lf 11879653543)) (node (lf 516157) (lf 84671790792716) (lf 516157) (lf 516157)) (node (lf 761937) (lf 135253084520516) (lf 761937) (lf 761937)) (lf 3522841))) (node (node (node (lf 42333143965709) (lf 6346391609265000529936) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 9372062999808240975958) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 9002704743684521541652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080992568731861164)) (node (node (lf 116560313417877) (lf 7379535384781250838556) (lf 116560313417877) (lf 116560313417877)) (node (lf 9002857885867424645268) (lf 1157559254988521498) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 9224254827052323602458) (lf 119311307415701) (lf 119311307415701)) (lf 9298262528114529304756)) (node (node (lf 10671579279) (lf 9371765736944066543656) (lf 10671579279) (lf 10671579279)) (node (lf 138001260109979) (lf 13557309514) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 7453286339975785627690) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658288700)) (node (node (lf 3087368235) (lf 9372080995515052818484) (lf 3087368235) (lf 3087368235)) (node (lf 1548465) (lf 7453286323483111211020) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 134156391448686) (lf 1777825) (lf 1777825)) (lf 3359023))) (node (node (node (lf 918828892453732493) (lf 9372026932528314974224) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686377) (lf 1157506477490077708) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 7748398204264028389396) (lf 5436465229) (lf 5436465229)) (lf 140203773255855)) (node (node (lf 1515673) (lf 9150566931048665137180) (lf 1515673) (lf 1515673)) (node (lf 16577388723) (lf 1125990077601628196) (lf 16577388723) (lf 16577388723)) (node (lf 135804653068499) (lf 9076897047244492931098) (lf 135804653068499) (lf 135804653068499)) (lf 140204310421719)) (node (node (lf 28590255439909) (lf 9150666016837537234984) (lf 28590255439909) (lf 28590255439909)) (node (lf 8389107757) (lf 17249026170) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 8560199070791429079082) (lf 14832853197) (lf 14832853197)) (lf 140204310388927)) (node (node (lf 90671650296583557193433100) (lf 9372026953419035902006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125907840344261) (lf 81373390077966) (lf 125907840344261) (lf 125907840344261)) (lf 16443547813) (lf 3539273))) (node (node (node (lf 13892968591) (lf 6198817663272125448220) (lf 13892968591) (lf 13892968591)) (node (lf 1482805) (lf 1157516373229092878) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 137448886583316) (lf 14027432081) (lf 14027432081)) (lf 16846332147)) (node (node (lf 12550660251) (lf 9371765731446508404766) (lf 12550660251) (lf 12550660251)) (node (lf 12416639129) (lf 1157532867782803498) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 7453286336677250744356) (lf 14564384969) (lf 14564384969)) (lf 113643749955257345633878072)) (node (node (lf 29689901285415) (lf 7600869301964008489006) (lf 29689901285415) (lf 29689901285415)) (node (lf 4228309039) (lf 1157559260625666158) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 135251876560946) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 1433647) (lf 9298239979323086733370) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 93468018163726) (lf 15638077641) (lf 15638077641)) (lf 1117024664621449416) (lf 3514795)))) (node (node (node (node (lf 1269901) (lf 3539325) (lf 1269901) (lf 1269901)) (node (lf 131403384971407) (lf 8855419053356566134862) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 9224281842053018107918) (lf 114912724082885) (lf 114912724082885)) (lf 15772262573)) (node (node (lf 46732801187861) (lf 9297933718055750565916) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 1157559254585868308) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 8560054946807259938842) (lf 64327135158293) (lf 64327135158293)) (lf 134706483601589)) (node (node (lf 8117288054694580748428) (lf 9298140884738121613342) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399648939) (lf 1157555958064201778) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 7748515307749944885286) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140204578660539)) (node (node (lf 15637749927) (lf 9372080992216517935150) (lf 15637749927) (lf 15637749927)) (node (lf 499761) (lf 9224065668171392303116) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 127556905664586) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490077))) (node (node (node (lf 41784394776589) (lf 6420241635954756255760) (lf 41784394776589) (lf 41784394776589)) (node (lf 7583703085) (lf 9298276025712291807322) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 7453223277486374420500) (lf 61028197556239) (lf 61028197556239)) (lf 1957999)) (node (node (lf 14429905055) (lf 8043618171436002656284) (lf 14429905055) (lf 14429905055)) (node (lf 65425170161715) (lf 1157522971775352868) (lf 65425170161715) (lf 65425170161715)) (node (lf 9003002018649834406084) (lf 130852219371546) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827109511223)) (node (node (lf 8191210140627843104910) (lf 7600959370658021179432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 14094180434) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 107763548586026) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16980599005)) (node (node (lf 11745468587) (lf 9371846809433940754486) (lf 11745468587) (lf 11745468587)) (node (lf 1515681) (lf 115458116829196) (lf 1515681) (lf 1515681)) (node (lf 1925349) (lf 137455329034356) (lf 1925349) (lf 1925349)) (lf 3359031))) (node (node (node (lf 25840603766799) (lf 6862891440528599253016) (lf 25840603766799) (lf 25840603766799)) (node (lf 31889461510195) (lf 1157522970164740108) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436448841) (lf 9224137730163476873236) (lf 5436448841) (lf 5436448841)) (lf 1144046262788145326)) (node (node (lf 32437673631771) (lf 9372062967922403770396) (lf 32437673631771) (lf 32437673631771)) (node (lf 16577388711) (lf 11140382753) (lf 16577388711) (lf 16577388711)) (node (lf 1108007568621101266) (lf 7231871364596804927524) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1144050661371822294)) (node (node (lf 99517413531813) (lf 7527055302971760164908) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107357) (lf 1157560357721391178) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 9002956957358282653738) (lf 16980353237) (lf 16980353237)) (lf 9445881518900173848766)) (node (node (lf 103915460059301) (lf 8043681238323460374586) (lf 103915460059301) (lf 103915460059301)) (node (lf 125358554284229) (lf 7231817309306648477710) (lf 125358554284229) (lf 125358554284229)) (lf 66528037642281) (lf 3539277))) (node (node (node (lf 44531361898509) (lf 6715326497336932417564) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299827) (lf 10805690382) (lf 64325524299827) (lf 64325524299827)) (node (lf 8855378520966094717072) (lf 6567779565245240213530) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16577880275)) (node (node (lf 981886983952629915) (lf 7822257243650597011486) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 1157540564364312618) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 115459727441956) (lf 16711885013) (lf 16711885013)) (lf 9445854497302006923448)) (node (node (lf 12215189671) (lf 7600959373956556062766) (lf 12215189671) (lf 12215189671)) (node (lf 8523341871) (lf 1157562559563251828) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 9002920932959310135346) (lf 17114587355) (lf 17114587355)) (lf 3383707)) (node (node (lf 25841409253391) (lf 9372080998813587701818) (lf 25841409253391) (lf 25841409253391)) (node (lf 5235114059) (lf 9224137726864941989902) (lf 5235114059) (lf 5235114059)) (lf 1117024664621220008) (lf 3457393))))) (node (node (node (node (node (lf 17582833678) (lf 3424633) (lf 17582833678) (lf 17582833678)) (node (lf 61026049777679) (lf 9372026963314640552008) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698520779) (lf 9002812826777043746830) (lf 14698520779) (lf 14698520779)) (lf 1925291)) (node (node (lf 9731956877) (lf 7822131141761518780444) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 1098966829294845966) (lf 64324987297813) (lf 64324987297813)) (node (lf 6040485971) (lf 8560027925209495666714) (lf 6040485971) (lf 6040485971)) (lf 9224480056519836713138)) (node (node (lf 33537051025421) (lf 9297996769550045495326) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064487979) (lf 1157560355573907498) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 137449960325156) (lf 51133398278219) (lf 51133398278219)) (lf 68727731871803)) (node (node (lf 57728185999397) (lf 9371864819434403758126) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325179) (lf 7748272099076415275020) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 9224317890641246437426) (lf 17114587343) (lf 17114587343)) (lf 3457297))) (node (node (node (lf 1663119) (lf 3539327) (lf 1663119) (lf 1663119)) (node (lf 7010555477762724118670) (lf 9372026966613175435342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 6051225691885624573972) (lf 13758980237) (lf 13758980237)) (lf 16980517037)) (node (node (lf 117108525703317) (lf 6862999529118679597084) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460757) (lf 1157522971104264218) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307530437) (lf 8781451904489196240922) (lf 119311307530437) (lf 119311307530437)) (lf 136905641074869)) (node (node (lf 34636696870927) (lf 7379481348182792060968) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276715) (lf 17248583748) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 130853024677926) (lf 122610245066955) (lf 122610245066955)) (lf 9298289549712696230074)) (node (node (lf 15637749925) (lf 9150485879449511854132) (lf 15637749925) (lf 15637749925)) (node (lf 96718788214909369626001440) (lf 7231871351402665394188) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 127557442535506) (lf 1826977) (lf 1826977)) (lf 3457321))) (node (node (node (lf 11611119757) (lf 9371729694952907980816) (lf 11611119757) (lf 11611119757)) (node (lf 11879702697) (lf 9372081032898448162936) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 7231871355800711905300) (lf 131406606491791) (lf 131406606491791)) (lf 69276749652014)) (node (node (lf 14362787998) (lf 7822338307344378200092) (lf 14362787998) (lf 14362787998)) (node (lf 135802102669491) (lf 11006910500) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834291348) (lf 9002956948562189631514) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 65978684325942)) (node (node (lf 270353) (lf 8855364989270316662824) (lf 270353) (lf 270353)) (node (lf 4094124077) (lf 17248927854) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 111062083518506) (lf 6241869853) (lf 6241869853)) (lf 69826975227999)) (node (node (lf 1053944579064430763) (lf 9371900852629469298742) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9445588753034933305504) (lf 137448349712396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443580645) (lf 9224471030620763357266) (lf 16443580645) (lf 16443580645)) (lf 3506497))) (node (node (node (lf 43433863667727) (lf 8043618169236979400728) (lf 43433863667727) (lf 43433863667727)) (node (lf 133602945179827) (lf 909815644810723340) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965201) (lf 107762072190996) (lf 7583965201) (lf 7583965201)) (lf 13577380161131920359472)) (node (node (lf 49481915793435) (lf 8043555122140730982430) (lf 49481915793435) (lf 49481915793435)) (node (lf 3825639449) (lf 1157540564095877158) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 93469494558756) (lf 5973385289) (lf 5973385289)) (lf 2039929)) (node (node (lf 125355869667493) (lf 8043618180232095678508) (lf 125355869667493) (lf 125355869667493)) (node (lf 12684992669) (lf 1157560358258262098) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 7453367409167124955186) (lf 6376087639) (lf 6376087639)) (lf 1056881)) (node (node (lf 11879686309) (lf 9298086856935755857978) (lf 11879686309) (lf 11879686309)) (node (lf 1477237858288402505) (lf 9002704740385986658318) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 65977744687144) (lf 3359067)))) (node (node (node (node (lf 13490266265) (lf 3539321) (lf 13490266265) (lf 13490266265)) (node (lf 97318524477583) (lf 9371900864724097204300) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688581) (lf 111060204470286) (lf 51132458688581) (lf 51132458688581)) (lf 16846250187)) (node (node (lf 114910844559501) (lf 9297870667660967264284) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740181) (lf 1157522970701611028) (lf 101716973740181) (lf 101716973740181)) (node (lf 119861130461395) (lf 7231871359099246788634) (lf 119861130461395) (lf 119861130461395)) (lf 66528305913909)) (node (node (lf 85837127663781805736280076) (lf 8043699237328807100446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638576050203) (lf 1157532868319674418) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626341195859) (lf 9224471005331995918372) (lf 67626341195859) (lf 67626341195859)) (lf 68177976049722)) (node (node (lf 101716168335525) (lf 9150512897748741242926) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819226783) (lf 6051225687487578062860) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 127556503011396) (lf 778329) (lf 778329)) (lf 3424537))) (node (node (node (lf 909820593553129612) (lf 7600761199080276983824) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 8781505959783715618958) (lf 9372081013107238862932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738501) (lf 84672327663636) (lf 14832738501) (lf 14832738501)) (lf 16980222125)) (node (node (lf 116558702772373) (lf 6863008536317934354460) (lf 116558702772373) (lf 116558702772373)) (node (lf 9002857885867424759956) (lf 17248239642) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 107762474844186) (lf 134704470319301) (lf 134704470319301)) (lf 9298276040563618513076)) (node (node (lf 10551960966121102983182) (lf 7379508369780556333096) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 138001528610971) (lf 1157560357318737988) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855819) (lf 9002956955159259398182) (lf 138003407855819) (lf 138003407855819)) (lf 68727732084797)) (node (node (lf 1400875) (lf 9371927873127721943092) (lf 1400875) (lf 1400875)) (node (lf 1564833) (lf 7748398199865981878284) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 137453047332946) (lf 1810593) (lf 1810593)) (lf 3457325))) (node (node (node (lf 112710479126669) (lf 7822338300747308433424) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 134151224172660) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 7231889370199221420052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735727)) (node (node (lf 1261056277933719577) (lf 9371873816738053865500) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819292339) (lf 1157552658589745188) (lf 12819292339) (lf 12819292339)) (node (lf 1540282755513507922) (lf 9003056027753991962650) (lf 1540282755513507922) (lf 1540282755513507922)) (lf 140204444672215)) (node (node (lf 1319057) (lf 9298113868637915480104) (lf 1319057) (lf 1319057)) (node (lf 4094074909) (lf 16509837430) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 134151828045866) (lf 6241755165) (lf 6241755165)) (lf 140204578889919)) (node (node (lf 33538124898341) (lf 9298140897932261146678) (lf 33538124898341) (lf 33538124898341)) (node (lf 5637734469) (lf 8781596011980690964492) (lf 5637734469) (lf 5637734469)) (lf 1876165) (lf 3424585))) (node (node (node (lf 113811198713999) (lf 9372026936926361485336) (lf 113811198713999) (lf 113811198713999)) (node (lf 133053122248883) (lf 1125988426924900364) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448465) (lf 130851816718356) (lf 14027448465) (lf 14027448465)) (lf 16174948529)) (node (node (lf 12550643867) (lf 8043591150937750011934) (lf 12550643867) (lf 12550643867)) (node (lf 8120639513) (lf 1157562554328760358) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 9224137738959569895460) (lf 5973286937) (lf 5973286937)) (lf 113643749955258445950943320)) (node (node (lf 3154452519) (lf 9372026947921477763116) (lf 3154452519) (lf 3154452519)) (node (lf 4228341807) (lf 1157559260223012968) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 127555295051826) (lf 6376054863) (lf 6376054863)) (lf 2105585)) (node (node (lf 11611185293) (lf 9150566947541339553850) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906181) (lf 90169483231246) (lf 128107668906181) (lf 128107668906181)) (lf 136905372803241) (lf 3440993)))) (node (node (node (node (lf 13423149208) (lf 3441021) (lf 13423149208) (lf 13423149208)) (node (lf 96218744414351) (lf 9372081008709192351820) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052440094493458500) (lf 134149948997646) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16175161517)) (node (node (lf 29139004497941) (lf 6862963500321660567580) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460787) (lf 17248190484) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 7231889373497756303386) (lf 1744981) (lf 1744981)) (lf 65978550091828)) (node (node (lf 103914386137229) (lf 8043744273325080887326) (lf 103914386137229) (lf 103914386137229)) (node (lf 67623924949035) (lf 1157536166854606898) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 7231925408891845099558) (lf 50033349713947) (lf 50033349713947)) (lf 139105067163835)) (node (node (lf 128104984289447) (lf 9298239972726016966702) (lf 128104984289447) (lf 128104984289447)) (node (lf 516153) (lf 7748326142271943819276) (lf 516153) (lf 516153)) (node (lf 729169) (lf 137452107808836) (lf 729169) (lf 729169)) (lf 3375389))) (node (node (node (lf 42334217707533) (lf 6862900443329807499280) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703087) (lf 9372081014206750490710) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 9224065672569438814228) (lf 1695823) (lf 1695823)) (lf 1135039063197843628)) (node (node (lf 12282224793) (lf 7527109337371195686940) (lf 12282224793) (lf 12282224793)) (node (lf 1499191) (lf 1157560354500165658) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 111061009776666) (lf 134705007206597) (lf 134705007206597)) (lf 9298276040562678857908)) (node (node (lf 12819095707) (lf 8043618178033072422952) (lf 12819095707) (lf 12819095707)) (node (lf 138001260044443) (lf 13557047370) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 7748434245155675324458) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14020102025499227422780)) (node (node (lf 3892674603) (lf 8043618185729653817398) (lf 3892674603) (lf 3892674603)) (node (lf 1548449) (lf 7748434228663000907788) (lf 1548449) (lf 1548449)) (node (lf 2105553) (lf 135255903092846) (lf 2105553) (lf 2105553)) (lf 3457327))) (node (node (node (lf 1171471) (lf 9372062961325334003728) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 1157516373094875148) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 8560054943508725055508) (lf 5436465225) (lf 5436465225)) (lf 1144046262788374734)) (node (node (lf 1777817) (lf 9298140883638609985564) (lf 1777817) (lf 1777817)) (node (lf 12819292327) (lf 1157562554194542628) (lf 12819292327) (lf 12819292327)) (node (lf 14967038163) (lf 9224470999834437779482) (lf 14967038163) (lf 14967038163)) (lf 140204310421687)) (node (node (lf 2953117733) (lf 9372026945722454507560) (lf 2953117733) (lf 2953117733)) (node (lf 8389107741) (lf 1157540566511796298) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 9002920928561263624234) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106302)) (node (node (lf 11068316686594672508940) (lf 9298276005921082507318) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 125908377247941) (lf 6051225688587089690638) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3391821))) (node (node (node (lf 927837191354318991) (lf 6346391615862070296604) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325255864371) (lf 1157518572252381198) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948553) (lf 9002920916466635718676) (lf 16174948553) (lf 16174948553)) (lf 16443662547)) (node (node (lf 14698143899) (lf 7379535385880762466334) (lf 14698143899) (lf 14698143899)) (node (lf 16711622839) (lf 11409825834) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 107763145932836) (lf 16711885015) (lf 16711885015)) (lf 136905775554793)) (node (node (lf 100617059377319) (lf 9371765740242601426990) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 1157560360137310318) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 137450899849266) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 26941189349391) (lf 9372026955618059157562) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044953874766045380) (lf 7453250295785603809294) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1117024664621449384) (lf 3539297)))) (node (node (node (node (lf 1400973) (lf 3359103) (lf 1400973) (lf 1400973)) (node (lf 105015105872015) (lf 9298140911126400680014) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432139) (lf 8560235084195285319694) (lf 14027432139) (lf 14027432139)) (lf 16980517093)) (node (node (lf 28589181566997) (lf 6862972507520915324956) (lf 28589181566997) (lf 28589181566997)) (node (lf 101716973625493) (lf 1157560354097512468) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 7231925402294775332890) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028053)) (node (node (lf 8117414157133615939732) (lf 9371927861033094037534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399648923) (lf 1157559256599134258) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 9002893904764476096550) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 138004481663163)) (node (node (lf 11879653541) (lf 9371765743541136310324) (lf 11879653541) (lf 11879653541)) (node (lf 499745) (lf 6272631652368769122316) (lf 499745) (lf 499745)) (node (lf 1827037) (lf 130855440597066) (lf 1827037) (lf 1827037)) (lf 3359007))) (node (node (node (lf 41784394874893) (lf 7600833256674315042832) (lf 41784394874893) (lf 41784394874893)) (node (lf 3288670225) (lf 9372063002007264231514) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 7748371182666264117268) (lf 61029271330831) (lf 61029271330831)) (lf 69826572574799)) (node (node (lf 12215107736) (lf 8855274910680699322396) (lf 12215107736) (lf 12215107736)) (node (lf 65424633258023) (lf 882795697723179044) (lf 65424633258023) (lf 65424633258023)) (node (lf 8117540287063797563540) (lf 134150754304026) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 66528440148023)) (node (node (lf 1318945) (lf 9371846801737359360040) (lf 1318945) (lf 1318945)) (node (lf 9224227824150619963546) (lf 14093918290) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 7453367404769078444074) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980598973)) (node (node (lf 12550774955) (lf 9371864823832450269238) (lf 12550774955) (lf 12550774955)) (node (lf 2105529) (lf 127552744914956) (lf 2105529) (lf 2105529)) (node (lf 1990885) (lf 137455463252086) (lf 1990885) (lf 1990885)) (lf 3375425))) (node (node (node (lf 43432789811215) (lf 8043483061248158040088) (lf 43432789811215) (lf 43432789811215)) (node (lf 3624304691) (lf 9395511308) (lf 3624304691) (lf 3624304691)) (node (lf 7583965261) (lf 97866467393556) (lf 7583965261) (lf 7583965261)) (lf 1144045712696787118)) (node (node (lf 50029859676187) (lf 9372080982320913285148) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651925158) (lf 11141390374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 91270471270436) (lf 5973401685) (lf 5973401685)) (lf 1144050661371822262)) (node (node (lf 125906229469349) (lf 7600842279266732589100) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091067) (lf 1157562556744679498) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 9224317886243199926314) (lf 14832803997) (lf 14832803997)) (lf 2105473)) (node (node (lf 11611234469) (lf 8043699252721969889338) (lf 11611234469) (lf 11611234469)) (node (lf 125358554316997) (lf 84671925010446) (lf 125358554316997) (lf 125358554316997)) (lf 62129453998121) (lf 3391829))) (node (node (node (lf 10035389081661512728588) (lf 6862900449926877265948) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 29140480991253) (lf 17248141326) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 7231862351899992031258) (lf 1728595) (lf 1728595)) (lf 16577880243)) (node (node (lf 1286173) (lf 7896044219945569435678) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 1157552658992398378) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 127554355527716) (lf 14564368537) (lf 14564368537)) (lf 9445854496202495295672)) (node (node (lf 12215238823) (lf 8855337970971087274030) (lf 12215238823) (lf 12215238823)) (node (lf 8523341855) (lf 1126035157578367094) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 9076707909254282559538) (lf 14967070879) (lf 14967070879)) (lf 3424519)) (node (node (lf 61026049810471) (lf 9371864833728054919240) (lf 61026049810471) (lf 61026049810471)) (node (lf 6040420427) (lf 7231925395697705566222) (lf 6040420427) (lf 6040420427)) (lf 9150666052578913616040) (lf 3482023))))) (node (node (node (node (node (lf 11342651537) (lf 3449251) (lf 11342651537) (lf 11342651537)) (node (lf 91277957943850287122137102) (lf 9372062992111659581512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053962173398221003) (lf 9224173755661961019406) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16846282987)) (node (node (lf 11879456911) (lf 8043492070646436053020) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 1157559254183215118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6040502355) (lf 9002749782979330211866) (lf 6040502355) (lf 6040502355)) (lf 2007157)) (node (node (lf 51129237069837) (lf 9371783745845017919518) (lf 51129237069837) (lf 51129237069837)) (node (lf 67624059232283) (lf 1125993376136511530) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978131) (lf 7748542328248197529636) (lf 67626206978131) (lf 67626206978131)) (lf 69827243499579)) (node (node (lf 10920940896786848227366) (lf 7822347324439237607470) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12819292335) (lf 8559928838321111941132) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 9224471013028577312818) (lf 14966972575) (lf 14966972575)) (lf 3490065))) (node (node (node (lf 1400987) (lf 5829873768000938803216) (lf 1400987) (lf 1400987)) (node (lf 8781505959783715651750) (lf 9372062995410194464846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432133) (lf 6272586620770541846548) (lf 14027432133) (lf 14027432133)) (lf 16174915757)) (node (node (lf 117110136316053) (lf 7527082315773431414812) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 10335035418) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 9002812833374113513498) (lf 119311307530389) (lf 119311307530389)) (lf 139104664461525)) (node (node (lf 52228882915343) (lf 7600842277067709333544) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911276699) (lf 1157552660737228868) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356819) (lf 134151559610406) (lf 138003676356819) (lf 138003676356819)) (lf 9372076526007534436538)) (node (node (lf 15637815465) (lf 9371864822732938641460) (lf 15637815465) (lf 15637815465)) (node (lf 1564861) (lf 91268860657676) (lf 1564861) (lf 1564861)) (node (lf 1810649) (lf 130855977467986) (lf 1810649) (lf 1810649)) (lf 3506473))) (node (node (node (lf 13758603405) (lf 9371765723749927010320) (lf 13758603405) (lf 13758603405)) (node (lf 11879702673) (lf 88520082333708) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200842) (lf 91269397528596) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 61580100878382)) (node (node (lf 1253401) (lf 8043699236229295472668) (lf 1253401) (lf 1253401)) (node (lf 12416639143) (lf 17248321572) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 9076743924857162055706) (lf 1761367) (lf 1761367)) (lf 69277219209270)) (node (node (lf 1319071) (lf 9150512894450206359592) (lf 1319071) (lf 1319071)) (node (lf 4094124061) (lf 16375881844) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 115460130095146) (lf 8389369941) (lf 8389369941)) (lf 115457138711704186634616894)) (node (node (lf 1417261) (lf 8855401025763917086774) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 9002920912068589207564) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9224444021117626990696) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 10671497359) (lf 9371783742546483036184) (lf 10671497359) (lf 10671497359)) (node (lf 133603213631667) (lf 1157552656979132428) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448525) (lf 111060607123476) (lf 14027448525) (lf 14027448525)) (lf 16175194345)) (node (node (lf 49481915809819) (lf 6862972508620426952734) (lf 49481915809819) (lf 49481915809819)) (node (lf 8120639541) (lf 1157552658723962918) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 7453250307880231714852) (lf 8120901717) (lf 8120901717)) (lf 66528440393833)) (node (node (lf 125356406538405) (lf 7822338316140471222316) (lf 125356406538405) (lf 125356406538405)) (node (lf 16980091053) (lf 1126015366369067090) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 9224254840246463135794) (lf 6376087631) (lf 6376087631)) (lf 2105599)) (node (node (lf 11879686285) (lf 9371873833230728282170) (lf 11879686285) (lf 11879686285)) (node (lf 12101532535098593321028) (lf 9224065669270903930894) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 136904835899561) (lf 3391835)))) (node (node (node (node (lf 11275534480) (lf 3375485) (lf 11275534480) (lf 11275534480)) (node (lf 131403519221927) (lf 9371927886321861476428) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 115458251046926) (lf 42336231399437) (lf 42336231399437)) (lf 16846250155)) (node (node (lf 14027202705) (lf 9371657643955939688476) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025331) (lf 9932382228) (lf 134702591025331) (lf 134702591025331)) (node (lf 133055269994707) (lf 91269800181786) (lf 133055269994707) (lf 133055269994707)) (lf 68727329169461)) (node (node (lf 85837127663781805736230924) (lf 9371864810638310735902) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67624193450027) (lf 11946696754) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232909840411) (lf 7231889380094826070054) (lf 52232909840411) (lf 52232909840411)) (lf 69277487677498)) (node (node (lf 11342766245) (lf 9298086850338686091310) (lf 11342766245) (lf 11342766245)) (node (lf 17114325167) (lf 6125012663782550487052) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 130855037943876) (lf 778321) (lf 778321)) (lf 3473689))) (node (node (node (lf 1155085) (lf 7822122127965194256400) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 9150666042126304673878) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758931085) (lf 7748326146669990330388) (lf 13758931085) (lf 13758931085)) (lf 1135039063198040268)) (node (node (lf 954862087519273109) (lf 8043600157037493141532) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9002839869819446395028) (lf 1157536165243994138) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 8560172040397571784730) (lf 117112149942421) (lf 117112149942421)) (lf 9298276040563618382004)) (node (node (lf 10551960982613844549658) (lf 7527082322370501181480) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 102816351084699) (lf 1157562556342026308) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855771) (lf 7231925411090868355114) (lf 138003407855771) (lf 138003407855771)) (lf 14020102025499227619420)) (node (node (lf 32438747504683) (lf 9372026952319524274228) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105535) (lf 7231925394598193938444) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 134155988795496) (lf 1777873) (lf 1777873)) (lf 3506477))) (node (node (node (lf 112711552868493) (lf 9371864802941729341456) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 137449759055994) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065200782) (lf 93468420816916) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 132507191861423)) (node (node (lf 10330573028833030774804) (lf 8043735265026314502172) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12282388647) (lf 1157555957124677668) (lf 12282388647) (lf 12282388647)) (node (lf 1540295950055702615) (lf 9224416956638909235226) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 140204444672183)) (node (node (lf 1351717) (lf 9298140890235679752232) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 17248993398) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 135251339690026) (lf 8389369885) (lf 8389369885)) (lf 140204578824383)) (node (node (lf 24741897609229) (lf 9371927874227233570870) (lf 24741897609229) (lf 24741897609229)) (node (lf 5637767237) (lf 9224317869750525509644) (lf 5637767237) (lf 5637767237)) (lf 1876133) (lf 3457353))) (node (node (node (lf 11745353871) (lf 9372062965723380514840) (lf 11745353871) (lf 11745353871)) (node (lf 133053390684339) (lf 1157562552583929868) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432137) (lf 134150351650836) (lf 14027432137) (lf 14027432137)) (lf 9445818464106941382832)) (node (node (lf 14698127515) (lf 6863008537417445982238) (lf 14698127515) (lf 14698127515)) (node (lf 12416639157) (lf 801734202965245994) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 7231925407792333471780) (lf 8120901657) (lf 8120901657)) (lf 113643749955258445950812216)) (node (node (lf 3691323431) (lf 9372062976718496792620) (lf 3691323431) (lf 3691323431)) (node (lf 4228341791) (lf 1157560359734657128) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 130853829984306) (lf 8523604055) (lf 8523604055)) (lf 3416479)) (node (node (lf 12684992653) (lf 9298140900131284402234) (lf 12684992653) (lf 12684992653)) (node (lf 14564270277) (lf 7748371179367729233934) (lf 14564270277) (lf 14564270277)) (lf 132506789159081) (lf 3473761)))) (node (node (node (node (lf 109962438312080) (lf 3473789) (lf 109962438312080) (lf 109962438312080)) (node (lf 131403384971431) (lf 9150548944137946316878) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458444) (lf 135249460641806) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16980467917)) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 1157540562887917588) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 93468823470106) (lf 64327135158341) (lf 64327135158341)) (lf 68177573347380)) (node (node (lf 121508719730837) (lf 8855419026968287068190) (lf 121508719730837) (lf 121508719730837)) (node (lf 67623924949019) (lf 1157540564901183538) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 97867675353126) (lf 67626072694811) (lf 67626072694811)) (lf 139105067032763)) (node (node (lf 12416524455) (lf 9372026949020989390894) (lf 12416524455) (lf 12416524455)) (node (lf 516145) (lf 8559982881516640485388) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 9224281871739832057924) (lf 1056857) (lf 1056857)) (lf 3391773))) (node (node (node (lf 42334217805837) (lf 7526983229984559317008) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 9298239996915272777818) (lf 3288703017) (lf 3288703017)) (node (lf 44535523139599) (lf 7231862348601457147924) (lf 44535523139599) (lf 44535523139599)) (lf 1135035764260307116)) (node (node (lf 14429708441) (lf 7600896313666168111132) (lf 14429708441) (lf 14429708441)) (node (lf 31339772796967) (lf 1157562553523453978) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 115459056353306) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 14966579355) (lf 9297996775047603634216) (lf 14966579355) (lf 14966579355)) (node (lf 7010609527555859234970) (lf 17248632906) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 9002812842170206535722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14020102025498824769596)) (node (node (lf 3892690987) (lf 9297996782744185028662) (lf 3892690987) (lf 3892690987)) (node (lf 2105533) (lf 107761535320076) (lf 2105533) (lf 2105533)) (node (lf 1712289) (lf 137454926381166) (lf 1712289) (lf 1712289)) (lf 3391797))) (node (node (node (lf 2080514063) (lf 9372080975723843518480) (lf 2080514063) (lf 2080514063)) (node (lf 1466419) (lf 765700456734605324) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 9002776801278559600660) (lf 7583965263) (lf 7583965263)) (lf 1144046262788374702)) (node (node (lf 12416393365) (lf 9371927859933582409756) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322663) (lf 765703206922960934) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650899) (lf 9224480007033692536858) (lf 16577650899) (lf 16577650899)) (lf 135805995245751)) (node (node (lf 3489988645) (lf 9372062974519473537064) (lf 3489988645) (lf 3489988645)) (node (lf 12685107381) (lf 1157552661139882058) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 9076707904856236048426) (lf 14832853149) (lf 14832853149)) (lf 9445881521099733975230)) (node (node (lf 11068316686594672459788) (lf 9372062982216054931510) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 116561924391109) (lf 6272586617472006963214) (lf 116561924391109) (lf 116561924391109)) (lf 1908841) (lf 3457357))) (node (node (node (lf 1187857) (lf 6420178592157042720796) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 882794047180668942) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 9002956945263654748180) (lf 14027399313) (lf 14027399313)) (lf 16443662515)) (node (node (lf 120409073901723) (lf 7527109338470707314718) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 17248370730) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 9002893903664964468772) (lf 14564384921) (lf 14564384921)) (lf 136905641238713)) (node (node (lf 100067236446375) (lf 7600896323561772761134) (lf 100067236446375) (lf 100067236446375)) (node (lf 8523341879) (lf 1157562559160598638) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 7748542335944778924082) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 61026184060971) (lf 9298276008120105762874) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663051) (lf 7748398200965493506062) (lf 1663051) (lf 1663051)) (lf 1080992018976014504) (lf 3408241)))) (node (node (node (node (lf 1663117) (lf 3383707) (lf 1663117) (lf 1663117)) (node (lf 131404458746023) (lf 9371927887421373104206) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793849541) (lf 9224317870850037137422) (lf 121509793849541) (lf 121509793849541)) (lf 16175112397)) (node (node (lf 46182978224149) (lf 7527055294175667142684) (lf 46182978224149) (lf 46182978224149)) (node (lf 134702591025317) (lf 1125988427461771284) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 97866870046746) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028021)) (node (node (lf 8117414157133615939724) (lf 9372026940224896368670) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001394393267) (lf 1157560356110778418) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 111061815083046) (lf 121510733439179) (lf 121510733439179)) (lf 9372081034555501134042)) (node (node (lf 128104984289445) (lf 7822257255745224917044) (lf 128104984289445) (lf 128104984289445)) (node (lf 466993) (lf 90169349013516) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 134153975529546) (lf 1827033) (lf 1827033)) (lf 3408159))) (node (node (node (lf 10537279629) (lf 7822194185559232315408) (lf 10537279629) (lf 10537279629)) (node (lf 7583703081) (lf 9372081016405773746266) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 9002749779680795328532) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574767)) (node (node (lf 14362591384) (lf 9150422815860589019164) (lf 14362591384) (lf 14362591384)) (node (lf 11437260579666835947558) (lf 1157532867380150308) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 9003002018649834406036) (lf 135250265948186) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826975031351)) (node (node (lf 270367) (lf 9150503887250951602216) (lf 270367) (lf 270367)) (node (lf 9224218816401005428890) (lf 17248698450) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 7748515309948968140842) (lf 6241869909) (lf 6241869909)) (lf 9445872513900345000124)) (node (node (lf 12550791339) (lf 7896134305132256542774) (lf 12550791339) (lf 12550791339)) (node (lf 1450145) (lf 130851279847436) (lf 1450145) (lf 1450145)) (node (lf 1990891) (lf 9224416983027188301898) (lf 1990891) (lf 1990891)) (lf 3408193))) (node (node (node (lf 43433863553039) (lf 6862900447727854010392) (lf 43433863553039) (lf 43433863553039)) (node (lf 3892740147) (lf 10805673996) (lf 3892740147) (lf 3892740147)) (node (lf 5436448785) (lf 7453286327881157722132) (lf 5436448785) (lf 5436448785)) (lf 1974385)) (node (node (lf 50031738724379) (lf 6862945487022662680606) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655833) (lf 11141128230) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 7748380198661611896868) (lf 5973401673) (lf 5973401673)) (lf 1117028513516011702)) (node (node (lf 125906229502117) (lf 8855220876281263800364) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 1157552661676752978) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 9224416965435002257450) (lf 16980353229) (lf 16980353229)) (lf 1056895)) (node (node (lf 12684992683) (lf 9371864826031473524794) (lf 12684992683) (lf 12684992683)) (node (lf 1646665) (lf 7748326143371455447054) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3424597))) (node (node (node (lf 82209907429036952849072140) (lf 7379409283991684235292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 909815644944941070) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 90170288537626) (lf 50033618231379) (lf 50033618231379)) (lf 16846315731)) (node (node (lf 15944730714125) (lf 8043618172535514284062) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 1157555957527330858) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 130852890460196) (lf 16711885001) (lf 16711885001)) (lf 2056315)) (node (node (lf 1384489) (lf 9150485876150976970798) (lf 1384489) (lf 1384489)) (node (lf 12819325111) (lf 1157562559697469558) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 9224281861844227407922) (lf 14967038159) (lf 14967038159)) (lf 3375377)) (node (node (lf 34637770743823) (lf 8855365006862502707272) (lf 34637770743823) (lf 34637770743823)) (node (lf 6040436811) (lf 97866064740366) (lf 6040436811) (lf 6040436811)) (lf 1958123) (lf 3506545))))) (node (node (node (node (node (lf 13490135185) (lf 3473785) (lf 13490135185) (lf 13490135185)) (node (lf 97318524510375) (lf 9372081006510169096264) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 107761669537806) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 11879456909) (lf 8855148809891132719132) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 1157562552718147598) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 9076536759274302636058) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867093)) (node (node (lf 85837127537679366701088780) (lf 8043681222930297585694) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 34638576115755) (lf 1157562554597195818) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626206978123) (lf 9224281854147646013476) (lf 67626206978123) (lf 67626206978123)) (lf 69277555056730)) (node (node (lf 10920940896786848227364) (lf 8043708253324154880046) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 12819292319) (lf 9224011624975863758860) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 111063828348996) (lf 17114587295) (lf 17114587295)) (lf 3522833))) (node (node (node (lf 1663131) (lf 6420169578360718196752) (lf 1663131) (lf 1663131)) (node (lf 8781442908838841073806) (lf 9372081009808703979598) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 6567734525950431543316) (lf 114912724033677) (lf 114912724033677)) (lf 16980418765)) (node (node (lf 117110136348821) (lf 7600869292068403839004) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 10805788698) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785989) (lf 9076599809669085937690) (lf 121510330785989) (lf 121510330785989)) (lf 139104664330421)) (node (node (lf 52231030431771) (lf 8855220874082240544808) (lf 52231030431771) (lf 52231030431771)) (node (lf 138001528610995) (lf 1157555959272161348) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245066907) (lf 135251071254566) (lf 122610245066907) (lf 122610245066907)) (lf 2072701)) (node (node (lf 15637881001) (lf 9150566944242804670516) (lf 15637881001) (lf 15637881001)) (node (lf 1564857) (lf 7748380185467472363532) (lf 1564857) (lf 1564857)) (node (lf 1810641) (lf 134154512400466) (lf 1810641) (lf 1810641)) (lf 3522857))) (node (node (node (lf 13758734477) (lf 8043618164838932889616) (lf 13758734477) (lf 13758734477)) (node (lf 16174686383) (lf 141302814277665) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 7748380189865518874644) (lf 999913480378728590) (lf 999913480378728590)) (lf 69276682272814)) (node (node (lf 1261038684137005076) (lf 9371864809538799108124) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 135802102669479) (lf 1157536165915082788) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 9224317877447106904090) (lf 65426915254355) (lf 65426915254355)) (lf 140204444672243)) (node (node (lf 1319069) (lf 9371873823335123632168) (lf 1319069) (lf 1319069)) (node (lf 8389107771) (lf 16375619700) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 127554758180906) (lf 6241820701) (lf 6241820701)) (lf 115457138711704186097745982)) (node (node (lf 26941055131685) (lf 9371909859828724056118) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 9224281840953506480140) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 3547567))) (node (node (node (lf 11745239183) (lf 9371864807339775852568) (lf 11745239183) (lf 11745239183)) (node (lf 102266796671155) (lf 1098966829160628236) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448521) (lf 115458653700116) (lf 14027448521) (lf 14027448521)) (lf 16175194321)) (node (node (lf 10671595675) (lf 8043564129339985739806) (lf 10671595675) (lf 10671595675)) (node (lf 3825541145) (lf 1157555957258895398) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 7748398213060121411620) (lf 5973385241) (lf 5973385241)) (lf 66528440393817)) (node (node (lf 125356406571173) (lf 8855364991469339918380) (lf 125356406571173) (lf 125356406571173)) (node (lf 16980091037) (lf 1157562557281550418) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 111062620389426) (lf 8523604059) (lf 8523604059)) (lf 2105597)) (node (node (lf 103915460010125) (lf 8043735281518988918842) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 6272631653468280750094) (lf 128107132035269) (lf 128107132035269)) (lf 128108474212521) (lf 3375457)))) (node (node (node (node (lf 13423018128) (lf 3391869) (lf 13423018128) (lf 13423018128)) (node (lf 131403519221903) (lf 9372026965513663807564) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132458688525) (lf 127552879132686) (lf 51132458688525) (lf 51132458688525)) (lf 15772246187)) (node (node (lf 7674638256168252850316) (lf 6862945485923151052828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 10805739540) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538430163) (lf 8560036932408750424090) (lf 133055538430163) (lf 133055538430163)) (lf 68177774944340)) (node (node (lf 86322065875085) (lf 8043708244528061857822) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624193450011) (lf 17248436274) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 93469628776486) (lf 67626341195803) (lf 67626341195803)) (lf 140204713140467)) (node (node (lf 128104447402149) (lf 9371873826633658515502) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325151) (lf 6272586616372495335436) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 134153572876356) (lf 761945) (lf 761945)) (lf 3490073))) (node (node (node (lf 24740957921293) (lf 8043483056850111528976) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 9372026971011221946454) (lf 3288719405) (lf 3288719405)) (node (lf 14832738445) (lf 8559982885914686996500) (lf 14832738445) (lf 14832738445)) (lf 1135039063198040236)) (node (node (lf 116560313385109) (lf 9371765730346996776988) (lf 116560313385109) (lf 116560313385109)) (node (lf 9002857884217955877012) (lf 1157552657918656538) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 9002893898167406329882) (lf 134704470319253) (lf 134704470319253)) (lf 9150688575524852891828)) (node (node (lf 10551960982613844549646) (lf 7822230227550390878248) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 138001260109995) (lf 13556596769) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407790235) (lf 97867943788586) (lf 138003407790235) (lf 138003407790235)) (lf 14020102025499227619388)) (node (node (lf 31888924573739) (lf 9372062981116543303732) (lf 31888924573739) (lf 31888924573739)) (node (lf 1548473) (lf 97865930522636) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 137454523727976) (lf 2105561) (lf 2105561)) (lf 3522861))) (node (node (node (lf 112711552966797) (lf 9371873810140984098832) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 1157503178955145228) (lf 11879653521) (lf 11879653521)) (node (lf 1071978770998050958) (lf 7453250299084138692628) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140203773485263)) (node (node (lf 1253525) (lf 8855419025868775440412) (lf 1253525) (lf 1253525)) (node (lf 135801968418983) (lf 1157559255659610148) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384979) (lf 9003083049351756234778) (lf 14564384979) (lf 14564384979)) (lf 136905775308983)) (node (node (lf 28590255439909) (lf 9371927866530652176424) (lf 28590255439909) (lf 28590255439909)) (node (lf 4094009373) (lf 16778535034) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 137450362978346) (lf 14832853205) (lf 14832853205)) (lf 140204310388959)) (node (node (lf 33538124898317) (lf 9150666024534118629430) (lf 33538124898317) (lf 33538124898317)) (node (lf 117111747322053) (lf 9224470992137856385036) (lf 117111747322053) (lf 117111747322053)) (lf 16443547845) (lf 3490121))) (node (node (node (lf 13892837519) (lf 9372080980121890029592) (lf 13892837519) (lf 13892837519)) (node (lf 133053390700723) (lf 1157509776159227918) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948557) (lf 135249863294996) (lf 16174948557) (lf 16174948557)) (lf 16577896691)) (node (node (lf 120409073885339) (lf 8043600158137004769310) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639145) (lf 1157522972178006058) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 97867541135396) (lf 14564384981) (lf 14564384981)) (lf 113643749955258445145505848)) (node (node (lf 3691372583) (lf 9372080991117006307372) (lf 3691372583) (lf 3691372583)) (node (lf 8523341883) (lf 1157562558757945448) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 134152364916786) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 6936768500368374268044) (lf 9371927876426256826426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 91268994875406) (lf 15638012101) (lf 15638012101)) (lf 136904835670185) (lf 3490145)))) (node (node (node (node (lf 1171597) (lf 3506557) (lf 1171597) (lf 1171597)) (node (lf 131404458746027) (lf 9371909873022863589454) (lf 131404458746027) (lf 131404458746027)) (node (lf 12249052440094493409292) (lf 137448483930126) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16980467885)) (node (node (lf 46732801155093) (lf 8043555121041219354652) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 1157552657516003348) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 7748398207562563272730) (lf 46734814781461) (lf 46734814781461)) (lf 139104664576213)) (node (node (lf 6936696433977169445004) (lf 9150566932148176764958) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 67623924883483) (lf 1157552659529269298) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 107763280150566) (lf 67626072629275) (lf 67626072629275)) (lf 140204578791643)) (node (node (lf 128105521160359) (lf 9372062977818008420398) (lf 128105521160359) (lf 128105521160359)) (node (lf 499769) (lf 8781343810401557757964) (lf 499769) (lf 499769)) (node (lf 1056849) (lf 115462277578826) (lf 1056849) (lf 1056849)) (lf 3473693))) (node (node (node (lf 24191134990349) (lf 8043492064049366286352) (lf 24191134990349) (lf 24191134990349)) (node (lf 3288702993) (lf 9372026973210245202010) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534031) (lf 90169885884436) (lf 52232104534031) (lf 52232104534031)) (lf 1135039062795190444)) (node (node (lf 14429905049) (lf 7822257242551085383708) (lf 14429905049) (lf 14429905049)) (node (lf 65424767508531) (lf 1157518573728776228) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 127553684439066) (lf 134704470204565) (lf 134704470204565)) (lf 69827109511255)) (node (node (lf 12819095695) (lf 9371783751342576058408) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150620029098) (lf 14093533217) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 9224173771055123808298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980599029)) (node (node (lf 102816082665643) (lf 9371783759039157452854) (lf 102816082665643) (lf 102816082665643)) (node (lf 1515697) (lf 111060070252556) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 135256305746036) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424565))) (node (node (node (lf 3154255887) (lf 5829873772398985314328) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 801729253753634828) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 9076563777573532024852) (lf 5436465169) (lf 5436465169)) (lf 1080995317913600174)) (node (node (lf 1269787) (lf 9372026939125384740892) (lf 1269787) (lf 1269787)) (node (lf 16577454263) (lf 1157518573862993958) (lf 16577454263) (lf 16577454263)) (node (lf 16577716439) (lf 6272640672762163413028) (lf 16577716439) (lf 16577716439)) (lf 140204310192311)) (node (node (lf 3490021413) (lf 9372080988917983051816) (lf 3490021413) (lf 3490021413)) (node (lf 12685107373) (lf 1157555959674814538) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 9224281857446180896810) (lf 14832804045) (lf 14832804045)) (lf 9445881521099197104318)) (node (node (lf 97318390292645) (lf 9372080996614564446262) (lf 97318390292645) (lf 97318390292645)) (node (lf 125358017413317) (lf 6567734522651896659982) (lf 125358017413317) (lf 125358017413317)) (lf 66528037642313) (lf 3490125))) (node (node (node (lf 26939175854093) (lf 6641539521041959993372) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661834773) (lf 9529729038) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948497) (lf 6272631660065350516762) (lf 16174948497) (lf 16174948497)) (lf 16846348531)) (node (node (lf 14698373275) (lf 7600896314765679738910) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 1157536166317735978) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 111061680865316) (lf 14564368585) (lf 14564368585)) (lf 9445854497302812229816)) (node (node (lf 11678318759) (lf 8043618181331607306286) (lf 11678318759) (lf 11678318759)) (node (lf 4228243487) (lf 1157560360539963508) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 8560199075189475590194) (lf 14967070927) (lf 14967070927)) (lf 3358983)) (node (node (lf 34637770743847) (lf 9372062984415078187066) (lf 34637770743847) (lf 34637770743847)) (node (lf 50033081294923) (lf 9002776797980024717326) (lf 50033081294923) (lf 50033081294923)) (lf 1117020815994978472) (lf 3441009)))) (node (node (node (node (lf 1269903) (lf 3473791) (lf 1269903) (lf 1269903)) (node (lf 131403384938639) (lf 9150666037728258162766) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 8781695092272004923406) (lf 13758980293) (lf 13758980293)) (lf 16175112365)) (node (node (lf 46182978256917) (lf 7600842270470639566876) (lf 46182978256917) (lf 46182978256917)) (node (lf 103915996881045) (lf 1157516374034399258) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 7748434236359582302234) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641205973)) (node (node (lf 8117414157133615890572) (lf 9372062969021915398174) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001394393259) (lf 1125997774183022642) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 115459861659686) (lf 138003542139091) (lf 138003542139091)) (lf 9372081034555501134010)) (node (node (lf 12416524453) (lf 8043618184630142189620) (lf 12416524453) (lf 12416524453)) (node (lf 1056825) (lf 6272640659568023879692) (lf 1056825) (lf 1056825)) (node (lf 1827025) (lf 135253487173706) (lf 1827025) (lf 1827025)) (lf 3490079))) (node (node (node (lf 11611021453) (lf 7527055287578597376016) (lf 11611021453) (lf 11611021453)) (node (lf 7583703057) (lf 9372063014101892137072) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 9224110708565712601108) (lf 131406606491851) (lf 131406606491851)) (lf 62129856700463)) (node (node (lf 14362787992) (lf 9297996768450533867548) (lf 14362787992) (lf 14362787992)) (node (lf 101717107957927) (lf 11006148641) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 137449289236506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69277286588502)) (node (node (lf 270365) (lf 9298077839840896450600) (lf 270365) (lf 270365)) (node (lf 9224227823600260169882) (lf 17248878696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 9002893906963499352106) (lf 6241869901) (lf 6241869901)) (lf 2089087)) (node (node (lf 129205167055019) (lf 9150512902146787754038) (lf 129205167055019) (lf 129205167055019)) (node (lf 2105521) (lf 134149814779916) (lf 2105521) (lf 2105521)) (node (lf 16242262244) (lf 9224416987425234813010) (lf 16242262244) (lf 16242262244)) (lf 3440961))) (node (node (node (lf 3154370575) (lf 8043492068447412797464) (lf 3154370575) (lf 3154370575)) (node (lf 3892756531) (lf 9396297740) (lf 3892756531) (lf 3892756531)) (node (lf 7583965257) (lf 7748434233061047418900) (lf 7583965257) (lf 7583965257)) (lf 13577380161132323012656)) (node (node (lf 50031738740763) (lf 8043537107742221467678) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639543) (lf 17248337958) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 6567806592340562624548) (lf 8120901719) (lf 8120901719)) (lf 1144050661371592886)) (node (node (lf 98967590600869) (lf 9371729710346070769708) (lf 98967590600869) (lf 98967590600869)) (node (lf 12685058205) (lf 1157555960211685458) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 9224471008630530801706) (lf 14832738461) (lf 14832738461)) (lf 1056893)) (node (node (lf 11611234445) (lf 8043708259921224646714) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874309) (lf 8559982882616152113166) (lf 57729796874309) (lf 57729796874309)) (lf 65978214719560) (lf 3539285))) (node (node (node (lf 10035389090458612408334) (lf 7526983236581629083676) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 64324987412501) (lf 945844441963970574) (lf 64324987412501) (lf 64324987412501)) (node (lf 49483795300435) (lf 7453223280784909303834) (lf 49483795300435) (lf 49483795300435)) (lf 16846315699)) (node (node (lf 33537051025429) (lf 8855274911780210950174) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 1098971778372239402) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 134151425392676) (lf 16711884953) (lf 16711884953)) (lf 69827377979483)) (node (node (lf 57727112241189) (lf 9371846805035894243374) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819325103) (lf 78074720927756) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 8560235103986494619698) (lf 17114587351) (lf 17114587351)) (lf 3408145)) (node (node (lf 61027123585067) (lf 9150512912042392404040) (lf 61027123585067) (lf 61027123585067)) (node (lf 120410416455883) (lf 7453286324582622838798) (lf 120410416455883) (lf 120410416455883)) (lf 2056427) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p31086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d943b489d50ece275c3b585b30b520efc1da81ef0c5e18dc2de86010be210c41e786a913861a1c71a49738eca1dac4e885b30b420efc1d686390452112c4b9863f138138ce3b283b50b520f0408f88af14d22a6407e8e33156138ee06780ba91e329a43b285b30b520f041df83b51c662ac408e88af00422a1470d808f11e2211406c802f00b226dc4b081b712e538ce3b285a907820ed471d811f1c6622ba71acb0114d21d941df83b51c6a2b3a719ca690eca16cc1e083bf076a38cc012801f011e05e4422818d005e07bc4b04e3b81ae1d943b389d714921d6c0488e37115e15341a981091c731e643b988170e6938de3b3876513ae0efc1d680eb1c66009400f80ed136e27340bd870304522de430287209c6b07bc0e689609c632ba47188e3395d21d941df83ad004a007c5808a85044607e44b94e31876a0eb422083389c5319f47144e2f8cfe0cc41374ab78ba219d455b4e2d8ed61d9c2fe862c9c5710341fd4e298ece1d9438e852d0881389e14181569c4b07140d84e238ed61d9c301862c9c431554076811c81e30e0407881389c3f17ac37d48999c3e0d1c1a188989c3f224c1a888be9c3b1d8426f85630b313826704810c9c370eb42d081389c33171c0b24e1789ee12f270ac3cf0aae10c2709c54f0aa20f6a1ffc3ff088d38463de83a29a1334241d14e0f8cde1b6a706c7750fe5382e3b788029c1316643ca88110fd1380e29e8e029c0f20443d44e038ac6380a702c1470abe013c08e4e0389b611f42cc849d0fd2380640887da8fdf1dcc3f785989bff0d442a481d5082e1eb43ebc7f10fad34263dd881b903a206a683cd090a26341a55ec8110f692aee55e8abb078537f618a8d2c9bf717141ec4df98bfe18d26fbc327059237d633f826e9be717bc37d4df18bfe18c26f7c24906ba05640f74ad195a22b4c1e14ded8cee16fa6f4c60d0b7d376e0ac8dd186ba0aa25bbc5c10b7d2dce2ff85be95db2bbc57683c295af1d3432a4ad595aa2b5c1e14b638536062c0b24b5f8cfe16fa593c353164d2d663a486e0965718142df4b278ebe15341d1810d0f7a2c76408879496330e8c3fc87fb0f812c56256848e8fc716643f1881d0fcd2c2e33d85be8fc320743f04ae3854a059a559c76b0ece1d94513863d144124f633c8dd0925b07e40da4441927a24b430287670eca19fc38f832f0e3a14040b4876b077e0eb432986550866088c22083fd166924f649686050ed61d9c3b283b5075a24f42dd86550e3e0cd410c8ddc929316cc2d0852b088d24f649686050ed61d9432983ad125a18143b587670eca0ed449e8721066a252432a493d925a24f42208ddc927b24b430285a90b4214cc497c67d0b7d24b63b587670eca17fc49687210e3a16ec33886770cfa19fc497893d16362c5458584951bd618b249ec3b5075a0cd41808ab306021dac3b3862d13a6101c49e8dd71bc62af2497c301125e2c54559cdd916c524f66ed8b1a925f24bc49e82bb15662ae45958b589573144c4e4c4830926252e58183da927b1da43b28b1d1656272424286bb0d7a28ea497c301125e0eb40b483bb05b6252c49e84851656097c4e4cb130a262a8a4a5c7690ece2c745bb8ab316562d6428989c914b2272a49ecb2b076a0eb419a876b0ece1d9449e89cf0d6e27444e0863f12e625260db862e927b16cc2d08444925f2c646ec8b72925b17fc3b387650a0224b449e8de91bda16ec38f892f065e25245af8b270b92379c5b8494982d20c044a48af915c606d24a4c3010b9214046e4848316021254578492f8b922c5458581690ed21d9c2d785a9077e0eec1da84b9163612542e685c115720aa458b81a902fe24bc4a58689129137b66f4893d125a14042ff85bf0ce219fc58a8b1b1bce2c2a6f5c407079937a62d485a1125a14cc2ff85cb16571dac3b38b2a9bcf125424149d38ed61d9c4e94de581fa038a52cc68904b9274e0ed862e927b24b449e86710cee274c59e49cf8ed61da43b289d5139e18ec4df49d3969216a42d085330b7629640b48255075a0eec16d850113a5378e24a83cc93a71da43b3825b13a6120a6f0c31104bd2cae20f862c94b30aec5bb85010906124c24a8b2b08060f6a49ec92d0a0217fc3b487670eca1c7c18085bf04be0acc15d86db16c624f4241495184fa24fe0bf8154927b17242e58b77092a2caa496c5ff0ece1d9433e852b0e3e0c044a8832f1ba224b46ec8b4c925b16fc2808b1302d21dac3b383bf07760ed42e485cb0b9a170458d82a915722c5c0d4817f125a077c5818632925b2c2c58987690ece16cc2d4843114b2103449f893d0d1224b24e9c68b0d1a274a6efc0fd013d37760008a7a9bb72ddc6ecc2bb04bd37563b4876707760ed43558dd5054d375e13e825c9bab1da43b384af0d51374e13f825c96af07140d94b03880e0fea566c6bb14492ade3b48767052e1aaa4a8c3010b7e2b340b483ad077e08942e485cd0b8237444a88dc9156d25461dd83bf02d206a44a88dc9160525464a88b571b922c025abc6e51b922bea4a8c76b0ed21d944aa89510c7a24a2566c5bf0a021dac3b38b570b9a17045668b6902fe054c1fd81c5080e18ca6e8c7690eca135436c4dcf81fa00ea6e6c7690ece25c44c586891319372e3b58765042a19526e4c1fb03692ade57d817f156d371e57d81fb16d12b8e5af81fb15c5) (ReplayFast.packedGroup 6 0x13b458d8acf04f62a64066878b01521dbc71b8781023a00b4040430981de1d943b589d10ed227542eb89b90bb224c42ea82390eb60efc1dd83b5075a1a04137826b061217340d482b10012002c0bd8091108a21840a1823f08c606f417584ed019a1e2c3b787810fee01fc32f80530c7208a2184c76b0ece18bc31681bb008e37ba077c7650ed627443b489d50bae26e411c876701de25cc317862d061210b41e78e149c6720144094e158ece1d944eb876913aa270c343876b13a2175c4dc85d91262002c4788def015e38ca184c7650ed627443b489d50bae26e42ec89310ece275c2d785a907760ed425c83091386002c0ac8687056202ac71b8e0492e725cc07787650ed627443b489d50bae26e42ec89310baa1d9c4eb875b0b5e16a41df83bb076a0eb42dd85cb0b9a12e40d489c3001605ec34384e50a8a21845248b6116520bac24b8a99019a1e2413780ab1c6e1db40de833b101e1bf4396497381de1d943b589d10ed227542eb89b90bb224c43b389d70eb616bc2d483bb076a25cc2e585cd09720aa44e1800b13361a1c272854510c20d341728a490e6a025c40c80cd15371dd43c8497381de1d943b589d10ed227542eb89b90bb224c411c876713ae1d6c2d483c107760ed4317862d1bb6266c344834d06120f1421683cf138613942a2873510261dbc3ee84a1012202643dbc11f115d0c263b2876913aa1d9c4eb899b0d122d843b589d10bae26e42ec89310b5e16a425c8b291386125c00580af153103be3b582390ece1724317862d080e1edc2df86750eca1da44ea876b13a2175c4dc85d9126216bc005886109da0bac004884508c608fc0a186850ece275c3ad85a907820ed44b986990976266c048834d019a1e243c5876d0ede1ed440787810f7e0a1439a872f01020e8c2a68541005a0c2445789cd136e03bc08e49738eca1da44ea84ed05d61dac4e881430d0a176449885d70ece275c1dd83b50d66270c0ac8545054e024406687890eda1f6c1e484a08f6f1dac3b382390b9218b4317876513a21da44ea85d713721764498875b0b5e16a42d083bb076a0f1420f83cf0d521acc4e1866f0ce219d40ac8531054e27340048091108a13640a184631c06271a3d5c017045108e63d583b504720eec3db85b90ed216f43b386030bfe391435582a7076a0eb471f47ab8b721da42de87670c0617fc3db82391c8a1aa4300876513aa1dac4e885b30b5216841df83b503de270431b84311c2a12ac4dc85310bae27345b78b550a222d7211cc7b70eca1da42de85ff0c0217f430189d50ece275c1dd83b5075a390411c86850d0e391c15589c304de0cec4b087ab16d2007c4b947ab8eca1d9c4eb876913aa08e434389c30d0a391c72086010b721dac4e885b30bb2175c49887ab137126ee54d86e5152d258630085b90ed61da43b385b30be617c43d5c1591c2a18da11cc9bb029a180430187650ed627443b389d70eb600b40f5896104720d440ea87a90f561db43b887f5102a1cd42c88e530cbd26ee72087b70bfe180430185bd0b721d943b489d50ed627443b389d70eb616cc2d483c1076a047c457854d06a61cd4407876d0fea38cc55b86a91cae385431b89bb02b2116c498823d0bb2198a720c7b70b7a16e43b2876913aa1d9c4eb899b0d561a247238e328f6f16e43b2876913aa1d9c4eb875b012239040a68e4f1336059c344834d05ca186414389bb0f6e15243b788130e69393e7208e4f1c8e17fc30086030b721d943b489d50ed627443b389d70b660ed41d68295066e26dc72486871386395c70a863702b224c42f985d91ca1395e3b283ad076a0cdc4db876913aa1dac4e889b90be2175c728cb1715f60c4c5b74e4f8b7a16e43b48767054a1aaa720c0910bfe180c2de85b90eca1da44ea876713ae1d6c1da83ad1c9e39444cd86ab0d120d341728b791602390430c89bb0a921cd4409876f0f6e0a1412a83131cab0cdc4db4e418eca1da44ea876713ae393c728899b0d1216e42de86ab0c061dac4e886371c82101c2168e4396d6175c7214e4f8c02180c2de85b90ed61da43b385b30b520efc1da81ef0c6e10c472784b70d51393e3018e4f1c69394630085fd0c0616f42dc87690ece39443548e4f16e2394e00b89729ca317fc30086030ece1d944eb85a90b420ed41d680a7115e006419d8537136e273406e87031569393e04885ff0c0616f43b2876913aa1d9c4eb83bb076a0eb434386891386266c05280a7055209bc43088af0676050417584ed0a9a0d4c06b81091c9b1e543b68e4b8f120332723ce47012217fc30185b9005a1d943b489d50ed627443b389d7076a0eb40a681eb12c2059c11c835103aa0a543d583370ee226dc3cb8e490d0e270c05280a710c222bc0a0854d021939265bc8b0106262c6a723c5bd0b7200b43b2876913aa1dac4e8876713ae1d6c2d785a91c8a05340f589610c6e08e41a881d5085a1eac26187711386205434385450e6939163b2876913aa1d9c4eb83bb076a0ac44cd8689159e2a6413d826b163539064e0802d0baa02443b2876913aa1d9c4eb876b0eb62584317863706a216f42ff8407085a17c41ee8e411c861aa435580a5014e2184457814105d613b42a686f1021a2c744004e4387922ca2720c7650ed227543b389d707760ed41d686850d12266c1548e3f84de38f600c833a9383)) (q (ReplayFast.packedGroup 6 0x7ba11cc4b70471231e1f783d68f0f1dac3b481990be51dd63ba8786915f0c040d948678ed21d9c2d785a90d561ab433984ba909b18246e548458e3e0ccc220472b900e1bc21a6c2bb009d01263b4876514221dac5078767077e0ed41d68633009221141a685c90c5a388c2ff81ef1bde17cc55b8941066e176472889dc869b01243b3876b0c661d943b48a111426283c2d985af077e0ed41a686870e5607bc71185c10b9626dc2eb83f313f51cae3b2876914221d9c509868714162114024876b0c66283c3ad83bf075a05340ac81db02ba25043168e2d05d208f42ec85ff12c22bec5238b6916de1cac0c387a10ede1efc3fb83a30cc607fc22a846313062824426806b04510d3642280490ece1dac31987650ed22844507834d02b205744a085d90be62daa422c0490ece1dac31987650ed228445098a0f134a2434344834d03b617347168165031a2dc45808765077e0eb41128ae903f6260a1a6c7670ed618cc1df83b503de388c2e085cb1c8501263b3876b0c661d943b48a111426283c3ad85a907820ed401681eb03be22bc4228049134a0d34172890d16022dac52485d70bb227ec4a0800900162134433823f08c613b4040877f0f021e0c3b6876f0ee2203c3c587c10e6a1cbc06683a30a9a024418688c7023603ac4ee490d8ed61da43b385c90d561f362de862c809300b43b3876b0c6607ac45781df0eca283c3ad85b30b420efc1d6890d0b9218b471685ff0c021f344638049109a050c11f84630102005c3c2822908961dcc4c18a090ffa18fc32f490d805a1d9c3b5863303d622bc42287650ed228445098a0f07820eec1da8b6b14920ac42eb85d9012227ec4a08009001621344338019002e010c11f82eb1c362ac454288c7164e048c48648af8ed21d94508876714260eec1da86850d121a1c4d28a0b0562024405380a5118e219c09f854d06a6043427682eb1c9921863ca88110f1121163b3876b0c66077c0168765141e1d6c2d985a1077e0eb42ea85c10c5a38b42ff86010f9a231c024884d028608fc23186630ffa1dcc3c2807d00a608a4225898300ba28223e6c7650ece284c3ad85a90b420ed41d6813f0a9a0d4c39a88170ee61e6408580d7067614dc4ee80dd141918de3b887f88c6718dc2dc86328f6f1dac3b485f3001617c23d3c6f107ca201c359c7fb0f991ab635985bb0d591ba62e085f08dcf024426143098eea1e9a11cc5cf07b503be013811c814702043c0876f0f16032a027c7650ed227543b389d70ed61d6c2d985af0b520eec1da83ad047203bc02785bb0b9617342e085c90db6291c5b68b6b0dd21a1c34486e71386266c26180a70552024405288af04de21842a68353019a1e243b68795101e04340848733005a035c37e833b037600a42188632809f08e43b2876913aa1dac3b385af0b5218b4184804f09ca13a427689c3137221841e780cf0975013e184876b0ece08e431687650ed227544eb875b0b5e16a42d0804f0122028c34286870d12270c4cd84b9014a029c20f8861115e05042a683530f6e1db43ca880f02121ccc06b8533139a145428b8b528f6f1d943b489d505d6050472540a381de1d943b489d50ed627443b389d70eb6028c42288ae8147013c04880ef0eca1da44ea875b0f6e1bc440088090eda1dcc407878f014621844e0c141019925ce11f84630cc5028e3b3876513ae1d6c05180a11386266c2a28931869a1cd23dbc2eb05ca2184050899a809f0c243b58767047218b431787650b520f041da87b7126222bc027811e926303bc3b2876913aa1dac4e8876713ae1d6c422c54d06a61cd43d1880f073a0ba4175876d126221843fa86630016117c4dc47b78eca1da44ea876713ae16bc2d486850d0e12f44e147a386a6153437887350bf72004244c811101d0c263b58767047218b431780ef0eca1da44ea89d113ae1d6c2d483c1076a0c2449882e9047a25cc04885fb09121bc440088030eda1dbc40787f70cc616442318735108a0d4c02687b689131e8c0a6897301221dac3b382390c5a18bc3b2876913aa16cc2d785a909be139427489c7138626e424483cf098637541f9804704de06ec4e047a38bf61d943b589d1061224c411e876913aa0ba4077875b0f461bc42c986630fee1dbc3d081868bf725cc048830904721dac3b3862f038a18b407787650ed227544eb85af0b520eec1da86850d0e1a244e1899b09860aac15883cf0d0209bc4e985fb060206cc57d49738eca1da44ea830912620ba423d876701de275c3ad8acf12e51e8e3b2876b13a208f43b489d505d203bc40387710f46061a567c68709ca1514378849f1c0220024b9c3090ed61d9c11c862d080e03bc3b289c312e62a5c25689b7879a2c924b9c7690ed617ca478c6810b7d0c263b58767047218bc3b2876913aa275c1dd83b5075a25cc2df86810cfa376c4cd86890612392472a430984721dac3b3862f03be23c2077c23901de0c242e489738ce616fa184c3090eca1da44ea876713ae1dac4e885d912620eec11c89730c5e376c4cd8689163603bc2eb89b900162b3c4e9818d15d238c47148e49136d2b3e3b2876913aa1d9c4eb899b0d122b3c13d8a990152010c4788e3492e70c243b2876b13a21da44ea85d713721764498876713ae16a41e083bb076a173415480090016266c42288610d120b940a1823f08c6) (ReplayFast.packedGroup 6 0x1dac4a9871b07760ed40068ab706a20a9c2e8803f02c51f360a087cc956f1d943b5822f12a60eec1da8351055515163b387650ed629042a6854511ae029c514435181221d943b589c3123a1da451f871b10d60bac27681410ece29043ad83b5075a03243c5801b00321dbc19a87bf13e60d1c1b683a3047608d4428803f12d508be3b2876b138624745088769147e1c6c43582eb09da05043b38a410eb60eec55b80911576376c4b58351019202ec3c581730ede26543df8377045e0e8a55dcab7029e1a1404887650ed21dac51f871b10d60bac27681410ece29040648789008a1db446b854d12630d4c4984ab794220eec1da818d054d2ac63b487651c1d2a7e3b48767095619cc3544a858746032c3df8a49900a1e2a523c8d70a9a024c72687da94631efc1d149c38782005c4e14a118ed61d9c3b283c1077e0eb400d8017003228441118e1b132a247402c8851008200fc3194a118ece1d943b58a410b5216841da83ad0036005c00c801d14e2110419d8537150e283e4f98a0b8e0628da3dcc76b0eca0efc1d6805303f2088c4ca47938282033404087798f1620143c047739452029c4d6471b805a1dac3b2876714821d6c38d896d0122235c09f854d06a61f6c3cc8773102e1cd43b387650ed629043b48a3f0d0e1a2451480a513591c6e016876b0eca16a42d083c1077e0eec1da83ad0036005c00c801d12da386c46b891d13360af402780b7145e15bc3bc80db01b228dc4f98537066a110438d82cd044629c456a89950caa080457347798ece1d943b58a4106a6153409f875b076a0eb408587930f321de43b9879b102e04b4398836d0dfa0cec4f942bd8ece1d943b58a4106a6153409f875b0b5216841b982bd02161e4c3cc87790ee61e6c40b812d0e6215a437e8537146d0af61b987650ed21dac51f82df0ece29041a9854d0eb616a42d083b5075a036c06c8a3713e614dc19a86fd0882095439882bd101a20743dc49af8ece1d943b58a4106a615341e08e1b123a1da451f875b0b5216841da83ad15622a1406d80d9024628dc4f98537066a1bf422082550e622ba440682cd0ef2013c3dc82df0579266e3b2876b0782386c48e876714821da451f85af0b5216841dd83b50d0a1a1c3448a29135a12f415586811336030c24882cd04c214dc4f9844101b22a7a4cdc7650ed60f0470d891d090e28dc06d8aaa92db1d9c3b58045008618ca49dc76b0eca16cc2d483c1077e0ed421884030046009c2008a37011e047470d8a2310a2235c48e805b01b629ba498c75b101e1cd248fc7f10f1d23666e38ae490db2b7c57a81fb168521963b58765043e1952429c5fd0ca51f7616c86da8fb70d4c08647718ed61d9422d845114451ba634489308a171dac3b487670b921aa42de862e89cb1dac3b284e50bae266a272c76b0eca24ec50141518ed61da4374406f80de033c0a8445581421f9a0a8c15108aa124c2d985a9086203be2d483c1076a03bc05544a18b3212763c588050fd511560a88045092602aa1cdc7710f0501be24987690eca172c1ec839b00de05040a1886d000e214a037c76507361da403784e7019e21b2050c81d0f3501be3b4876507361dac51f8151083e0f142a2875b0b66168427280a100de11542cc406f82a20f1420f839b09ca10b42d483c1076a1634037811d093901be3b487650b6616840378a3b01e6247c2b88a25003e111a037c7690eca16cc2d085650ad2289448f806f088d12762a280910ed21d943ad85a90b42128451d85330a6e11ec37e849d0e6638cc3ee44a1892602443b487650eb6380c2b48a31123e02d4055445588aa118c5128853088a111c03580e98bfa1952050c54501221da43b2875b0b5216843f387e90fd61de43b6876f0f361e543ed880f0f16128424e87330d1a11ec37e89af0a6228ec38185150a22142c4fb8109155a236407480a1123e21b40968393019113963b48765076a0d4c1a3835111b227dc4b680eb1c090e6e24985cb02a210b41e2854501221dac3b487670eca1d6c1df83b50d0e139425087db0fba1db43b7878910261cd41cb839b068e03345a486ad0d520a942de862f03de033c0dd886482a3124c5068a0f0ece1dac319814f009228442e685c102a21a1c5a441518b6616bc1f981c50ed21d941df83bb076a0eb45058a0516522c9455d85db0d1a0542508c14f0ece1dac319804909261da43b28e2316921a1c34689af1422282c5914a118ed61da42f98def0f6e010c0554a0f829e0124249876b0ed21d942d985af077e0eb451f8687141a2ca41e38a0307e617043c38e2d1c462ba45b88b01044a07ec4ca4a0d8b960f6a505c7690eca16cc2d783c5078e0fcc502414f8b92053a3e6c0cd10c204320a7c14f0ece1da43b587cd0d51282618a825e93f706344c149dd8cea0a644eac2cd04d527462e886aa9387006470d414f895e08e43b587690ece1d942d985af13860fcc2e189d10cde1b6435585f3098a09c4152817d0ed61d9c319862d0bfe18040e2814e93a3170c4dc8787095e16bc2d083bb075a273626c82db138f033c05f49c38ed61d9c319890d054a02944a0803f001d26e63b487670cea0a64355414f829e2b4c5638ac9136f144424249a58a2a12124cdc5dd12a5260e2e881649277176449d49618ed21d9c35580a70d5125063b58767077e0ed431985c91c46))) (q (q (ReplayFast.packedGroup 6 0x4a40a78767148224ec25b806f145104a61da803d0b520f043b2876b00ee235c094811d0ece29040758e2113e628dc3818b79025717fc3904129876a00f42d483c10eca1dac03b88d7023e1d9c5208769147e1a1c344877280f7098419c40798ed61d9c31940778ece1d943b58a4106a6153409f803d0ed228fc3ad83bf07760ed403b876d0f2a203c03c86e90e6a1ccc4d686850562024408480d700f625ac0f786fd0ece1d943b58a410b52168401481bb025501ee3b387650ed629042a6813f00ee1db43ca83bb00f21d6c3b48a3f101e1ba44d683b506a61cd434282b101221f6c3438a29025200f42d983c1077e07140178851011e01ec1e9893a8253012403c80770eda203c3ca87670eca1dac520854d027e00f43b48a3f0eb616cc1e083bf07760ed44a086330dd207bc4d682b101221f6c01888510042023a03cc0770eda203c3e987950ece1d943b58a4106a6153401e8769147e1d6c2d985af0b5216841e083bf0b9a1ba439a8733135a1a1434386fd145201e4024862d1c4638b430081d109860f142228a230ee2104c20b83f7006228dc42881290a6d074637e87670eca1dac52083530a9a04fc2d485a1076a0eb4048829502120cdc06b812b93e614dc50540798ed61d943b38a410ed228fc1a980770eda203c2a6875b0e6a1a1c5148079007a1aea03cc0770eda203c3b387650ed629041a9854d0ed228fc3ad807914521a1c39a40b58ba60f6203cc0770eda203c3b387650ed629042a68769147e1d6c03c812b016a1ba44d6412b807a1dac3b28769147e16cc1e083bf09ca17e453280fd00222abc094c01f011d02d60a680770eda203c3d487650ed6056c0ac818d12d601ec3b387650ed629041a9803d0b660f041df808f10a200bc11b8a5303a2293c0d587b880f71d9c3b2876b14820d4c2a6875b0b5216841da83ad0042007c011862f0e6617fc29b833b141d01e60a680770eda1ed43ca87670eca1dac52083530a9a04fc01e8769147e16cc1e083bf076a0eb43ed810901ae01ec4d6807910a2023c05a86850252068c09582950042019419a899b123904ae3b487650b5e16a41dd83b5055612f42a284d505a21b7a094c76b0ed2004c27285f9014a2a5a05ac7650ed61d9c520854d00ee1db449840798ed61d9403a802f00f225aa03dc68905ca0a1a03cc159002101de3b2876b027e1da451f878900ee21ac27682eb019501de400803d0eca1da43b58a3f0eb601ec51784df00ee214409580cf000a001c4a985f905d2299454b86ef01fa01e203bc7650ed21dac51f807b145e01dc4d682bd02520ba405a895282531d943b58077135a01ec51787bd027e1d9c3b2876b14820d4c3ad82bd07461fa43b287690ed628fc26f87671482153409f875b0b661684094891d0ade0ddc2cc899508ba115c0248a2300e2100422341298ed61d942d083c10166013c1b4837113e6265403680f0816b0f043b287690ed628fc26f87e90efe1d9c520854d027e1d6c0058a0308c2166470e807f0ade28dc029891d01e6386a03dc7650ed61ef43b38a4106a604fc3b48a3f0eb602d405b891d009e0b7c1b983a3019e1d943b58077135a1e7409f803d0ed228fc2d983c1077e01ec15e8851000a023c09585f900a62a5c53280fd02510af601e876b0eca08ec11b823112a625ac4ca81b91bdd01ee3b58765000e002c428823b12a501de3ce87890eca1dac09f803d0ed228fc2d983c1077e0af443580770b16137c51780b5016e24740278373025e014c04788510eca1dac3b48a3f00ee13a450184df145e1e2415e886b05ca1ef43b38a4106a604fc3ad80b5016e24740278373074608ec005895280ef1d943b58769147e1e2415e886b05ca1d9c520868904e220043bf813f007a1d6c378871b013228a403b812b10a21bb4534807b01011bb601e876b0eca1174230804914061aee1e7893a80f700f43b58765077e0ed41d6823b046e08c44a9896b132a002c0dc8a0303de11844fd807b00a6088a095c005000e139203bc3c10eca1dac3b48a3f0f120af4435871b05ca1d9c52086890eb6200437687bd0f3a0d4c09f803d0b660efc07e8079145e02d405b891d009e0dcc09483a300a601dc3b740798fd21e743b387650ed629042a6813f007a1da451f875b0b660f041df86bb009e02cc48e856f0b3204ac02980790edf023c428471b8eca1da43b58a3f05ca1d9c52086890eb6200437686f10f120af443582710e36033c54c87670ed21ab42d786b50fd21d943b58a410a9a04fc51f875b0b421dbc2e784ab152a25b41e78a0309ca001442884610b32132426c8a2e92db1d943b5804907ae00c400388508edf1724433471b807a033c52842bd85ca04fc2768093019100f63b387650ed629043b48a3f005a1c6c435814109da0bac01e89ad12da291a117c1410a9a024c3ed403d8eca1dac1da803d0b520f041178a110ede006408d88d7003a006c34289c3123a00b415e82cd009d266e06c89f28edf00f43b787650ed616a41e083b50036005c00c801d023626bc46b476f807a1d943b585a907820ed400b8019003a046c4cd88d68a8b26ec54c43518ed21d94167867b0db500f63b287690ed628fc38d886b05d613b40a0802d0ece29040488545019a1e243c5876d0ede1e543c087db11ae010c01e804512d62144024823708ba0202117c22f0eca) (ReplayFast.packedGroup 6 0x5c00f811d11b604fc07785d70bb2281c4ab80090826002c42a886f08c60bac276807f0f061fec3c680cd012a024c01f8a2b13620f3c0ac807881df1d9c3b285a9000e005c1da83c1003e047446d8021077e053c5328afb0d760b7c25680b1052a2b2c0f780ee85bf001c0118b55003e2abc3b387650b5216845ae85330d5906ee2e583d8829f2c5c00387670eca0ed41d6801f00420cd45578afb062227e2077c1cd12dd028e0f784310c65011e2e689d2800f1d9c3b28769148600f400385d70bb2281c4ab841300160024437885502820bac276846301461d943b3803d0ed2290c00385d7140e17644ab800910aa002c4378413078216a41da802d008e06340a7863901de024408f88db005e024c4b78159136103be01e84630ece1d943b48a4310de13b417581410eb603343c787f10ffa197a023c02d007a1d943b387691486001c2eb8a070bb2255c004885508c6002c43784ed05d605042d985af0baa0fcc20983c10b5216841df83bb076a06a401f80cd0f1620143c0807f008e06ec05580ef023a111c07387a9144d06ee01687670eca0f042d483bf076a0f3c50980310066236c4b7811d004a07ba023c0470ece1d943b48a4307760ed42a28a9905622a241a889b104fa2a2a01fc0470ece1d941e085a907760ed4048811f0562236c04989b0800f1d9c3b2876914860b7c30c82df08262cfc1f780070eca1d9c01f8855028606ec3f8845f0ff21fec403878f0ed2290c3ad82e912ae002c0d1886f09da0334378809107c9117e01e875b0cc50ba60be876b0ed217042f941bb8eca1d9c01f885505be2cfc1f7800708261da4521803d0eb61e943fe86610c72053c0b4819912ae0ba40c2403f8ece1d941e085b3077e023c02081bb007e25ba0ddc7670ed60714319404b812a151c3e64007808e1d9c3b28769148600f41e085b30b5e16a41df85930b22118c22d88551426023c0048007009a012c016895710de25bc46d82e9069e1f3404a81ba882700f43b38765047a08fc4ab800910a90b7e59f87650ece0b7c43780cf0ed2290c50384e9007a117c023876b0eb60eec1da85f90332068c00282b110aa26c411f82e5029e18e433085f10ff217143fd83e50e55053e2d985a1077e0eb40a743e5808e1d9c3b28769148616bc2d483bb076a0ac426189b10d1628aa16fc7670eca1da452182eb140e13a40a080cb007a117c3c887c70fa20f8a0ddc091098628aa0a7c44d04561d9c3b28a27007a266431f87670eca289c3b589990cb20174540412d8fe21e12083c23f08c601f2023c0470baa172434287670eca1da4521876b0eb6041c0a7886f05d613b43788803100a1fdc09685d5007a1d9c3b2875b12e621520a7c0470b921eda096c0090be502ce3b480b2820f1da402385c901671dac2f84047876a011c2d483c10166047c00c811a816702cc3b287670ed2290c01e85b30b5e041c2eb83f3140d041e3b387650ed2290c08384ed05d6142c46d4107816616cc2d783f3008e1d943b380b3029e17243b48a43007a281c2eb81070ce61aa4249809d152d041e3b387650b5e16a425d8107145502ce3b2876711b604fc02386850ed2290c01e875b078a1dbc2098a0708be175c2748a9716ba06ec1f28393073a0b7c17482eb0f921f3c3e589d712ae21bc40e87f1100a00143cd88090f02215405b80b30dd60204519892101fa132409646ad8a2628f2209c7650ece236c3b387650ed2290c209861985d20bac4ab800b10dd104e02387670eca1da4521803d082621bc27686190bb2255c0048855047e118c3568a13079e28ac04a8a928d5b04fc01880a28c331d9c3b287691486104c43784ed0a1704fc342875b0de220243f8878f0195104e3b387650ed2290c01e800b12ae176459f414f8ece1d942e480470d0a1da4521803d0eb609c417288670d5a0f140a781bb88be175c27487a6829f281c1e7890c820f2a5c592849716b9011e2e4804713721e7408386731ba9041e2098787137216bc2d083bb075a041c33789cc820f104c2ea87670eca011c0a781bb0ee2006401680910b5216844b0801d1386010446d8533124221540838a3c88271d9c3b28047029e06ec2038769148600f42d985af07e6281c2eb8b250a16100e24983cc8377011c25b850a808f011c2e489b9029e16cc2d481bb096e10c430c87670eca0f042d485a1076a0eb401480230806009c19a8139023a27e4390841311b506ee02385c90ed21d9c3b283c10b6616a42d083bf076a0eb435686a9054a19cc0f78029004a00840dd81b90a660474047813900ee266442a892100b229ba3ccc66f0f2b170c2df4047808e053a083c03d08c608fc0a187670eca1d6c2d985a10a86036c0838aad0f321e543f888110ffa1dfc330807d0c7210e4029844b144d1ea602d89208f3b174457147738a9a38e43ed47718b6616a4218860107ed1dbe2e78a9e8edb1fc43cc471b8b9e16fa03bc07711aa230406f888c80ef01dc48280db13dd1bb62e485be8d77299455780fd152d100620086bb062a0c5c57746bb960e0c44590456f8ece1d942d485a10a6e14cc2ff867d0e3d104e3b2807708032a8455a831315450fde3b58767057b172431742878bb20ba40e8cb190cc504a601e87690eca27dc2ec893680ef037406c891a80df0c5c0d9403d876a00f42d483c10eca1dac03b88d7023e)) (q (ReplayFast.packedGroup 6 0x4e60a281388eaf1d943ab47558eca1d523a9c7650ea51cf63b3873c8d730d8c70246b7808e2bd2307c18507461efc40287a08a5f0e8c2cc8e0d0f89113e3dd83a288930e8c3e387c4869b197432a422d836205ac0a94203840608046874227889e167c224404f844e0ea41164047809e24f40278047069a183433e8b76869b0d3402385c10f0e011a1a6c04f008e1ef43b285b30b420efc1d68b4316a22d3456f834d0e821a042e085bf0c1e00842228a7b04562004101898e888320743d8404f808e2474306804f0cee2dda027c0470d7a16bc2d084d9123a183442487bd0b660eec1d682db16862c3c5a68adf05761104027852f088a1ae44e7863b0d6e201a3eec4c509091e1623185990fda1fec3fc89728e4306640bc46bd8b821e1a023c6bd0e421d9430687670cfa2124587871f0602011c56f825f05661e12390c7bd16a21af40238adf0ed21d940108a7b0e420d4433c8b0f0db60acc01488db16691c860108a7b0b4216cc3de844d16862d4435e8b4d0e821c8401488008e432cfc3b487650b6616bc512886b0dca0fcc3b78b488d7b180c0238adf0ed21d9448e86bd0cee1f7235ec91d004229ec2d085b30f7a11344468b0f0b5e2d3426c80290ece1d9459a88010d720acc12f83010d7a1c8248ec02114f61ef459e8b5100522cd4400890d8a220ff2446c7bd1686011c56f85b30b4222341a88b51169a1d04486844d14f600a45a88b3d0eca16a42d08b350a6220042888a1c921b011c3c78ade91b7200412f800707f9236616c833291af19c437648c78a260ff2446c60d10911af628083fc8d731af43b487650d7121ae3b48765007a28942eb8a00908b009429b478f859a0cca3c2c1bd02f51396166826e8667084c0bd40478ece1d9419985b90b76011c4228b50808f0ccc2dd87690eca011c36d86d9056613142728b0f127a2cf412f8007090913963b483330b761d944358047967e1ef45a183330b7205a42d985af077e0eec5a68741008e172c0d483f309c90cce01483328dab02ec36a80bc86671e14199860d16a10cce3c2888d16a2110419980cd8ece1d9406647858c062cd44468169127a2cf42888b3f0f7a2d0c2d485a10dfa14c42d98445077e0eec3c78785107e18ec02381a910851e3e46386fd076a0eb401283388f0b1e14003878e918f2234437c7690eca21ba460c03d0ed61d9c460478f8ece1d943c7488d8c062232460c9e10e022882446c7bd02d2223471485bf0d020d32446c603111a00940b487bd08820d32446c5bf0f7a1da43b285a90b42212433a80250a6a2d0c5a68b3f16a22aac59e8b490e821b9428a8a3a8a5f1d9c3b283330a5e1c82437c67b10d70b4436d47bd909a1d943b586090caa08643de800115bd21263b387650cfe212235ec7690eca1af4566804e8d7b1adc35e89be8f6b1b9436145db8ed61ed42ed85dd0bb227f22edc76b0ed2287c2ed89fe90cf1aac26148558ed61da4492898b0bb22622428c03d144a17644a3452f8a5e110235cc6b9142d1f6e3b487da8f6b1dac3b487b4900321445a147db8fb6200449485d71245214621c8b3490930cbc38f48438ed21d9401e8a3b0bb2253a3c8c791000e1d9c02787910e02272a41fc76b0ece00f451a870113d11a963b587650d4920d63a0870c901f145c1fe47db8ed61da43ed434d875a0eec16d8b4316a22d3456f834d161d20260e681b28d7326f435c8a14900f1dac3b48a2d0d722712401c2cd01851ea60f881b489cb1da43b2803d09ca1ea42ed8a04900317642ed897c8fb7264449385dd12f50d363a0834c8fa304c406147cb8c7e1dac3b289e10c7a27923e4c2b304bd1ef66ee8a708f731d9c3b2898f131a1ede37f83fc8f6b250c4a285d712711ea63b4876509ca25523d3c7410c8d1e963b58769131626242eb89788f370c040da47918ece013c4d986ff1369001e3828703000d1e3e3c28a1d0e02286a3c6c31703691e2e712862e8f0b1d9c3b289df13ca1bfc4f1478392ba18ec4ad477183f206c231fc6410c7e00f2395c83f1092018c41a46eb80b6017447346bb8a2e0fea352c979140218f44fe46978d2e1a942df46ad8496023a330c5790eb1196606a80ae8c330b2c137838101750ffe23283fe88db11b42a885b68b271d8c330454588ea023a285c6a70ab21cf2274c76705f21a7437b411f828e047a24ec3c3051207ba22fc67b0921116e1a987328143028440644558b8a231a209c5cb07ad0f962fe865a878304f422880630b3211540974109827e0d1406e810885d30ba4421823310a10ba611f823113290b7e0a180310a9604320a7c13f069e00bc08640c984fa0a0c62d40b38ce612bc247403f85d613b42cc849d0191001e0038021007e005c003403f8b5216cc01f80b30862008c00340cd8cee1c7a059c03d0eca1d9c509845b0ed2290c3b583bf076a0eb431981ef0b9a18b47168601019a215405980090346063450382250bae23644cc40ef96d207ec57240b3807e1d9c3b28769148600f43b589570be6176405940cd800e014c3b387650ed2290c01e875b078216a41da8143047e01fc3c287830fe21fec3fe878d12e6175c2ec8a0712ae002c6f7886f13620bac27680cd0122024c08f88da81672d54592840d14c901e61f785f0807f00fc1f7803f0b8a02ca01fc00700a61d9c3b28769148600f41e085a9076a) (ReplayFast.packedGroup 6 0xed41d68a73002e1d6c00f836b06761f2a024c7a10ed60ed41d6863d0dfe230407b8a18807b1ee40fd85b301d216843c184450f42176c35285af0ed21d9401e817701de2bac3db8850807b08040fa81ff0b6603a42d08783088a1e841e280470eca002400587a50f6e00f4427875b08c600b4216807f00921dfc2a487c5082d1d6e3b487650eb616a41da803d144a213c434814308c601fc17584ed0f0204b452483a313820d4c048811f11951e960fd82010eca0efc1da87a5150e2bac31e8017031a29b40f78ad3039a25a23dcc5af0b6603a42d08783088a011c3dc88550fb62d443b3898d0eca263c1da83ad0e021bfc4ba898701ef03dc19d47db8b6603a42d08783088a172c023876b0ece17fc3c5862d0c5e1c6c580842d1bde37323dcc5b301d216843c184450b5e172c0238afb0f721e2c5b747a58ed60efc1da8b07040207ec5438aeb002e063453681ef15a607344b345db87ba16bc2e585b301d216843c184450ed61da459f85db0f4a21ac3f3863d143e1f6c2ff871b0b7e2d2433b86e516991f6e02383b5075a2d443a088c1169a0d4419b45db8d6e1dac3b3863f0bb6175c01e89930f162d4438081b48f171dac3b385ff0f15176e31f876b0ed21d944c8863b132d16be3c18b3512be16bc2d983f301d216843c184450fb62cfc59185db0f4a103421c8a61002e29ea4afc6b70ed61d9c3b2895f16a217fc2ed81b503620c040e2871f0b7618ba4bdc5cd0c59257e2d980e90b421e0c22287db0ed616a42ed87b9087229ec00b8431009218ec4c045db8b5e16cc1f980e90b421e0c22287db167e176c35b804704021f9c53d818d002e028a3edc0e91685028e3b587670b6616a41df83b501451e0e0748a3d0fb6173400e8b43076a011c1df81ef0ed61d9435b8a61158a07344bd878312bd25ee31f876b0eca259c31e89688fb71804074876b0ece18bc31681c5084625ec0bb8a3e8bb71f6c31f85da92f70ed402383bf03de071452746a58ed61d94352863f12f618ec4bf4a4f831a28fa523c1b10d6d290e0e6815294830c4c12f4a3f8d6e1f9c0d84a3d8b4216cc0748023089903a63b5876501d128ee3288758946f0bcc37c4a35811e093c0094a33823204741af80ae945f156c1ac811c945b153c29b4a2b8cfe0a541364a29809e08a41218178944f0e2c09c4a238cfa14b424745e18dca178249bc1f1126d28865ab8162943b12247084a1b856605e250bc52d137d28561ae82410785284e302821d15ad284637285e2941f19c4353872294170714503c1a30b8e058a502c2bb02e11a5624a869494070aec12d46918dca1a42500c4951891255e33f828f12ad27fe0b289fd84e2096a4fdc0cf015d063e0c7817693f334243a349f7852e09aa14ec29d130527ce23886ac93df124c24749e58e461c7c1c4866093c70bcc37b49e185661b024ebc3111bb1274e1888dd288071404201848e895312a424749cf85fa1bda0d3c1a70ded273635987c29397147c29285b6938b129c24749c3895612324dfc67d092126f63028794937706640bb49b98c0a1c6a0c9c20d032605da3cac6710f2926d61f78dfa936332744468cba935f0bac29749ad8e4e266e39f812a933308040d84995880e11523cfc79f0745262e33f897c931300045f5497d8b8a16fa400c0cf00251afe36186bf0eba0dd4400874692f3144c4b9c3fb0906101c24987fa82131efc58e810892df0acc4b6c17d02f125ae13889618dca1a4a4aec149028a02f24adc18d02f1255e18e826c92ab06340b149538a260fea195c3210655253e14e818b1305251e13f825a928b174c0b3432b86560f0a4a1c29f02cd250638785be831306240bb415f831a057a49dc18d02ed24e614c87f8926f0acc0bd47f18366055c18087f0926305f40bb4929843e05da493c27b04b5249624c848092470acc490c17b123b07c40d848db856606d40f8817a911b09f412d486d859a05ea272c67f09c921261668e2e9043054c0d8817d03e205da38dc6710e352076188881184ba06cc13881c502cd201e24a848087830ddc1e04805819e02aa400c7ef10411fee2e983da8ff319fc198826c8fe719fc13647f184e209b23f6c51309090a1e32f86370f8508f611e8286893b0d7424e47eb827e382201fc141007d1dce09f87728f471d7c3d1404b89ce012a3f4c13f164d116e3af845a8dd31d8437447e7808e21b23f2c7691c3d1f1e3b48df28de31d8437846ef8ec21bba085c13f0215043609f810c8e8b1d743a247478eba1d1a397c75f0e5d02060a1808080fb050c03e46638ec6198a063c141018d032e0a080ca8e631d7c39847358ebe1cd2396c75f0e591cce3af87328cbf1d8c32f47af8f8e1eba3e7c7f10f9d1e7e3f8879e8fab1fec3ea47b38ff61eca09ec80502791f4e40887e48f8b20443e94003903a000a2ccc7f30b311f0e3f685988f831fac2cc47bf8fd216623bdc7e70b310e8e3e183a28eef1f041d140038eee000a09ec77b000501fe0a1807e825f04f409743ff8aee0ffa330c7650cc1142e3b3850a8d5b052c356454582961512083c143020d04262a181088f7b1d8c4b947bb828e3882078c14501e11ec617a8dda8f4318fc559411b828e046a047c14b011d04660a38118822f051c08b411d828e0472336c76b0cd91bee3b486fa8eb31d943ac46f98ed21be237bc7690ded)))) (q (q (q (ReplayFast.packedGroup 6 0x199432b463f8aa2155c24745df8cca18c22dbc5ff16ed16ce0cb85a9858e05e2003c0071429168600389ca8657001c195446d800e11b224ec00709390f0e00385b6867f001c1e1433d86260c5c61342af867a0e9419f42ad855e0ebc156456f84e20552211c4930905077e0ef89188803036c45f43f7862609721e8c49909050efe1bd87468777131449243b58cfa37a21d6c6771bd10d46462890b01b2276a199c87311c6037447040838106003a174c5e312de1b0a0efc9ed01b2234a0d7c2cd01750586289848282a3043c0584129840206d2051c6ff120901e63cd84e480d70acc19940578d6a1d12023c18d0025001e2118007166900f618981b4800f00f41df83ad008e04a42dc85cd0b96028c003884f0f55001e02b800707ba108c01e85b30b420efc1dd844700d601e40d48010825300f40f886b702521e2c5a841298f721ada03cc4230b66168422284470bfa219202bc00707ba0542003c76b0ed2015c2e58079000d03361418154800f001c59f4071839a389a02bc007167e015c01e83bf075a17043c382251c5a101c1e48b2280af108c3b587670b6616a430180570b8218bc31681df0861015e0038b250792108c5aa876b0ece101c206863303be2992003c04700ae108c0b0807106a2001c57b80cd08462d6c189803d03e21dac3b487670eca1f2436d85bb0c5e07140d7400780ae0584038856f000e1f241a880cd07ee1dac3b487670eca1b6c36f85bb0cf2131431781c507a2095409487b105d226dc5b042e985d21ee457c42e98ed21d9c28882e913d61a244f640078ade015c0b0807106a2033412a83f70ed61da43b387651c920ed436d85bb0c5e07141e880070f22095c17487b102510ba63b487670eca269c4d482e913550f463db803c876b01c412a805702c20d440668401007a0efc1d682b3076a05cc00f8222876b01c402b816106a203341fb82551c9210042b783bf076a04a431f85df003207bc1e8463f8b9a27fa2efc2550ed61da41dd83b505522b4c13e89a3125617644d0456f80ae05840388351019a108c2d485a1127a14c21a8c2550ed21d941da83ad06020cdc33b87c90db501c602b83b5075a01c41a8886f066d0d4643783bf07760ed41d687a115d901c60b08057084600f41df83bb076a0eb40668b5100e208941a88b130f722bb2038c84f084600f42d985a100e2111a0b0c05707ee108c01e87690eca0efc1da83ad0b7216f42fe85ff0db608a411282b302e60d4419b81610252007c2b74161807a07c41df83bb076a0eb45838b2116f206c412d81c504e209f40b08ad087ef108c01e87690ece1d941df83b5075a17243378ab10db21aa40db85fd0bfe08940b98351066e0fdc0948b5087ef16a42d084870a6106de33786ec80af108c01e87690ece1d942d485a10bbe11ec02b85ff0f4218fc2e4867107ee1c7c38e86ab060206dc299827106620974577463f808e210c2ef80570f422c042ff803d0ed61d9c1df83ad0c7e18b420383f907f610cc289884f0fce2a8231fc5cb15e218ee24a83ca80af18ec42784330f96210c01e8057160e213410c8aeb00022a1a02bc03d03e21dac3b3805707f118f616681788c771f2c31d8047160d18ee3e585df108600f41df83ad035608a45ba863f0a26007c55a45df8f961da43b387a516ce177c5bc85c90ede19cc31e8b2c8bbf1f2c3d28b7d108600f40f8876b0ece1b940238b070362178c2ef81c502fa18cc20383f90866213c5ba881f0c762782427c76b0eca214a3d2c7a50f42011c57c47a18bfe00f40f887670eca1e2c2dd87a08f4b210c3b287670bfe19f438f8301007a07c43d281b50bfe19f43b28767076a0eb438e85bf0b96028c714876b077e0eec56a884f15fa194c4328948909f00f41df83ad0c721eaa3d2c7650ece17fc38e850116061e92421c423166920fe2fe85be825320fc094800710850f46211876b0ece16cc2d486330c5e0f44218483f8ed61da43b3883f000e1bfc4f889f50bb224d241fc767107e213c2ec894d0e0224ca427c7690ece28e438089ea903f0efc1d681790449028e211876b0ece16cc2d4843112f6028a3f3c01f04511f6e30186bc8f97108c35b87b9166918f631e86a88f7300f40f8876b0ece06c40da81c5000e2c0c31940498092197a211c601007a07c43b587670f7200f40f8876b0ece1f6c31984230d6e29843e58ac48fb7011c1df83b5003a07ba3e5c1cd148d1ee62e6862f038a291a3dbc91d160d1e9601e876b0ece1d94319862d036e16ec38f47a18f361c7a3c1c49508fd1d6e20683f88c7f1dac3b383fd07f618fc02b46bd8b9a16fa02bc1b1038a015a352c4890f7d18f624983ca8bb709f412c45af86263762174c70114b103de05c8072807b00f42e0876b0ed217c43c180f707de1da43b585c10be6011c0d180a281ef005c6ee8adf0d7a00f2077c1fb036100f63c1803d166903a60e68820807b03a401e8b4280af101c31940498c6e207a01ec5af007a10e431f8a7b0d6e1e0c02385a90b420ed41d6801f155601245a885370676145c18b897680931adc2e5878a807b16bc2e580470ed61d9c1df83b50f7200f42ff862d0c5e10b40f786b703f624ec56f403d8f7216cc07485a10f0611142ed80470ed21d9401e8afb160e015c024885080af2c1c35287650012002c024884f00ae1dac3b282e90f42) (ReplayFast.packedGroup 6 0x145424f87df15362702466c145028e21ec1bd8569029620a42d883b90292100448185410e5a203440a881b0c6e1d1435a86f90baa1ef457d88ba90ef29c43428ad70b620ee40a58145028e052406e80df104a27ac03b87050ace0dbc43b888b068e1cbc4068815103618dc3a286b50df217543de8afb110d21de0a28149028e215c34d869d015a220c43b809715390a160a2814715ae29c44f58077110a0db442f868502760c1454b83150d361a7446688a905c6025c7088abd0509233e0a28147119e036448a4b0795f22bf2580c2e70102040c2244afd8b620ee437c814b02922bee2f58ab095f316d41de866f0de620fc33649eb8b460eac3ab8755136717f40db48ed95ae23b44f541df95ae05140a381de933b16c41dc83b30b56024404a8093055612f44ce422b877a0eac0e180210455245e0ed81c291db05140a3891691572b5c0a28147136623b406d88aa95ef293c24042e98dca0ba257ac27d15e307340ab4aef8bfe1c8c3928aed8bfe189c4a04aeb8e4604ac33b88e095d317042ff866516ee2b94387862c95cf19e426a849095cb17f4332865495c719ec5bb4adf8bfa2dda56bc145028e03e45534ad5847e197a143c23f08c60a1a569c6010b7d26be27689ae95a31d043624acf862606ca566c21502ed2b2e28883fa923710e41fc40a381461c0c380891a8147028c47e4ab795361dd455b4ac98b4616d42224ac78b321dd403f43bf8ae60efa562c1230ef1234e4698463047e14bc1d18101123e2702469c23f11a52aee11f84ed05d60d4c55d88d3824e04941d1812d123e234a55dc3530a9a118c11f84ed05d614bc2cc81230eea041c07e803e86e7051447e814706f60dcc03b86cd13652ad648f812d09d62aea4dec5b1028a0b9c17188df11d61a8c3c848238b620ee40a2882310321d1435a86f70d0a1a6c56246cb8b62168c1dc83ab0d961be44de86f6947b05140a3836906de23bc3a1c6cd00ed1cc6173823b074628f40968ab48b2705140a380d90d9a01dc0a5883708c60d142d883b9027613a437c89e31542246409585d50d0a2dec3988815102e18dc3f787430b251b362d885a307720eac36686f9137a278a562c73112312aee2308ab793822ad607e8080947b08ec51e445f8cf609bc36b845e95671a8c4664ab18bd20052557c145028e037c06e870311152ab60a58145106608fc47f4aab828a051c48080db117910060a2814708012a8e0a581451066118c22b88ff0c9223da42cc145028e052442c80db10b9234e08380fd138123460a5813b028e052445c88d311a220bc42d88cf060a0c3c3af82eb047e118c22487ff0cbd245e46880d9122d2a8606c854d1231217e0a281470292217c06c885a953f01fc1cd877695330b743cfc79f025d2a5e0a281470e0a1c040ef4903828a051c37f84018802240a54ac5a30b6a0084014844a813302641e64a938aaa046a545ca8b187a125c67a4a8b892a126461a4143863609b209fc31904d900de09f8143006d084e10981769513080432249bd8eaa26f43ac4a8785f21a8c37d4a8186ca29ee12081ee94e719dc2ff872494e317fc33887370e45207e0f585cd13ea10b4318881f0c6929be2e984ad07b529b624980b090c30df40b38861130529a62518dfa94cb125c2414a618ce217246f44a598e92194a529c2150cad29460a58149001d293e26280bc948f09ec12e4a3f8de61aaa51ec9c1149228c251dc39107261f3251cc67504d528960a5814902fa005250fc0950795286617a82ed02f128562dd85bd06ba0d8431a49f583d6059a4f8c2951c311ab6006801308ea1ab24f0c26b06aa09ba4e5c013001a13c423a83c28b2708fc23185928ef30bac27680cb0ef201fa4d5c4f109b126a6204840b0f81269e34089a904de0e0409c84d3134d26a63408387017204e44d3c57b0921268e28a8482934305ec0bc826b04de0dfc12182f505260cfa4cbc1e903c60cfa4c9c1e103ce0cfa4c8c3890afe1b5c3ac450b86c2142a4c7c2d302f5063e0c685c7031e05944aa8179070a0bb4003498d85e2011e0068545008d261e5fe89819ada10e46b3438f871e161c09c42f185e205e24bfc1db0b9a18c24bdc58312eb0e243aa486b8aea21aa4b4c40d0791259e0ed85cd0c69257e2c08a26929b144424149498ab6047a49ec19f02c924d62c08138925711cc3364925831a241210fc21f02f524160b1835d02c9238e36d86e109e61bea470c5831475232e39f872491830bec05d48bf8a5626fa437c6090cb521ae278846c90d310e41fe46ed8c0616fa364c2f3146e1bec36486ec90cb1544218486185de0d5a42ac609042a21843e4838710a921862c285870cb52156012813886af09241ab833e90a3145c386484f8296052442741af828a05240d7484f831a003225dc4b90f3a12ea426c14b02920032421c6810919207e1b086210a161fea3f3c62f0c620d842aec55d0e7911a6234864d048e19b23e5c46f0cd91f2610a817a8f8f172c25683db07b2123424783ed0aea11b23dcc7490db11ede33f826a8f570bcc4f186fb0d9216da3d2c6cf13c51e8627986f88f37135433c848c8f230bf43e3410b8a9a122458e8e070e66042c18b81d28f1715fc1c486d70ea91e1e33a829304d11dbe2f385be8ed7044c054476990c22702078c58101e11d9e295867d091d1d9621683d68d6f)) (q (ReplayFast.packedGroup 6 0x13ac489891111da241c36589bd00ee112441186fd152e1a6c39e40ff828a2b5c04a80d910be051c07f82dd05d60b8c47788ed11d61b3403b810103be2a8454b845b102e203440d81030ada244c3678afd0b26233a081c14b028a2b5c04a80d9106e04ec3f784630e8a233c35a8afc820316c41d985ab09d21a74539873c81ff052c0a28ad7012a036441b834510be04ec3bb84491c220e8c3ea863710322c7448f8ab501fe1cc408181050a5e04044e0410595ae025406c814511be241c0a58837068a16d41de8589020a197c46785ed0cda041c0ef87330146192432586eb121d041e0a5814515ae025406c883710be051c31186210666242c017814f143e105a082c053028a2b5c04a80d90b4616d431c843b089a243a081c13b012a0d1470880ff089220643bb86370736052c0a28ad701b220dc2d181470756041403e8589005e00c419983510c5618940ef88cf0e662b5437e80a30c721d5a07fc14b028a2b5c04a80d9106e0d140a3845d08c60d4446786210c4a077c199802f0215025656b83b90296051409d81470b6a0ef41d5814911fa218c42380ff024e025408388ed0ec213b408185c914e2245403b837b0ae6234c4f481d50baa19b431c85fd072e277c2348977036e16fc11880590cea1ddc54c87b3115608140b482da872f04ec56b814511fa052c423814910c6041c476876109da025407f814702061724538891500ee0dec46989e90ae6049c22b805b020a08dc4b1862303be15343f788170e6904163bb852f0736041403e41038292218c08388ed09da1d8404a80ff0296211c0a288fd15ae04ec08189e9047e118c56288d28207051447e8ad70b46051c2da83bd0756040c1bd837700ee25dc325866d06e71d5c3ac810d8cee16da081c14910c6041c47684ed0ec2025409380ff0296211c09d81470b6a0ef40ea85d50cda040c224810d1032258c0178a6700a218840ef834b8a9a1cd2081c14910c6041c47684ed0ec2049c07f814b108e051447e8ad70276051c11b823112c625dc08186250c96077c4ed80770a9a1cd422e85730d4907563b087a30de227b44058623089208dc4b14107812a049c07f814b108e052456b85b1077204ec1b9810714961bec2ea81d113d21f94558410795ae0dcc04a812701fe052c423814910c6051447e813b028e1724538891500ee1d7408389e9047e234c224858f09ce20644f387350d3627b2083c5c9160d025609380ff0296211c0a48863028a23f456b813b028e0e7c16e82eb05c622ac476899f0d9a01dc2b981070d3a1a8c0ef89e70a9a139c04a87350ee6205c01780310fde258c1a884630c4a27a2083c14910c60bac47682dd11560b9c499839d0b620ee41d985ab0fca1eac4f4873d020e077a093c14910c616c41d985ab0d0a049c4f6873d03aa0b7417588ab0f5623b20eac3b30b561a1409389ed0e7a17fc0a488630b620754048809513ce130c25e85cb125d07560a588470696258c11b80ff0292218c56b813b03aa16542c784ed029e23b43b68373074507560a588470696258c01782370292218c0ea85910f2507560a588470292218c1a589630ed2053a093c14b108e0d2c4b1802f046e0524431854d072e23b427682eb024e024451d87e8824f0e5c476868713ce1a244cf814910c60bac093814b108e0d2c4b1802f046e1a1407f8ad70b620ee41d985ab0562130c0a683cf03aa276455a87ac872f1a140a588470696258c11b810713d21d7c07f814910c62b5c2d883b902761bec1b987e50bd224cc4ec82e7156a0e8a093c6850296211c1a58963046e041c4f485b10772276c09388ed0df61f942f48a251265049e0a5884708ba0d2c4b1802f046e1a1407f814910c6051447e8ad70b620ee41d985ab0d121a1c27682eb133e279c09380910562130c0a683c51bfd049e2a6875f0fd2049c3f5434b8d0a03fc0a588470292218c2d883b90766040c0ef854d021a0e7411d823f126627a43f2862511da276c34484ed0062267c0ac82b101221f32086c10303be15340a58847028a23f42d185b5020e27a431289db08ba00c4086839b0faa01f420a805300b2016c1fa897713be1934225410d8296211c08181df020e27a431289db0062184c30f80ff0292218c2d883b9076616ac3cb82df045e024404a899f0556279c47884bc820f15343af80ff0296211c0a48863028a23f456b85b1077204ec0a38abb08c623b437d83730baa1ef43fe87ff0c6e04b42248b0105ba24cc45587910d9a276403b84eb0ae61f0a081c0ff0296211c0a48863076616ac31186170c561cf431489e913b600c42a581030f2e043404881070126267a083c3b907662d7c15541038296211c231823f0b4616d41cd87d50c6e041c20a865f00a610e41fa86390896277a07fcad7072e0e641a78103069603fc1a98963133e27b431189e90296211c231814910c616c40408793025a139c27687fd13ce23b433185d5150d2af639a845d0d49074611f846303a12a760a3814b105e22e456b8237047e225c31188ce922b168c1d587570eaa19bc41f48cd8c42240a3efc45d00621f163df87c5082902b60a2814715ae29c443b809701b6150c42c868502921a6c34e80ad11f223a4273809505c61f7a04bcad710ee21645388685028a051c0a489eb00ee233434d869d015a22dc451853d09ce0b8c04b87df953a) (ReplayFast.packedGroup 6 0x206c0a385c914e2245403b89030ace21340a588330b620ee405183930e8a1ad437c85d50bd6025c33188fe81471a1403e8ad70092037406d8145120202b420083530a861cd440c8817028e1724538891500ee1d74426813b0892028c1ba88aa81471d742e48145029221740a588330b620ee409d83bd07562ad422488f306f217bc47286f902e619bc41f82250c061b2204bc46308c223fc2f488f280fb012456b85b10772052c0a380a3012e1bec03e810110b220a4063810508c6118445d85e9116104160a581471052223c11d810500fd031e0a581471052223c11d82e7028a21ec1dc85b10df6175409d83b300a6016c09188b5021622ec3b187bd03a21ff43ff891f0612031c0c38091029a0a0415888a28217168c2da8665089904160a581471052223c11d83b90b621bec2ea8149025a1ff43318ab1117504061dc85b10092025c37d85d515ae052c0a281470292037c43881011562221a080c1450292051c56b804901be215c0a5882504760b9c23187bd0ffa1ffc096830900fe00040c2407d95ae012405183b90b62025c37d85d500fa1e44080814b028a051c414887b117608fc23187bd0ffa04b402a807e82030ee42d88049012e1bec2ea8ad7029605140a3814901be209442b888710fa118c3de84eb0ffa1f3c1f140a3828a051c55580df111101f602485b10772051c03e88bd012e1f9203ec04915ae16c41dc8145028e037c44488770fc9012656b85b10772052c0a3807d117220bc0248237047608fc44b8891119e187c05188ed0fca17ac57c86f8814701f40248147073a052442d84ed019601f40248a9d03be051c0a5882f046e225c56b88b9047e233c31288c50a9211741cc83a1028a221409d8789149212243e087330ae2028c46440ff824a128406540d989da0bac5424057877a0eac3288a95045101260a3814b00fa20bc0a2888500aa01240a3807d11722b5c0a2888506da052442d813b076616ac02b86fd060a1cf42e4891500ee1d742b98285029d015e02480d9028e01f445c8145110a0db40a5882f0b620ee409d807f025a03fc08088ed0dee015c2748a71115229341a083a28203051c0a5807d105e03640a4877910b503fe0a3814b00fa20bc06c807f025a052442d80ff0ef223b207fc049028e01f445c8145110a0db409d805701fe0e8c1a18341112e22a430b862902021b1c2df40ff828e01f445c8ad7028a1d8c3ae8a4d119e01dc2ff870f0c3616fa02bc149028e01f442d82dd05c622b445486cd0201012606c814700fa22e456b8145110a0db40a5882f01fe1624082810b00ee012403f877d03aa206c02b41d581fe04140a3807d1172077c1a3875f028a22141b6814910b616c41dc813b0efe04b424483a30e5e0bac34286f711d901260a2814700fa22140a5882f0b4616d4029805b1192113403e8147028a22140a5882f00b6232402c88a115ae042c03b80ff020a036445c86390c9a0efc02488ce8217051c0a28ad703be03fc2a4835100fa22140a5882f0b460eac08588c903aa0164450865111c21d5c33b8aee83ab01f40a381df01fe05142c488b9068e1d7c442836d0292216c09d8a99115a1b340a7c8ed05d61e7a085c14700fa077c07f81450b1222e41a3875f01b222141b6814910b6052c417813b00b62a6445686cd11da0bac54f410583be05140a3807d110a052c41788b915ae168c1d586fd062e1c0439480a300ee23243ab875500b617f40db8a8315fe086403940ff828e01f445c81df068e1d7c06c8145110a0db40a4885b029620bc56b813b01fe1c0403b80a31192016c2b88a99135e22b436688ec81471bf42d183ab028a051c56b81df00fa22e438080770eaa1d5c31c85b10772028c32781b711a21bec3638b7681ff051c03e88b9068e1d7c06c8145110a0db40a4885b15ae16c41dc813b0e66203440b88191036112416e82eb05c622b447688a90d9a01dc2b987450fde1ad42738ab30ded03660a3807d11720514442836d0292216c0a5882f15ae16c409d85970b221174231845706a2233c46486250c2218840ef889901461ccc40c844905ce0b741758891115a23b42f586c881472b5c2d18145028e0eac37e8701012b01dc324875680fb2b5c0a2809510be0364051810501fe0e4c1878a3d11da13b403e81df1542116c083c8131492032a03ecad7012a217c06c80a3020a03fc51e88ed09da05140a3836f00ee0dac473836911de0c2c0a58837068a168c09d85b5020e233c231810b066618ac314890b0062152c0a787fd025a1f5c3f7807d082a10dc02983f5121e1944225414f8296051441b84630b460ef41d5866315aa176431c88df024f1d5c3ac8173075a0892085c463005e074c3d6812d0101041e0a2814b106e168c0a383ab0c42186c3258623121601443ab875900620eb452a41058296051456b809501b220dc0a387630ebe233c48c86210c46242c02880311489028e0a5814515ae025406c88370b46051c1d58237046208fc19988e7119e184c31180a30c961d5c3ac81038cee1c8a051c14b028a2b5c04a80d9106e08fc4678147046e0ccc312890b0062188c55081df0c3e184c1a2885f07720ecc09580a308b629ac40b801b03d61db458282df045e0c442df809111d62c7c33a82b081ff051456b809501b20d1442f813b028e0ecc2d580ff0b16163c27084e709da))) (q (q (ReplayFast.packedGroup 6 0x1f456b8049007e03740a28149028e037c42b82eb029620943b0813b00fe0ccc02b80818a8214fc445862b10fd015e56b8147028a012401f80df027601f43b080dd029620940a4885705d601fc199805500ee13b42d183ab00ae222c30b86230c52221c143863912821d5a03fc343046e112202bc07d15ae012401f80dd028a05240a380df10ae0bac276814b104a1d8409d83470e66112440b823f046e1fbc443833308ba189443f405580fa2b5c024803f01ba05140a4814701be215c17584ed029620943b0813b0e0a159c1b78055111615041a38733102e20643f7844908ba118c11b887f110e18941994055807e0dbc024807d15ae03740a28149028e037c42b82eb029620943b085b1027616d402a853f0a7a21fc44186210c56221c199834303a217542eb887d079e0fca02acad7009200fc06e80df0096159c03e81450292051c42b82eb09da1d8409d8599153605140a481470196215a025c14702960514412845d08c621fc3108886807f01240a2814715ae00fc2e48a7100aa036c48a80770ace052c41985430d0a01f442c84ed0ec204ec025840708ba00c43ef87ef0a2e144c40b8a6b16ca1cb402886730802185c2df404b80922b5c02a80db028a051c01f85c914e2245403b8567029620cc2a1807d10b20bac276876111ea015c312861106660d3c01787cd012623a402585bf0d3223e202bc145029620cc09d88ff155a02b202ac145028e2b5c01f85c914e2245403b804910f615a40a588290d0a01f442c82eb09da1d8409d805500fe22ec02b8399046e224c312862311662af42004057828e04ec42c814b1052051443d856900fe22ec1bd80c708ba015c46688b280ff08fc23180c680ab05140a3887b15ae00fc2e48a71122a01dc1bd8049029620a442c807d0ec204ec2a0853f0a7a040420088b3116e22ec31586a7047e224c451834901b100fe56b8049012a00fc06d81470a7e22cc29e88b7029620a404088bb00fa216402a814b028e20a4231823f05d613b42d885ab00fe1e040968a490ffa27043de80910bae130c1e788b0812b052c0a3804915ae00fc06d8829010222ec231823f0ad201f442c82eb09da1d8409d80c68103052c0a3804915ae00fc06d88290ad201f442c82eb09da1d842d1814502760eac0808095111e028c2cc87ef0eea2a6c40b8105112608dc04088b30c4203fc20088990dfa1bfc297807706ee1d5c325889a820b04040a3885905d613b41dc83b30c46100437488a302b20ac404889c08103052c0a38829046e00cc04040ff8202051c312862111321ccc20040a380922b5c01f80db028e0254447814b105201f442c82eb0ec2051422e845708c222cc45a88b10c4a17b444980a3046e01dc1bd810500ad025656b804901b604040a58147105215a403e885905d613b43b085a3028a04ec1d580ff08ba115c45988b50c42100408386fd0dfe0252083c0db028e052c414813b10b215a408080ff08ba22cc31084010c4a226408387328203051c2a0853f0802188445940ff8476031e07f8ac680af052c0a388290276164422e88b30c4a188444c840108922064399403f80fa2b5c024885905d613b42d8814b028a051c2d5883310f6150c02b8077007e041422e846311ea23fc3128621066604ac1a7802f14d6012c3e6842d0dce23e202bc14500ae23740a5883300fa012456b85a30756031c22e8463154623d447f87590eae18443108102818f21640a2814b106608ec0a3887b0a860bac276876102760ecc2d58ab710321ffc2cc850f0aca116c47b84010e7a1c3c04b88ff0b6e028a04bc5d90f79015e0a2814b10662b5c0a385b5077a015c556823704620ccc472862511ea117401f81010c9619b202bc049028a051c43d8543029620cc03e8ad710b20bac27687610276015c03b8567012e23cc0638105007e1174231845711ea23fc47b86250c4211a4199840111ca0d3c3998379143900fe56b8049028a051c03b81050ace21ec2a1807d10b213b43b0813b076616ac3f7881708b6100439e85ff0e4a19fc33e899d007d04161d985ab0dfa1cf448140c7828a052c419813b0baa17b4082409788c2025a02bc049028a051c43d8543029620cc03e8ad710b20bac27687610276015c06385d5020204163c288fe8203168c1d5866506e5031e0a2814710f6052c419813b0b6a0ef406388ff0cda2a8c04b40c7827602b62318097956e166202bc14515ae012442c807d0b460ee41de83ab0b1a15942b188f711f6025c05188ff015a1d643ab8ac90da21b5c2ff86bd0352008c02b817a815b05140a3887b029620cc17584ed0c722b5455b87fe814716d41de86490cd9025e0a2856311f616342d183ab0baa025c33188ff0cca1d643ab86d10b6d025e2ea81450aca23dc287814710f6150c42c82eb09da168c1d985ab07561fd43fb84891c16116c37784010d6a1cf457688e115d21d6203ec04915ae16c41dc814b028a04ec0a3814900fa036c2a180dd10662174480884d01461e4437d87e511e6175404b88ff155a13ac3b187bd0ffa2ad43f782dd0ace1d0c45540a3909a012456b807d01b6051406e89010a86051c2da83bd0d0a17245388915015a01dc200856712060d4c39a880d1036028c1ca8aad0e8e17ac31c866c81471a1403e8ad70092037406d8145120202b420083530a861cd440a8637101a) (ReplayFast.packedGroup 6 0x19942f8472d831a015a394c27107451c6624986b08e1f1b8c2fb4703892e253237fc6030c02350a1a4c17b0db61b742bf83488ddf197432f46eb8002305a354c66f0de61aa22eec25d0bba1c2a373c5150a263682368c5151b411b3e3a087068d9b101c31a46cb83d61e72363c6650be91ade0008bf48d4b126c4b0469d9bd618d234dc6710b6d1a660008bd48d0f180c0db46638626236c520445d84e21174357465f880e18c2328c7270c6913363f084cc8c9f1c0c34a43398a22379a117c3ab0b560ecc19c822e8c9b09fc115464b892a268a324c7e702cd18de2bf87568c570c5c41a462383b2250a1e7c84f079d188628a83d08c371bcc36c46178cfe2caa30ac60b16bd0f3e492893b031a25540bc816504820e141e740079432001a309c3830eb1183e15081668bd7000460042f98d621aa417c87a08bbb1c9c2ee45e986220c5467545e38c1624ba2eec2710d6117660008bd08baf00045ed459980022ff22cbc5c91b39165613f8cfe8b27000460945918002302a06cc76101b1163e16283688b1b0c442c5c25f02de06d2142c4290509162614185698936377a2a7c5c91a95153661584eb84f613aa2a4c40d07990db6103836c8a8717246b745418b9232ea1b6c21106d914fe170860e8a770c446e44539856627f229ac3151a9d0bce17986fa89d713ac12d450f9246249a286c497079513b624a816089d725bc231433389360cca274c7490e4913860bf8a428987073449044c18b9630d2063c24f018d12fe00685450025128624b84a080eb01d401c44a1892a3152244c21500f9118e13d815480eb01d4008445d8dc6178a22dcd4119620c446b24457859e256a225c31103650276062809c889305fc066443b801e0f741e4442f85b205e220bc4970799105614184990139100613f809c875b126c1e643a1892a125c6364285885e0f0a04bc285012e0e821cbc2a906be02aa16ec2f90df5025e00d8019012e0b7400d8019075a0e5a1e7ca19067d0efe27784c285bb0b741d6c5bb059a01fc13743a382fa055204bc5bb012e0ab21d0c28504e217045f58bef073f24fc607439d85a238ba1cdc37d06f50e660f8893102a90a1614285bb13aa006400d82dd072f2fa45f38bd3072b0c441c9c8db04bd0b765fe8bdb17e20cb416e8c128723006409c438d858a23040bc437b86fe05ea1bbc08700a10db61b6833e86eb166c2ce84c286e7169c2d684c286db0b1c1b4c19502f10d3e246834f09210d460a4814701510d3e2a784c286930e343ab434783da079419f434584fa0c3a199c15507961774349432d86220972187c15502fa286c12d430b92da0552184c2cf04d50c1617e86fa85d70c5c6e442e78602037a171c6e30d250a1614284931826126c4fd8bd0850b2fac1428bef182630542e08c0f02fe1b941e684070d1e054c2f08727038a197431942df84fa280a16ec27d17f90a1e267848c850b2fac2e08bef1826303c0bf815504fa01dc5fe42818a02061211fc32d04d908f626085a5097d08ee13e8154846f0c4c6eb42318622375a117c535007d08ae18a825c828305fc6074047831a011a04ac095038503660a080d884331d8411e40db8b9a036a0efc18d131907562e8886083a719cc4e141d18c0a37b20c4c2070311063e3018916830f173c25b83d8830b1a04248414f8c12294a09dc60514b104b61f58a68824f17f435b41258cee2d62091c6770f71042e10a886e80af173402b404b8706012a083c5cd13e90416427818e820713cc3d241018b961d9207fc68104dd03c62e983d681bf1a0413640db83b6059a063c46b011d02b633285f2812f0b3404b80a3943209aa04bc2cd04d609bc1aa82b0812b008403f40938a76166c29c4081841a05ea03fc0cf138e03c405d407d85b205ea03bc67b05a209aa02bc1eb02c50156121838502e6088a025c719009315e43ab403f8b4605140a383ab15ae012401f80dd01be015403b8081009616242c685651102015c44583470e66205431b807d0eae1d642ff810280fb051c0a58145104a18e43248ad5110d015e0a2814715ae015403b8049007e037c06e8081009614342c6858900fa052442b82eb029620943b0813b00ae17fc3878aed0b7e21fc314833300a200cc531841500521f6452a830b00fd015e1d985ab00ad02061d985ab0dfa2abc02bc9eb0e79012e0a2814715ae015403b807d009200fc06e814901be215c276814b104a1d842d1813b0756015c1c8836b10ea0254025888b0e66205c3f7845d08c6115c43f8887110218443258aeb0ead012e03e876115ae012401f80dd01be05140a4814710ae13b402b839100aa01dc1b4887906d621d404a80930f5e0c2c1ca814b104a168c09d83bd0756012c3e18637010221fc05183330c4618a44438287012e18e40938870814700cc0e94081809605140a386210c2a18ac0408886812b05140a383b30b56150429f853d111621fc441861515da1a5c39e4081828e052c0a28825077a0eac04b865f10e218e40b9822b0449015e0a2814715ae015403b807d009200fc06e814901be215c276814b104a1d842d183ab00ae1ffc0408333068608dc04985910a8214fc445887f0c42221c32f863915da1d5a049c819028a04ec0a385990e66012c4454081828e052c0a28825027602042cc845d08c621fc3128886810305140a3808080af)) (q (ReplayFast.packedGroup 6 0xeae01f846c86a300fc24e433f807e0f0a19ac03f067d099616c81790dba179417e869f09f21bea117c2d10f2d089637885c701e218942fa41ef83c6094437841af8bfe37b20a7c41f0c0218b20a5c5c90cea1bb20a4c5c90e61051e0e6844a828b0c0413887d481ef172437640738b9220fa031c1db1025016e33f832f04dd00fe0f781af007e2b6c010800114f1016621c88c6807f053c02d803f00b2218452b405980b2005c36a405994ba00fe1d9805b007e0eac0398059003e0cd40d78145029202ec132826100c621ac05e81470b62168c1dc814b0b560ef4528800d06a206a41f7876f0bde179c26c871310ce1f3202cc059028e0ee40a583bd0292294400683ef035206bc0f7405980e6016453e822514e90166039822f077a0eac0d782230b5616d4016843101ee168c2238058845f01cc0a78b1116120896206843a828f01cc07b805b007e05140a480bb03de09843f7407380b600fc1d583b3004e0cec0398145029202ec13281af0772052c1de8147001a217c0d441478c162dda039c61f00b701cc011882680632254018883c80b3052c0a2814700b61cac02c8959005e227202cc05900ba2422039c1ef035e168c0a285ab029201cc299801f017a13142808225090a2b82112c5010002121453f4073966205140f781af0292209c05e84870d0214042d885a3029616d42d583bd075601cc112801f0a6e1814528800d0ede0fcc117894a80e70514280814b00e620c621983fc90570acc18080fe904f07bc36aca79035e21d2222c5cb0c690cde0e6806e83df2c340a7c145029207bc05d82b3029e2bcc22283370a5a37845534337829e2bcc12a8337109e2b0401f88610602202452e461f8daa00fa222c14f15e605240a280bb056629045a7414f866e07bc2d185ab0042209c01f814f005221120a7c03f0a02168c2da80291662111c0a7844507f9053e3068215029e0ed430f81c2904f05240a280bb05660c0412f48258c1a06f410a89e48dab0ecc1d5802700520cd21ddc41f08250cde0f78255077205141d5814912ba02ec26a82da845f16c41dc85b5077a0fcc2e9884c83df08bc12a85b10b4605140a481ef017a13642ff81b6845f2ce40a38149045e02ac249814502922bda117ca8f16722d140a28149077602f20f7c1ef004a07bc013833683df168c1174063828a0524437405b829605140f7805b0daa00d4418806310711b560a58145028e209c031882480b705140a3803300b600c443941ef83de00c443841ef8296051c41d80351055056621c82010f4d03de0f7884f01ee07bc1dc81450756052405d80bd05b6135436a885f066d03de07b81ef0292052c00681590b62168c0a28149017a01dc26c486f85a202ea222cb3110de2d0207bc145029202ec0f786810a6225740a583bd075608942d185b5088a03dc53c887580022b6a438c145028e227c02c888090d7168c1d985ab075621aa298c5fd0d790cde2d183b30b560eac19b8531007d21ae19d8537007d218e33f885f8bfe1af20f7c3b3077a07bc43185cb10bd218e1de83b303de21ac42fc01910c617fc42f85be90df10e453c485f90c6168c2d5885f0cfa14cc430486b8b8216c42da83f314a1218e2d185ab0a6e218a426c1a91099218e01f83b3075638f2430c3b3075600fc00c833490bf168c1d985ab075619fc34085311c7a00fa21dc14b029210ea42ec4b1096a0f0a3a2c5c70e89216e1c1833a90b319d44fb44bd8aae12f20c5c18b02f1215e121817b07160cfa060c4fb0181211e27e89e28f430b3c12146f98df21e8441bc4f90919090e0bc824302f520ce2ff89e48f5f064410581768cc31d64330857f030913d627a84fb091913ce33d86db0f5e0b7627982dc861319ec184482f941a0fca414c317062631e2411c4ef0ab20f0a153c38506fe0e9c1d282b1054e19d41374387870e02fa40cc3610e79205e18e87f28da3205465986d11b2d20563e98dab0a2e32d23e9c5130a2232fa28dc7bf0fa6146a409c5cd02c5202e07381388fff1f5c08b47fd88e210c2378c5d302c517ee2fd86f088ef03ac517425388ee094a0ebc1d70fef066c0b147f58262293a3c0c675052e1e02125c363067e0924125800c8fdf17340b347eb819e1f5a3f4c0cf015102e613081850f9a029c05c80f8823f006408f47e58cea26823efc4991bbd0b0e161828b04d5087610e898e8fb3124c05746ad819e1ab23ebc0a9015e156c08e47d58cea09b2046c08d034a0fc400a4209842e08223e7c7cf191232042888c7e8f9f341c28b85151a091f36340848e8f83180c4b347bd8b9a18ba3dcc2d10dc11ece26a82d101851ebe33d82cf0dc11eb63d58d191a36126462147ab8f56280462347ab8936125c69547a585821e8e17b80ba85c30d04170479f8d0209aa3cbc67b04dd1e4e2b0811c8f23158439e47898ab6046a170c2e1089d1e16166817484a7094c047478183aa09b23bfc673091d1cbe2e0872e8efb170433283658c6218b41b285590e791de63bc83d88e0f1444383477987b621ac24747778566271a3bac1a313e11dce1528982878315c41e041df876e077a39ac5c30e691aa62e186a88edb19e418440ad8b8202b2104c209067d1da639b871c8ecb10345e14763881a2e923afc1db0f391d5630587948e8b068c0b247438002306239ac66f147d1cc639b8df88e5f) (ReplayFast.packedGroup 6 0x6540bb45ab8dca1b02051c2430b76028c2d548cf8e7618ba350c749024a074435086da919b19fc137872304da0d8417683348517205c19a828b05821eda21fc43f067d0bc617d82f09197232c6c185171ae9232e28985151af923261428632918b173467948c18a260f42379c58f06691b7620389528d630c04465451d8a3a0cfa024c6f30aa21b741c480488d571aac35884f9146d228e38a826e8e8f159c3a3486b970607345f64139874a0ec409c859f011d215616c80c2902712b46fd46a18d420b7235cc5d30d711ee643088a289e70b3c279477d8bfa1df2378c6f11289186e33d87b88bdb19fc40940eb896e03aa2e1c5d30bd9065e2e181968aa319bc30d414f8b96053a27ec55109f91bd601088548bdb040421681eb00ae041c2f68df10de1065e0cb86f50be51bc637885d3141a03c428586330c6a17f42f6437b86f616ec43548a1914203c232dc38b070a02ea2bfc57d0afe196a329c57d0afe194a45ec1cd01dd001600280ba91772fbc0fd8bf0819316546b780c919dd22de1f483d6916b13741f145958b2a09ec13e8c6c8b2b165461b477b876626fa266c4cd0ef5184e2bf861291671c8c2bc871e84c309844f2837d05b510c62d285ad08611db6126866c8d9317fc46b46698cd20cd227dc4ad0d021682052c3ef136a1d140d180a500290b561f680b509f6003a025c2d1045e135402582d48d4f1db416786c885ab1a0437042c785aa0b1c19a428d851a0a4c19a445f8a5a288c3fc83311c5e1a9c507812b0712181422f866091630a64456c4af015d22ae305852b080913de20f85cb077613dc1ed48a98cf21242451c101085a041c0f5805707d20fb4417800900a20d7c05387889143180c03185ed12fd08960d183ef04490af639b82bc913b1c14323489b819e003a44cc679107d179e2e785e6912f00ec1e680fb14d915b6190871e86f31d741bc856d0a5d22566738ce9092a3382449cc3b18ea09f462f48918a221c3241bc681059a20da447c28312c1221e19f859d0b3e0ecc33e88869117106419f412394560a541a587b68207048c4d9883f020604923b4c6710bfe1da2444c6c90f3d221e2698490910b12ac3bf483784d61b2638a80fe820717042dd85b9020620dc36446378dba1b6c1c186368e2b0d541cd82430e29220e2e28362902f0a4440b4881821e02a243fc4a7067d21f62e98295069609aa38aca190669121e3398715090d21ee1678e2e90f319f41b1476f8b9e12ac1ec471387b216ec24644d18a4e1342161c9c7019e0b0c3b7871313560f621bdcb63059a0a541bd4877898a271a43ac0f108e228d2439c299147121c614a81068ea31d4416a88e2800f16ec0bc816502ee001c0b1486f8436263a435c29513a9219e2ba85368fc30a7c19a411b80a218d400c811a8f4306740b145778cfa2caa0c5c2bf031501060cc804086ff15ec51343098242131406142c38cf60b0c18482cf0f4209bc1bf817a89971dec3f084ca89fb15dc232833e86af13f437b434b86fa059c0b282ef06ad04be2e983ce814304bc050834a8fdf09fc501404182ee0fbc22a801108e2019c02087ee90c310b422a435b874a0ec41114287894a0a1a075c6750b9e1ac43ea80b106b603ac3c9485d839a06c242cc4390eb50986130826313c91ae635c855f02ce01141af811c88eb00745c843f3931e0b4c1c580ba877b033c1de40ab819e02bc0558a1910b10ef6009800d08ea0fca154c0cf091e123405780ab09a60d7c2aa82a905ea0ef21cbc397015d21661af82a890af14041fd484f87620edc15440e7819e02ac057811101ce0aa417680ba909b33e413e8da684cb16ec26a82650f35211626a8d9e907b28cc055476f819e16ec3b789d4907703d44d387b28f031014013878080f70d541be807a90731d243028654904f147c33e89c490471d741a0870513f1204e1938725071209ba3ffc3a5076208a23f7c245011d1f963168a810c611f1e278833e807f00fc42c42fd85fa0cd21a9c673095e12321a5c353069517b612885ed12550fae1f58dfa8f2f364c1898d388f0315ec09c44ff84da0b6a17fc4ff05fe1bda268c67909a212421bfc35506fe0cd22d1c2cd0b450dee0b3816504ce0dec1ab47798cf620fa346c25d09061a343854007870a001a3b7ca19059a0a4423680ba8e63128c19f46c78b821b1a1f2c70d036a1cfc0f883e48e57119c19f4487890e1ac226cc58109b11c4e2c080ba8dd3000460a46d58a660f621c3c38702711a260008bfa8bf730c413d8ca485cb0b9437486890bf51a7e2af86348c4b0ec41db82aa86c712b42d040b98a5a38bc05c87f88087033c054804306c61ffa30fc131017903d63d984d5045e03d40c245ef8af616040c2438f804a00841c74561819e02f20cac191032a0cd208dc56106ce046a274c6770c0a13a22f3c673095616822f2cb99002e2f922dac67d0b6d0ea61d782f50fad01a62c2806908d604e41d4808f003a111a298c6830a6116c60008bf08b43168424645ab84de09ac1cd8355066900fe01f87808b4700fc3f245a1807e1de2003c03f000d082601f82088a6700fc42e449d807e208a236c03f10ad092e01f824a850b00fc142436d807e0db21a3c03f068d10ee01f8992878700fc4cb43bd807e272a0eac03f03a90ee601f87c686af00fc1ab43b3807e1682195c03f0655))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32d4340897d0b8a0fbc22a812d0c2217d42f888d30ded23be3348cb491af172c37648b58b9620fa433c4ab03a6221447788668d37086463e869b0d9222c433f892e8d37086463e891908f617142ff869b13160fbc64e8cbb047605f412441a78d8e069c3974669895626d2032c27100c908666558cbd04323232264c01b1285086663e8669043232cc2648cbf0a2232dc49f8a6504e230ac46b84828fd3033c47280ae899332cc65f851114ca30ac2648c9d090622a450144c98a2238ac264801b1721132628885d50fd22aa45528cbb07f61e0c31d84090816132426389cd11691fa63f4851114ca30aa3f4c873097a0a641be833b06b21fa24a5c12712f62b924a4c1fb0079250e0678a351135086610c8cbc926707ec0da889d07f9086610c8c8c922f006c46648f98b821bb210cc9450431176e4938c2c861b10341d642198cd232cc10c8c8d061a32d41598c95197e176c5208c9c861b31f464a830d198205fc0008a430c872f7400b8b92861b32541868c9d0576290465f430d8f3e1a040008271080624fc48b4219996619a41868c8d043232d20e5c74103f603bc3608643036a072c0b84219856631f464a85db043224cc56f851d03e232fc34cc03d1939176e3408001080624c2186cc8d19661a6465a8c7d061a32544a188f91976176c64e49338a6a24ca4a1c2bb19390c3607f868106022b7c1864933836a07ec65185db199d1a666598699196a08663398adf0806086429a81b503f632e234cccb50cea2b7c07f83010cea0c362018219000206d40fd8b97002e2f8210cc9430d31072e0e5830d0431247e280891e8cd332343348933128b00842eb4403881a100c1fd493398fa323464a8001196e1384498cbdb002e2e42173c27105cd19a64998919195632f463e8cb30d92323449885c10bfe32ec24a83cd080e103416582c117220d1c31a86310e7619a24a1c017171d24d624985010f9924ce65e8c8d126631f449a8cb7193a05fc11d89418d9232ea49acc7d0f6e09c449f8cb6926731f417f869b126332ec16f8c9c85ff19fc2db401385fe004a497ccb7125b32ec4a88c9c923f13140c249198b6a32d248bcbdf002e2e5248ac2150a3b2b9428e81269153124c485484784e2207e00d80cf008602a40578a2f038502ee05d895f017d170e2e185fd103d0e4606789c7002e0fcc05d84d70721200633d82cf0ad511761e5849308ba0552056c6c7108e02b2370c2a5030e002c37047b384e21f5a38bc74f15c901162e780cf096e0f6c40280af06be0112124c8010026034e06982488dc312dc0574087810e0694006424f9136200412782ef0351099633c879b05b2099445486e10e2e16fa171c2e30e2f15e438b8a2c8bdf0b344ad4125852a0d2a025c1851086012c16887b3024a17ba489c2a911ea1c4c2b085bb1c2615ec3c8491183ba070a487c57b0ac1242e13889fa855312b415448b7895e27ea17cc67305f2123c36488b69213124c4b5408d899e221c14580cf01191e9e1ba8a2c87330e643d348b78aa614da1a5c79f0696037a445c29b12791e461f6888a8e2b22dc43f47118e2a09aa08ec3590e221e42022c55f008a0472483c087032200323e3c5750f8d240e189892c920300045fc48ff8a22145c64f48fd870e02f228ec5830a3923ee24a86928bdf17bc516479387ee358a36cc1db0de10bce36c82f30dc11116300844486cf0d9c3c9443f8c0e101421e843e88e711cc1dd48f38b960d9630083649177008c014820311751cc62538421067e15f42484713895a1c4a2abc5570e6114d64798d2f0a6a3252479c8f911e60c5c6b948f9993a0c4c65f48f79b560c5c65a48f5895a122a479c3150622353a43fc4ef10fd23c600f8caa91df173c33982f90aa62212445c3e9067d1cae44584a711561cac1eb488b883a222a2bec5750afa1012476c42507d2104a475c67300e523a6005883c91cf0f7450848e589262532471c231173d238628888df8906124c1ed8407159523260ed8944918719f4458c5cb16e5215e2ff892e9097033c458482d89aa215c45446d38cba37c22d6c67906c5019613380cf1c7601fc032800e8a3b1b4c4ba44218a46147220dc42108360cfa22dc45b0b5a0c5c1898c9a8b5b37f4649421382fa084a25ec2990fa90b8e17186d885fb16b42cf88c8818313bc060424987b212f41eb403584920bf2019c035105a00cc4614035805e00d442548dd91ba02ea18cc31906ba070a46ec935017d1b6e103831906690b7616e86da919b16ec2dc86bd05ea2e721a6c49b111d0bd61a682f511462eba2a2c0a712910d365d288cd0a8a0bd41a648db803e2e421a6cbaf02fe05c4330856f03e217245df8077178200845d481fb177a16e42d5873f069a17822a2c545119b17045dd4545974a0bd40bf82b30b762ebc2b7826a85eb0bd42e48bbe85eb0bd444682b30b822eec17a854502fe05f40bc8ba48a8b08ec17ac5bb0b721af45ce4245819e226c009824f00ca06a41d382f5101602a2033c013001a019c12285448cc300045bf412b8cfe09bc391812b0c0a264218ec3a507620c74466812b0c0a1982075c29901d50ef614383bc88ef16ec14a80af04da11dc05448d7892627ea451c2cd01451a862dd807705a21a822b5c8a304d5013602689f2899715ac26e84ca91a70bbc17a879e8bbf17f42e085de91a3) (ReplayFast.packedGroup 6 0xb740b9817719aa074c3088177194e321c0098cc50af20b740b9863710cd05de65982dd02e605dc0e98cbe82ef153416e8611002605cc31e81770d32186c33482590b5919a63348ca48d3305dc34c833d198e09646614699867a327a334c61b193a096613e8313007a24dc12c417798f232246428c811052010464181b503e205dc0bd817d056628444a387b507ba308c26287128c7b31dc64b8c9109d60cf4612454d8c22004c0b98c7d008a153464e4637802601040b9461b986613ac6544611802631f41cc8c948bf70b342b545f7859a087a1acc17d0c790b76009835905b917c61a285ad8bf60c3a2bcc34519a10d661728012867b12b4055417382e632aa197c33d0369042e219810a82e7004c0b98359065e31f465985ad0fa615e22d6ccb30fa6200464e85351c562e446eb8cbb136632e4434801717b50cbe0098c7d06b220041974541863e23421acc173196631f465585410fa60d642bcc01b1c562e421acccbf0fa632f464a83590a6a20d44868cb90aa310cc1f24359997e1f4c4a68de70926125c65d8c2b097a0a64439837d06760d64058454180260b94197cc9d061e09f44a04319842a21b215fc4391219081e10a881e80b71834197805b1bee19fc3f982bf040e05dc18c81948a3b071448e4173996a05cc26fc265002512ae167805a84cb1354132417382e632d21ccc2cd02f605e417cc1f102fa0d52172c67f059a1c44272417382e632f2109c201025221a421c889c82e7004c0b9839918fa121417c8cb3193a12ac33982e504260f6465d44ab993a1bb41a2854085f3004c64e82f90ce632ec13e815502fa05e4159853504b10be617c834519750be617c84af185614d452342f98b92123426982f88953147c2544485906e004a1ecc27d078f0e8c5664207840e209439d83348733004c41b82dd8d9231f465d8345193905ce65a8cab123231f40098cbd02e632cc47c86730d020f1c16e8213993a32e465d827d073210e40aa821317b50f1e65482e5868a334a0b9ccb3197e32541e382e50e420acc1ec88eb02e62b7a1ecca4119450b962ea87410d3207c40bd8177056605f456886c102aa054c26f81ad106a1c2428382e4878f17043408adf11120acc65c85d50e822b442628843030a1b0424985010dc6137c1e683cb0d9e102c1ee82e5074617da1c7c0ad02f10d560da830102aa09c41334173815a05cc28e42e3839a06cc173815685bb24543e441d38a222b2c20384231419052e241849305c5004e64684ab03a632cc0a580130d3631f449682dc847708ec66942e39606283216ecc8319963334650827d0a22096c1e882b3185e21dc2424013878e004c33788d70296004c1e3866f116222d4171414b83a60f1c009814b07b2008433d8077045e0b4416e8355071e01fc3d282b087b3154433d8077045e0b741aa885a82970f1c00985510296173c3bc867b00ee08bc31b82930d46216c1ed83d90c3610ac26b879081d712dc0758553885a28322a8c67b116112ae65a84ab002615440e983c718fa32dc0bf8679055217c2255c013078e12ac3cd42f38af20bca0e9c1d3078e004c659845d0c210b8e37b8c9483a70f1c009855103a632d2124c3ef0491074e63e85c50cf216b44be81d31976154c14182e28aa7309c13e82e38cf21e6c26a82e283a719e4255876f0d520f9c0e9848f0aa61f1a2a8c013009632d222ec67711610f1e659869b0cd2154438c83c708ba31ec6588cad193632bc0bf846304fa1c3a22ec92f0e690f1e65580130cde1a14334869b0e3215446598813197e32dc0bf894d159615041e3845c902711ec6598c890f9e172463c84830926177471588291716006c63b47198aa2004c38c8c7b195a1cfe0bf856f00ed1c66009867b0aa219a434d8cb30e3232fc288822f05ba0c0439f870c8e6b11ec3e78de719091c662a8866900261a6c6598719197e1444532807704e20a6449f8c2e8e3319ec23d8c890f9e17245328c23053212f4180870b0e4e1c6424145518aa232aa387c25b18521c1e1598877136d154634d8669002632cc2a88cbf196614443874551997e25344db8493098a1aa42a887270e7e1c1a387cde7197518de11782d10c6d0b8e24982e309211bde65f8cb91292327234dc69b002631f44a286c9125e19dc37b874905b91bde03b822f04e20c0449f8c991b92332234dc10d002519a63348cb485bb01dc16882dd0c3519a6655801319660004498840d1059012e26a804a891709c439a421989a6122a009cc8d197a1a6c0098c7d043232cc33486f7197e14443878cbb07a230aa387c70f02aa22a44a644f19c76271c2c084f109b11c3e0bf8cb68b03093c2c046f78b9e238465f46c79bf61cbc36384b1139d19a610c80130d3632cc308ccbf0bb7253424989b4802731f410c80130bb61bdc308870f10260aec334817f185e251c6654813994232942248c268e1f26c415982bb194232940bf8a11122638ec1ee84d304891bde63e82190d36004c2ed86f71969160671d89c70b02091237bc555196e05fc2f8cc2b019a32ea2aac681095a2c5442184d30a6f14dc2aa88048bb732d434d821918fa219c009c5f10bb6004c308ccc305be327a009c3ef0b8a204c4da84930c2219a40be80130bed19a62318c2a8c2332946138283019a1a4c0be870e8bb719a464f82bb07de061c2ed45f191de)) (q (ReplayFast.packedGroup 6 0x7c08680130a2638aa334c56f18b6003433487f904e224fc6344669821a1a1c009456f821a361c006810d0cd2359c6cc817f05a215ba34cc01f002519a60868c650c8a359c0068087021a2edc067808307ba18ec2f88d9c8c8b00340868d4309c2366231bc645080e0714369461f9c5e0b446a64613890213142e2c0cf0c3d122e24a80d2801b021c00f808700420032042cbaf04622efa006c5b5021a004c0438085001a171400b8d4517720734245844b1ad1122e30b80ef1b490db6254888682571c743098722801b003404280871b1204ac0108d388257021c00b8bb50cfa22f456f8d8c801b021c010800d021a004c04285b51a8a08c41b6400d821a004c0958085010e16d46a28d69001a319c00b8bb9081a1a6209dc549126a38aa095c10d010a04aa044c021010d0216042810d002604b404440858112021408680130c6e122c36483110a26375c6ec8db70cca20c409d448b8622122c6eb8dc91b61122e1888dc91bb236cc2a68737091518de044810d0026021c36480210ca634e2044c10d010a0224009861986221b2416fcdd71b3902260868089010d021604282df010e005c0b58bae8bbf1b246b741a5802e2eba042c0870c6e003633f80cf0c320a2c0d2808500191476093851d0bbd18de34d866905be0434009867f0d4218dc45a86aa8c6f043400986a90dba18da354c10d0026021c09686a88d5723043648d8e8d5307ec42e86a3802e2ed2350c12d18c51a6e334810d00260b7c0438c651b0e005c22a8bb7080e1a660e68dce8cd3043400986690a262994343c5131bce1b246364669821a021c0098669002e2eda334cc65092e377c141859485bf0434009808701120b7c01084870ca7144c6f38d4a890f1a1406942df804234e4096c99512a502260108d42810f0b7c08680890026021c000848702da1534138812d17a115360ee825a82db09ec231816d04b5121e5bf816b839a290c0b581b085bf000408680890a9a004a0eec16d02a904b60678880825716d46cb40d38d92352a043c599010e043404480130ff209c449f81dc810f166433f8adf021a022400987f91c5e0cc4095800105da09c433f854d15e22dfc117808701a620ca095c5ff0cfe1cdc3cc89e4815b285c296845f0ff238bc19880b902560bb439d82b0811b0154056408980020b7c096808d01122ff4607817f019e0554138827d015e12bc609408985be000408680d70cfa220c6038c0b09520224067801b107a2dfc2498548889302cc1a985c9097a0a64243408d811a035c16f8001021a05a4607817f0b02012c42583dd182a2844609408d81ae0b7c4d3808c825b0b7c0008653025a179c5e88c0f0892304a096c67d021a04b4306897c825b035c09646538cd200043298bfd17a2303c13d893e8cd30004603800105be043432986c901ae2f446078c130936223c0258c148ca716d416f46478cce0bf22b7c56f0f6d04b633e84550c7e04b44438427005506a60d484be87e30ec442787d6811312a433e82870056221c1f8808911350236254867d019e18640468560895319f4254463d80362dfa17ac2f5045d18de22a8d8c8be319fc2e4829910e61cdc355430985660c22043c67f019e1864043828a85bf00042f885ff0c6e2ff43648c1304fa0b7c33b897d073d0b7e5fe82df182518de2f8861b8cfe22c22f8c5f10691184614187de8bf3125c24a8c728be304340008c0b0bc730342898de70b5b1b2460945958d9236722bccbb9117a369220dc8bf1156133c269841a8a9b00945f844f38e361652086c0230219137e3648894891312544b0410d821a26221e9c5c10aed0bd6168807e85bb0f7420942d9983613845c140118022094c2fc42cf902e0a643f5410d8052008c00e8489021a0b3c34283d2859f043430a82f5059e16c40e680ef0d420b72167c6150b961224167800105b2125460342d98c2a172c08681dd00020b6460a44898d92164a17fc2bb18290436086802305fe182c3ca85990b260b7e00082df18290f4e1e98598890b1cdc15843d38002303c4a88c128723000460643498002301a167c349059d0db63648da6869300a400e80230b62000445e8b7e859f0b3c182432f82fa290a167c5b504760b3c182c00100463032178c01717710b3e01182cf05bb000460842cf8bc61d9c45f84ef004614ac16782dd0002135460a42dd8926000416cc169180e0f2c1ee86c91826223c2c08bd0859f0f4c134c4a7087d08ee01181dd8002303a0dfc41b0c3a194a0c8c4970a9105de13887f282e72754394878481a70d8415840a38c8e14043584013802605dc0698489002605cc0bb80d30c6e236463e82f105ba32cc051832f1966172c47684eb0d0e180c21782d900fa05f40c8836d047619b40ee8631080e02ec56580cf1859028e33d82cf014605ec0bc8b0b069208441b681bf0f0e09a418284f30b3a1d5a197cca317ae32a447f886885e3137c069c2f101a60b740bb8173002631f412a84eb065e1a0c46b432f808a30aa178c01302e60b74069863710ce31f412a833d0be1034e64e817702e6004c242878f11460b340bd81790486084405d82f10db60cd43c380cf0017002c06942598a0227bc4b0417782ee05cc009807d03e2325422e8c7d065e00f4400807d03e210bc0be82d904b2290c1c88b98865f200464e425989d60cbc30d41779966) (ReplayFast.packedGroup 6 0x33da035c64d19de340c39a8c7d1062338c0358cdb062a005c5ce8c371bb2340457385011bc901ae6778d03062a01ac12f4831872a14ec66d47358e6a009441947d18002336a39ac64d19de340c04383130cc6336c12f82b305761f4426a8d008c9b20c46778d0319f231f43268beb0d62338c28a802910d233da326cc7d19f230dc326873519e5193663e8c3719f2193467f85150b9e008c46f8cf690630094418483399de340c67185f317d520c64148cef1a06338c4a48cda9053340c677866319c5209600f82649047140443445238bfe19f44df8823091d0e1e06784d515ce1584291838686ff135403e8ae706fe2152411c12b0ab21cdc1df477f892614043bf430986120392146c28d147106de30081b689b3180457144b1918e004a161c2cd10020b0c71d89c7096213622afc40709262832154c5e7095a033c1548805107a16ec2af83da8957179c46189d31a15128e20f85cb0c0219f43b384ab0b3e128a40bc01f00890d8e2e7867306c5204e20f84548fd712b4506426b84d609ba3d2c7a519ed1f8e33d88b48f7b125c4d187b7804e31f23d3c02310751e9666d802313111e660148ce28f2b173c4e44787892a15223c1c1cd0f05142628483cd027a26a2287c1cd0a1d1e161ca80128ea312643a846cf83f6174c36747839246223228cc40d079a0fec1fc853d0aca25a428c83df07c21f8a3b7c40d159518de21c89990c6e0fe23abc1cd1331039e24980e68ea309fc4b0469f890614543a143f380022fca1b3c2b31c75092e2c780cf100a0fcc41e824b06ce1a7a39ac49713451cc607d88048e570cd4394c211131d1c6601e816f14811c460fc878c8e1f145c384c3fd00c203922a0c329042a150237bc3f10ddb1b840d4431f8c0a0c7a370c2fb097d0c7e10a821d063e234236ec3f3120e0cd218fc31f12211b6e07e851701c51b4e28b83171bc91b3e15d89ff02fa2812363c74110a115763f2855d0c5d017e0da805f01c91ac6100878c8d5709ec11546a98cf216fa2f9c31302510d5e1ab85f28d470c4409446a1839a248434dc2b3148109ae13589e105620e9c19d4687830a1e9c42142518c06076c45080630f7a09443e546698536386232ec4391265191628b88688c570cd410688d085d30f74174461f8fc2059a309c17d0cba17822b7c67301ed0b3e2e683ce85030b3c262828110d1159e219880e8997103435d44a389461caa255c4a30e610e7622984ca86df0dbc1ce405b8956016a0c3c1870d8d0ea620f88f286670a0c19942fb85f60ea207ac92b0775012e07a804a8a8b1b843b94445883e111215ec5ff057911261af8544801b0534006426185da0982161c2cd05850e762b3882285e30e9c3a841038cf2040a167cad1105604a205fc5170c55021603b8017021a0214167800d173a02fc7158cf2817f0434042809d859e052a043c02119c502160068cf880ef2624006c077010a003404380211a8d022626a879b017e124c04e4077810e007c1788085011201dc0068087021a004c1188da30952005c6d680cf095e20f2178c085011200340b68c68810b021c04282f102fe02241ce84a90042005c067801f107a0554257827d1a950e76042839d010e008462640858112021c0d68085002e05ac5e04085821a021c044839d05e209543cd84d5142e004c18881b3039a19a400b84af010906b60bf8dd9045a06b4502439d82fe118c044434d802e2eb2056c4e11afd022604482f1015a021c2b78645010d02b6056800d010e04340b4804b0c260e740bf84e1069a112400b8bbf0c3e2f021a6c613073a1384056810d010e005c5c4834d11862ed21a6c04b17821b241a68bbe873b003404386a1001a0e72309c0870042184c00b8ba88c27021c010800d1a8e05fc056810d0096353400981690c2631342248d4b1a8e187e47385808c27230c30f42f18c2601dc00680871b4605fc52182f08c8b0084697461f9a721624069461b975222c42018d388c2701dc043848b804235121cec13b1186362a044c087021a0e740108d43010e043400b848a80ef021c0108077010e043400f80130b1a021c044801f00ee05b462680451a96133613e854c891713845db441789b6133216ec0250025022604482dc873b00340868d9885bb0b7403b854d04fa0e743648bbe873b005c04342dd82d634e4322816b081a105c626848b010e043424186130d0d01de0438021001a021c03b839d05b917c65218bae85bb01dc6974083880e0b7203bc61b00ee34e4043816b0d4501de041810d0be201dc6b384970a921a6a03bc61f02d60034043807704e224fc350461f801a1cfc6a345f18106021c30f84970be11a1e28980128c3f003424b810d1b3e366444785948be3043424182cf8a261a62041c2cf0106358469c8087045e0c040d981cd0d45020e1678d6118c634e400680871b1636440bf80cf14862ed42f8808311ce363a167c2cf010e34bc2b7c00d073b35ac27081a4859f0b3c2b786870c3e0e74043810d0026144c0b582d110e6379c00b8bbe8d43005c5dd461f821a1ad430f80cf05a2004c05f88730a2613143c18d4a8d0f3134043816b0cd3005c5c442cf8ade19a416786870d3706940434687859e003469784e11ad50b3e0068687059e1fe4138829900322eec5e08489177d0b3e343810d0026144c0438de7002e0b3c5df4687810e))) (q (q (ReplayFast.packedGroup 6 0x358427686988a8f007c55c801289b70f0467780231a62121e00b864c878301f4011801f002616cc28985f10782121c6a58de712a6120c2af8d388783144c18886c901c6254c46387ed0906151c26d831101ca08c40da8b47078117c628986c919fe379c0a58cf28b6701f4011801f002633dc30c8d428adb0d146a5432b8d9201f2190c32106560b1c1b445678f5e21bc379454b8e7615b229dcdd710122f12208c4450eda053a0a3c1cd177d045e2d9833480fb008429d801f00fa008c00981171a8a051c00b831710122ee20a3c1471ab6005c2088bcc828f005c0a38d9717721b4471541478a96051c69e8d33062a375c0228d58828f35a40a38bb88a97356c5e681471b0514ee03e8cf887cb159c1f2407d8a7617dc29d878f1002007c011807d022e17c42fa80130a2a18c400b854a8beb01f408b801f0a76008c3688de713ba36e229dc021003e008c03e853b0da2004c2fa80170d36350c350c4cb17511a6e34d8395175d1a6e3508e2b1acd17d66d08e2b0be919360748bb08a77007c29d46319a9a352441a8de7060212f46a545f198fa340c28a8de7059a21cc67f45718626202229dccef18fa0e6e1ca8ce280fb01f400f80230736004c2fb878f100214ec6c98d871a72363405f8d908a771e3c00b853b0a2a152c20b8d428a97145440083170c62152c4048bc08a970cdc05f8bbc8a773684373841791462722208c35914850e6e00f802300fa340c2fb80130f1e200467e8ce31a0202fc67b407d8042104400f839b0046005c03e821f00260acc20b8a091a5d105e0118013125205f410f82b30be20c5c12f407d803e0e6c01180170822105c0098d2f0a7601f40368855098a269229dc3150a2a12ae6a488351a99105e0098317082e11464048bae882f269418b851501ca1314090869b018510460108d4f003e008c3c28d728737007c6818c7d19e6008c67b894d0926283420386ba859307343f8413d868a352c0748bbe822f008408b8801027a33e46d58d4518ce0e6c6b4413d822e2004011813d0592353c29d8c4c8593008c08b8801027a1ad400f80130da214d4164841118e22a4454687ed01c6039440786bb129a152c2b88451082d104640084ab1ae6112c0e685f48593368463286ab1acd0a4e3818d6084df38ac6b0413d9a06338c09e8cef0d36087a08bc023022e33e46d58d451b52319c1cd8d69003e004c3688317106a17dc6d24117804610446a1864d003e004c04985f71a9e14446a68c4d1a921d041e88d4b002e19d45d480fd1bca0c043ea826f05260b2408b875311a919362088d4f00463134671853b9a5e007c242c6ab00251046208821f059a007c208821f056614d429d825f18b510460118411090a007c00986d1066e0c5c3268835002e2ef2326c017178118c66cd88351b3d12162428023082231c400f86d107a236e433a89d504e22bc42fac0171785121601184850a7631ac6378c5b18ca1d0418988908a7712140118411003e004c255c3370d560692242c41118e213ac6b944119a0604f410f82b314820b3467743df802e2eca1cdc27b07ed0d5e1a28da6827b04f467e430f86ae17d2153c4eb11260c3a12cc5cb0fc903862e683c30c6101ae0708cdb00d6262203cc7890f9901ae03c863904b2038466d810d19ee01ac00b8b9d0096230c67985230a0238aa12cc25917d603843e842598042340c671801f18fa03841758cda81c301e431c883700d501e631c8078810f03f40704085859a21b4514839b054e099a03cc07919ee021c12c808519b509961b0848484b301e40358087186e33dc67c884918fa144c1e8864c80f300a4043806b19c6008c5f58201021a01e466d40879a0604f466d825918fa2624175808684b3336c00f8988827b33e4681806b027a33dc12c82bf17d5096667c8d0319ee09643c78ce284b3144461b801f18fa0c5c00b8de5173904f60148d0319c6008c5f58201004e1e3463e406b827a2fac3e8813d04b233cc0358ce3005220ec67b406b87be096409e8beb19de01ac3518cf70872208c13b82650a4509de3cc8cf284b304f45f587d107be04f45f58cef186e01ac0208cfb0822338c012802919ee09dc33e85e719fe032412c88688823104431b8cf6882314ac013888518fa274c67f413d827a336c677801f18fa14ec043413d80420f7c0358c3719de1044679816900a62b0c55f8ce3004612ac63e813d04ef0994680413d8622097c0da82b7057207d409e825d04ee28c2255c02319ee288c00c84930a922e72208c087003e31f437e84aa87bf01ac39a8cf307be1044010883b97d6246c2068830882301ac39a83df186e33e46798cef19c6104466d80010b1a2fac3dbc01f18f910462088beb0872231c63e879987f2146e206850980322e72208c169092e2b0c55f80530796120c24084dd0a110f7e67c8cf319de33dc3cc8cf7003a2e7461b849715862afc37e802317d608043db8cfb0796120c24081b509ba0f7c2b18311079a104428d47b7821a336c39087550566251c67f473599f21edc67b873500422fac419c02500b231f239ac7b719ee01ac671873517d618de10085cb0c6d1cd600f87348f6f00a46778ce300461a8e5f586a30f6d20c600d8b9c8e6b31f46778cf9002e338c5ce8311186e008c67b85131bc919363648cfe80d71cd4035883317d631f468186450052) (ReplayFast.packedGroup 6 0x1542bb88eb0ece22fc24984ef032a06fc254843e80ab073408b400f803a03dc0558bfd175e07344cc8d6d0d9203dc1068d611ade12540558baf0c1606ac10e858f0c560ec40138c9d032a033c25f863b07ba003c06382530272001402a865684af00745d7420d815603dc1068bfd0bfe172c12b85ff043a163c315873b1042172c0e281cd0c6a10b45d742579ace35b44c0899912362a240e286ee841b03dc0558bfd0c16172c20f801d004e2ebc64e87571ada26e42df8a0d092608742c7862b0e7628542228043032b316c0648dde827b120c25a8501087d045e4cc8d6c81ef1b2409e80ab17d603dc67b811719f219f42da8cfb032a15dc45a88c5041a31f455f8ac30dfa1464284420d83560e6a0cac67d19fa01ac1008823036a2c541888cf305e231f208bc13d015603dc67b839518fa09dc15e8cf3032a199450981990cee1d2441c838d041a045a0ccc199071d065667f86390dfa33ec12b8d010cee065212bc49512c21b9413c8de70d1e140c399880d0726206c18382570e8e16aa15eccff057a010467d42bd8b9606bc68086e507260c044e48501057a258434782570e4e266c2d542bd892611f417481ba84ef04f405580f7072a31f45f58cf719fa10e415e827685e3146c48d42bd97d618dc67e41978cca284c0cb8347057904f609e80f7015600643c241958e920bc41c681950b5218aa1c6c5ff0a950cf600c8012827b02ac36481ab02790cae00e8b7e854f009c5ed40f7815603dc013839518f903de36480ab003a009c1ca80f6840f23b439b841081ef2e443c18cba815702ac69782070d922ff46778d6101ee006c5d780291ace00946b7858918b62164153431f80362eba103c0ab1a5e081c6b486c9005203dc012801b175e2ff441385cb10f215dc06482ad18b604644c0822701fa229a103c0ab1a5e1834103831f0e3635ba18fcd6717fa33bc00d8025175e3274308805918b60a9e1958d6c840f02ac0148d2e815702ac671820719e600a467b831f004a006c1538b9d10b22faa18fc31f00d5081e1038cf90cfa1b2419e88b500d5081e0148cf717d6081c4198025054f0cac67e4207986e01ac4dc8025019233fc63e87df106102ae10380ab09d63132103c029040e02ac00d80250026230c1c682a7181a302c5bf85130c220e5e3ca8c12854f004c1c6827b054e2edc5dc8059078e2ef2153c013071a0a9c6cb859504f61f7a153c013071a09ec30682a70e36369c02c83c71b610a9e00986850c220a9a1c6c60d18ca2f44633851310d231ac27983c6840f02ac1a28207089d09d600d8b88840f00a410383450d9203246368d8f1b4e125c6ef82dc840f15bc07b8029004a19f4016834501920ab46368d8f1b3a304c6ef80fd081a124c247851f023222941ff88a7078e10e46d840d3892e3692055c0ab040e35140698ba917e209d400e80191a86325402c85131a9226e42c780cf08460e5a103c0d30156006c012802917722dfc0098bb700b20cac5de40d3840e00b4069827d019e0554446817d0566019c0ba420784ea02ac1c680250052081c1da80451b39081e10383450b59081e0148025002618341da8025019e01141d1805904e2081c6d843a3805a0e8a1c6c025005a033c02283f1109a0e3213ac275090e34e45d480ab1a8a150600e8d43019e15046a5835705470a8c3b5454189da006464a4487868a113e00d8a61177d0d5e067858f0db909d605582751a8a34e41ab802701a60ed6067802d0d0a09f41d1c3f1071b0e8c25f43579a8610345f880cf10b2352410e858f0c56378c6a582a3015202bc088849302c2004a13ac27506ad0dc60148d8686af0d140148d9d0ce2165c6f4427581560fd413a8c071b120b7406b80590656363213ac3f505ba178c06b82750657085437a838d0c1a08742a088d1103e070c1518dd084eb21646d285131bce1b246d841f5804e325207bc0250052004a055c0ab01ee350c3b384af0ad903de014867d01ee0d146ce40ab815607d413a8d390cfa100a13ac67d01ee100c1a28d8e815712b41b180aa843f00940ffc215159a05f4423815483eb07d41a280d283eb245c1da41cf80fa000c04ec0231049000e010832b00fa000c69783570cfa069400b809d038f100c6b0409d99de19f42f38d6f07720272001c35706560fd403e8003043e24a42bb82b302fa007c009839b1bc2055413e854e800701f41ab867d06560fd40298017003e004c0e7861b002e014c0b48311036a097c1b8825d0366202413a81c714be296c5e082b70006113a0e7c16919c634045618abf19fa2e7418881b504be112c00181ff03ea0adc0e7844e86af0084195835719de34bc6b98d71034a290c0be8487125235b2243c0bf07bf007c64e43c1862e0f7a1abc02106560d5c1fa83c11a9e005c5d484871a72136e20686bb0d31121e03e8d4f0bce352c00f83e584fa08ac00943c186560fd41e0435780420cac1fa8357043e0acc00f80130bd2097a1efc51707c90d5e19583f519fa34046818ce30d320c4c363406b80d633f2195c023065633c424380211a610cae010802319ee0d14011807d19ee136c6a984eb0ace313c15188b6813b316c0388bae80fb008403e82e5013a33e41958d3301d20f7a195c09d19f20cac1ab41ed838a07940f682c71241136e01183c1803e1e1204ec3c10046136c1958d6f013a)) (q (ReplayFast.packedGroup 6 0x3c451841f04b211cc234840507761e0470987c710050236046894a80bf0c5c28a805e81470c6400740878236028c0438d931b1a361c15f8d88810f028c08d800f010e04846d58da51b2e084c6a241218242054c6cd8511082d054e15f8d4304021d5c3c6833d176d04866a78db51b421d5c02c8bc3003232fa043c0a30236021c6d281971b2d021e051811b001e053c01286d10026269426288a300360b0c40189c9176e31940908086829f36d40cb8da08147046c0518d8d005234e43ab801d1769028e0148027014636ac6d28d450d6232d2051c00f004e028c2e5801d083e0f6c249814f13462e440e68c94829f0d640a940a39a9e36d43ab801d17850216007886d059a0da43ff80a3010904f60a784730821046e172800e822f13dc08b40f591da03d41dd84f7083e20bc210826881eb128c2f383bb09ee107c208882f0ab21cf41d483b101e9045e20f8a0d092604f2088c8ed077613dc20f8411040e20bc39c8e16821710b43be8a0c81d334cc24a8d34808b181c2df400f808a003c4148025008a33bc63e839b008a31f40078d0319de03a4022800f1a0631f45f5802919ee191467e87c90dea1584407878b021503a603587c905662822051c46d1c750116088804501d22ff4051800f0032359c6b98c9d0a6a1c3a088c0450146045c69740e9803a009c022800f1ae6028c5d78d2f039a01bc64e40a3804a006c02280291ace003c6b98c9d0a2e028c0748baf055209ba074c04517fa00a4051800f004a0c7c6b380e9159a05f408886730bce071a088cc5b019a35ba074cd731ace327428b898107f9028e00780451ad2028c0748d2f0222359c08d8045001e35cc5fe8019175e0afc6b680cf043a163c31583b1065e12fa08dcd691ae6359c2888bfd10d235b4067821d0b1e00ac48383350226108c402411181d2009c00780451a5e14d400e845081d3011400780291ad2359c0748d611ae61dbc18f40e983a635ca051c00f008a35a46b98c5b014603a469780271ace0a4c288811100322eba088c1cd1c4e1e546b740e9804a028e0228c5b001e35a46b98c9d0a2a028c6978535055e03a46b38093022229943ca8d6082230ab4064899e81d30cdc12b40a3993a35a46b980291ace0c7c28a86111ade09bc28a8794808b01140078c1701d22fc4051857116fe00640888c0b06262f6c1bf8c15017e30444758dd7182504462b8832a81d3028c0078045182e00a4074802500260c546eb8c13016612bc1a985750a6d03a6022800f182e00a40df8bd08147003c0228c170146198c5f840a3982e00a4605863d181a14440518e2b180d028e2888345072d0116051800f008a07fc10680e902360444331834501db352c05984af01da2012088c045001e028c0ff820d01d2046c29a80130056145c0cc80cf06ae0a8c088411b83fe046c00c84eb189a15c45c4411b83fe14d400985170332291c62640e9801e028c02281ff041a353c10f8c71023600645e180e91b6a1e0c0c9421f801e028c02281ff1a9e046c00c850f1785046e00780a3008a07fc6a78535025236d4475811a841b36843318d4283ff0834012801303fe08a432283151bae009400d821f1b6212bc05980cf100a045641e81150f7508a600d8bc301d236d447583d91b7103a61a2885901d107fe0128da10452366c30481fe84530c5416f80b306a6140441a8844841b08341208228848f00941f24241804a004c18a870e845308341a28db9045223ac6da42299b72179c6c984390eb60902106c4eb18c903a66dc83631b2501862568b150b760f6a022c0e900c201143318d44808b03a4331804483330c4c384404580c2011407441119bae352a022c0a309d631346a180451a721dbc2a08ba8808b028c2758c4d02220064022856c8223350c15f8d4909d631342c7821d005618ac08888e5100903a600780611a9e13ac63880e91786033c1ab82a3068a36e208dcdd71b710026004811a80c3003c0518199041a0184633821f032e3692030c00f014608341148511004a004c18a80e500c2203a114c00f01460664106822918e1090600d8bc2845308a46da821f8c12087a114cdab00b20b72106cda11b2e015416e41ed804a01120ccc0a3033206fe01284848333028c0078da104f60f1c6da819790d2065601286d0814700740514139819e3132051c00f0146198c09c419391d636e209ccbc303561d5c6da86070272364c013853504ba375c138827b1b7231c42e480430496124c34b869c827306ac013853504ba375c13d8db901ee31c2051c02902723514051800f09d631340678027192a14d41158dd704e222b46a540a3801e028a09cc00f014600a402a81f481ef107c11c40ab8926268a051c0291a9d015618a8515134a0c2412f400f81ee33bc05580f717fa003c02a8d6701d22ebc2ff85c10e4226ec1c280a30cca065c0c9819903da233c16340a38356260411483f9048e090432f40558eaa01542db8677033101566b6875704ad003e07b820d1ac202ac6b5800f00aa35a433e80a30aee150c08b833318b608742c7828706ae12a41a388870e76191a08bc0e9175d028e07b80ab17fa08340078d6700aa17fc6b4867d1ada26041008869014606d202acd6701d22ebc3648d611ade13b402a40c7892a177a02ac0191939003e07b8bfd0156182c0078d690a56009c00e8c9d175e) (ReplayFast.packedGroup 6 0x52c4308d9701d6061c1898dc91b49061e6c0865d180103ae6e088bd1799016604181a100ca01640b4866501d6110c0c98852827b020c0a5813d030e005c0fd881703a606645e384e11b7907ee2e588e11392144c0b5801f17310666189853a830f020c09e814b030e06643a1871903a735dc2708bb08333074c5e184e11b5d061e2a980190926061c34f8cb2830f154c249894d0dd504f610e8083029604f46ce8d67046e368209ec14b027a005c2e588e1030d064e3a78198830f05ac5e1413d8106052c0b480eb0452090409e88bd0ae235b209ec241117a36d2075c1a100ca016410e866515be17f42e5810b0d061c5c1ad8a7b0ab9020e03285cb01d6061c041841f09ee0eec506836508e60cfc09e86010325020e0418d4501d6020c0c3814b0b9607ec0bf821f0e7e353c00f8013040e145424989c90376354c4738d54843f172c1f988e1120107ee2e58d5d11c23542041c18701d601942e58083083e0eec506836503f604f609e892b07621cf20fdc41f0c02019427b80eb141a172c1b28473067e064e2be890f087d020e0c3814b043e020c0fd81930496007c02984e10c862f341758bca83f7092412b817f09c22ef40fd8355056605c212bcbbb117a20246e28317003e3322124c5cb049213840008b8111c22e1a124c001183e22f45c24083843e061c0a580830491092e6df8bc9039a01bc00f8cc08493368c2708bb88327064c000886a8107087c0c3814b01d6172c3bc824902fe13845db8bc317822efc5658083142109260b58bba843f005c1148390830f204c0c382011a89061e0a5821f07de21840c38578843f052c11483ef030e26d42498249003e087a124c241117a366c2ed8db484832f0c5db8b7f0cba2ef20c3c5cb0ef2061a114c5530926006410fc6d1090503de07b8023004e033c37b421d896e26d2106c4711135081e0b089a31aad08066a785db1a85064e3b882d88147089405181930ba6077a0ffc2710455078e249880483bf353c6a288e11a85028e2a280650ba6107c27b83bb141a1bc41b281e3125611cc21f833f0af6028a0c9c1df0ba607fc00f86d1032625cc6b4881d1969064e0c98d6683ff0e442c885d303eb00044708c1683bf174c14a8167052a222c02183c305960c9413341bf8ba6059c00f8042834310941f38412832f0a540cb414b801e008c007801f0f9e33e40b4814b0f4906661f78186832f21f413641958ba6068c1244193903a32ca0bdc023001d03c60b980f107b612d43c84173883a10643c886d4814b174c470404d88aa281c02680a4809319bc0244047808e002a0a9c7a70095053e010800a8273077c005412180fa337208dc1cf0015000e001800a818b06843344045829a011203ec07d0015003e0078bea814715d42b040818a221544486407f8a221a32032c5cb085612d41ed405b8016033c264802507e20fbc37640598a660fac19f400f8fa2002e007805b0015003e007804500b633e2007c00f10020114680847b00ca0164022800f0236020410e82cd0b1e01fc121862b098a0a3418d826705222a2c2404081808a11ec032811b00b21f3c3ee8045001e01fe10e82cd0486271c0514065823601640058045001e340c67982cd043a02040bc8721051a05f467d8cff14221b943de83dd11f6019461b400b808a33e402c8045001e002c03f8849059a087404082c301470a346818cf7186e33fc043c51107a101fe013800b80b2003c16688a3043a0204161817902f60a3400580ba80b301145f58045010e33e467e806b19e6016463e802705e233da02cc04500b2003c022802919c608043c68d03059a01fc2724087808a003c161806a80b3016467b40858d02235a02fc8cd107d0116022805b906e003a022c05b010a003c02f8085008a003c08d8d971b560b340518da5063205ec6a28921039a2ee400c81f1010d028e6d5815910d206546a240878f1a004a042c085001e028c042800f1002305404380450236302c60b85110632304441a87031bce0c045e884bd182502160078399001e021c02280c5010a046c6a18d4f059a0874040851102f60a346a58e2b1752006409c8012818b003c18c8085810a021c022800f05ca053c16680250ad605ec05d80130cea033c1d089a2808b0314022800f059a24840e6801d1771031602280291a89017e4008da8808b046c0908087001e011460b82cd043a02041468c130c960a9a022c11b0242021c0a9800f008a0b3449081cd004e11d2022c045092a035c4d182cd02f602ec06280cf082a31c2022c05f0cea228c022405f80be36e20a9c11b0242003c01482cd043a02040bd828d1a96353c0fa813981ae145405d83d1027104860148084810f021c02dc00f00b6028e1cc8bf080b7003c18c800f100230440078c1500b6305c0518bf1059a130c5bf801d0032302c05f8bda8147304402d8c17182a303400780291816144441a8301059a099c138830a80b7003c33f805b17e213940b983010f51016e02d800e810f003c04380a31b121f8c0208da91b46003c166821d063202040bc8d45051a05f42618da714222ee41ee81008147003c40080870236003c05182cd063205ec0bc82f91a71028e020800f01460b34451821d010205ec0bc828d03e205f409083551a9e35346a18d471a962b2c508840707ba0f5a090c00f059a15ac2de817b003a)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c408410f821e077c0f081d506721c646b741d5821e078403f8d9d092a268c0ea41e183c200d46d541e1821e01fc0f080351b720004276802d006a00642f241e1806a36820efc07f10e235140e9810f00fe077c28881e11bce34d20f0c10704e21c1c12d41df83a601fc698810704e208ac659801900fd075600c8cb283a700d46a7410f821e00ac03f81bb020e09c414a83f70002005c5fd41bf83d606fc083410f83a600ac69e80351a82144469f807f021e1a344388d2c821f00ac69e80351a821444180810f052a05940b3826703c2079c17782cb0669043e0158d3d006a116c241810f03c5074e03f802b1a7600ac01a8d95020e09c414a879280ff173403f40bd881a225a03fc07f00560a5405e407f83a635bc0e9807f1ad2359c3c38bae83a701fc01a81d503be074c38c8dc283a700d46ce81d3081a2b2c01a8db883bf01fc0ea81df006a1c646d541df806a12540ef8787129a2f0a0efc591100e207426285c5196507566a58d451a8600d46f385111a9d074e38c8bce837f17f433287e6834310cc28e407f805635840158d8f034200ac6c481bb062601fc0158d86837700ac01a8d92834300ac69c4199802e302a092c5cd0249065e00f8c0a806b00d4091c67d10bd00d60918034818f00040118c00806b031c01a8d68818f048c0cb80350332031c0b08c9d003215245d741998332008c01a8d66833300d42cc41238b9a048a0cbc035005617340918d608327103446640e1819e010c05780a90ab612ea01ac0e1006a04de010839081c300d407081370ebe00840128001182613b45ed4137805603ae010834881c300d4060c0290279018e06780bb0129016e31181d711160cd201ac05b0b9a00d436480631a8a36a46d18da70576033c1c8881d0f6a1fd465a406380b600d436485cd0056030407080eb0002207403180bd04e2280c00f8cbc80c7305460982bb1bb20c04031413184e203de50186e881d736b411d8d99000213b4607801f196d03860158d910576096c062c271017903062e68255005605a469c8d4b100e13142d8888b0ac2271c09b82da806b1b2401a80e10b9a0e4440e8cb5026200ac07540358cee17fc01a85cd005603dc00080c511160304075829f026e061a062c0c51825061e1e187f7066904ce01180270099049e6c38023069103de01580e10b9a000440e8c07195604c4075c0c10a7238ea070c6770bfe038401ac79d0ee60a9439b81e913a200d43a5871f03aa0e0471d40e1805634e46a28d4b018b201c26280c10a72271a05ec5cd1116033c2e68167020e02a405781e907861f5c2ad84b909de04cc05e40c18b9a059c0f481071116033c1e180a9015e1f5c09982d70ab6030425c40a3804616c2031c4950dca379c2d5868f0a0226b202dc05b03b6281a02dc05b03461dca02dc05b00c603ac02d80c502d2028c070838b070a38ea075ca070346007435640e18b8e0f0c3d0822280c703142e380630e9a0f0c0b18167033a1f82051c6650c0a2b9405181270e9a111c23280e080c72b9406285c70442083c1e1861e80b7016c03180eb0b8e207400f8cb881d7282c077406380b635146a58063015b008c6a14063805634e46f3851301e1016e2e3805b0002305415d81a313fd016e2ff85c71bd900ae015805b0cfa0ee202dc02b001a016c67c85cb005604340068cf70a8e003a02dc0ad00b6008c03140ad815a03ac02d802b00b2174c07b414b95720f7a07bc01f1ad22ae464e40eb80b600ac02c8d66815b016c031c02b00b2166202dc05b0042016c00b805b0046019402d801f01ee03ac2a285d30296207465e8cbb015a32da02dc02b0bfe05cc031802500b505ce00c87b880c700ac03180f701d615142e98001010630346058c1517e2304c6078a771bb205f44e482bb0d9e280c2d585e1140a09cc119836e8297174c6a28d43157203c209ec0210b2103de22e802a81e3007c64a40eb8a8a0652056c01f037e033c484883c81071ab40b1406380c614a4305841f080a15f42c2856080c7174c078405b8ba6222c2a280590c46075c19a8329019e196c40f84bf0f62070a02cc67f032d00ae02c85c30055013640e85d68057013402c802b095a29bc00f86b9100900ae0268059095a02d402d80650f2200ac031802511d1016e02680590ba629bc0b984d300b5016602680590b9613ea02cc059009a005c00f82a880b3013425681bb0fd6107c2a9806500b21e44015c02b0a4e086202dc4ad00b61c4c47a83ed0841016e1f4841907a901660268059004a00a42aa4059809a01641b180ac80b3013425689b4809b016c2a280590042016c02c804d0ba6188c03180650c060094464801b03b61b6421282fb0e7a0a543f3825103de094c1048335031e0b5403d83830df60cfc298857f0dbd0136026805b80b607b402c405b80b205a4075808300b503ae02c802102d2020c00d80cf05ea009427882c103520ec43eb826311ad02b60b4805b8036008402d859f07d209141278e3a8147049c2c18ae4810700841f78455041a132202cc0a302d2020c0568059003a03da02cc0590b96077a056c81300b235141008059810605a402c801d01ee204c02cc083029604f402c80eb002e061c38c80ad1765061e6df84e1179903ae6d587190bd5016609e8083029601640c380171ad203ac4a485711795061e02c813d0106) (ReplayFast.packedGroup 6 0x3640698225196e25840258cbc81b3013434080d3009a174c1a582710d0216842498005006a089402580d91bbe31a44b08c6e81b32eec4b08bc081a7174c56940c38a2e0fec203806f038a1bc2026c04d00f31a043ed404d809a325401a8005009a00fc5d48c4d1a72352c06c8568809b01e4061804d1965030e655803f197600d4615849b000a15245c84079807e01e46c7803f000a2efc0698db912ae038406140d389963674011859280f31a0442f8079006a00140698b8918e2132c63280ef80461762069c0790936034c6ef80d984e217341a540d3800a1a045e182eb00bf017c5de4079800a2ed40698d9312ae053407088c500f1034e0938317006a1b6c63140c38b9a01e61a58289030d001600c80050ba60d2c144828f0d02168400b80d3134e0b2c06184d301b1001600e803f006a015c08381eb0336067c147833500f2038400b89a70d0e134c26782cb000a0a1402840e986ee0cd2070c327018d01e6549807881b31c54213887e81a70cd421d87f6818f0b2c07f40a9806e00d46b08c5b1ad206446b340938002016e0118bfc806f173401b80a30087016c02180371752350c0498c95006a313446185350db6353a049cc951a862ae46a2406781260abc29a88b880b7010c01b8d391752350c64a805b1a7210344a988571a89016e64a84cb1a9d010e01b801f0b6100de2e6803700862074026c00100462f6a01bc043006e00d440e8c2a806f010c01b804d1186019c40e805b196a372418383030d92034c65d405b80b6275c3f7894080b7016c05481d11b3e25e46d440a99b3625e46d2405b997a074465c4043808600d400f85d8808700dc0268001008614b400f85e718262b9c13f80a88087013406383070606016c000801f181a010c60a81d118221b2460980d381de09fc24c86930392036420040c78002007c0638dc91821031e0e88dd9182901360268719103a32fa033cbb7172225e45dc405b803e1982026c001003e016a01bc037009a2074655404d8002019a01bc037009902f60118b7e809b000440e88db16fd00de05e8037000219f4063804d004e100c0cb40c7803e008c33e858d080632ca04ccc2b011232f201bc037026600d4063858b06220c1c18181df081a026413883f907f60f3412d85650a7a0ad40b783c90362114c27181c9003e2a94554852e813300d40b381c501de0f340698c6a806f00dc05e40438fde16b201bc00110220c4401b8023054d00de1888301006a031c07480e10576096c138804302ce07140ef8037081a0fe44b48e2b079a00ec01c84610aca138c29e8099021103a627485011c56365c5328c6481c336a463781911b3d031e00083910b2206445e840bd8e3200042c68c17003e32fa05dc0230dd502be21584b307b502560788bf080c714ac57340438eba1d845a582bb0d8100d6021812500c600ac6b0802b006a05344624035806a00ac6c98095002e006c60389031a71025604a8623006a00ac6c98025019e32ac0ff87d6812b00ac69c80350056364c40e89031956019e00f8c0680c7018c033807b802e1662033c063006a019c6b98baf193a00045fe80230996359a033c063003e1662031c0630036010c0318035005605a4033807b00c6009401a80430c460084067809502621f5a054c2ff04b501ee014806280cf171c2dd85b90042033c03383bd015202bc0148025103e067c51780950cb613fc05d40638b9a00d4021807b017a025401a881d018e007c29a8062818f000401a8c170b5e305204acae709aa02540798560817b02f4062c0170b6102f603d80351a9e2ea46a1840d0d7603c42d8409595ce1e6c26a890f145901ee00e8035008601ec01382af005605a401385c70b76008c06783bd070e056c0cf80a90fae0e9427f89c71c76134c405407b8266028a02acae70f36015451640639bb232f202dc719182d010e02180350056016c010807a80b70254021803500b6075c0ed86030ebe281c0b380210fce01fc10b818f06fa018a04ac025008501ee2dc80cf004a019c05780e1103e13bc2ce8a270ac1019e01280cf003616e40ad815d00ce025403d81c280ff19b43e585a710321f0202ac59d0aea0bca021c05500fe0a54021801d019e11dc0b3405580aa01fc063807f00aa00d405e802300021c6460e40bd80fe008c35b805580aa0a943ce807f0087009c02140558056031402a807f00461a2202ac0c5017a01fc01a802b0046009c22d81b503f2302402a8bd8818b01fc05e80c5004600d401380e9092a000460289a317ad03a66c28c030e223292062c07f004600d4015801d019e009c0628807098a23f42cd859d097220f2062c001184201545f140bd80fe00d401580bd1a5a34dc07489a3004e324205ec02b1a7201fc0158035017a031412e810f0c9e379a087c00100462fda05ec023120101fe03f803f00fe1e740f581d31ad201fc3ce81c5017a2b3c0dd40bd83a6043c03f879d038a0a940158bab017a34f20e9c10f03a601fc3ce81c5037614440f08acf1c562eba0f0c1bb00fe074c3ce81c500562b3c6b041bb80fe043c01a81bb17861e740e282a50179074e087807f03a60a943f4410f9a8601fc3ce81c5021e00045678bff00de077e00f8cb2821f01fc3ce82a5006a000460c801f019e07a43eb407f8b9a01fc43881df021e01fc00080171801077e0ef81e103ab)) (q (ReplayFast.packedGroup 6 0x340b58bb91786296c02580931782102402f8dc91056072a01bc079006e00040cc8001021200340698de70a2201ee00b86ea80f300dc006822d039a2efc5dc8bc306722eda02fc68105c6017a01bc0790002066411681c5001a001400b80190dd6025c00982eb0d760c5c28b8037182101e6340800100f20b245db4079801a00141718bc316fe233411681c5003e004c17586bb062e145c5de8037880e00dc3854043800a00d40218cf9000a05ec0028cf700f633fc364807880f700140078de70a261eda03cc0051a061dbc037cb9d002e003a033c1130675010e0028cef006a010c002810d19ee1a04007801708062e72021c0051a0600d40078023000a003c00b8b9d000a33dc26d800e806b00d41a48043006a0004002800f003a107c5bf84e108aa303a021c035069200d40218001181630340158bd1000a003c0068c170a220f441cb40438002010c5bf85e718260014007802b17a203344308140808700140b5800e806b00d40218067004600346c9806f1b1a0bac478406f802e00346c98d891b0e2ed42708d8b0a222b2c1fe84070341019e0028cf3008700d4021801700460034015805300ce007c368806f18ca2e2461584e1025a31a2037c00d000a01bc270807900260cdc0968da080f336bc19b8cb680df2edc49883d1177e173c55c4067801a007c5dc8dab066e32d2021c017008601bc00f86c9000a004c0158b9d186e33dc3698d028087008c01a801f000a004c015816900861e942898cff07a230da021c00519f100d602180350bce358201ac0430bce005c01a867300cd010e0218079069a0014676800d0356202400f845a80f3008c0158043000a01e4006801f002e004c5d781cd09c235ac22a840703660c5c6e78c6080f3001467740438046010a037c3f5000a05a43d240438086005c01a868100cf0b245da4043803e005c4618005002600ac0218067045a07345de82eb1785019e340802b00ce051c1164067845a07345c48adf019a05fc5dd4043800a004c002806b0086340c5ce86d319ed010e61f8c39062e1aec0378517080e071438584c1006f17f4328403599e6001601a801d006a00a400280370085016e3b4838314e1015e04485d100f1010e02d8035806a010c02b80990d92019c00d807b0e32313204cc0a900860262054c0d900cd01ee01a8c7080cf001401a8c5b0087015c3648043003601ec03386eb00ae17440ea85b080f7005c0214067800a01ec021c0a90086001409e80368087015c36480670152036402180af081a030c07081368187024c02b40af80022dfc0028021006d010e02b85d1000a03ac02140a980ce015c0028baf1ace358405486c91ae501e61e1860f00f102a62068057000a2b2c6b48093879a1dfc1fd406780ce04f403380050185019e02b80671192009413880210126097436480010dd60c545ed4067800a00dc02b85d1015202bc23d8005006a2ebc0008bfd003e327408c851301fa1b2403340a980ae02a42f381368153001401b80a881b3001401b40a980ae00142f38d688113067c14e40578112015c04cc03500421762049c0050b31022602b801b00ae026402b8089012609fc0128021000219841c887df17b5022602b801b0112015c04cc0010042304a044c093015200d406c827f04b60acc15d80db013215a40448d9081b702245e040d98ba6024c13f80570c06008435480f68153009402b4093800a015c000802117f9015e0028057003a00dc049405b8002001402d405781b2031405440098ba6015c0f585c3085a04042ff800881b3173406c80a9005a000440e801912610366054800500f502a60548005006e34ba054c0050152030e01b8d668153030c06c8005006e173406d8d690152052c2cc40db8cfa230c0e340c381b2001401b80c3000a00d462d8d6f061a3582061c0051ae6166406183de81b3001401b8bae800b218c00240bb851e04fa03fc5c7033a058c126830e809b0c9c1658df4800b0134002829701b5013600285cd0c06076c0eb80d9140e059c14787e700f201fc1918217031d001601f8035000a03bc0264005800a013405d8001004e008c609862117b5031e30086bc800b01340028304810f25346a7404d807e021c026803501e2031c6328087009a03c4063803501e617e46ce8b2f1666368401688071bce0eb41e5856309ba141422c87c481e7013404380f11b0e031e06380f30002042600b8c1281e7379c00c87d281e3021c01a804d01e203cc2fc8da10002120c28a8197196503ce02680871b0e03c601a80c701c231b419c8c7081c3125c4a687650799031e01a8c631b1e12644a68d92810f031c04340d9851224f2069c0170721021e0028d97006a00140268c67000a369c0028d89075a10345dc404d807e01346a180d3009a00d46268d4f010e352a069c04d000a3512026c03f009a001401a80d318ca36741e88001032e1b42069c04d0ba600d4069800115722f4400f8c2a81a702946dc83d100021f4c00f8c16809b0134063c017000a0e42026c0051b2e001401a804d196a23dc6338dab0db62ee2026c005003e0e42002c0050b9a1a04026834b051201e419280c680f317340c3404d851e050a002c04d000a1a04458400580f200fc002803501a632ec6a58db918da2efc18b8de50002145c60980231b39034e02685d3069609c434085a10926) (ReplayFast.packedGroup 6 0x345c3648d25092a009c027c5491a3900e601c81b100ba022201dc0091a2e19f40138d1d0032100c5d240098062172c00480331186117401d804f00d6020c6938d1f00be343c05a868504fa2bc45d2886100c902d601885cb001200cc01d86c91a49020e01885cb001200cc01d8d1480d700ec01885cb001200cc68a804f007600c42e580090066230c4dc8d2508ba349c68f80cb00cb09f4690875112c2039c622404f807600c42e580090066336a01dc00900560034035800d00ee0024018802102ba00340158009186e117400680091a0200244dc800d0fde33fa019c1af0005002609180090066019447687910a6602d2019c005025e007c09a803300121b2469280190b96020c2b0817d09ae049c1ee8d211422349a019c6c9032900262ff871b025e001401880091a3d00c633f88b1004a009c19882550062006451580b9006600d40068b9b09be33942a48ce0806700c405c8331145601f400c87f904e2009407d803b006202e41988a2b00fa24e469280271a3a00cc00c87f91c5e09c4012840d03262e9c02787270d29013e33f85ff0e461c7c08f862d071209341a8403b806202e41988a2b00fa006449c8d25004a009c68e87f904e219fc2ff80f9009e0fec46685010e461c9c34a81210a9200ec249873081f301f407d4033806202e41988a2b00fa24e400c87f904e2009412a85ff080e00cc07c8d25009e03ee66c8d0d15e22e8a027c07d004a009c68e87f904e219fc19883fb0a021c9439185ed009e1c9c07d8695024200ec5d340f9806a003426f83cd19c100ee34a8d11039a00ea019c0270062006421883310cfe17fc3138723116614841d587fd113500c600c87f91c5e0bb40bd85cd0bfe1724158835d06be00cc03e823d119a03e430e801f00ee094c080803081f317fc019817b0b9a01f407c87f91c5e0bb42e482b104ca0d7401280270cfe0cc4319843109fa08bc130801f06b6056a0bdc5ff0ff238bc176802710c603e41328019023e0d7436482b0823f18d4317846f10c903e62ff87f91c5e0bb433f833114e21c9439185ed0e721cec15885cd023e013e19880f90b0e185c1178758806719fc198845f0a5a00cc391402f800a00ac1584009988a002468b80271a3a06440a840099a4a311468a85cd08f6009c00481d11a4e1d440ca8d20801331140128d250932007c6918d0f00122e946928c451a2a09fc5f78227009e04e409f898512e223b42248625113e023c4cc802f108105e668e80351a8505c6622827b1a2905be01a8d1482bb00d466f415b8c0a195a0a5c27b029609720a8c0191749052e1898042828f1b0c362868b0e0a11fa0a1c0231a3905060e68af104e222bc3ea413f8406348a09ccd1d0872348a099c3cf00f904c6451810880b7173432440578a02016c02b4127819e160444d801910e904960e2815e823304640928bef04aa00d45f881190d0223e2092c10500150466093812517de001400781190056179c60980cd0bb1049e0928bef000a05040074125859a049208cc11917de002c4ad8119059a2fba092c95b00150466093856f02320acc092412784aa00d45f841259826301c6078005001e095401a868102fe24fc199817104e22f445f881f1047e037c0e0881e82331e7c1388005073e003a089c1390555001e003800a821f0c0406f80ff04e20acc34887010b55043603b810d00162fba086c077059e2fba033c067137d01de0028076821306340b241018d921eb207bc0991a1d038616280e081eb0bb43d140d1874e0b0406888dc81e71a0456f40f191da16842ab841281df00140864007831206340038acd003604e449d8179042206e40de833502be0d8421789e481ab0edc06a86e0806719f40198373091d00ce33e848f137e0dd424e4031806600c44b2404d809a0a2a075c3b3091d038616983c281bb037407040e5859e046a070c2cf00fa20dc00140dd859e01f4353811a81b7009c64640d9803a2e92069c41f08aa03d2065c9b507de1cbc27c81a6818701f466b40bd81aa1f5a058c005001a003c01080b08153001405440b18dfa0262057c005001a02a6010800e81430014679800d1b25027e2d780348137001467d800d1b5d02660028ce3001a353a04bc7190069019e29288fc80c3348c4cc8d0e80bf017c0148d1c80bf348c03080671a2e172c1fa814d00be347c55c82dc80cf01841fa814d00ce20b468f89531236004c044c01f17dd019e206807880bf2b9c280886900bd01860a680031a2a05340018d270052053400180671a4602246228d1d029a00845f788690872246c280840700c200942588d1e81132b6456e814d04f6118c0ab825b04ba08d41a182b7057228c4524805f1a3a21a4012801301ba027c04d84e70195019e0a680030052348c0a680031a3a345c033807980362e92033c85900bf00845f740439a4a1b246944037802e2fba01ac035008605ac2cc81a5006b00d400e8043000200d411681cd017900d601a804300be00dc33a8001059206645db405f806a010c02f8079006e11ec00681ab011221cc14c84bd06fa019c249848300322052033c15100ce02c2044c00d00f61c0c00b85d880f300dc00680e102d62f0c5c4894d019e0a643ec405f806a010c02f80370d0a003400280010032004c03d83170a2e1e34071870d01ca1c2c0fb85730141017e01a8043006e))) (q (q (ReplayFast.packedGroup 6 0x13605d85e7000600140158d03015603241fb40038cfa22c42ff867d0d7a000a025c81d1a29002e2e6818d00d9000e00580030062003c011801301a602c2001c00b0006336a005c04b001a002c001804d15ce018c2808e2b1a390136001800b00960134006867d080634740a1852b117e106c29184d3089a11ac233889a809b00340018031191a003400186c91a4a19f4025800b080634742c4852b0836042c21e836d1889012e00580730006003468681cd0062322c3648d250462344c0d982e715e1002e025800d0006002c68b404b99e6002e03780030cfa003400586c91a4a012c4df88bf091a1404249800d1a3a0fec2058409080e1bf4039847b15b22b746878d27174a005c1fe83cb021a10cc21c8437020e0e7428e8d210dca0f8435f404b8006003402580d91a39012e0188003001a012c267806700161b242ff867d009a23342df404d802e10a4262800d00063494018867d00e60434026848f0a02343c693823102de269c43483fd1a4610cc28e8d2106661ed41b38c44809b0dcc249842907ea00340018d2501c608c405d804d00a219ac0458227010211e2028c6670bfe0dcc214804d03ca022c17e8051014e037c180811d0f521952033c00d000600c4025800b0d9234942ff867d07661dec07584d3067e127431f855b02561c743a685bf119a005c07182311a2a0c74068834701d1002e364800a8097004c00e8b8c8017018c025800d00063494005806704fa13543bb825a80cf003468a400b801a000c692800b001a00c40398ba111c62e32005c67d09aa024c00b80668007002c04e80030cfa17ea02ac67902062b7c02a406d82c624140b280e102ea045403680f48243096c13881250361047e0ea8bc2822b082c10d83348227100c67b405b82c6184c02d41099c5603f62b88da081c701cc68740bd80e634e40788d16817701cc05bc16f1a5d02ae0398ce280ef01cc66d8d0f002e0b8c5d24073800e0214006807307ea001403b80ab017600ac05b824718e102ee05580730176318c05e8c6d0ce6100c13a40bd80ee001c26680848177021403b80bb099a001a05dc007010a003405d807307ea00146c78db9003602a45df40bb816612bc00d80cf100a009408a40b78056179c63640ab810a01dc13d854d000d01de03b80068153132c16e40858152001a03cc2bb124d01de000802100bd01ce014813d000d017e08c8bfc809f005c03b4047802e000408c40438a021772003c04f0086011c4a78189000e076439540078086013c0c48047129e001c0b382a10e55011e003805f009e010c2f7801b004204244928112800f013c2e385d1008600842e985bb0b72017c0c480290036009403c8215042206e40428047031a057c003895b04e20acc05b8093085e01cc12d8c5d1aee35e46b186a51af5024e27a834e80e7096c03940858b76010c0278189031602ec19a4079809e24ec021405f80360094021804f00be01e40ec815e80f3013c02f8079008606243954079875e02f202fc043009e062414d829f00be0cd2039c98707fa23fc4658ca880bf1ca4021404f829e010e02f86c9004a323403984070086345c0278d1f1a5202ac5064073809e347c0398025191901ce01489531a39010e0218c45009e347c0148d1d003606445d24043805234740428c8d00e6345c02f80790d0a132c021408580e6345c00c8ba500523474206805f0d0a013c68f8acb008501ce012804f1a3e017c11c8407005234744a98c8c80bf00940278d1f191a00a468e8d2500362e943c3805f1a2d01ae55c8c8c809f01e40278085012619f46948d1500523474016804f0bce0094646851700e6336c35d80e300d63112039c31500e5024e46b804f9a2e00a468e801b174a103404980fd188a345c24d804e8127024c69240fd9a2e006c5d280291a3a10340278493004a323440280cf146612a435d8d28809f00a402740e3974a03f468a831501c5042e2d2848f092212941df4067942e019a083c13917dd04063308ba481f706b401a407780ee1baa07cc0051a3903c612a803481cf011c0d440d38b1a00d2065c7871a4902e60188c8c816b01f466d408999f2001468f4083800a004a040c3dd079501ce6eb8d2480d71bf4203806b1a1e1b6400d87631a2d01ae203806b1a2e10345d2810704e20a541fb8d1480d71fac3fd80ab1a3d01962e085771a5203cc68a8d25003606fc687823719b501761fa803b8032323402e8019191a347401d801b00d619d46878d270d9234a405f80731a4500ee00d801d1a1e345468e80650032323401d8311010234a2035c9b300ca06dc68e40659a460064646851310d200da01dc03b191a1b2402ec0091a2e349400e84ed1a390026004808300d6347a004c05d0012230c64680651a3d01762a984931a52017468f801d129a347202ecd291a46172c0698d1d0036343c00b8bef027205644078d2700ba3232041c5e71a4a05cc66d842d0fd6311414185530926172c44c8d2712c234841e9810a80d7019400c8c8c80cb007468e805f8b962ae202ec79b09a2129c33c879101e100c6018801f00ed00c6018803a8067361c6ce8d991b3e12246cb403180ba00c402f82cf0065017e01885ff0b761734314807d000614b450b87230e3a1b5c121832080bb00c402e85cd00fa000c2968ae680bb00c44aa80328077054401d8d1f0012) (ReplayFast.packedGroup 6 0x1a029c0031772013400183f5000e05a4044800d1b56001405440518006001c0b4805101122cec59b8bb9001a36ac0148d97081a25a43ad8e2b02da0f34271856508a6141c3df87c31c021acc24f827d127e0f8a028c007018201440038511000238ac0108b7e80a3001c042800d1786000460b80231b4210341e6816d0a9a124c4858c70809b0dc400380a100420fd40168025010500b60b48001180e006c26581008033290c404885d15e206040c1830104e20d043f982670faa34a41598d25121a2b2c0a385ab086a103c26383788017000c02980230032001c028802d001601f468e8d271a1e345456c8add19b6005c5d281cd1486055c0d9818110ba09c4180836b0fe6099c3ea82e11a520acc6928441121a16ac32082048017008c00c800b1a3a014400b8055003e174c035402d805a016c02681051ad5016e01680510032008c68e805b003e08942e98ab9191d016e01180191a3a00b400b805100ab2e9468a8d17007e032a016c003002e014400c802300fa34745d28d2100aa345c206802d07f5015600f812d0025014600c80031ad2000c68f804d800617bc03e4019800600d42458015804600840b4801502f20f1401a8169016e03dc3818018802b005c0b48179006a00140b48d3919c602dc5d4801f002a004c024c6110a9e2ae2021c1571c4e010c0d94047820a01f2022cd27006a3532021c1451a4900f60528d28805b34742898511005a004a017c00d003a008c5bf8571182d006669c80191a8500b60188d28803300b404c8015003200bc01bc5111c562ea2016c003005a312c01e8d0c805b00bc00a802d1882168c2508037129a316201bc0030b46315403e818b1bee21ec3fc8957066a315c138807f12c2314a016c003005a006414a87f9052a00dc2068131173d00de01f8acb1bc6357a017c0031a8900560018015005e01f42e980370086314455c8c248087000c01ec37b00f900de001803d00f900be00a8d0f0056313200ac003002a00bc06180371a3a00f61bd8c4e806f000c00a802f018600f401b8d38807b000c628837b1a2100de6268d0f192a2774329402f80060534016c07d1a1d00560028013018a05a407b8d430d4234e2004c04517dd000e0048681000601cc016800501e2338c01e80430f3e278401b8d390bce0ee4023802f04d605f40bf83b705ee23b400f8d47011e0fbc00a40378012010c07f83010f3e09c4340802d01e200140398ce3007a2ea40b482550092351c079840302f213640ee803680930024021879f04e200b4078800500e624fc6714043805a05a4004800500e603c467180431a8e05fc02380bd007a2ea434082550806028c0bc4047801200b4078800500e6338c34085e70772352c0668c4c80870acc00482d1001200b4078807301e635242e0803d175205a40028ce301ee1a0412a80031a9a00dc56883010002131406f805f1086061413881570926142c28081c5008634e41dc801f189a377c64a40439c560f3437f86cc806f002401680f100e635240b480f70006353401b891f15a100f60168047001100de03984ab1a9d00b60168837001100b6004815300e6343c0018d29001200b40798d23006e00f407c8027191a0c5c45d81b4807b002401680f31a46349c0398d0f000634a41408bef007a005c5d2403d801200f409d80bc807b00b41128037801200b40798d231a4e01cc68780031a52095466d803702f20a0403b8bee806f002401680f31a46000c69480731a1e1a040138c8d062e0b240948037174900b60398d0f00121a040168cdb05922e9400e80731a1e00240018d290d020b245d28017023209540bc82131a4600641e08c8c805b000c6948d2700e6343c0048681005a348c06380f9042602fc5f7801f191900b669085fd000634a40398d0f001200fc692802d021e2d5a016c5cd00b50026001807301ca02ec00480050b9a0144694400981ca02ec004800300e600b46878ce31a7200f42e080431a9a19e435486ff080600045d4801717e1010e03982bb1bb201e4446853501da313201ec0731a8e05fc0aa827104fa09ec6a5854f189a19cc257879b0d5e196437c402d805a039405d8003007a01340248d2906260fdc6eb81711a4a02cc33985c9095e010a024c0971b7603ec04d403d805a0394001803d19b6025c681403d81ca02ec001803d009215c4270809a809302ec2b88d28807b039405d84d50006019c01e8d29002e2fbc2f98d23003200744d98054807b000c0728067012e01ea016c0e50176000c2e0802d007a012433c8ae70d52140430080630212019e5d28065812e2f0a031c1131739012601680e50176000c024804d99b6340c2d78d008093000c07280bb0092019c694404981ca02ec001816b178616bc5e0403d81ca00240018d9319e6345c04f8d9101ca002405d807300061e5c2e08ae709aa22640248dd71b1d00b603180e5000600f4016804d00ca025c00c800101a61792031c017007a003c07280bb0006018c0008d29046e349201ec0e50176000c039867315be013400b8063000204fc01e8d2880c70074605404d87ea01cc00c80170a6a004c0da80d3027e2fba004c5e7009a053403180bb001200ac064854d0013000c0398d291a1e0024033c5711749018e026814d039e0112026c04d025e046a026c5cb000601cc05d804d1a52336c028c1d51a1d)) (q (ReplayFast.packedGroup 5 0x1401280151a3a1dbc01140258b9a002c0c68955081a07141e483dd00e9008e0018005059e347a010c003000a00f468f401d8e5a000c0028d1f002a00ea00dc05d1a3d005e0018007002a350c6a280171a72174c4708ab91a9e00c464a40178006001c00a8d431a8a005c6a5849502c232540188086802f000c00380151a86351400b84970d9231346a786cb006d005e00180071a8a00546a1894d0906015c6a7401587ea002a008c0030169002e003800b00220054051823b01de025c00281691a06138403d8066802b004400280071a8633dc00680971b410046001800b0022347403e812f0006002c0088d1d00fa001c6a180150ba2005c6b38457026209c40194017800601f44ad82b3127607c409040158006002c00881331a39004606e8003002a336c00380111a2e009c6468017016e347c00185d3083e1fec24989a31a52016430b8110802f174c003881d1a1d00560018d1f004e32340088d1700462fbc0038d0f002a345400b8311188a04a408b8d22802b0054692814d004e008c0038d0f003a03445d281cd0036311406781570042039a00dc00700e2343a00ac0071a1e00740a08ba48023009c0088d250036311400a8cdb000e343c011801d019e03545d280e715e200861d887b2802b009c00a8c8c8037036c0088d25002a336c0018017000e343c68f849709060f340218515080e07140a48d28802f02440038d0f1a2a05c41964015800e343c01f85d10095004600180071a3e12540088c45004e323400a8cdb0b9a00745d2856904fe02dc4d186151a5100560018d1f092a0a0c6ef80d88023036c0018d1f0c02125406b88071bce13142808de30796101c1ee8561080a01a444d400b802a008400580171a3a008468b8bef0baa004400780071a1e2b7456c801d174a290c0e681b110122bc40fe81f3068214fa008c003000e008400d80b71a3e00fc3ba81a30e8a34943d58c4504e21a4c28686e307ba0074008401b8042001c687801b19b6171c0d18a210622036a00dc0071a1e00745d28027039a112c64640178016005c00d8001181600140078001005d006e00580070b61005e00580070035002e0108007002e05e400380b709b2002a00bc021002e050a010c003008d005e00380ad002e008c0028bb719ee003407e4015800e010400a8023003e05e46a18d1d01f2004c0158cf7065a09ec632401b806a16c200ac04108aa107c2c88d1c800f00542e580290036001c057802103ea164200dc003026e001a00ac01b005201340298015000e02bc5e18bb7004200b40128b90802b00940018051000e00a4042800d0da238ac00a859080a7014c0018d97060a) (q (ReplayFast.packedGroup 4 0x345c00a800d1a3e002c3c38d25001e0c0425e81911889003e001800500fa005400680070002343c40480108013000c002807d000e00046878011002a00340078d2900160fd419b8013003e000c000800500fa005c0038d0f0d0a004400c8c45002a00340a5816f0cea22d40e68009027e06c200cc003002e173c000800500fa003c6948d1f0472238420f8d1c802f000c002807d0002347c008800f1a52005400680071a1e073456c857102de06cc1648301062e19ec5788c8d008a09c4133801f001201840058019011a3482007c003000a000403e86c91a4a000c0028001002201f400a800d000e343c0e681b306022bd4578817702dd0006002800100160fd40038ce3001e007c06980128003000400a816b001900060018007000a01f400a800d1a8a03dc005876f1a7200ac62680010092025200ac017002a025c0274017802a001c06240158006002c002807d00350036001800500fa2e940038ba9173a003403240058006005400e8021176e2ee40028bbf00462f0c0188b910a2625e400b40238006008400e8005177e2ee400a8bb7014a144400bcde71769001600e8021000a2ebc2e680170d92047a002c01d000a00842f78ba48043008c01282cf002a001468e8d1712f202e401040258046005400280251a3a1e1c69286c91a52) (ReplayFast.packedGroup 1 0x18007000a01f400a800d0002004468781cd0012345c007800b081a004c68a831107f200e4646401380060004002807d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31086 : (runProg 6 (evenMask 217) (s31086,get4 s31086 0) p31086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h53 h57 h68 h69 h73 h75 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31086 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3859,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1164,Z5767,Z1164,Z1164⟩,⟨(R u69 Z1901 69),Z7121,(R u69 Z1901 69),(R u69 Z1901 69)⟩,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨(R Z379 u4 4),Z5065,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1324,Z6156,Z1324,Z1324⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7404,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R u113 Z2939 113)⟩,⟨⟨Z678,Z5265,Z678,Z678⟩,⟨Z1466,Z6484,Z1466,Z1466⟩,⟨Z2295,(R (R Z7537 u35 35) u99 99),Z2295,Z2295⟩,Z3109⟩,⟨⟨Z1002,Z5555,Z1002,Z1002⟩,⟨(R u96 Z1601 96),Z6893,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z7714,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3885,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨Z1194,Z5833,Z1194,Z1194⟩,⟨(R u118 Z1958 118),Z7171,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u118 Z2774 118)⟩,⟨⟨Z497,Z5110,Z497,Z497⟩,⟨Z1351,Z6304,Z1351,Z1351⟩,⟨Z2162,Z7438,Z2162,Z2162⟩,Z2987⟩,⟨⟨Z724,Z5312,Z724,Z724⟩,⟨Z1502,Z6532,Z1502,Z1502⟩,⟨Z2331,(R (R Z7599 u35 35) u99 99),Z2331,Z2331⟩,Z3155⟩,⟨⟨Z1030,Z5613,Z1030,Z1030⟩,⟨(R u32 Z1640 32),Z6960,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2475 112),(R (R Z7775 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4818,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u96 Z1229 96),Z5871,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z7215,Z2019,Z2019⟩,Z2807⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5147,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u75 Z1389 75),(R (R Z6366 u35 35) u99 99),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2187,Z7468,Z2187,Z2187⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5389,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1520 32),(R (R Z6586 u35 35) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),Z7651,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3222⟩,⟨⟨(R u69 Z1088 69),Z5686,(R u69 Z1088 69),(R u69 Z1088 69)⟩,⟨(R u96 Z1657 96),(R (R Z7007 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7829,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3617⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5001,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1281,(R (R Z6068 u35 35) u99 99),Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z7247,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2865⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5211,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1424 32),Z6422,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),Z7502,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z931 u81 81),Z5453,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1558 96),Z6644,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1133,Z5728,Z1133,Z1133⟩,⟨Z1832,Z7078,Z1832,Z1832⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3863,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1178,Z5795,Z1178,Z1178⟩,⟨Z1925,Z7136,Z1925,Z1925⟩,(R u113 Z2720 113)⟩,⟨⟨(R u68 Z392 68),Z5070,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1335,Z6180,Z1335,Z1335⟩,⟨Z2112,Z7410,Z2112,Z2112⟩,Z2959⟩,⟨⟨Z694,Z5277,Z694,Z694⟩,⟨Z1479,Z6494,Z1479,Z1479⟩,⟨Z2306,Z7551,Z2306,Z2306⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z1016,Z5562,Z1016,Z1016⟩,⟨(R u96 Z1605 96),(R (R Z6908 u35 35) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),(R (R Z7734 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4757,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨Z1198,Z5849,Z1198,Z1198⟩,⟨(R u118 Z1966 118),Z7192,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 Z2778 118)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5122,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1355,(R (R Z6315 u35 35) u99 99),Z1355,Z1355⟩,⟨Z2169,Z7443,Z2169,Z2169⟩,Z2993⟩,⟨⟨(R Z745 u11 11),Z5337,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1507,Z6560,Z1507,Z1507⟩,⟨Z2335,(R (R Z7604 u35 35) u99 99),Z2335,Z2335⟩,Z3164⟩,⟨⟨Z1037,Z5645,Z1037,Z1037⟩,⟨(R u96 Z1645 96),(R (R Z6973 u35 35) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2479 112),(R (R Z7780 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3528⟩⟩,⟨⟨⟨Z287,Z4868,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5942,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2026 u99 99),Z7224,(R Z2026 u99 99),(R Z2026 u99 99)⟩,Z2821⟩,⟨⟨(R Z588 u11 11),Z5167,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1397,Z6376,Z1397,Z1397⟩,⟨Z2201,Z7475,Z2201,Z2201⟩,Z3029⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5400,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1530 32),(R (R Z6592 u35 35) u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),(R (R Z7656 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3248⟩,⟨⟨Z1098,Z5699,Z1098,Z1098⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7016,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u118 (R u113 Z2553 113) 118),Z3652⟩⟩,⟨⟨⟨Z335,Z5035,Z335,Z335⟩,⟨(R Z1302 u81 81),Z6092,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z7259 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u118 Z2879 118)⟩,⟨⟨Z647,Z5236,Z647,Z647⟩,⟨(R u32 Z1431 32),Z6440,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z7509,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3056⟩,⟨⟨Z936,Z5487,Z936,Z936⟩,⟨(R u32 Z1573 32),Z6660,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),(R (R Z7698 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u118 Z1139 118),Z5743,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u68 Z1857 68),Z7084,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2671,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3875,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1185,Z5815,Z1185,Z1185⟩,⟨Z1942,(R (R Z7141 u35 35) u99 99),Z1942,Z1942⟩,(R u118 Z2763 118)⟩,⟨⟨Z459,Z5083,Z459,Z459⟩,⟨Z1339,(R (R Z6199 u35 35) u99 99),Z1339,Z1339⟩,⟨(R (R Z2135 u73 73) u97 97),Z7423,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z703,Z5293,Z703,Z703⟩,⟨Z1483,Z6502,Z1483,Z1483⟩,⟨Z2312,Z7571,Z2312,Z2312⟩,Z3135⟩,⟨⟨(R u68 Z1021 68),Z5581,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u32 Z1627 32),(R (R Z6937 u35 35) u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R (R Z7739 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3439⟩⟩,⟨⟨⟨Z262,Z4769,Z262,Z262⟩,⟨(R u32 Z1209 32),Z5861,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,Z7199,Z1972,Z1972⟩,(R u118 Z2783 118)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5138,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1359,Z6340,Z1359,Z1359⟩,⟨Z2177,Z7452,Z2177,Z2177⟩,Z2997⟩,⟨⟨(R u75 Z761 75),Z5362,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1511,(R (R Z6570 u35 35) u99 99),Z1511,Z1511⟩,⟨Z2342,Z7635,Z2342,Z2342⟩,Z3181⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5652,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1649 96),Z6984,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R (R Z7791 u35 35) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3536⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4900,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1245 96),Z6036,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z7231,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2833⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5184,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u75 Z1402 75),Z6398,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2227,Z7486,Z2227,Z2227⟩,Z3037⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5412,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1534 32),(R (R Z6600 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),Z7661,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3255⟩,⟨⟨Z1116,Z5704,Z1116,Z1116⟩,⟨Z1750,(R (R Z7044 u35 35) u99 99),Z1750,Z1750⟩,(R u113 Z2557 113),Z3660⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5057,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨Z1307,Z6120,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R (R Z7264 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u69 Z658 69),Z5257,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u96 Z1445 96),Z6456,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z7514,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3078⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5513,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1577 32),Z6692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),(R (R Z7703 u35 35) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3335⟩,⟨⟨Z1148,Z5748,Z1148,Z1148⟩,⟨(R u68 Z1863 68),(R (R Z7109 u35 35) u99 99),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2675 u115 115),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3879,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1190,Z5828,Z1190,Z1190⟩,⟨Z1951,Z7151,Z1951,Z1951⟩,(R u118 Z2770 118)⟩,⟨⟨Z478,Z5100,Z478,Z478⟩,⟨Z1343,Z6224,Z1343,Z1343⟩,⟨Z2146,Z7428,Z2146,Z2146⟩,Z2982⟩,⟨⟨Z719,Z5305,Z719,Z719⟩,⟨Z1497,Z6520,Z1497,Z1497⟩,⟨Z2318,Z7590,Z2318,Z2318⟩,Z3147⟩,⟨⟨(R u68 Z1025 68),Z5586,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u32 Z1633 32),Z6945,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),(R (R Z7770 u35 35) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3456⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4799,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1216 32),Z5866,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z7207,Z1993,Z1993⟩,Z2787⟩,⟨⟨(R u75 Z557 75),Z5143,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1373,Z6360,Z1373,Z1373⟩,⟨Z2183,(R (R Z7457 u35 35) u99 99),Z2183,Z2183⟩,Z3006⟩,⟨⟨Z774,Z5374,Z774,Z774⟩,⟨Z1515,(R (R Z6574 u35 35) u99 99),Z1515,Z1515⟩,⟨Z2346,(R (R Z7643 u35 35) u99 99),Z2346,Z2346⟩,(R u118 Z3192 118)⟩,⟨⟨(R u69 Z1071 69),Z5671,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨(R u96 Z1653 96),(R (R Z7002 u35 35) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2507 113),(R (R Z7795 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩⟩,⟨⟨⟨Z308,Z4910,Z308,Z308⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6060,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2041 48),Z7237,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2838 u115 115)⟩,⟨⟨Z621,Z5191,Z621,Z621⟩,⟨(R u75 Z1406 75),(R (R Z6413 u35 35) u99 99),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2236 u99 99),Z7491,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3046 u115 115)⟩,⟨⟨Z920,Z5422,Z920,Z920⟩,⟨(R u96 Z1548 96),Z6624,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),Z7670,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3262⟩,⟨⟨Z1126,Z5712,Z1126,Z1126⟩,⟨(R (R Z1762 u66 66) u97 97),Z7072,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2646,Z3679⟩⟩,⟨⟨⟨Z357,Z5061,Z357,Z357⟩,⟨Z1314,(R (R Z6134 u35 35) u99 99),Z1314,Z1314⟩,⟨Z2079,Z7400,Z2079,Z2079⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z667 u73 73),Z5261,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1452 96),Z6468,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R Z7532 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3103⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5543,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1581 32),Z6708,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),Z7709,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3341⟩,⟨⟨Z1160,Z5752,Z1160,Z1160⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7117,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2679 u115 115),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u3 Z113 3) u4 4) u11 11) u35 35),Z3860,(R (R (R (R u3 Z113 3) u4 4) u11 11) u35 35),(R (R (R (R u3 Z113 3) u4 4) u11 11) u35 35)⟩,⟨Z1167,Z5785,Z1167,Z1167⟩,⟨(R u69 Z1906 69),Z7125,(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨(R u68 Z380 68),Z5066,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1327,Z6158,Z1327,Z1327⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7405,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2942⟩,⟨⟨Z679,Z5266,Z679,Z679⟩,⟨Z1471,Z6488,Z1471,Z1471⟩,⟨Z2300,(R (R Z7538 u35 35) u99 99),Z2300,Z2300⟩,Z3115⟩,⟨⟨Z1004,Z5558,Z1004,Z1004⟩,⟨(R u96 Z1602 96),Z6894,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),Z7717,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3886,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z1195,Z5834,Z1195,Z1195⟩,⟨(R u118 Z1960 118),Z7188,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u118 Z2775 118)⟩,⟨⟨Z498,Z5116,Z498,Z498⟩,⟨Z1352,Z6308,Z1352,Z1352⟩,⟨Z2164,Z7440,Z2164,Z2164⟩,Z2988⟩,⟨⟨Z738,Z5330,Z738,Z738⟩,⟨Z1503,(R (R Z6536 u35 35) u99 99),Z1503,Z1503⟩,⟨Z2332,(R (R Z7601 u35 35) u99 99),Z2332,Z2332⟩,Z3156⟩,⟨⟨(R u68 Z1031 68),Z5614,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u32 Z1642 32),Z6961,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),(R (R Z7776 u35 35) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4825,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u96 Z1232 96),Z5872,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2023,Z7217,Z2023,Z2023⟩,(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5158,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1390,(R (R Z6367 u35 35) u99 99),Z1390,Z1390⟩,⟨Z2188,Z7471,Z2188,Z2188⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5393,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1521 32),(R (R Z6588 u35 35) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),(R (R Z7652 u35 35) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3228⟩,⟨⟨(R Z1090 u81 81),Z5692,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u96 Z1658 96),(R (R Z7008 u35 35) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2550 113),Z7831,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩⟩,⟨⟨⟨Z320,Z5007,Z320,Z320⟩,⟨Z1284,Z6070,Z1284,Z1284⟩,⟨(R u48 Z2050 48),(R (R Z7248 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2866 u54 54)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5217,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1425 32),Z6424,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R (R Z7503 u35 35) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3052⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5459,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1559 96),Z6648,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z7689,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u118 Z1134 118),Z5730,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1843 u4 4) u35 35),Z7079,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3864,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1180,Z5801,Z1180,Z1180⟩,⟨Z1929,(R (R Z7137 u35 35) u99 99),Z1929,Z1929⟩,(R u113 Z2724 113)⟩,⟨⟨Z395,Z5071,Z395,Z395⟩,⟨Z1336,Z6192,Z1336,Z1336⟩,⟨(R (R Z2131 u73 73) u97 97),Z7413,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2962⟩,⟨⟨Z695,Z5280,Z695,Z695⟩,⟨Z1480,Z6496,Z1480,Z1480⟩,⟨Z2307,Z7565,Z2307,Z2307⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z1017,Z5563,Z1017,Z1017⟩,⟨(R u96 Z1606 96),Z6932,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),(R (R Z7735 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4760,(R u69 Z244 69),(R u69 Z244 69)⟩,⟨Z1199,Z5852,Z1199,Z1199⟩,⟨(R u118 Z1967 118),(R (R Z7193 u35 35) u99 99),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u118 Z2780 118)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5127,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1356,(R (R Z6316 u35 35) u99 99),Z1356,Z1356⟩,⟨Z2170,(R (R Z7444 u35 35) u99 99),Z2170,Z2170⟩,Z2994⟩,⟨⟨(R Z746 u11 11),Z5342,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1508,Z6564,Z1508,Z1508⟩,⟨Z2338,Z7615,Z2338,Z2338⟩,Z3165⟩,⟨⟨Z1042,Z5646,Z1042,Z1042⟩,⟨(R u96 Z1646 96),Z6975,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),(R (R Z7781 u35 35) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3531⟩⟩,⟨⟨⟨Z288,Z4869,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5943,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z7228,Z2027,Z2027⟩,Z2822⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5171,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u75 Z1398 75),Z6380,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R (R Z2211 u11 11) u35 35),Z7476,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,Z3031⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5401,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1531 32),(R (R Z6595 u35 35) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),(R (R Z7657 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3250⟩,⟨⟨Z1100,Z5700,Z1100,Z1100⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7018,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u118 (R u113 Z2554 113) 118),Z3654⟩⟩,⟨⟨⟨Z336,Z5053,Z336,Z336⟩,⟨(R (R Z1304 u73 73) u81 81),Z6098,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),(R (R Z7261 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u118 Z2882 118)⟩,⟨⟨(R u69 Z652 69),Z5242,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u32 Z1432 32),Z6448,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z7511,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3073⟩,⟨⟨(R u3 Z942 3),Z5505,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u32 Z1574 32),Z6664,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),(R (R Z7699 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u118 Z1140 118),Z5744,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1858,(R (R Z7086 u35 35) u99 99),Z1858,Z1858⟩,Z2672,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3876,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1186,Z5816,Z1186,Z1186⟩,⟨(R Z1945 u54 54),(R (R Z7142 u35 35) u99 99),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u118 Z2764 118)⟩,⟨⟨Z471,Z5091,Z471,Z471⟩,⟨Z1340,(R (R Z6200 u35 35) u99 99),Z1340,Z1340⟩,⟨Z2136,Z7424,Z2136,Z2136⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z714,Z5298,Z714,Z714⟩,⟨Z1484,Z6504,Z1484,Z1484⟩,⟨Z2313,Z7578,Z2313,Z2313⟩,Z3140⟩,⟨⟨Z1022,Z5582,Z1022,Z1022⟩,⟨(R u32 Z1628 32),Z6939,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),(R (R Z7740 u35 35) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3451⟩⟩,⟨⟨⟨Z263,Z4773,Z263,Z263⟩,⟨(R u32 Z1210 32),Z5862,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z7201,Z1977,Z1977⟩,(R u118 Z2784 118)⟩,⟨⟨(R u75 Z544 75),Z5139,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1360,Z6344,Z1360,Z1360⟩,⟨Z2179,(R (R Z7453 u35 35) u99 99),Z2179,Z2179⟩,Z2998⟩,⟨⟨(R u75 Z762 75),Z5368,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1512,(R (R Z6571 u35 35) u99 99),Z1512,Z1512⟩,⟨Z2343,Z7636,Z2343,Z2343⟩,(R Z3182 u54 54)⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5658,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1650 96),Z6985,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2484 112),(R (R Z7792 u35 35) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3540⟩⟩,⟨⟨⟨Z300,Z4902,Z300,Z300⟩,⟨(R u96 Z1247 96),Z6052,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z7232,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2834 u115 115)⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5185,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u75 Z1403 75),Z6400,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2228 75),Z7487,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3038⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5414,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1535 32),Z6604,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),Z7664,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3259⟩,⟨⟨(R Z1119 u54 54),Z5705,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1755,Z7068,Z1755,Z1755⟩,(R u113 Z2558 113),Z3672⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5058,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1311,Z6124,Z1311,Z1311⟩,⟨(R u112 Z2073 112),Z7269,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u69 Z659 69),Z5258,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1446 96),(R (R Z6458 u35 35) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R (R Z7522 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3080⟩,⟨⟨Z967,Z5531,Z967,Z967⟩,⟨(R u32 Z1578 32),Z6696,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R (R Z7704 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3337⟩,⟨⟨Z1151,Z5749,Z1151,Z1151⟩,⟨(R Z1865 u99 99),Z7110,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R Z2676 u115 115),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3880,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨Z1191,Z5830,Z1191,Z1191⟩,⟨(R u118 Z1953 118),Z7152,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u118 Z2771 118)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5104,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1347,Z6228,Z1347,Z1347⟩,⟨Z2156,Z7434,Z2156,Z2156⟩,Z2984⟩,⟨⟨Z720,Z5306,Z720,Z720⟩,⟨Z1498,Z6524,Z1498,Z1498⟩,⟨Z2319,Z7594,Z2319,Z2319⟩,Z3151⟩,⟨⟨(R u68 Z1027 68),Z5597,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u32 Z1634 32),Z6947,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2472 112),(R (R Z7772 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3460⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4805,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1218 32),Z5867,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,Z7208,Z1997,Z1997⟩,Z2795⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5144,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1375,Z6362,Z1375,Z1375⟩,⟨Z2184,(R (R Z7458 u35 35) u99 99),Z2184,Z2184⟩,Z3009⟩,⟨⟨Z777,Z5381,Z777,Z777⟩,⟨Z1516,(R (R Z6575 u35 35) u99 99),Z1516,Z1516⟩,⟨Z2347,Z7644,Z2347,Z2347⟩,(R u118 Z3193 118)⟩,⟨⟨(R u69 Z1076 69),Z5679,(R u69 Z1076 69),(R u69 Z1076 69)⟩,⟨(R u96 Z1654 96),(R (R Z7003 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2508 113),(R (R Z7796 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩,⟨⟨⟨Z309,Z4916,Z309,Z309⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6065 u35 35) u99 99),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2044 48),(R (R Z7239 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2839 u115 115)⟩,⟨⟨Z622,Z5192,Z622,Z622⟩,⟨Z1408,(R (R Z6414 u35 35) u99 99),Z1408,Z1408⟩,⟨(R u48 Z2243 48),(R (R Z7492 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3047 u115 115)⟩,⟨⟨Z924,Z5423,Z924,Z924⟩,⟨(R u96 Z1549 96),Z6628,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),Z7672,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3264⟩,⟨⟨(R u118 Z1128 118),Z5720,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7073 u35 35) u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2647,Z3708⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5062,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1315,(R (R Z6136 u35 35) u99 99),Z1315,Z1315⟩,⟨Z2083,Z7401,Z2083,Z2083⟩,(R u113 Z2934 113)⟩,⟨⟨Z671,Z5262,Z671,Z671⟩,⟨(R u96 Z1456 96),Z6472,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R (R Z7533 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3104⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5547,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1582 32),Z6710,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z7710,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3343⟩,⟨⟨Z1161,Z5760,Z1161,Z1161⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7118,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2680,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z3861,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1173,Z5787,Z1173,Z1173⟩,⟨(R Z1918 u97 97),Z7127,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u68 Z385 68),Z5068,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1330,Z6160,Z1330,Z1330⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7408,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z2946⟩,⟨⟨Z680,Z5267,Z680,Z680⟩,⟨Z1476,Z6490,Z1476,Z1476⟩,⟨Z2301,Z7539,Z2301,Z2301⟩,Z3121⟩,⟨⟨(R Z1014 u4 4),Z5559,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u96 Z1603 96),Z6895,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z7731,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4751,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨Z1196,Z5836,Z1196,Z1196⟩,⟨(R u118 Z1962 118),Z7190,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u118 Z2776 118)⟩,⟨⟨Z501,Z5118,Z501,Z501⟩,⟨Z1353,(R (R Z6313 u35 35) u99 99),Z1353,Z1353⟩,⟨Z2166,Z7441,Z2166,Z2166⟩,Z2989⟩,⟨⟨Z739,Z5332,Z739,Z739⟩,⟨Z1504,Z6548,Z1504,Z1504⟩,⟨Z2333,(R (R Z7602 u35 35) u99 99),Z2333,Z2333⟩,Z3157⟩,⟨⟨(R u68 Z1034 68),Z5624,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u96 Z1643 96),(R (R Z6962 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2477 112),(R (R Z7778 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4848,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u96 Z1235 96),Z5879,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u99 99),(R (R Z7218 u35 35) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨⟨Z565,Z5160,Z565,Z565⟩,⟨(R u75 Z1394 75),(R (R Z6368 u35 35) u99 99),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2189,Z7472,Z2189,Z2189⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5394,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1522 32),(R (R Z6590 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R (R Z7653 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3234⟩,⟨⟨Z1095,Z5694,Z1095,Z1095⟩,⟨Z1712,Z7013,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z7839,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5011,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨Z1293,Z6080,Z1293,Z1293⟩,⟨(R u112 Z2058 112),(R (R Z7257 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u118 Z2867 118)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5224,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1426 32),Z6428,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z7504,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3054⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5474,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1560 96),Z6650,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z7696,(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u118 Z1137 118),Z5731,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1844 u4 4),Z7081,(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z2669,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3873,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1181,Z5810,Z1181,Z1181⟩,⟨Z1931,(R (R Z7138 u35 35) u99 99),Z1931,Z1931⟩,(R u113 Z2725 113)⟩,⟨⟨(R u68 Z398 68),Z5072,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1337,(R (R Z6197 u35 35) u99 99),Z1337,Z1337⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7414 u35 35) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2965⟩,⟨⟨Z697,Z5284,Z697,Z697⟩,⟨Z1481,(R (R Z6498 u35 35) u99 99),Z1481,Z1481⟩,⟨Z2310,Z7568,Z2310,Z2310⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R u68 Z1018 68),Z5564,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u96 Z1607 96),Z6933,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R (R Z7737 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3436⟩⟩,⟨⟨⟨Z247,Z4761,Z247,Z247⟩,⟨Z1200,Z5857,Z1200,Z1200⟩,⟨(R u118 Z1969 118),Z7195,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u118 Z2781 118)⟩,⟨⟨(R Z508 u73 73),Z5133,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1357,Z6320,Z1357,Z1357⟩,⟨Z2171,Z7447,Z2171,Z2171⟩,Z2995⟩,⟨⟨(R Z747 u11 11),Z5343,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1509,Z6568,Z1509,Z1509⟩,⟨Z2340,Z7633,Z2340,Z2340⟩,(R Z3179 u54 54)⟩,⟨⟨Z1044,Z5649,Z1044,Z1044⟩,⟨(R u96 Z1647 96),Z6982,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),(R (R Z7784 u35 35) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3533⟩⟩,⟨⟨⟨Z289,Z4875,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5951,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u99 99),(R (R Z7229 u35 35) u99 99),(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z2823⟩,⟨⟨(R Z591 u4 4),Z5173,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u75 Z1400 75),Z6388,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R (R Z2214 u11 11) u35 35),Z7478,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,Z3032⟩,⟨⟨Z883,Z5410,Z883,Z883⟩,⟨(R u32 Z1532 32),(R (R Z6596 u35 35) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),(R (R Z7658 u35 35) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3252⟩,⟨⟨Z1101,Z5701,Z1101,Z1101⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7021,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u118 (R u113 Z2555 113) 118),Z3656⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5055,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6100,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R (R Z7262 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2891⟩,⟨⟨(R u69 Z653 69),Z5247,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u96 Z1440 96),Z6450,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z7512,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3075⟩,⟨⟨(R u3 Z944 3),Z5507,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u32 Z1575 32),Z6668,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R (R Z7701 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3331⟩,⟨⟨(R u118 Z1141 118),Z5745,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u68 Z1859 68),Z7088,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2673,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3877,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1187,Z5825,Z1187,Z1187⟩,⟨(R Z1948 u54 54),(R (R Z7143 u35 35) u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 Z2768 118)⟩,⟨⟨Z472,Z5095,Z472,Z472⟩,⟨Z1341,Z6208,Z1341,Z1341⟩,⟨Z2144,(R (R Z7425 u35 35) u99 99),Z2144,Z2144⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z716,Z5303,Z716,Z716⟩,⟨Z1485,Z6508,Z1485,Z1485⟩,⟨Z2314,(R (R Z7579 u35 35) u99 99),Z2314,Z2314⟩,Z3141⟩,⟨⟨(R u68 Z1023 68),Z5583,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u32 Z1629 32),Z6940,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z7747,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3452⟩⟩,⟨⟨⟨Z267,Z4775,Z267,Z267⟩,⟨(R u32 Z1212 32),Z5864,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1981,Z7205,Z1981,Z1981⟩,(R u118 Z2785 118)⟩,⟨⟨(R u75 Z545 75),Z5140,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1362,Z6348,Z1362,Z1362⟩,⟨Z2180,(R (R Z7454 u35 35) u99 99),Z2180,Z2180⟩,Z2999⟩,⟨⟨(R u75 Z763 75),Z5371,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1513,(R (R Z6572 u35 35) u99 99),Z1513,Z1513⟩,⟨Z2344,Z7640,Z2344,Z2344⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5661,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1651 96),(R (R Z6992 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2485 112),(R (R Z7793 u35 35) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4903,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1254,Z6054,Z1254,Z1254⟩,⟨(R u48 Z2038 48),Z7235,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2835 u115 115)⟩,⟨⟨(R u68 Z605 68),Z5186,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1404,Z6402,Z1404,Z1404⟩,⟨(R u75 Z2231 75),Z7488,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3041⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5416,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1546 96),Z6608,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),Z7665,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3260⟩,⟨⟨(R Z1121 u54 54),Z5706,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7070,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2628,Z3675⟩⟩,⟨⟨⟨Z353,Z5059,Z353,Z353⟩,⟨Z1312,Z6130,Z1312,Z1312⟩,⟨(R u112 Z2074 112),Z7275,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u113 Z2928 113)⟩,⟨⟨Z660,Z5259,Z660,Z660⟩,⟨(R u96 Z1450 96),(R (R Z6460 u35 35) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z7528,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3093⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5534,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1579 32),Z6700,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),Z7705,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3339⟩,⟨⟨Z1152,Z5750,Z1152,Z1152⟩,⟨Z1871,Z7111,Z1871,Z1871⟩,(R Z2677 u115 115),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3881,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1192,Z5831,Z1192,Z1192⟩,⟨Z1955,Z7157,Z1955,Z1955⟩,(R u118 Z2772 118)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5106,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1348,Z6230,Z1348,Z1348⟩,⟨Z2158,(R (R Z7435 u35 35) u99 99),Z2158,Z2158⟩,Z2985⟩,⟨⟨Z721,Z5309,Z721,Z721⟩,⟨Z1499,Z6528,Z1499,Z1499⟩,⟨Z2326,(R (R Z7597 u35 35) u99 99),Z2326,Z2326⟩,Z3152⟩,⟨⟨Z1028,Z5601,Z1028,Z1028⟩,⟨(R u32 Z1636 32),(R (R Z6950 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),(R (R Z7773 u35 35) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4806,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1219 32),Z5868,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2006,Z7212,Z2006,Z2006⟩,Z2796⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5145,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1381 u11 11),Z6364,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2185,(R (R Z7459 u35 35) u99 99),Z2185,Z2185⟩,Z3018⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5387,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1517,(R (R Z6576 u35 35) u99 99),Z1517,Z1517⟩,⟨(R u48 Z2349 48),Z7645,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3207⟩,⟨⟨(R u69 Z1082 69),Z5681,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨(R u96 Z1655 96),(R (R Z7005 u35 35) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2515 113),Z7807,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩,⟨⟨⟨Z310,Z4926,Z310,Z310⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6066 u35 35) u99 99),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2045 48),Z7240,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2840⟩,⟨⟨Z628,Z5197,Z628,Z628⟩,⟨(R u32 Z1419 32),(R (R Z6415 u35 35) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z7494,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3049 u115 115)⟩,⟨⟨Z927,Z5427,Z927,Z927⟩,⟨(R u96 Z1556 96),Z6632,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),Z7677,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u118 Z1130 118),Z5724,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1818,Z7075,Z1818,Z1818⟩,Z2648,Z3710⟩⟩,⟨⟨⟨Z377,Z5063,Z377,Z377⟩,⟨Z1316,Z6138,Z1316,Z1316⟩,⟨Z2084,(R (R Z7402 u35 35) u99 99),Z2084,Z2084⟩,(R u113 Z2936 113)⟩,⟨⟨Z676,Z5263,Z676,Z676⟩,⟨(R u96 Z1457 96),Z6480,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R (R Z7535 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3105⟩,⟨⟨Z989,Z5548,Z989,Z989⟩,⟨(R u96 Z1599 96),Z6712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z7711,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3392⟩,⟨⟨Z1162,Z5764,Z1162,Z1162⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7119 u35 35) u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u118 (R u113 Z2708 113) 118),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z185 68),Z3862,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1175,Z5788,Z1175,Z1175⟩,⟨Z1924,(R (R Z7128 u35 35) u99 99),Z1924,Z1924⟩,(R u113 Z2719 113)⟩,⟨⟨(R u68 Z391 68),Z5069,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1333,Z6168,Z1333,Z1333⟩,⟨Z2110,Z7409,Z2110,Z2110⟩,Z2958⟩,⟨⟨Z693,Z5272,Z693,Z693⟩,⟨Z1477,Z6492,Z1477,Z1477⟩,⟨Z2303,Z7545,Z2303,Z2303⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z1015 u4 4),Z5561,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u96 Z1604 96),Z6900,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R (R Z7733 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4754,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z1197,Z5837,Z1197,Z1197⟩,⟨Z1963,Z7191,Z1963,Z1963⟩,(R u118 Z2777 118)⟩,⟨⟨Z504,Z5119,Z504,Z504⟩,⟨Z1354,(R (R Z6314 u35 35) u99 99),Z1354,Z1354⟩,⟨Z2167,Z7442,Z2167,Z2167⟩,Z2991⟩,⟨⟨Z740,Z5336,Z740,Z740⟩,⟨Z1505,Z6556,Z1505,Z1505⟩,⟨Z2334,(R (R Z7603 u35 35) u99 99),Z2334,Z2334⟩,Z3158⟩,⟨⟨(R u68 Z1035 68),Z5644,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u96 Z1644 96),Z6964,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2478 112),(R (R Z7779 u35 35) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3515⟩⟩,⟨⟨⟨(R u69 Z283 69),Z4854,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1236 96),Z5930,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2025 u99 99),Z7220,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z5164,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨Z1395,Z6372,Z1395,Z1395⟩,⟨Z2192,Z7473,Z2192,Z2192⟩,Z3026⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5396,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1523 32),(R (R Z6591 u35 35) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R (R Z7654 u35 35) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3235⟩,⟨⟨Z1096,Z5697,Z1096,Z1096⟩,⟨Z1723,Z7015,Z1723,Z1723⟩,(R u113 Z2552 113),Z3620⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5028,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6090,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),(R (R Z7258 u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u118 Z2869 118)⟩,⟨⟨(R u69 Z646 69),Z5230,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u32 Z1430 32),Z6436,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z7505,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3055⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5484,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1561 96),Z6652,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),(R (R Z7697 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1138,Z5733,Z1138,Z1138⟩,⟨Z1856,Z7083,Z1856,Z1856⟩,Z2670,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3874,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1184,Z5813,Z1184,Z1184⟩,⟨Z1933,(R (R Z7139 u35 35) u99 99),Z1933,Z1933⟩,(R u113 Z2726 113)⟩,⟨⟨Z403,Z5077,Z403,Z403⟩,⟨Z1338,(R (R Z6198 u35 35) u99 99),Z1338,Z1338⟩,⟨(R (R Z2134 u73 73) u97 97),Z7417,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z702,Z5287,Z702,Z702⟩,⟨Z1482,(R (R Z6500 u35 35) u99 99),Z1482,Z1482⟩,⟨Z2311,(R (R Z7569 u35 35) u99 99),Z2311,Z2311⟩,Z3132⟩,⟨⟨Z1019,Z5565,Z1019,Z1019⟩,⟨(R u96 Z1608 96),Z6934,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R (R Z7738 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3437⟩⟩,⟨⟨⟨Z261,Z4763,Z261,Z261⟩,⟨(R u32 Z1203 32),Z5859,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1970 118),Z7196,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u118 Z2782 118)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5137,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1358,Z6328,Z1358,Z1358⟩,⟨Z2172,Z7450,Z2172,Z2172⟩,Z2996⟩,⟨⟨(R Z749 u11 11),Z5345,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1510,(R (R Z6569 u35 35) u99 99),Z1510,Z1510⟩,⟨Z2341,(R (R Z7634 u35 35) u99 99),Z2341,Z2341⟩,(R Z3180 u54 54)⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5651,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1648 96),(R (R Z6983 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),(R (R Z7786 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3534⟩⟩,⟨⟨⟨Z293,Z4882,Z293,Z293⟩,⟨(R u96 Z1244 96),Z6032,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2029 u99 99),Z7230,(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z2827⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5183,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨Z1401,Z6392,Z1401,Z1401⟩,⟨(R u75 Z2219 75),Z7483,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3035⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5411,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u32 Z1533 32),(R (R Z6598 u35 35) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),(R (R Z7659 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3254⟩,⟨⟨Z1103,Z5702,Z1103,Z1103⟩,⟨Z1749,Z7035,Z1749,Z1749⟩,(R u113 Z2556 113),Z3658⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5056,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z6112,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R (R Z7263 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 Z2921 113)⟩,⟨⟨Z654,Z5253,Z654,Z654⟩,⟨(R u96 Z1444 96),Z6452,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R (R Z7513 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3077⟩,⟨⟨(R u3 Z953 3),Z5508,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u32 Z1576 32),Z6672,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R (R Z7702 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3333⟩,⟨⟨Z1142,Z5746,Z1142,Z1142⟩,⟨(R u68 Z1860 68),(R (R Z7098 u35 35) u99 99),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2674,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3878,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1189,Z5827,Z1189,Z1189⟩,⟨(R Z1950 u54 54),(R (R Z7144 u35 35) u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u118 Z2769 118)⟩,⟨⟨Z475,Z5097,Z475,Z475⟩,⟨Z1342,Z6212,Z1342,Z1342⟩,⟨Z2145,Z7427,Z2145,Z2145⟩,Z2978⟩,⟨⟨Z718,Z5304,Z718,Z718⟩,⟨Z1486,Z6512,Z1486,Z1486⟩,⟨Z2315,(R (R Z7588 u35 35) u99 99),Z2315,Z2315⟩,Z3145⟩,⟨⟨Z1024,Z5585,Z1024,Z1024⟩,⟨(R u32 Z1632 32),Z6942,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2468 48),(R (R Z7769 u35 35) u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3455⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4779,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1215 32),Z5865,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1992,(R (R Z7206 u35 35) u99 99),Z1992,Z1992⟩,(R u118 Z2786 118)⟩,⟨⟨(R u75 Z548 75),Z5141,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1364,Z6356,Z1364,Z1364⟩,⟨Z2182,(R (R Z7455 u35 35) u99 99),Z2182,Z2182⟩,Z3005⟩,⟨⟨(R u75 Z767 75),Z5372,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1514,(R (R Z6573 u35 35) u99 99),Z1514,Z1514⟩,⟨Z2345,Z7642,Z2345,Z2345⟩,(R u118 Z3189 118)⟩,⟨⟨Z1070,Z5662,Z1070,Z1070⟩,⟨(R u96 Z1652 96),(R (R Z7001 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),(R (R Z7794 u35 35) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4904,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1255,Z6058,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z7236,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2836 u115 115)⟩,⟨⟨Z618,Z5189,Z618,Z618⟩,⟨(R u75 Z1405 75),Z6404,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2234 75),Z7489,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3044⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5417,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1547 96),Z6616,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),Z7666,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3261⟩,⟨⟨Z1122,Z5707,Z1122,Z1122⟩,⟨(R (R Z1761 u66 66) u97 97),Z7071,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2645,Z3677⟩⟩,⟨⟨⟨Z356,Z5060,Z356,Z356⟩,⟨Z1313,(R (R Z6133 u35 35) u99 99),Z1313,Z1313⟩,⟨(R u112 Z2076 112),Z7399,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u69 Z664 69),Z5260,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u96 Z1451 96),Z6464,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R (R Z7531 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3101⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5537,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1580 32),Z6704,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z7706,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3340⟩,⟨⟨Z1159,Z5751,Z1159,Z1159⟩,⟨Z1873,Z7115,Z1873,Z1873⟩,(R Z2678 u115 115),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3884,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1193,Z5832,Z1193,Z1193⟩,⟨(R u118 Z1956 118),Z7159,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u118 Z2773 118)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5107,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1350,Z6300,Z1350,Z1350⟩,⟨Z2159,Z7437,Z2159,Z2159⟩,Z2986⟩,⟨⟨Z723,Z5311,Z723,Z723⟩,⟨Z1501,Z6530,Z1501,Z1501⟩,⟨Z2327,(R (R Z7598 u35 35) u99 99),Z2327,Z2327⟩,Z3153⟩,⟨⟨(R u68 Z1029 68),Z5603,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u32 Z1638 32),Z6959,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2474 112),(R (R Z7774 u35 35) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4817,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1221 32),Z5870,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z7214,Z2017,Z2017⟩,Z2797⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5146,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1388,(R (R Z6365 u35 35) u99 99),Z1388,Z1388⟩,⟨Z2186,(R (R Z7460 u35 35) u99 99),Z2186,Z2186⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5388,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1518,(R (R Z6580 u35 35) u99 99),Z1518,Z1518⟩,⟨(R u48 Z2350 48),Z7649,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3211⟩,⟨⟨Z1083,Z5684,Z1083,Z1083⟩,⟨(R u96 Z1656 96),(R (R Z7006 u35 35) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7822,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3616⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4932,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6067 u35 35) u99 99),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),Z7241,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2864 u54 54)⟩,⟨⟨Z634,Z5203,Z634,Z634⟩,⟨(R u32 Z1420 32),(R (R Z6416 u35 35) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z7501,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3050 u115 115)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5430,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1557 96),Z6640,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),Z7686,(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u118 Z1131 118),Z5727,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1830,Z7076,Z1830,Z1830⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z3715⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5064,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1317,Z6142,Z1317,Z1317⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7403,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R u113 Z2937 113)⟩,⟨⟨Z677,Z5264,Z677,Z677⟩,⟨(R u96 Z1458 96),Z6482,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R (R Z7536 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3108⟩,⟨⟨Z993,Z5550,Z993,Z993⟩,⟨(R u96 Z1600 96),(R (R Z6892 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z7712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3393⟩,⟨⟨Z1163,Z5765,Z1163,Z1163⟩,⟨Z1899,Z7120,Z1899,Z1899⟩,(R u118 (R u113 Z2712 113) 118),Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31086 ok31086)
