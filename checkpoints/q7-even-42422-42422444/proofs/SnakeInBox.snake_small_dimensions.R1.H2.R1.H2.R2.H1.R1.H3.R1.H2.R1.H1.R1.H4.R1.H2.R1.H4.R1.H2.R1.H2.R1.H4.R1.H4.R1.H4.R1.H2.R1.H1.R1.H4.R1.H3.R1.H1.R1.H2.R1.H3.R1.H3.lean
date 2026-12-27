import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s11949 : Store4 := (node (node (node (node (node (lf 2113540) (lf 1548449) (lf 8043681215233716191248) (lf 84669643505690)) (node (lf 43432789811215) (lf 14363033746) (lf 882794046778015752) (lf 43432789811215)) (node (lf 34636696838159) (lf 1648386740299874350) (lf 891787497707831304) (lf 34636696838159)) (node (lf 105015105872015) (lf 3359007) (lf 693632416128122894) (lf 105015105872015))) (node (node (lf 2483200005) (lf 116561924366468) (lf 8043618169236979400728) (lf 891802894360690724)) (node (lf 29139004497941) (lf 14564384981) (lf 738678859104550926) (lf 29139004497941)) (node (lf 1315079681179164676) (lf 69827377979451) (lf 74774978379784) (lf 1315079681179164676)) (node (lf 12685058213) (lf 3547567) (lf 78073513754638) (lf 12685058213))) (node (node (lf 13355835527) (lf 14027399305) (lf 7379517370382741323804) (lf 891820483057057842)) (node (lf 7896026205551489900690) (lf 16980353243) (lf 88520752775190) (lf 7896026205551489900690)) (node (lf 100067236438150) (lf 3219847) (lf 76974001389580) (lf 100067236438150)) (node (lf 12685107355) (lf 3490145) (lf 107759522054164) (lf 12685107355))) (node (node (lf 10403029131) (lf 61028197556295) (lf 9371783745845017919518) (lf 107759522103364)) (node (lf 8043492070650799079562) (lf 106390194915959185433296928) (lf 107762945048644) (lf 8043492070650799079562)) (node (lf 1532077) (lf 3211535) (lf 7305793435686459179020) (lf 1532077)) (node (lf 17114325179) (lf 3416479) (lf 82471559774230) (lf 17114325179)))) (node (node (node (lf 1138823) (lf 2105529) (lf 6862891440528599253016) (lf 891797396802551834)) (node (lf 7600770206283894702214) (lf 1531274456747122708) (lf 725157614727577612) (lf 7600770206283894702214)) (node (lf 8191210140627843072142) (lf 1007667) (lf 675614714251886600) (lf 8191210140627843072142)) (node (lf 11879702697) (lf 3309861) (lf 891790796242960398) (lf 11879702697))) (node (node (lf 11074084997) (lf 179226167328839) (lf 7896134288639582126104) (lf 882796790993535014)) (node (lf 10182836931263069331460) (lf 14564270233) (lf 88520752545812) (lf 10182836931263069331460)) (node (lf 94569275629700) (lf 140754468700348) (lf 74774978576392) (lf 94569275629700)) (node (lf 12416639143) (lf 3293509) (lf 747682203089190932) (lf 12416639143))) (node (node (lf 1122313) (lf 1486237360290627659) (lf 9297996768450533867548) (lf 107760327360562)) (node (lf 84628054252200188107210772) (lf 14832738461) (lf 882794047985975322) (lf 84628054252200188107210772)) (node (lf 97318121824421) (lf 3318163) (lf 693631311784656908) (lf 97318121824421)) (node (lf 8389107741) (lf 3342701) (lf 108859839004692) (lf 8389107741))) (node (node (lf 1269899) (lf 122059751022790) (lf 7379508369780556333096) (lf 107760327704644)) (node (lf 8043618172539877081226) (lf 1826977) (lf 10805526638) (lf 8043618172539877081226)) (node (lf 11879686309) (lf 3277077) (lf 891789700221157388) (lf 11879686309)) (node (lf 12819226783) (lf 7600743184681767469072) (lf 82471560249366) (lf 12819226783)))) (node (node (node (lf 1089541) (lf 46734412161093) (lf 7379409281792660979736) (lf 747687701452734500)) (node (lf 9346855575561) (lf 1761367) (lf 738678858970333196) (lf 9346855575561)) (node (lf 270361) (lf 1736884) (lf 738665109035188232) (lf 270361)) (node (lf 11879653521) (lf 3309863) (lf 78073513263118) (lf 11879653521))) (node (node (lf 13221798021) (lf 1646665) (lf 8855148809891132719132) (lf 91266847490086)) (node (lf 1237015) (lf 14967070875) (lf 91270269943828) (lf 1237015)) (node (lf 1324087980348211239) (lf 1056893) (lf 639588121087950860) (lf 1324087980348211239)) (node (lf 3825541145) (lf 3227975) (lf 91267652698132) (lf 3825541145))) (node (node (lf 9740205143287027277828) (lf 1679437) (lf 9298140883638609985564) (lf 108859839004722)) (node (lf 50029859676187) (lf 14967070927) (lf 91270270042150) (lf 50029859676187)) (node (lf 12416524455) (lf 3449251) (lf 747674511205515276) (lf 12416524455)) (node (lf 12685058221) (lf 3408249) (lf 8188182548) (lf 12685058221))) (node (node (lf 6346382602072256233604) (lf 14027448521) (lf 9298140900131284402234) (lf 8188166218)) (node (lf 85837127663781805736280076) (lf 1777825) (lf 639585915219591176) (lf 85837127663781805736280076)) (node (lf 12684992653) (lf 3424537) (lf 78068681179150) (lf 12684992653)) (node (lf 516153) (lf 7379400270195359711248) (lf 747682203894595610) (lf 516153)))) (node (node (node (lf 4630585349) (lf 117111747289221) (lf 7379481339386699038744) (lf 891802890870865956)) (node (lf 7674638256168252833928) (lf 14430036119) (lf 882794047046451212) (lf 7674638256168252833928)) (node (lf 1319065) (lf 1693423836756377656) (lf 882780298319118344) (lf 1319065)) (node (lf 1378133375436881971) (lf 3350935) (lf 891790799732785166) (lf 1378133375436881971))) (node (node (lf 11208302727) (lf 14027399367) (lf 7379454319987958022172) (lf 891803993872318502)) (node (lf 1252047979033067543) (lf 6241820701) (lf 108862456250388) (lf 1252047979033067543)) (node (lf 161631833538599) (lf 2105597) (lf 891789696731086860) (lf 161631833538599)) (node (lf 12416622761) (lf 3342667) (lf 7248166932) (lf 12416622761))) (node (node (lf 7379454313395251101828) (lf 59928551661581) (lf 8043618172535514284062) (lf 7382859826)) (node (lf 1270064576834273307) (lf 14966972575) (lf 108862456250418) (lf 1270064576834273307)) (node (lf 11342749833) (lf 3178761) (lf 76970780409868) (lf 11342749833)) (node (lf 16980091053) (lf 3539321) (lf 882787994900512790) (lf 16980091053))) (node (node (lf 7527046286980775231620) (lf 16174948553) (lf 725156514947497992) (lf 7527046286980775231620)) (node (lf 1302559) (lf 1966248) (lf 639585922064695304) (lf 1302559)) (node (lf 61026049777679) (lf 3391773) (lf 78073513017358) (lf 61026049777679)) (node (lf 1564849) (lf 7379508356586416799760) (lf 747682208726433818) (lf 1564849))))) (node (node (node (node (lf 1106053) (lf 2105533) (lf 900799098364952592) (lf 84669777723418)) (node (lf 1216014782356914191) (lf 14631469202) (lf 891801246032773128) (lf 1216014782356914191)) (node (lf 86441664369572614550798350) (lf 1974385) (lf 74774038609928) (lf 86441664369572614550798350)) (node (lf 3288702993) (lf 3178789) (lf 747675606824828942) (lf 3288702993))) (node (node (lf 4630683653) (lf 1630279) (lf 7822320290746845429784) (lf 90168141365284)) (node (lf 46731190542357) (lf 14564384969) (lf 747686058359308302) (lf 46731190542357)) (node (lf 1315079681447600132) (lf 69827243499579) (lf 882780301943144456) (lf 1315079681447600132)) (node (lf 103366442524836) (lf 3178821) (lf 738672804676943892) (lf 103366442524836))) (node (node (lf 11208417415) (lf 14564270217) (lf 8043618171436002656284) (lf 107757106135090)) (node (lf 7896026205551489900678) (lf 14832804045) (lf 882794047717539862) (lf 7896026205551489900678)) (node (lf 1384489) (lf 3227907) (lf 675616913275142156) (lf 1384489)) (node (lf 104466222637210) (lf 3514795) (lf 107760327360532) (lf 104466222637210))) (node (node (lf 1155211) (lf 43435743043599) (lf 981871588239163422) (lf 107760327409732)) (node (lf 8043618172539944263826) (lf 1827037) (lf 108862456676422) (lf 8043618172539944263826)) (node (lf 102266259734666) (lf 3244303) (lf 882782497745174540) (lf 102266259734666)) (node (lf 12819292335) (lf 3506557) (lf 882787998524538902) (lf 12819292335)))) (node (node (node (lf 1204359) (lf 1450145) (lf 7379400274593406222360) (lf 84670583226394)) (node (lf 7600842263877932630150) (lf 1777877) (lf 88520081440780) (lf 7600842263877932630150)) (node (lf 1318945) (lf 16980287669) (lf 675614719083724808) (lf 1318945)) (node (lf 16174686383) (lf 3162407) (lf 78070292037646) (lf 16174686383))) (node (node (lf 13221568645) (lf 117661570236615) (lf 6862900449926877265948) (lf 891803990382493734)) (node (lf 10182981046451145187332) (lf 1794139) (lf 88521021014036) (lf 10182981046451145187332)) (node (lf 98967322140804) (lf 2089087) (lf 74774978854920) (lf 98967322140804)) (node (lf 12819292327) (lf 3342661) (lf 90163309215764) (lf 12819292327))) (node (node (lf 22541666230281) (lf 181424653697099) (lf 9371783744745506291740) (lf 108856617779250)) (node (lf 828750302635278472) (lf 8523604059) (lf 88521021800474) (lf 828750302635278472)) (node (lf 92919941079177) (lf 3326211) (lf 7231862344203410636812) (lf 92919941079177)) (node (lf 12685107381) (lf 3244399) (lf 8187887636) (lf 12685107381))) (node (node (lf 1155085) (lf 999913480378695822) (lf 7379508373079091216430) (lf 108859839037510)) (node (lf 1286173) (lf 1810649) (lf 630578715964833800) (lf 1286173)) (node (lf 11879686285) (lf 3211543) (lf 76974001831948) (lf 11879686285)) (node (lf 17114325167) (lf 7895891089861657165840) (lf 82471560265750) (lf 17114325167)))) (node (node (node (lf 872488965) (lf 1459208065542299652) (lf 7895918115857467949080) (lf 7231871364596804927524)) (node (lf 82209907429036952849072140) (lf 1777879) (lf 1157515273583230988) (lf 82209907429036952849072140)) (node (lf 270353) (lf 2080982) (lf 7231862342004387381256) (lf 270353)) (node (lf 16174686377) (lf 3326247) (lf 882783597256802318) (lf 16174686377))) (node (node (lf 882795696314450053) (lf 40136939708425) (lf 711654511084814364) (lf 91267652796454)) (node (lf 30238650343447) (lf 122060556427418) (lf 141298384551956) (lf 30238650343447)) (node (lf 1324087980348211239) (lf 1056889) (lf 738667307118788620) (lf 1324087980348211239)) (node (lf 8120639513) (lf 3342663) (lf 107756703334420) (lf 8120639513))) (node (node (lf 9740205152083657170948) (lf 59928551710789) (lf 9371927859933582409756) (lf 7248363570)) (node (lf 50031738724379) (lf 17114587355) (lf 882796797234806822) (lf 50031738724379)) (node (lf 11342766217) (lf 3482023) (lf 747674512145039372) (lf 11342766217)) (node (lf 12685058205) (lf 3424633) (lf 693636809342795798) (lf 12685058205))) (node (node (lf 7526974222789667537028) (lf 16174948559) (lf 9371927876426256826426) (lf 8188182602)) (node (lf 85837127663781805736230924) (lf 1712289) (lf 639585917232857096) (lf 85837127663781805736230924)) (node (lf 97318390243469) (lf 3522841) (lf 882783596853755918) (lf 97318390243469)) (node (lf 516145) (lf 8043483056850111528976) (lf 7231871359099246788634) (lf 516145)))) (node (node (node (lf 1409392645) (lf 116561924391109) (lf 7379508360984463310872) (lf 90164919943204)) (node (lf 10403111059) (lf 1761431) (lf 891801246301208588) (lf 10403111059)) (node (lf 1319057) (lf 1693423836756377656) (lf 891787497708077064) (lf 1319057)) (node (lf 1482805) (lf 3440961) (lf 78072708153358) (lf 1482805))) (node (node (lf 13355786375) (lf 14027399365) (lf 8043555121041219354652) (lf 91267652993062)) (node (lf 1252047979033116695) (lf 8389369885) (lf 10805133332) (lf 1252047979033116695)) (node (lf 100617059377319) (lf 2105585) (lf 76970780164108) (lf 100617059377319)) (node (lf 12416524441) (lf 3424597) (lf 7382384660) (lf 12416524441))) (node (node (lf 7379454317793767399558) (lf 120960239378628) (lf 8855274911780210950174) (lf 8188166194)) (node (lf 102815008792731) (lf 17114587295) (lf 10805133362) (lf 102815008792731)) (node (lf 12416524425) (lf 3211529) (lf 76973062111244) (lf 12416524425)) (node (lf 4228341791) (lf 3187075) (lf 891795194289471510) (lf 4228341791))) (node (node (lf 7527046286980976582788) (lf 16174948497) (lf 88519813005320) (lf 7527046286980976582788)) (node (lf 17044242358287) (lf 1638568) (lf 738665108095533064) (lf 17044242358287)) (node (lf 11879702695) (lf 3440925) (lf 675618012786769934) (lf 11879702695)) (node (lf 1564833) (lf 8043618164838932889616) (lf 882790193923768346) (lf 1564833))))) (node (node (node (node (lf 1138821) (lf 1515697) (lf 9298059812248247402512) (lf 882790196608270362)) (node (lf 1216014783430770703) (lf 14631485586) (lf 88519813447688) (lf 1216014783430770703)) (node (lf 122606218076303) (lf 16174948529) (lf 74774172827656) (lf 122606218076303)) (node (lf 7583703057) (lf 3195173) (lf 747675611656667150) (lf 7583703057))) (node (node (lf 4630814725) (lf 179225630408775) (lf 7896107267041817853976) (lf 90168141643812)) (node (lf 46732801155093) (lf 14564384921) (lf 88520215904270) (lf 46732801155093)) (node (lf 99517145063557) (lf 2072701) (lf 891787501197901832) (lf 99517145063557)) (node (lf 1499191) (lf 3195205) (lf 82466727706644) (lf 1499191))) (node (node (lf 13355901063) (lf 7969930299079227113608) (lf 8855274910680699322396) (lf 107759387836466)) (node (lf 13745439023113) (lf 16980353237) (lf 88520753365014) (lf 13745439023113)) (node (lf 22542605918217) (lf 3260675) (lf 675616918106980364) (lf 22542605918217)) (node (lf 8389107771) (lf 3195245) (lf 108856617779220) (lf 8389107771))) (node (node (lf 10403045515) (lf 61028197556239) (lf 9298140884738121613342) (lf 107759522381892)) (node (lf 8043618172539944263818) (lf 1827033) (lf 10805526602) (lf 8043618172539944263818)) (node (lf 1417261) (lf 3457297) (lf 882782500026875916) (lf 1417261)) (node (lf 12819292319) (lf 3383707) (lf 891795197779296278) (lf 12819292319)))) (node (node (node (lf 1204363) (lf 9445588753034933305504) (lf 8043483061248158040088) (lf 84670583504922)) (node (lf 7600842271574514024582) (lf 1810645) (lf 725162012774154252) (lf 7600842271574514024582)) (node (lf 270367) (lf 2064596) (lf 693629112761401352) (lf 270367)) (node (lf 11879686313) (lf 3211559) (lf 78072573739022) (lf 11879686313))) (node (node (lf 11074117765) (lf 117661167575174) (lf 7379409283991684235292) (lf 91264431570982)) (node (lf 10182981059645284720644) (lf 67626072629275) (lf 90170758299668) (lf 10182981059645284720644)) (node (lf 98967590576260) (lf 140754602934462) (lf 74774978871304) (lf 98967590576260)) (node (lf 12282290327) (lf 3162439) (lf 90168141053972) (lf 12282290327))) (node (node (lf 40134926082057) (lf 181425459003467) (lf 8855419025868775440412) (lf 108858899480626)) (node (lf 972878685320454294) (lf 6376087583) (lf 90170758414372) (lf 972878685320454294)) (node (lf 11342766245) (lf 3350935) (lf 747674507313201164) (lf 11342766245)) (node (lf 12685107357) (lf 3285391) (lf 7382859796) (lf 12685107357))) (node (node (lf 9887797121270329483268) (lf 7583965201) (lf 8855419042361449857082) (lf 108859839316038)) (node (lf 15944730714125) (lf 1810593) (lf 6051162634893771505672) (lf 15944730714125)) (node (lf 12684992677) (lf 3277079) (lf 76974002110476) (lf 12684992677)) (node (lf 17114325151) (lf 5829873768000938803216) (lf 738675004639838234) (lf 17114325151)))) (node (node (node (lf 1409359877) (lf 1459212463588810756) (lf 8043492068447412797464) (lf 747687706284572708)) (node (lf 79724190736521) (lf 1827031) (lf 747686058225090572) (lf 79724190736521)) (node (lf 1319071) (lf 2080950) (lf 747672308289945608) (lf 1319071)) (node (lf 16174686353) (lf 3277107) (lf 882783599672721422) (lf 16174686353))) (node (node (lf 9597689991) (lf 13490512069) (lf 9297870667660967264284) (lf 7305793449980110340134)) (node (lf 47830836387863) (lf 8389369947) (lf 10804936724) (lf 47830836387863)) (node (lf 161631296618535) (lf 1056881) (lf 76969169551372) (lf 161631296618535)) (node (lf 12416639157) (lf 3195211) (lf 108856349179924) (lf 12416639157))) (node (node (lf 6198790635083801870468) (lf 42336231399437) (lf 7379454321087469649950) (lf 7382581298)) (node (lf 50031738740763) (lf 17114587351) (lf 891803996489564198) (lf 50031738740763)) (node (lf 11879653541) (lf 3514795) (lf 882782497342373900) (lf 11879653541)) (node (lf 16980091061) (lf 3449251) (lf 693636813369327638) (lf 16980091061))) (node (node (lf 7527046280383705464964) (lf 14027448465) (lf 10805583892) (lf 8188182636)) (node (lf 121506572230797) (lf 9445732885817342951584) (lf 639585918843469832) (lf 121506572230797)) (node (lf 103915460010125) (lf 3244315) (lf 891790796242714638) (lf 103915460010125)) (node (lf 96718788214909369626001440) (lf 6862900443329807499280) (lf 747682207786909722) (lf 96718788214909369626001440)))) (node (node (node (lf 2483134469) (lf 112163609419908) (lf 7379517368183718068248) (lf 90167335862308)) (node (lf 1237139) (lf 5973385241) (lf 88520082276364) (lf 1237139)) (node (lf 1351717) (lf 8523849851) (lf 74771757154312) (lf 1351717)) (node (lf 29140480991253) (lf 3506497) (lf 78073513459726) (lf 29140480991253))) (node (node (lf 10134610055) (lf 14564270277) (lf 7379481341585722294300) (lf 91267653271590)) (node (lf 6715326495144419672198) (lf 14832853205) (lf 10805526548) (lf 6715326495144419672198)) (node (lf 95668787273862) (lf 3162371) (lf 76973061865484) (lf 95668787273862)) (node (lf 1531963) (lf 3318163) (lf 891820483057057812) (lf 1531963))) (node (node (lf 7379454317793767399556) (lf 120960239378572) (lf 837756400163045406) (lf 8188182578)) (node (lf 120409073901723) (lf 778329) (lf 10805411890) (lf 120409073901723)) (node (lf 6789194545579406164104) (lf 3244301) (lf 76973196328972) (lf 6789194545579406164104)) (node (lf 12819325111) (lf 3219847) (lf 82468338548758) (lf 12819325111))) (node (node (lf 1171471) (lf 14698602709) (lf 738678858701897736) (lf 1171471)) (node (lf 34636696870935) (lf 1639378441600868428) (lf 74770146295816) (lf 34636696870935)) (node (lf 97318524477583) (lf 3473693) (lf 675618016813301774) (lf 97318524477583)) (node (lf 2105535) (lf 7822320286348798918672) (lf 891797393312727066) (lf 2105535))))) (node (node (node (node (lf 1204357) (lf 1515681) (lf 5829873772398985314328) (lf 882790197547794458)) (node (lf 6420178585566483398790) (lf 1744981) (lf 88519813840904) (lf 6420178585566483398790)) (node (lf 8191210140627843104918) (lf 140753663295664) (lf 74774978134024) (lf 8191210140627843104918)) (node (lf 11879702701) (lf 3227941) (lf 882783596854001678) (lf 11879702701))) (node (node (lf 9463472261) (lf 179226167279687) (lf 8043681219631762702360) (lf 90168141660196)) (node (lf 46732801187861) (lf 14564368585) (lf 88520216494094) (lf 46732801187861)) (node (lf 98967590600869) (lf 14020102025499227422780) (lf 74774173270024) (lf 98967590600869)) (node (lf 30239992635415) (lf 3227973) (lf 882787994900283412) (lf 30239992635415))) (node (node (lf 13356032135) (lf 50033081294923) (lf 837755300651417628) (lf 107759522054194)) (node (lf 31337759301641) (lf 16980353229) (lf 88521021210650) (lf 31337759301641)) (node (lf 26940786647049) (lf 3293443) (lf 6125012663782550487052) (lf 26940786647049)) (node (lf 4094074909) (lf 3244397) (lf 108858899480596) (lf 4094074909))) (node (node (lf 1171595) (lf 61028197523471) (lf 9371927861033094037534) (lf 107760327688260)) (node (lf 8043618171440365453450) (lf 1827025) (lf 10805526636) (lf 8043618171440365453450)) (node (lf 59926403915789) (lf 3522833) (lf 882782500966400012) (lf 59926403915789)) (node (lf 17114325175) (lf 7379382255796850196496) (lf 82471559970838) (lf 17114325175)))) (node (node (node (lf 80273610948740) (lf 1613893) (lf 6862900447727854010392) (lf 84670583521306)) (node (lf 1187857) (lf 1745093) (lf 725164211797442572) (lf 1187857)) (node (lf 270365) (lf 2064564) (lf 693629117593239560) (lf 270365)) (node (lf 16174686381) (lf 3227943) (lf 78072707956750) (lf 16174686381))) (node (node (lf 13221601413) (lf 117661570228358) (lf 8043492070646436053020) (lf 91266713272358)) (node (lf 10182981059645553156100) (lf 14832853147) (lf 141298250317844) (lf 10182981059645553156100)) (node (lf 1368103) (lf 1056895) (lf 639588120282644492) (lf 1368103)) (node (lf 855785096552431766) (lf 3211591) (lf 91262820859924) (lf 855785096552431766))) (node (node (lf 9740061028098951421956) (lf 181425459019851) (lf 981870488727535644) (lf 108859033698354)) (node (lf 32437673631771) (lf 14967070935) (lf 882795697723179044) (lf 32437673631771)) (node (lf 11879653543) (lf 3416479) (lf 7231871351402665394188) (lf 11879653543)) (node (lf 16980091067) (lf 3252619) (lf 8188166164) (lf 16980091067))) (node (node (lf 9887797121271134789636) (lf 14027448525) (lf 981886981401952314) (lf 108859839332422)) (node (lf 85837127537679366701088780) (lf 1777873) (lf 7231754255613330292744) (lf 85837127537679366701088780)) (node (lf 11611185293) (lf 3408153) (lf 76974002126860) (lf 11611185293)) (node (lf 516157) (lf 6862891436130552741904) (lf 738675009471676442) (lf 516157)))) (node (node (node (lf 2483101701) (lf 1459212463857246212) (lf 7379454317788934766616) (lf 882795691481907236)) (node (lf 97316511015053) (lf 1761479) (lf 88520081686540) (lf 97316511015053)) (node (lf 1319069) (lf 1753270) (lf 747672313121783816) (lf 1319069)) (node (lf 3691421747) (lf 3309875) (lf 882783600478027790) (lf 3691421747))) (node (node (lf 10134560903) (lf 110514274869385) (lf 9371657643955939688476) (lf 882796794617561126)) (node (lf 47832447049751) (lf 6241869853) (lf 107762944606228) (lf 47832447049751)) (node (lf 161631833489447) (lf 2105599) (lf 882782497342128140) (lf 161631833489447)) (node (lf 12416639145) (lf 3244363) (lf 4966465556) (lf 12416639145))) (node (node (lf 7379382255801213173892) (lf 59928551710733) (lf 7379508364282998194206) (lf 8187887666)) (node (lf 1270064574955225115) (lf 17114587343) (lf 107762944606258) (lf 1270064574955225115)) (node (lf 12416524453) (lf 3547567) (lf 891789696731332620) (lf 12416524453)) (node (lf 12684992669) (lf 3506553) (lf 7231862349700968775702) (lf 12684992669))) (node (node (lf 7527046286980976582794) (lf 14027432137) (lf 10805583994) (lf 7527046286980976582794)) (node (lf 990895282853224602) (lf 1966280) (lf 639585921259388936) (lf 990895282853224602)) (node (lf 1433647) (lf 3375389) (lf 78072573493262) (lf 1433647)) (node (lf 1564857) (lf 7379409277394614468624) (lf 747682207921127450) (lf 1564857)))) (node (node (node (lf 4630618117) (lf 116561655931012) (lf 7379535382582227583000) (lf 882795695105933348)) (node (lf 1269907) (lf 8120901657) (lf 88520215658510) (lf 1269907)) (node (lf 1315075283132653572) (lf 69827377979483) (lf 74774173073416) (lf 1315075283132653572)) (node (lf 12416622757) (lf 3522881) (lf 78073513738254) (lf 12416622757))) (node (node (lf 11208351879) (lf 13490495625) (lf 7379508363183486566428) (lf 91267653287974)) (node (lf 7895918115861830975622) (lf 14832853197) (lf 738678859641421846) (lf 7895918115861830975622)) (node (lf 100066833784966) (lf 3195139) (lf 76973196083212) (lf 100066833784966)) (node (lf 67623924949019) (lf 3440993) (lf 107759387836436) (lf 67623924949019))) (node (node (lf 9597722763) (lf 1695823) (lf 9297996769550045495326) (lf 891820486546735172)) (node (lf 6862900449933387776138) (lf 729169) (lf 891820489163980868) (lf 6862900449933387776138)) (node (lf 12550791341) (lf 3326221) (lf 76974001635340) (lf 12550791341)) (node (lf 12819325087) (lf 3391869) (lf 82470754467862) (lf 12819325087))) (node (node (lf 25840603766799) (lf 14631485652) (lf 88519813251080) (lf 25840603766799)) (node (lf 34636696870927) (lf 1639378441399271468) (lf 882780298318872584) (lf 34636696870927)) (node (lf 11745419407) (lf 3490077) (lf 675618017618608142) (lf 11745419407)) (node (lf 1548473) (lf 7896107262643771342864) (lf 84667361804314) (lf 1548473))))))
set_option maxRecDepth 524288 in
private def p11949 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x80410581fb072611e4014849302660e441c583a90706085405381208727014c1c981308dc3050c1ed8499000e000c0088207022a080410581fb0232028c05083bd092600a423c80c5091a02fc1488299069a126a21fc04907b6126400882070236045c105811907e2102c025843907be05dc22081a50276057424a81250262122c21f8391014a1b02220c119022e102c08a842d000e000c05e8441016612321efc117022a10b408d83f10006001404386e087b7001c0018005040e046c08a811704160464018802b005e122c23c83db07e210b420580c50096123421c80bd02ba04ec1ef86e18dca10f21edc02b005e11e41ed81430dc10f6e015802f08f2122c018800700060014103811b022a0804105811907b60314050848d017a068c1fc845708d2057409d83df08d61b9603f848887b700ac017847900220f6a371c33d02191b8601780310dc21b8c24581fb0416081c10084930232068c24b819d08351b8e245820702360804050804b03460fe2370c48b040e080408c84170142068c23442a1836604420bac2a7054208b20b9c17302ea08320c3c13f03c606d40c346d98db21b7e36f826504ce192a36fc65504c6193a36ec2c106511b6e001812502791b662c7858904c2162a366c2cf0d991b5e12a82128dab0e9410a46d3808e08ba0b6c16d066e00b40e9812c85af0b5c19646d18466084a367c0c500a51ade0a986b68d9b0a8c1f046cb84ca093a364c03f082500e608d8119007200a40a580548853046c08a841382fe021a1f5c11b022a046421483eb0102104a04dc03701350dbe04e829b0501030e1b780c88183030400580c283fb05440d4813e830f07f40c343e183fa0f820e6c1fd03990bd60fe82f4841b07f410646c788e21192224c0d108910ef61de82148d8b025402b46c384c20d02360c3a9042911c623880cf08a1017e013805e8d7f00e400743998732085235ec16f005a04a2355c1430d55021607d8084807700ec00746bb80260d2235cc1ad02811ade01c813c8d6b1a6c11246b3857a0aca0c5c18b060d0ebe1d782248d630984125435f86be0ee2357c253042e093419fc28705560a0a037c0ed00de0cfc1a141d1850e0a020c3c1d1030e0832356c25704a615520c7c18f060d1aae0cd812a872b053409e419f876e09320abc157033e04aa03dc395068901de03d800500ed1aa601185aa8d3f035404243dd850e0f561cc8216879f0aac1e6c29105090f0e1e18282878f0a3c14083c3800e08821ddc39904250e8600a834484e709cc183439f829e04f21cec2ab049d08d611a822c87330e8c0004379855609321b6c0c5002a02e605c836d06890da600a833a869f00541a4406d812201b2181c233044d0bf6192830305f90cce0868679044d08de11b803b00ad0c6612b824a8227098c114410f86620d3a078c10f01e103be08780ee81e7043c079411186660c62049c1130125032608880c8864f0cc4193433b87320cea1afc39906bd0d761ea83ba86b70f341b4434b879e0f1a19fc3cf06b90cf61ee835a83eb0e740fa4001867a000219dc34b0001043619f80008207043408142a582320a9219cc11307850cde016869e8133046c04c4109822a0422083c115020d0c1e19d8306819b0464066432d866e0cb2194c3390651080e0fa83a1073d017e02f809500e907f60fe837904051a5e033817f007e02321a2c34500011a3e0bf803f028111ce352822488cf009410a43e5834a0a441f24461804a085a229c2ad049d112e09c834780020d1c1c843cb803a047a180c3cf07960c0221bc229075f00041d783dd067d0f9634c813886c700d434b431d863a11c202ec0fb010a0004347836280b70174001805a87c309dc15f82f487bf00f404342a5854a03321a6c34d026d0f0e0c2826d01250efe14c80be86ff0f0c1bf439b8736114c22580d5086d0e6e1cd846101a211ca1cdc0d3019e119a1a7c1c905760c9c1a783de870300d4033800e8137026c030800e86e30f541b84365873607d21a9c35306c90c6e1f2838085c30b8418d8351077d0ef61de812086cf05fc09e435786ae0d9a1bcc33b029a0be21b7c37907c20dba353c2270d4b085434dc3a3075912ce34d8136877b0e241d4c3bd07510dce1ab8372895f03141edc00100a60d6419e439387160d661ed8358869b0e4c1a6822687a7027c032800e87a30cdc16b82f481ef045c07b41cd822e07340ee820c81cb027c06f40e381ca003407143c1895e12b4106435186a20f4a1aac35507820b821b5c3dd06d50d3e1a783d106310dd61e783748927124c248820c8197046406544b1896212cc10646a3851e0a0a350c3cf06c50d0611283af06820ed4125469f80c605bc038436d879a0db234ec691049d0d0e1a180008d370e0c1c5420980be08221a4c001068f0d241a34699872608a41a6c34d07650d861ee83608d2f00ac00743b7879e0eda340c0010d02048a06cc0ed01b11a560bc8138841300bc00741fd866e08240fe8313062a0a6c0d740af81da006c057438387b60e0a101c3390412080c0d1830e872b0f341ca4693849a1a4600083b70d1f0f3c1a1468d84c21a2e12782290d1319e41da43a387b60e8a343c02f0d0b0a3c110468382420004340c38307b60cf233fc05f006a003a33ec05f001d19ee12982168cf30f741d7438d87ba0e3233bc2610451) (ReplayFast.packedGroup 6 0x7ec165832d0735033e08d811505e6082c06783f501a209b4183845a81a3045406780c901fa045c21580ff053e040415b810b02060e6c165835507ae0a82067c2ed04020ca408d8117019203441f78125088a09b408a810307360cbc16680fd021603bc15a80f301fd032606782f304160324183846c81930464067842108de040408b844302360fec08a84590216080417680c9065211c2080c0f108ed033e08a81010222033c087829f08c5043e08a8111019e040408781b308c5043e08880cf022a03c40988465022a043c231413184020bb4194412585e6082c183411185da080408b811106521142088c115022e10bc0ed8101038a113c0d9829f0662045c08d83f302160bcc08883d90406060c0c2843b031e1132081c2e903f60cb207fc115022e1174068844681df045408b80ee81fb045408b81190812034420740c9839206cc14f818502060d5c1b9820301fe03f419c80ed0191040e1ec811081e30ba40fd832d01e1040608a811702321054067840c81e706cc14f82e081e3045408b839b05da080419480f301e20c72079c115022e0c8c19086c681e3045408b831f01df112422f40df82a60bea063c22d04e208ba061c0190da102f6132869c816f00a41c040b5804e19fa059c1670795029e08a8119008a0efa01ec03d01110296118807e81470a5c11540a1894e0c242524039846600e2049c115023202741df408189ca0c2426d407b893a0c2424b404b8612139201cc11b022a045c08c80110006001c1ed8039005a012c1f883e707ee01ec05180a107fa0fe41858403080a06cc14f81c90576020413e840101a203c41bd83510221020608d811507ee04641f3811707e202fc1ff80b5097e130c1de807f82860bea03dc11b009604641f3811707e200e4013802d07b6001c00180050022081c100820b03f611ec23a84b7078201ec049827d00fe0ff415c829d014a046c08c83e7022e0fc40858081016e06c40a381c701920dc41b240a583de07c406180f28127046c08a83f7022e0fc4070840101a212aa03fc003040e00e410081fb041600b41e0802708f60044002804b07b612dc04981450962051c08d811507ee04641f380c7000e01ec23a811707e2042c13e83fd057202dc0e380f306fe07d40808413093d01ee08d811507ee04641f380bf07fe02d4254404b8072009c03d847b00fe012c1008207005a082c0fd83c107b612dc008808081270804103820b03f60f04040c11b022e00041dd838304a202cc08f407f807201ec1ed84b70232045c205811508220204067841f000a000c03f80110236057c03b8251077501fe08c81150822046c043841900fe127a040c119022e102c03d83db0022024c15c808081270e6425b408180f6046408b840b01de0df41a9837b06ba0ddc18d84ab022a1044003800500220a2416e82df0102040c0f980928103045408b80e109760aac08c841101021a7203dc03907b601ec00880050006001c0168027014a046408b840b017a029c1cc40bd840e080408c81a3083502de00083830236045c1dd812304a202ce0b28076814b120426780a5037a0d3c1cb800106b2014c0a1814509a604fc0d284d7033a0662052c119022a104408b840b01be107c06784c880f700e401383db000e000c08a8119014a1204062804b098602fc05e81a500f60a4424080c50986134c1a6829909bd029600880050006001c01c802d004e02cc08d8117067600041dd83ab0706094410a8077014a059409140b3840e046c08a81170416046423e80c5009612fc05e80b3085a10e40ae813b010e02dc21e40b38232045423e80c5097e02f402582070236082c05080b308d2115c0ae813b010e11ac05bc07f094102ce1038201034500e61ed8011040e046c08a81170402082c0fd8499029600e41fb842d0752115424580a1077a115c092849280f7046408a84228073052c1ed84990022081c08d81170402082c0fd848b007202dc1f8843f075211e4014807b000100e6245814b07b61264008811b022e00e41f880b30146125c20b86c1072d00e6245814b07b6126400882070402082c0fd8393075200e424a8133088210fc0d28479026200a41c5807b8746124a01cc14b0752122c1ed84990022081c08d8201041607ec08c807b08f200e402d8493077a0f7c09d844080f7122c0a58011087e02cc03d841c884706b405e441d882e125a1d1c3a3070608540528120882f02840cc43a9823604640a1804b00b611e20a5c3db0932001c00180110236045408b811907ce102c2088133016610740d6848d02960a44116849b05020a1c35282250006001408d811504be020404484888297004405c40b7800e001408a8117037a033c06f848e816704cc00181a50166050c09f40b38006001c08c8115034a02f424680b302660f6c24c8011016e052c092847909160314029841b067a029c36a40b78006001c08c8115034a02f424683db093200441038201041607ec249848b077a10441d480b7084a09f421180a70d050ef605180a1077902ce08a811908aa02cc20b43938006001408d8115072504ce09982fa8753046408a8411000e001408b80e1084e03442474133892a001c00181150232122c09981a5017a12340d384968267050c00180050236045408c86e107ce1044099839382ee01fc043848882670f6c24c8011040e)) (q (ReplayFast.packedGroup 6 0x5860b084ff002614da0b0c01b002a13ba02dc1cb00b5052e18882c5061d051e12c80c2826b099412a824a8213038408480e6818f0a440e88214809308bc0638048824b072c0ee411b85460112084c1df0211020e1478082823309d404c41178032007c2764115804a19ea072c64504aa194a060c6d3018e0b4402240bf85b607b419640b982d605ec0b140a78502052c1424039851e00e414040a18d3204d201cc0390371020e01c829c810300e40f4405b8072049202bc039030d013e01c8172809700e41f0404980720f42022c03905e9010610680398072094402d833b07720204053809f06f20ada01cc0a700b6027c15b82ab067601041dc80a1008a012c053809f056e0aac01c805b040d011601c84db04c6093a020c0a7013e0adc1558039009201a4111804f008900e601c804109b200e4020830909c5010602482910082002c14c404180920a4411a403d818a00f201cc0410072138c18484d8807302fc04080c1076e016c01c84a7017a13a201cc1190092046c0c0824f04be00e4184847e807300e4062836d010602e402b84a4817300e40d384a300af0a5c1f54041814e027c02480390236045408c806500ae02e40c0804104b6039404440c180b60d0a05cc049007212e4062848300560e0202bc0a700ca016c01c8057054a135405c81a709b1015e053809f01820122004c00900ad039612f805b0d39033e13084528193001c10c40c1852e0a6202dc05b00c6004402d8147014e058407240bf897a0c2425a405b80b602fc00d801d095902fe02d80bf0921016e02d82b50551016e024811b023208fc0ac805a817f008424540a9818a0e841ad80a8812300a4067407b855a1a4a024c081014e024403480c1017e0044024807a817f029c04880bf04a6137418484e68183029c048801f04aa02fe04f82b706860aac0cf40918122135a053c1fb0402070c17482ed05660322048c30909c1013e14780030441012608d8117009100e601c84c506121302026c01d0d0101261078072808b0ba408d811505e60a8201ec6e3009d00e6024811b022e136c0268497066e018c266803d094a011426c8263007201cc128824b077212d403ec021067500e624b8027005e11fc01c84d6807b011401e404d813a012402684a5014e00f2026c2bb0556012426d82e902360454179811900fa011426c826b04c6091412780c1017e0ed40d28043006e19e41c684d108fe04dc048804d044900f617482f300ce09a401e42bb85360a12026c04d07d10ae6011833a848b0a44024804503ea136201cc2f105e6088c1228038856f045408b806901c10aa623d80130915086610c8282809302740248309022a046414d80bf006e121a024c309056e027414d836f050e0c2414c84e100920aa41198398856f011427142b5802a006c23c425b890a031425d40e5822a045c072403d8236045401e420f841e0bcc176825a85530064011847a854b0ba408d811505e600fc150c269011106ee0dd82a4836b1b740da83288133064404c41d783ae058a14fc06302de058a0dac28d050504960da812483d30af416982f482d30a541424149857e0aca087c17b0292043a093c08703d2022a087c169024d014e0118359028a043c029429d80160a0400181b8815b031400a80ac85330a3c14041b98372087a126c255049908de0da830e837308843668282831f00543674181805608da02cc027012a00d402c415183720572055c35b015504ee13c818e8203040c01f81010282054409d4127824e1b6c0944141835606040a0419385ee0bec0c983068513007c19d41dd83ba070a139c3470d2907be19d826503dd047e259812080bf047c02f855884e30b5419641238336048a136c2f705f6064c13940f3825a0c44079830e848f0c242d8422d861216b2115c3090bcd061e1ca814d0256061c094420b80160a5c06bc3170626082c11740bb834e112a041c2970da501e614880ba80eb0944003800d00ea01e404780eb0106091c06b4217861218ea105c1e705ad081e131869c840b027c04e85d2840702742d241f584c61a2a0f9c09f0c090176131805c83e30cec13181ef8772092a0f5c3b90d6107a616c810683b7076c00f801b0b7d076e2b280230a79076630b80210b650726133817900b9071e01286a8824300840ce8120838b05142598120830b08cc0c24123864a048a0dec287086e0a4413f41b384ce10da0d8c1a90281061635a80c2812705fc04941838612187a0afc3090b31042e1848596819702540058007019503f611982248197042c07e805880ab032c02a414f802e008427f405f82ca017a066c1e9020d032e06580cd0552016207bc07100ea0b2407b414b85a21aca0a3c117023601c209dc14f0419048e09182ff06960e1a099c233077504c60f58314824b07741064111842e1a6c114410f804a0e8a036c01300d9026e013809a8217009c3624103807e0d9a080c067085103fe03386c88127010c35c4045808a024a07ec1bb019903ce0ec80f1858a0ca2077c28f0502038e003821e81ab07e410281ae81a70b4c19640d1852e0a12067c1590251032608a811701c603242658117022a038c0648309098d032606881170192033c06a811b022a034c1f68125086209b419a8119080e03c40858131086a0ad40e2832707c60d5414f843281a3032408b811505d2) (ReplayFast.packedGroup 6 0x1e406f80b304c2004a059c52d0ade040c35d826b0ce9004e03c80df002607aa03cc309037a001429481030ce2050c03c86630466172c0e5812080f3040c0a1868f034a05fc058814101be15ac04c80b300ca0a641c280f900f1028e051828701a60f3435341bd812608aa0c7c18f0749061e00b8506828f08cc0fb4127861219aa08cc1870d09041e130831881ef0eac0a3409980ce05fc01f8127023202640838696811b09640994087814609f4189406580ca00fc0468087023204f2051c141007e028c0fe8081008101c603881d301ed03a6184865e81a709f406940e181d20734070410785ce041a0c1c005019f034431083090c31009e34880ce800b0a8c002822d000a009c04f825b003a098434e82ad04121892013c20b04b500460bb8143004d00160c181bd0022001412d41bd8306096c031c26100c607aa00cc0110d7e006209cc139037a0a741c741c184a60612073c06702fe04040e081d701cd0a8e31383090c3904d63488134822f004433e81168307060c30b4245850a0a0c1488244853706b414d831680c70cec1d983b900c50a86003821c853b0cac180429784ce0eba135c14304d507de00f86d682d7094c0ef411b8612151204ac01f003616ca02ac0ed015100a6014806702de02540b5402780ce046c0138095013e01540fb81268503094c32d41f5803e07d213ac3090bc509be011801f0a7509a610b862c84cb0c24331425b8c360c24311424f8b160c242ce42378b52008c2f9417d82fa13f400b85aa82fb008411b401382fa004c00b802109d5092e12580250046168a125c5d70042169a03cc36b00f108b6011822d038d08f61848552803308f401280190a2108f630b80170a3108ee184866883430c2433a4191861218da0c4c1890321035e08e80d6822f045c0d0419f8032067a11cc58306121612084c3090c7d03d6030809f05c603d41578108846f0054288422f816a1402031c2610d62018c112413b85f604ec17c422184a616e2052c0a5075d0826129813683eb0cec1dc8255049a0cfc1ea41df84ca092a0e8c233002e0cec19983ab0522074412d41d984c607aa0dec31307ca0c5201dc027007505f600984ed002a14ca0a7c025029d054e181869b04b5038e0de83d481af00940ec4005800a020c147868504c2003c0be80e280c7094411881f4806f018c01b80d681930a640a986a280a708cc07e8053075901261198048803b032400e417d846209441a0415385220aac34640df807e0822051c03f02fa0e7a00ec01d029501262398225050e0ec414183b707390076024823903be002c13a826f04a600741348261030a028c0a980df048208ba0efc23904ea077c110420b84c207ae21b83cf0d39070e1e7824e803b082c00e411b80c6035e013800e809301242fc83090be1034614b80d10016035a024c04901930a3c0648081061a08f411d818700960f0c160811a809301240a5c607061217ea053c14b0651012611c8221004a012413480a704e904de19d81ea814f086c0a480a705220c4c069831703ce09fc0d7828d03fe0ca411b40a78cf219dc09b81c30ba9028e28783090a19012614b820b014e0a0402480a284eb1834184860084e308cc029426f8c1e0c2430142698c120c242fe40d1852e034c0684221844217ba0cbc3490d060e440cb421b874a0f140e240c1804a094c1ee80c082930a6c13440c9851e0324077821b059e0522050c26702f20282135c389016509a604e81e283db054c35b80df05f209040c5404b83da03bc1e3831305a6012a12fc1fd0345096e1198466834702040d18310848b0a1c3534227805600e209bc679071a089c052813680ff047c120807e847f090402242398bfe0c24305423585d60b9415981d4845f04f40c582f884430c242f6421d851e1a14071825104621b0a10cc231052203ba10ac015095d05b6137816c82370b3c08d42138612142a108c30909f106de0db81ae841f18ac106c3090c71081e18485ea832b07e40ca81268403098434e41fb850a098c155869c81e3073c07841f5800e08720f6c28f04fd07a601586be808f1ac43448676803b034414b80470501004e00d801d002613ea0d0c1a1003a004c28941a18a96005c277412383420102060c31102460c32042c2670109011e02380c0832f065c09b41e381a60a120f0c2990d460a4415581f4815b09440128681015a02a40b2821101d60144047807683bf00940eec34306760edc1d586ae811b0194046419183f206420eac28b052609fa0e5c385031f0cf40c741918322049a026c167009902b61d0835b01590716129867b042606ae14382310355034e189831703ce034a0bac0170389030615e8175018104ce00c81328183011c06040b980c602e208bc025022d020618681d506210126153828d052e08e418980810092002c14240518046031402841c38c06069c2fb413183c604c20d5c30d05fa0bda0d4c1ab03520102063c00b003208cc19d83330756031a0dcc2650d3e1b2a0cfc23304c20eba054c0150151033604480cd011500160068005007101b60b3825700d900260028008830f0b1c1944181854609dc14a830d058e01120bdc317062a078413840c9851e086c064821e82d3027c158816880a31b8c028417380360d120b6c2c30089050601f814082d705b407b416182c2008c00f801909d5))) (q (q (ReplayFast.packedGroup 6 0x98431480470a2a0614129862e808f016431480590c6218b4315862f04a6009413081490436030433c816703de08942a685830462011c05a405981a2085c0848069041a0c2402c8585005b0a3c0328007005901a60a48191041a009413083090c7a086c33c8677044a0a441188313062e0bec0f381b680b30a840f0404f8036060a025c22f0ae9011e03480ca808715dc02c850280630a3c032402d81060a3c342821f07a608d40c0804a8037006c01680430b6d00b601680d1003600c4023853d0b8e076c2df8255026e1732023c031008e006c017801b009e02a40b08257026e0cec2e080f70a09013e29b853f04a609840c280a909d5011e016801b008e16cc04a80c90b71011e01680d1003616ec2dc853504ae16d43618219008d006e068801b005b013c09881f9005a03cc02d829e809f00b40ab804f00ee04b40aa812280f7165c2d0859f09f209840e0405b80b605ea00fc26307660ee40e181128037006c036801b0062007c03d80b3061219b4054808706d2028a059c031003603a403dc01f0aae1904328825500f607d404f85fc80df0964037401b818e02cc018801b01860c24338856b04b20212063c01b0062198c18480b38036194c018801b0c86156412c80c3010b0cec1ea83bb079206aa00dc0b30062006c0ed80c7010a095409b81a0810b199413084370d3a0a44155827f050a0a1c00381f3010a066c07940c7861215b200dc0c7003602cc19d83c9075600c40e28257003604dc11d40c7818e008c064c33b0145031e05980310612159a059c031018e025405980e5026e1962059c0310166025435681370c0601ec32e40b3812a1ab409b80b30c8d031e04a855b0aaa1ab406380b30a91031e03d855e806300c4342828f043e09dc12e82c7061901be00d806e818709bc00d856280bb06fc02e40bd8b02026c2bf40b3813e077203bc02d00ed02be0f280e08073066c01c40ad84a601ea042c08502e5025604a85350046155200fc01f0a72008c2b0401f803e006c2de40a982b204ec04840a387560f240e2408786120344292408586b602ba002c01f04aa0a2407183b9000901de027812880db049c325406985de064a007c00f0005012608e8002803305b403b400585560922001c01900060012021c3090b95010618485c2800707b40018069029d000e036801900860104279800304461b6404f80850092161a042c003013e01b402180410b1e032400c406d8086162c020c0190006010403680430032000c111809f0a3a190c36f823308e60a1c032406d851e020c12f40438086000c00c80690422042c04f81d080d30a3c001809f00c9010e00180190082000c00c83090085019618680810369010e021809f0cc607442944043813e0a641488309036619ca020c263013e07aa01cc0eb0151000e001817d003a000c00c803909e6162c02080630b1d01062c3819f0b1d00e6001801900820cec1d983b90072098c032804301fa1922021c33b07720194290403980721952020c33b00820ee432a80650cb900e628e80390c85010614b8219036500e613380fc800701040058003008600e40a740438082010c00c8069010e01b404284f1018e15ca042c19d09ee15f42ca859b067604cc1d580ad010901b6043806900820064005806d018e0764293406d801607643304069808200640438069001601b2034c08700320104005829703660a4418481fb00d1021e0418040810b16540a3852e80db082c27a81d10b2501a629482330cc50106184804080cb098c229405d855a0362020c0410042061a020c019008215e4283833b076617441338297036603f4118829101de170a020c019008213e42d0810d067619e41dc859d0d62067c33b82510b2e0a441e3404180320cec1dc810d06c20d241cb8389003a06740908143027a04fc0bb81a5033206b4020805d037217aa020c673010a179a00cc0cf01a201042c4864b0b6a0084036806506760ee404f864f03be006432082530c990196325864f0dbe155c034809f0b6a008403281e9026a1902032c5570a360194326406d8b6a008432586510bfa0ab405e864e808303440af80d100820c2409385c90cde0084036865f0cda008412981ee80db00ac342825103de19ba032c31906be01b2020c30900820344292801706760ee406885c9033a1a0433681670ad219bc0ef825104a61a1c32f404181a2049a017c3090b910066017803880270c242f2400f80ca003c04f801d0032001404e800d0026050401f817f0d1e040c0d88189008202cc2af85350aba01ae156802104010196009800f0032156404e809f001a050401f817f0d1e040c0d881890166010200cc06b001e027404f8141020601e404c400f802601940518087001e019c00c820b0cb1003e08181430536004c06f825301ce003c05a80f90b76147c119818f018503e600980670032082a073c2530bbe150c13080b5030a142206fc01300ce006410586468147021c009806500ce00642ac8643016a028c28e408780d60194007c067007e003c03c803280cb0a6c0a080df02fe019c08183630132019405f808701cd004e009809f013a00340a0817f0d1e040c35b8101013202ce0b88163039e04941874013802601e60bf86b680270c2401f8013022e01e405982610a5a19a4051c233014502ce03c8013007e045c0f54013800a) (ReplayFast.packedGroup 6 0xcc11882fb05ee0c1400580150aba156c35682610221003e0088001001d004600080d10062190400280030056191a000c031000e013c18481a70022199c2e1819d009a05d42b380010a450046184803100060034008804f01a200bc00c866d0ada0a1c148800102a614aa004c031000a001c00180d100120c240d3801b04e60cec00f866e80370c2400180d10b2e16640068531000201ea004c0090062161c008858c801300c40688009001e1902008c003000a0322007c0050006034401340098006008c002c031009e0084012804101ae013a001c009000a001c0278003061200bc0a4801905260a1c14685e70b960a4414a8153008a069c03f8528801300140188264800b1954003804f000604bc0188643005e052400c8287051a034c1458291052a054c022851d04820bec17b826d0286056c0dd827b014200242c58035019a022400280bf0629000e068806c8003005400d81830002170c012800f0af1000600a80070036060c01080010006165a007c0170007001c00d818301a2000432f80230cc5000600080d10cd6000c000800f0bcd000e00180010ce605e413386730272069c32b4003800200542ce4001802a047400185910002007405e809b01ea069c08f814305f605a4121823e80070474000801d00c200a4010802306760042000c0d10042001c00182b90002004413880c90a55000e00a82b90022008c001401187560ee4008866c802f006c0c180d10062005c2e885c90b86172c00c802504c2173c14882290cf2086a00bc017061216ea00bc01701a2006c0c1802d0072171401785c7050e094c08a80c1074e059c1db853903be00da01cc01b030600b401c8261004a00640178291050e0c24110811080730c242db402d80620c242d940178062006c0c1801701a200e42e4802d0b8500e606883090b6a0c2401885b30036060c00b802d846600cc069802e800f001c016810f029a0bec17c8279060d009e064864c8047098c0134007800e0c2401886290b5e09a401180c90c5d00160028058806f0014025401f800a007a019c005048900be0028064805700141054029800a00ea013c00503d5006600281e2802b001405a4011800a1aba006c00503e9001e0188637001a18540088006801b0014018863701a218e41348025001a154c00a81d904710036018863704d2009419d800504aa0ee41d5824d067e1182003c0d10c7209a428b800d000d005600280b5001a145a008c011004616c2008c005016e08e419d83b90c7e18f40b58268801f001401b400d833e18fa003c0310c6d001600d8183000a001c00c80628017006c097815d02a207fc053830e800f001c00d809f003a003400280d10b6e194c32a81c700ae192c0e4824f069200041c482710a3a0214005825104b2050c02f400d800a006c0e380d106760eac1e4800f001a1944056864c801f071432c400d800a006c0e38137004e0a02002c01b0306015c0038005034e047c0a1800b800e04bc02b80b1001a0be417d813b04f2062c183816301aa05ea002c057000e002c00783090062170c01285d10392172c012819f04c2065c09b83af000a050c129823100861502007c01b013e0072005c309000e015c0078021033a034400a8033034e02c4005866f04e6047c0ba80bb0b320044043401581a21a040b3866c801f03440174007800e00ac0078046800f00fc123803f0056001c0c18047002a008c01c4015802a09a401e8029047a0d0c1ba833b0772017431e81070c7d00a602b834306ea1a8404f816f005208e407d807503e100f61848516807300c40c8401584d2027c01885f3046e03242fa4007806200ac023809f007a00e40c180070a8e02342fa40078466001c2a880150776094c134400780ae001c02a86ab042900e602381830466005402b8007001a012410a83bb02860944095803900e5012602b8233011e014201ec01500ae00ac04f80070c2617cc024854f02de04b402d8129011e050c01e405b813e001c00680708093005402b805501da066c0248287062100fe0158047001e18442d7803f0a2a027c2f880150c66016c318403f807e027c2f885af0c5e056404886bd02ca01bc2a6403f806218a2007c03f001d018e01885b2808f011c068820e808f00fc0c1401980c600c4068811d00ce006400780468033006431a406781a203a402b81a7013e008408f8143028a08ec02b80b1001600340a583090392165c29182fb05f20904183818b0329018e04f80d1004200c42fd86410c92191c013864280af027400d80310496015c018827500ae08ac02b833b06120eac1e481c50bd1015e01885d9040a080c031802300ae1782031c0d10bb5016e013826880b306bc06a80ae80af177c01385dc80630a3c18680310102001c08c4049818a02ac1d040038036093c0c180030b2215c4035858e8007000c11c8183049e0c242bc85a1004209840528196807f001c0058056806703442b4402d830600ae0158019809200b4024801900f20474081803f0282024c04c803307a5006608e804902fe00fc0d8868f00ce00640d481710346058c078805b061d0066081803f00ce05fc04980970312063405c80ff0116027c06e810501b60a0c0ea80188057034402c86310c5618b4023802b0a2a005c031402b80b218c4315862d008e00ac10e8226808f0164318862b0c5a)) (q (ReplayFast.packedGroup 2 0xc42f14007801200040018007002a003408d4007801200041038009009e001c00280010006098400b80530425002600b804f0042000c002802b000205242ef4005800a000406881490025001600080d10292176a000c00f0022001c001800d001200c40008005005e0064143828d0516034c1488295008a) (ReplayFast.packedGroup 1 0x1402780030002007c03e80168003001c0008009029215ea004c001061205242bf40078292002400380010612))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11949 : (runProg 5 (evenMask 217) (s11949,get4 s11949 0) p11949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h74 h85 h89 h105 h114 h116 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u122 (R u116 Z3080 116) 122) 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s11949 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u96 Z1650 96),Z4863,(R (R Z7439 u89 89) u118 118)⟩,⟨Z309,(R (R u105 (R Z2133 u97 97) 105) u121 121),Z5990,Z309⟩,⟨Z741,(R (R Z2813 u51 51) u53 53),(R Z6755 u74 74),Z741⟩,⟨Z1191,Z3460,(R Z7081 u125 125),Z1191⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1763 u97 97) u114 114),Z5007,(R Z7538 u125 125)⟩,⟨Z471,(R u112 Z2269 112),Z6114,Z471⟩,⟨(R (R Z907 u17 17) u50 50),Z3109,(R (R Z6838 u89 89) u125 125),(R (R Z907 u17 17) u50 50)⟩,⟨(R u122 Z1351 122),Z3620,(R (R Z7169 u119 119) u125 125),(R u122 Z1351 122)⟩⟩,⟨⟨(R u65 Z127 65),(R u116 Z1863 116),Z5128,(R Z7688 u89 89)⟩,⟨Z561,(R u112 Z2377 112),(R Z6250 u89 89),Z561⟩,⟨(R (R Z988 u81 81) u115 115),Z3320,(R (R Z6916 u74 74) u125 125),(R (R Z988 u81 81) u115 115)⟩,⟨(R u85 Z1500 85),Z3762,(R (R Z7253 u74 74) u119 119),(R u85 Z1500 85)⟩⟩,⟨⟨(R u65 Z225 65),Z1989,Z5267,(R (R Z7744 u101 101) u119 119)⟩,⟨Z666,(R u48 Z2471 48),(R Z6566 u125 125),Z666⟩,⟨(R u117 (R u85 Z1077 85) 117),Z3384,Z6992,(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u96 Z1602 96),Z3875,(R (R Z7352 u89 89) u125 125),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u96 Z1654 96),Z4910,(R Z7460 u125 125)⟩,⟨Z348,(R (R Z2159 u41 41) u58 58),Z6030,Z348⟩,⟨Z775,(R u57 (R u49 Z2911 49) 57),(R Z6768 u89 89),Z775⟩,⟨(R u96 Z1232 96),Z3495,(R Z7119 u89 89),(R u96 Z1232 96)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1791 u3 3) u33 33) u51 51),Z5030,(R Z7578 u89 89)⟩,⟨(R Z480 u9 9),(R u112 Z2286 112),(R Z6170 u74 74),(R Z480 u9 9)⟩,⟨(R (R Z932 u81 81) u114 114),(R (R Z3208 u118 118) u125 125),(R (R Z6862 u101 101) u125 125),(R (R Z932 u81 81) u114 114)⟩,⟨(R u123 Z1395 123),Z3639,(R Z7189 u74 74),(R u123 Z1395 123)⟩⟩,⟨⟨Z141,(R (R Z1893 u5 5) u33 33),Z5146,(R (R Z7696 u89 89) u125 125)⟩,⟨Z588,(R u112 Z2389 112),Z6310,Z588⟩,⟨Z1016,Z3326,(R Z6935 u89 89),Z1016⟩,⟨(R u32 Z1535 32),Z3817,(R (R Z7264 u74 74) u125 125),(R u32 Z1535 32)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R (R Z2024 u101 101) u119 119),Z5342,(R (R Z7765 u119 119) u125 125)⟩,⟨Z670,(R u112 Z2476 112),(R (R Z6698 u119 119) u125 125),Z670⟩,⟨(R u85 Z1122 85),Z3417,(R Z7008 u125 125),(R u85 Z1122 85)⟩,⟨(R u96 Z1606 96),Z4743,(R (R Z7391 u118 118) u125 125),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨Z35,Z1723,Z4927,(R Z7490 u89 89)⟩,⟨Z354,Z2189,Z6046,Z354⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R u122 (R (R Z2996 u114 114) u121 121) 122) u124 124),(R Z6795 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1244 96),Z3505,(R (R Z7127 u89 89) u125 125),(R u96 Z1244 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1818,Z5069,(R (R Z7584 u89 89) u119 119)⟩,⟨Z512,(R u105 Z2334 105),(R Z6182 u74 74),Z512⟩,⟨(R (R Z957 u3 3) u17 17),(R u48 (R u32 Z3280 32) 48),(R Z6900 u125 125),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1430 32),Z3645,(R (R Z7226 u74 74) u125 125),(R u32 Z1430 32)⟩⟩,⟨⟨(R Z163 u3 3),Z1924,Z5185,(R (R Z7704 u89 89) u125 125)⟩,⟨Z622,(R u112 Z2429 112),(R Z6406 u89 89),Z622⟩,⟨(R u116 Z1024 116),Z3333,(R Z6966 u118 118),(R u116 Z1024 116)⟩,⟨(R u96 Z1556 96),Z3859,(R (R (R Z7289 u74 74) u119 119) u125 125),(R u96 Z1556 96)⟩⟩,⟨⟨Z294,(R u112 Z2061 112),Z5745,(R (R (R Z7811 u101 101) u118 118) u125 125)⟩,⟨Z695,(R u112 Z2483 112),(R Z6731 u74 74),Z695⟩,⟨(R u85 Z1129 85),Z3434,(R (R Z7042 u74 74) u89 89),(R u85 Z1129 85)⟩,⟨(R u32 Z1628 32),Z4758,(R Z7412 u89 89),(R u32 Z1628 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1756,Z4969,(R Z7513 u89 89)⟩,⟨Z405,(R u105 Z2230 105),Z6062,Z405⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R Z3075 u58 58) u59 59),(R Z6829 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1275 u9 9) u17 17),Z3613,(R Z7144 u125 125),(R (R Z1275 u9 9) u17 17)⟩⟩,⟨⟨(R u65 Z117 65),(R u116 Z1850 116),Z5078,(R Z7604 u125 125)⟩,⟨(R (R Z536 u3 3) u9 9),(R u48 Z2361 48),(R Z6198 u74 74),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 (R u96 Z3306 96) 112),(R Z6908 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1450 96),Z3670,(R (R (R Z7243 u74 74) u89 89) u118 118),(R u96 Z1450 96)⟩⟩,⟨⟨Z190,Z1943,Z5263,(R (R (R Z7723 u89 89) u118 118) u119 119)⟩,⟨(R (R Z643 u5 5) u9 9),(R u112 Z2436 112),(R Z6498 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u116 Z1031 116),Z3351,(R (R Z6984 u89 89) u101 101),(R u116 Z1031 116)⟩,⟨(R u96 Z1560 96),Z3864,(R Z7343 u89 89),(R u96 Z1560 96)⟩⟩,⟨⟨Z298,(R u112 Z2073 112),Z5954,Z298⟩,⟨Z724,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R Z6747 u125 125),Z724⟩,⟨Z1167,Z3452,(R (R Z7052 u74 74) u125 125),Z1167⟩,⟨(R u96 Z1645 96),Z4828,(R Z7422 u125 125),(R u96 Z1645 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1651 96),(R Z4865 u124 124),(R (R Z7440 u89 89) u119 119)⟩,⟨(R (R Z322 u3 3) u5 5),(R (R u105 (R Z2134 u97 97) 105) u121 121),Z5994,(R (R Z322 u3 3) u5 5)⟩,⟨Z748,Z2840,(R (R Z6759 u74 74) u118 118),Z748⟩,⟨(R u32 Z1215 32),Z3488,(R Z7096 u89 89),(R u32 Z1215 32)⟩⟩,⟨⟨(R u1 Z44 1),Z1765,Z5014,(R (R Z7545 u101 101) u125 125)⟩,⟨Z472,(R u112 Z2273 112),Z6118,Z472⟩,⟨(R (R Z908 u17 17) u50 50),Z3121,(R Z6847 u125 125),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1354 u74 74) u89 89),Z3632,(R Z7174 u74 74),(R (R Z1354 u74 74) u89 89)⟩⟩,⟨⟨(R u65 Z128 65),(R u116 Z1864 116),Z5143,(R (R Z7689 u89 89) u101 101)⟩,⟨Z563,(R u112 Z2385 112),Z6254,Z563⟩,⟨Z989,Z3321,(R Z6921 u89 89),Z989⟩,⟨(R (R Z1515 u89 89) u125 125),Z3763,(R (R Z7256 u74 74) u125 125),(R (R Z1515 u89 89) u125 125)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z1990,(R Z5304 u124 124),(R (R Z7747 u101 101) u125 125)⟩,⟨Z667,(R u112 Z2472 112),(R Z6598 u125 125),Z667⟩,⟨(R u85 (R Z1089 u81 81) 85),Z3385,(R Z6993 u101 101),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u96 Z1603 96),Z3878,(R Z7361 u125 125),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1655 96),Z4911,(R (R Z7467 u101 101) u125 125)⟩,⟨Z349,(R u122 (R u105 Z2165 105) 122),(R Z6034 u74 74),Z349⟩,⟨Z777,(R u122 Z2991 122),(R Z6778 u125 125),Z777⟩,⟨(R u96 Z1236 96),Z3498,(R (R Z7120 u89 89) u101 101),(R u96 Z1236 96)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1812 u97 97) u115 115),Z5062,(R Z7579 u89 89)⟩,⟨(R Z481 u9 9),Z2295,(R Z6174 u74 74),(R Z481 u9 9)⟩,⟨(R (R Z933 u81 81) u114 114),Z3211,(R (R Z6877 u118 118) u125 125),(R (R Z933 u81 81) u114 114)⟩,⟨(R u123 Z1404 123),Z3641,(R (R Z7204 u74 74) u89 89),(R u123 Z1404 123)⟩⟩,⟨⟨Z158,(R (R (R Z1894 u5 5) u33 33) u53 53),Z5147,(R (R Z7697 u89 89) u101 101)⟩,⟨(R Z612 u74 74),(R u48 Z2404 48),(R Z6346 u125 125),(R Z612 u74 74)⟩,⟨Z1018,Z3327,Z6949,Z1018⟩,⟨(R u96 Z1546 96),Z3821,(R (R (R Z7271 u74 74) u101 101) u125 125),(R u96 Z1546 96)⟩⟩,⟨⟨Z247,(R Z2025 u101 101),Z5511,(R (R Z7775 u101 101) u125 125)⟩,⟨Z671,(R u112 Z2477 112),(R Z6714 u74 74),Z671⟩,⟨(R u85 Z1124 85),Z3424,(R (R Z7015 u101 101) u125 125),(R u85 Z1124 85)⟩,⟨(R u96 Z1607 96),Z4745,(R (R Z7394 u119 119) u125 125),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1735 u33 33) u50 50),Z4931,Z7491⟩,⟨Z377,(R u123 (R u105 Z2218 105) 123),Z6048,Z377⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R u123 (R (R Z3046 u115 115) u121 121) 123) u124 124),Z6796,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1245 96),Z3506,(R Z7129 u101 101),(R u96 Z1245 96)⟩⟩,⟨⟨(R Z87 u74 74),Z1822,(R Z5070 u124 124),(R (R Z7587 u89 89) u125 125)⟩,⟨Z518,(R (R Z2345 u101 101) u125 125),(R Z6184 u74 74),Z518⟩,⟨(R (R Z958 u17 17) u51 51),(R u48 (R u32 Z3283 32) 48),(R Z6903 u74 74),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1432 32),Z3651,(R (R Z7238 u74 74) u89 89),(R u32 Z1432 32)⟩⟩,⟨⟨(R Z165 u3 3),Z1930,Z5186,(R (R (R Z7707 u89 89) u101 101) u118 118)⟩,⟨Z628,(R u112 Z2430 112),Z6410,Z628⟩,⟨(R u116 Z1025 116),Z3335,(R Z6970 u125 125),(R u116 Z1025 116)⟩,⟨(R u96 Z1557 96),Z3860,(R Z7296 u89 89),(R u96 Z1557 96)⟩⟩,⟨⟨Z295,(R u112 Z2064 112),Z5746,(R (R (R Z7814 u101 101) u119 119) u125 125)⟩,⟨Z697,(R u112 Z2485 112),(R Z6737 u89 89),Z697⟩,⟨Z1133,Z3439,(R Z7043 u74 74),Z1133⟩,⟨(R u32 Z1629 32),Z4763,Z7413,(R u32 Z1629 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1759 u97 97) u114 114),Z4981,(R (R Z7514 u89 89) u101 101)⟩,⟨(R u65 Z443 65),(R u123 (R u105 Z2231 105) 123),Z6066,(R u65 Z443 65)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z3078 u52 52) u58 58),(R Z6830 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1307,Z3616,(R (R Z7148 u101 101) u119 119),Z1307⟩⟩,⟨⟨(R u65 Z118 65),(R u116 Z1856 116),Z5097,(R (R Z7611 u101 101) u125 125)⟩,⟨(R (R Z538 u3 3) u9 9),(R u48 Z2364 48),(R (R Z6202 u74 74) u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨Z967,(R u112 (R u96 Z3310 96) 112),(R (R Z6909 u74 74) u101 101),Z967⟩,⟨(R u96 Z1456 96),Z3710,(R (R (R Z7244 u74 74) u89 89) u119 119),(R u96 Z1456 96)⟩⟩,⟨⟨Z192,(R (R Z1971 u101 101) u118 118),Z5264,(R (R (R Z7726 u89 89) u118 118) u125 125)⟩,⟨Z647,(R u112 Z2437 112),(R (R Z6502 u89 89) u101 101),Z647⟩,⟨(R u116 Z1035 116),Z3352,(R (R Z6987 u89 89) u118 118),(R u116 Z1035 116)⟩,⟨(R u32 Z1575 32),Z3866,(R Z7344 u89 89),(R u32 Z1575 32)⟩⟩,⟨⟨Z299,(R u112 Z2076 112),(R Z5962 u74 74),Z299⟩,⟨Z735,(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R Z6750 u74 74),Z735⟩,⟨(R u85 Z1175 85),Z3454,(R Z7057 u89 89),(R u85 Z1175 85)⟩,⟨(R u96 Z1646 96),Z4854,(R Z7434 u89 89),(R u96 Z1646 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1652 96),Z4866,(R Z7448 u118 118)⟩,⟨(R (R Z326 u3 3) u5 5),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z5998 u101 101),(R (R Z326 u3 3) u5 5)⟩,⟨Z765,(R u116 Z2885 116),(R (R Z6760 u74 74) u119 119),Z765⟩,⟨(R u32 Z1221 32),Z3489,(R Z7106 u125 125),(R u32 Z1221 32)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1788 u3 3) u33 33) u51 51),Z5015,(R (R Z7560 u118 118) u125 125)⟩,⟨Z475,(R u112 Z2275 112),(R Z6126 u89 89),Z475⟩,⟨Z923,Z3158,(R Z6855 u125 125),Z923⟩,⟨Z1360,Z3633,(R (R Z7177 u74 74) u89 89),Z1360⟩⟩,⟨⟨(R u65 Z129 65),Z1866,Z5144,(R (R Z7692 u89 89) u118 118)⟩,⟨Z567,(R u112 Z2386 112),(R Z6290 u125 125),Z567⟩,⟨Z992,Z3323,(R Z6931 u125 125),Z992⟩,⟨(R u32 Z1523 32),Z3811,(R (R Z7257 u74 74) u101 101),(R u32 Z1523 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1993,Z5305,(R (R Z7759 u118 118) u119 119)⟩,⟨Z668,(R u112 Z2473 112),(R (R Z6626 u101 101) u125 125),Z668⟩,⟨Z1095,Z3395,(R Z6996 u118 118),Z1095⟩,⟨(R u96 Z1604 96),Z3881,(R Z7369 u125 125),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1658 96),Z4916,(R (R Z7482 u118 118) u125 125)⟩,⟨Z352,(R u122 (R u105 Z2168 105) 122),Z6038,Z352⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u124 124),(R Z6782 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1238 96),Z3500,(R (R Z7123 u89 89) u118 118),(R u96 Z1238 96)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1815 u97 97) u115 115),Z5063,(R (R Z7580 u89 89) u101 101)⟩,⟨(R Z483 u9 9),Z2315,(R Z6178 u74 74),(R Z483 u9 9)⟩,⟨(R (R Z934 u81 81) u114 114),(R (R Z3261 u119 119) u125 125),(R (R Z6880 u119 119) u125 125),(R (R Z934 u81 81) u114 114)⟩,⟨(R u123 Z1406 123),Z3642,(R (R Z7214 u74 74) u125 125),(R u123 Z1406 123)⟩⟩,⟨⟨Z161,(R (R (R Z1896 u5 5) u33 33) u53 53),Z5183,(R (R Z7700 u89 89) u118 118)⟩,⟨(R Z614 u74 74),(R u48 Z2405 48),(R Z6358 u89 89),(R Z614 u74 74)⟩,⟨(R u116 Z1019 116),Z3328,(R Z6960 u89 89),(R u116 Z1019 116)⟩,⟨(R u96 Z1548 96),Z3823,(R (R (R Z7283 u74 74) u118 118) u119 119),(R u96 Z1548 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u48 Z2050 48),Z5743,(R (R Z7790 u118 118) u125 125)⟩,⟨Z676,(R u112 Z2480 112),Z6717,Z676⟩,⟨(R u85 Z1126 85),Z3427,(R (R Z7030 u118 118) u125 125),(R u85 Z1126 85)⟩,⟨(R u96 Z1608 96),Z4751,(R Z7400 u89 89),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1736 u33 33) u50 50),Z4932,(R Z7500 u125 125)⟩,⟨Z380,(R u123 (R u105 Z2227 105) 123),Z6050,Z380⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R u123 (R (R Z3047 u115 115) u121 121) 123) u124 124),(R Z6807 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1247 96),Z3559,(R Z7133 u119 119),(R u96 Z1247 96)⟩⟩,⟨⟨(R u65 Z115 65),(R u116 Z1847 116),Z5071,Z7588⟩,⟨Z519,(R u48 Z2351 48),(R (R Z6190 u74 74) u89 89),Z519⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 (R u32 Z3284 32) 48),(R (R Z6906 u74 74) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1440 96),Z3663,(R (R Z7239 u74 74) u89 89),(R u96 Z1440 96)⟩⟩,⟨⟨Z188,Z1931,Z5198,(R (R (R Z7708 u89 89) u101 101) u119 119)⟩,⟨Z634,(R u112 Z2433 112),Z6414,Z634⟩,⟨(R u116 Z1028 116),Z3337,(R Z6982 u89 89),(R u116 Z1028 116)⟩,⟨(R u96 Z1558 96),Z3861,(R Z7303 u119 119),(R u96 Z1558 96)⟩⟩,⟨⟨Z296,(R u112 Z2065 112),(R Z5887 u74 74),(R (R (R Z7845 u118 118) u119 119) u125 125)⟩,⟨Z706,(R u112 Z2487 112),(R Z6740 u101 101),Z706⟩,⟨Z1138,Z3445,(R Z7044 u74 74),Z1138⟩,⟨(R u32 Z1642 32),Z4773,(R Z7418 u118 118),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1761 u97 97) u114 114),Z4992,(R (R Z7518 u89 89) u119 119)⟩,⟨(R u105 (R u65 Z447 65) 105),(R u48 Z2255 48),(R Z6098 u125 125),(R u105 (R u65 Z447 65) 105)⟩,⟨Z883,(R u57 Z3106 57),(R (R Z6831 u89 89) u101 101),Z883⟩,⟨Z1315,Z3618,(R (R Z7151 u101 101) u125 125),Z1315⟩⟩,⟨⟨(R u65 Z125 65),(R u116 Z1858 116),Z5105,(R (R Z7626 u118 118) u125 125)⟩,⟨Z559,(R u112 Z2375 112),(R (R Z6230 u74 74) u125 125),Z559⟩,⟨(R (R Z985 u81 81) u115 115),Z3317,(R (R Z6912 u74 74) u118 118),(R (R Z985 u81 81) u115 115)⟩,⟨Z1466,Z3756,(R Z7248 u74 74),Z1466⟩⟩,⟨⟨Z193,(R (R Z1974 u101 101) u118 118),(R Z5265 u124 124),(R (R (R Z7729 u89 89) u119 119) u125 125)⟩,⟨Z660,(R u48 Z2457 48),(R (R Z6514 u89 89) u118 118),Z660⟩,⟨Z1036,Z3375,(R (R Z6988 u89 89) u119 119),Z1036⟩,⟨(R u96 Z1599 96),Z3868,(R (R Z7345 u89 89) u101 101),(R u96 Z1599 96)⟩⟩,⟨⟨Z300,(R u105 Z2110 105),Z5974,Z300⟩,⟨Z736,(R (R Z2755 u50 50) u53 53),(R (R Z6753 u74 74) u89 89),Z736⟩,⟨Z1180,Z3455,(R Z7064 u119 119),Z1180⟩,⟨(R u96 Z1647 96),Z4861,(R Z7435 u89 89),(R u96 Z1647 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1653 96),Z4904,(R Z7452 u125 125)⟩,⟨Z347,Z2136,(R Z6026 u125 125),Z347⟩,⟨Z773,(R (R Z2890 u118 118) u119 119),(R (R Z6763 u74 74) u125 125),Z773⟩,⟨(R u96 Z1229 96),Z3491,(R Z7118 u89 89),(R u96 Z1229 96)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1789 u3 3) u33 33) u51 51),Z5016,(R (R Z7563 u119 119) u125 125)⟩,⟨Z478,(R u112 Z2279 112),(R Z6166 u125 125),Z478⟩,⟨(R (R Z931 u81 81) u114 114),(R Z3181 u58 58),(R (R Z6859 u101 101) u119 119),(R (R Z931 u81 81) u114 114)⟩,⟨Z1374,Z3635,(R Z7178 u74 74),Z1374⟩⟩,⟨⟨(R u65 Z130 65),Z1873,(R Z5145 u124 124),(R (R Z7693 u89 89) u119 119)⟩,⟨Z573,(R u112 Z2388 112),(R Z6306 u89 89),Z573⟩,⟨Z1001,Z3325,Z6933,Z1001⟩,⟨(R u32 Z1531 32),Z3813,(R (R Z7260 u74 74) u118 118),(R u32 Z1531 32)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z1996,Z5306,(R (R Z7762 u118 118) u125 125)⟩,⟨Z669,(R u112 Z2474 112),(R (R Z6686 u118 118) u125 125),Z669⟩,⟨Z1114,Z3399,(R Z7000 u125 125),Z1114⟩,⟨(R u96 Z1605 96),Z4741,(R (R Z7376 u101 101) u125 125),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1712,Z4926,(R (R Z7485 u119 119) u125 125)⟩,⟨Z353,(R u122 (R u105 Z2170 105) 122),Z6042,Z353⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u124 124),(R Z6792 u125 125),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1242 96),Z3501,(R (R Z7124 u89 89) u119 119),(R u96 Z1242 96)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1817 u97 97) u115 115),Z5068,(R (R Z7583 u89 89) u118 118)⟩,⟨(R Z484 u9 9),(R u105 Z2328 105),(R Z6180 u74 74),(R Z484 u9 9)⟩,⟨Z936,(R u48 (R u32 Z3274 32) 48),(R Z6897 u119 119),Z936⟩,⟨(R Z1407 u89 89),Z3644,(R (R Z7216 u74 74) u89 89),(R Z1407 u89 89)⟩⟩,⟨⟨(R Z162 u3 3),(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5184 u124 124),(R (R Z7701 u89 89) u119 119)⟩,⟨Z621,(R u112 Z2428 112),Z6362,Z621⟩,⟨(R u116 Z1022 116),Z3331,Z6961,(R u116 Z1022 116)⟩,⟨(R u96 Z1549 96),Z3854,(R (R (R Z7286 u74 74) u118 118) u125 125),(R u96 Z1549 96)⟩⟩,⟨⟨(R Z272 u5 5),(R u112 Z2058 112),(R Z5744 u124 124),(R (R Z7793 u119 119) u125 125)⟩,⟨Z693,(R u112 Z2481 112),Z6721,Z693⟩,⟨(R u85 Z1127 85),Z3433,(R (R Z7033 u119 119) u125 125),(R u85 Z1127 85)⟩,⟨(R u32 Z1627 32),Z4757,(R Z7410 u125 125),(R u32 Z1627 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1737 u33 33) u50 50),Z4942,(R Z7512 u89 89)⟩,⟨Z382,(R u123 (R u105 Z2229 105) 123),(R Z6058 u89 89),Z382⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R u123 (R (R Z3049 u115 115) u121 121) 123) u124 124),(R Z6817 u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u57 Z1258 57),Z3560,(R Z7136 u125 125),(R u57 Z1258 57)⟩⟩,⟨⟨(R u65 Z116 65),Z1848,Z5072,(R Z7596 u125 125)⟩,⟨Z531,(R u48 Z2352 48),(R Z6194 u74 74),Z531⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 (R u96 Z3300 96) 112),(R Z6907 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1444 96),Z3665,(R (R (R Z7240 u74 74) u89 89) u101 101),(R u96 Z1444 96)⟩⟩,⟨⟨Z189,Z1934,Z5237,(R (R (R Z7711 u89 89) u101 101) u125 125)⟩,⟨(R (R Z640 u5 5) u9 9),(R u112 Z2435 112),(R Z6494 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u116 Z1030 116),Z3339,(R Z6983 u89 89),(R u116 Z1030 116)⟩,⟨(R u96 Z1559 96),Z3863,Z7310,(R u96 Z1559 96)⟩⟩,⟨⟨Z297,(R u112 Z2067 112),(R Z5951 u125 125),Z297⟩,⟨(R Z720 u74 74),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R Z6744 u119 119),(R Z720 u74 74)⟩,⟨Z1148,Z3451,(R (R Z7048 u74 74) u118 118),Z1148⟩,⟨(R u96 Z1644 96),Z4774,(R Z7419 u119 119),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1762 u97 97) u114 114),Z5002,(R Z7530 u125 125)⟩,⟨(R u105 (R u65 Z450 65) 105),(R u48 Z2261 48),(R Z6102 u74 74),(R u105 (R u65 Z450 65) 105)⟩,⟨(R (R Z906 u17 17) u50 50),Z3108,(R (R Z6835 u89 89) u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨(R u122 Z1348 122),Z3619,(R (R Z7166 u118 118) u125 125),(R u122 Z1348 122)⟩⟩,⟨⟨(R u65 Z126 65),(R u116 Z1860 116),Z5117,(R (R Z7629 u119 119) u125 125)⟩,⟨Z560,(R u112 Z2376 112),Z6238,Z560⟩,⟨(R (R Z986 u81 81) u115 115),Z3319,(R (R Z6913 u74 74) u119 119),(R (R Z986 u81 81) u115 115)⟩,⟨Z1485,Z3760,(R (R Z7252 u74 74) u118 118),Z1485⟩⟩,⟨⟨(R u65 Z221 65),Z1977,Z5266,(R Z7740 u125 125)⟩,⟨Z665,(R u48 Z2465 48),Z6534,Z665⟩,⟨(R u85 Z1070 85),Z3380,(R (R Z6991 u89 89) u125 125),(R u85 Z1070 85)⟩,⟨(R u96 Z1601 96),Z3874,(R (R Z7349 u89 89) u119 119),(R u96 Z1601 96)⟩⟩,⟨⟨Z308,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z5986 u89 89),Z308⟩,⟨Z738,(R (R Z2759 u50 50) u53 53),(R Z6754 u74 74),Z738⟩,⟨(R u85 Z1186 85),Z3456,(R Z7067 u125 125),(R u85 Z1186 85)⟩,⟨(R u96 Z1648 96),Z4862,(R (R Z7436 u89 89) u101 101),(R u96 Z1648 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11949 ok11949)
