import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s41908 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3408207) (lf 9224480007033692536858) (lf 1138821)) (node (lf 130854635823246) (lf 1144013272338382900) (lf 130854635823246) (lf 130854635823246)) (node (lf 61029271330891) (lf 9298276008120105762874) (lf 61029271330891) (lf 61029271330891)) (node (lf 16175194345) (lf 1125974681820938248) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789811215) (lf 3277179) (lf 130849266090022) (lf 43432789811215)) (node (lf 3825655833) (lf 1117009266760155220) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 78073983025166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943288) (lf 9076707888363561631756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330573015638421438472) (lf 1080953530968047640) (lf 1044943972181000242) (lf 10330573015638421438472)) (node (lf 4228309039) (lf 7379409281792660979736) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 141300800765990) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204310388959) (lf 8781532962685419290638) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319069) (lf 954870334661230632) (lf 1099005860212703314) (lf 1319069)) (node (lf 1646665) (lf 8043699242826365239336) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1157562559563251828) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 1071964470836232212) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432581) (lf 3391835) (lf 137447141097508) (lf 84122371432581)) (node (lf 11879686313) (lf 900827140340645946) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491851) (lf 9371927887421373104206) (lf 131406606491851) (lf 131406606491851)) (node (lf 7986896979) (lf 8781559980984648679432) (lf 7986896979) (lf 7986896979))) (node (node (lf 927828394321764490) (lf 734170311808974864) (lf 137447141425190) (lf 927828394321764490)) (node (lf 16711622825) (lf 1135043456478969976) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822150) (lf 17247322132) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302006923448) (lf 693632410490978318) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 87421711769739) (lf 918823944650850332) (lf 1071984262045827122) (lf 87421711769739)) (node (lf 9371806279240076607646) (lf 9298122867041077215256) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 141303753916458) (lf 1826911) (lf 1826911)) (node (lf 2105585) (lf 9076870019049658892302) (lf 2105585) (lf 2105585))) (node (node (lf 57727112241189) (lf 900827139401121836) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 8855364991469339918380) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255266891) (lf 639585919380340744) (lf 8255266891) (lf 8255266891)) (node (lf 3391789) (lf 1108013059601661972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10403029131) (lf 3309923) (lf 909835981346619428) (lf 10403029131)) (node (lf 1482805) (lf 918844288233209928) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 74769206878216) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 8559928838321111941132) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316510998665) (lf 927831143100301328) (lf 891820483057057834) (lf 97316510998665)) (node (lf 104466222637210) (lf 6420178585559972954128) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385241) (lf 141297579278362) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140411) (lf 78070828793870) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85835946946058649289785356) (lf 810737553727979550) (lf 1044942872669470788) (lf 85835946946058649289785356)) (node (lf 1548465) (lf 9371864809538799108124) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 1157552660737228868) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 127550328438804) (lf 3211535) (lf 3211535))) (node (node (lf 32438747504683) (lf 837765199141748782) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 9371864819434403758126) (lf 1663051) (lf 1663051)) (node (lf 138554573144236) (lf 1125974681820758024) (lf 138554573144236) (lf 138554573144236)) (node (lf 3408193) (lf 84665751126042) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479093899) (lf 3506545) (lf 1099005860212703268) (lf 112710479093899)) (node (lf 16376103093) (lf 1080976071694614604) (lf 16376103093) (lf 16376103093)) (node (lf 14027399313) (lf 882782497342234636) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086116386258998) (lf 9224065668171392303116) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 5704458261) (lf 878296495538143256) (lf 137447141425194) (lf 5704458261)) (node (lf 12685107381) (lf 6198808653873847435288) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978131) (lf 108856349065249) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598973) (lf 909805195020812302) (lf 16980598973) (lf 16980598973))) (node (node (lf 10671579279) (lf 774711505823563816) (lf 1107994367903809606) (lf 10671579279)) (node (lf 117111747322053) (lf 7896017198347805163550) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 1157560357721391178) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 5503270932) (lf 3391773) (lf 3391773))) (node (node (lf 61026184060971) (lf 878301994975412276) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249052440094493409292) (lf 9372026952319524274228) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507191861423) (lf 1107960283042971656) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342663) (lf 882790194863439898) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3293523) (lf 111055640772644) (lf 1597579)) (node (lf 3288719377) (lf 900827140072210486) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 9298086864632337252424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192074417) (lf 74772294025224) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1216014783430656015) (lf 3416479) (lf 1044942872669356070) (lf 1216014783430656015)) (node (lf 8120639541) (lf 1080981569252753494) (lf 8120639541) (lf 8120639541)) (node (lf 14497259716) (lf 1157536164438687758) (lf 14497259716) (lf 14497259716)) (node (lf 136905775554793) (lf 1107962482066604044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393353) (lf 734173611149213724) (lf 1126008766681628722) (lf 12416393353)) (node (lf 8523341871) (lf 8855148807692109463576) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331803290) (lf 141303216980006) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099734106302) (lf 9076689875064563744782) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1315079681447624741) (lf 1080956280485314600) (lf 1108016358136594514) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 9371873823335123632168) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 630578717038575624) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260711) (lf 1071965570347876372) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 5503336484) (lf 110511187370117)) (node (lf 16174686377) (lf 927848738104918074) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 9372081009808703979598) (lf 122609439662223) (lf 122609439662223)) (node (lf 7718199347) (lf 9076842994153359736840) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 878288798419763216) (lf 1099009158747635750) (lf 9346855575561)) (node (lf 33539064487979) (lf 5756068777307456864272) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804653068487) (lf 17247387668) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 7453178238191565750286) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407060603019) (lf 963859940924637212) (lf 1099009158747635762) (lf 120407060603019)) (node (lf 1056831) (lf 6420178592157042720796) (lf 1056831) (lf 1056831)) (node (lf 6376087583) (lf 10805198898) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 84665750994964) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 954857689941966892) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 7600869301964008489006) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056427) (lf 9076437670186895654920) (lf 2056427) (lf 2056427)) (node (lf 3277107) (lf 1126034055449444372) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3309929) (lf 1107994367903711268) (lf 13624369291)) (node (lf 64325524299827) (lf 963880282359513160) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448785) (lf 1157532865501102088) (lf 5436448785) (lf 5436448785)) (node (lf 138555110105268) (lf 76968364245004) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 6493974569610265067656) (lf 981874338628845584) (lf 1071964470836232234) (lf 6493974569610265067656)) (node (lf 137451705688218) (lf 7895918111459421437968) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384981) (lf 1157533966220705818) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663447738) (lf 78068681326606) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 85837127663781805736230924) (lf 900809546275553310) (lf 8781695121958818873412) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 9372080982320913285148) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 1157562556342026308) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 137447141048340) (lf 3408145) (lf 3408145))) (node (node (lf 1417261) (lf 927837191689322542) (lf 1417261) (lf 1417261)) (node (lf 1486246157188956235) (lf 9298086850338686091310) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1957999) (lf 693629114908885000) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 84667898609690) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552868493) (lf 3277173) (lf 1108016358136594468) (lf 112711552868493)) (node (lf 34638307680295) (lf 954876381639639118) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 1157533965281181708) (lf 6107603027) (lf 6107603027)) (node (lf 140204310192311) (lf 76969169698828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 819744752580083736) (lf 1108016358136594474) (lf 46731190542357)) (node (lf 12685058221) (lf 7379400274593406222360) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195851) (lf 141302814277668) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827243729007) (lf 1107963581577904142) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 122606218076303) (lf 810740302842593320) (lf 9076870049835984470086) (lf 122606218076303)) (node (lf 918844288368394372) (lf 9371720700947792756776) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105561) (lf 134148203888673) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 107756703334420) (lf 3522845) (lf 3522845))) (node (node (lf 61026049810471) (lf 900827139937992756) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980293) (lf 9298140897932261146678) (lf 13758980293) (lf 13758980293)) (node (lf 1144046262788374702) (lf 909801896485896200) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3539273) (lf 891797394118197274) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13221601413) (lf 3539285) (lf 135247849373732) (lf 13221601413)) (node (lf 7583703085) (lf 963870386754863158) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 8043735291414593568844) (lf 131405666967755) (lf 131405666967755)) (node (lf 16174948529) (lf 1107960283043086344) (lf 16174948529) (lf 16174948529))) (node (node (lf 113809185431691) (lf 3539325) (lf 1044943972181000230) (lf 113809185431691)) (node (lf 12416639157) (lf 1080983768276009050) (lf 12416639157) (lf 12416639157)) (node (lf 134154915848388) (lf 1071934785297694734) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905775456441) (lf 9076897039547911536652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 774708756574732316) (lf 1098989367538040882) (lf 1269787)) (node (lf 12819325087) (lf 7600815246673852039192) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 17247387690) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 9224281842053018107918) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 1144021519011135528) (lf 9076870068527682142312) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 9372062974519473537064) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355549880520) (lf 5682236760618164142088) (lf 136355549880520) (lf 136355549880520)) (node (lf 3424553) (lf 1107996566926999572) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261177481) (lf 3473761) (lf 135247849472036) (lf 110512261177481)) (node (lf 3691421747) (lf 981886984287633466) (lf 3691421747) (lf 3691421747)) (node (lf 8191291231262545068174) (lf 9372063002007264231514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 9224443968341068857352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 783715955024183312) (lf 1126035154961088550) (lf 82209907429036952849072136)) (node (lf 32439015923739) (lf 6862873421732043227152) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568621101254) (lf 5503197204) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827243696219) (lf 9076491716680959082510) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 120409073901723) (lf 1134996726765027356) (lf 1126034055449444402) (lf 120409073901723)) (node (lf 1056825) (lf 8855148809891132719132) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 141303619682354) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1107970178647539732) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289417) (lf 981891932693938220) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 8043618181331607306286) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250187) (lf 74770146295816) (lf 16846250187) (lf 16846250187)) (node (lf 3506485) (lf 1098962979258662938) (lf 3506485) (lf 3506485)))) (node (node (node (lf 42334217707533) (lf 3285391) (lf 1107996566926999588) (lf 42334217707533)) (node (lf 64324987297813) (lf 1135017068199903304) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 1157552656710696968) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 76971317035020) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 1144003925214478352) (lf 909835981346619434) (lf 7674638256168252833928)) (node (lf 4094124061) (lf 7527046280379342618640) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 1157552657918656538) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084829) (lf 1044913185855160334) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 846764701413228684) (lf 963859941058854942) (lf 9076870048736472842308) (lf 846764701413228684)) (node (lf 1614019) (lf 7600815249972386922526) (lf 1614019) (lf 1614019)) (node (lf 1056863) (lf 1157555959406379078) (lf 1056863) (lf 1056863)) (node (lf 3522833) (lf 5503238164) (lf 3522833) (lf 3522833))) (node (node (lf 33538124849165) (lf 963865988708352046) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058123378647646346) (lf 9298239972726016966702) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574767) (lf 74770146426888) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227973) (lf 882790193923768346) (lf 3227973) (lf 3227973)))) (node (node (node (lf 6346382602072256233604) (lf 3408249) (lf 107756703268902) (lf 6346382602072256233604)) (node (lf 11437512784544570728498) (lf 1117005968225271886) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 7718264915) (lf 1071933684510367756) (lf 7718264915) (lf 7718264915)) (node (lf 139654554370230) (lf 909804095509250060) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 14429708441) (lf 900809545872900120) (lf 909834881834975282) (lf 14429708441)) (node (lf 16980091053) (lf 8043483061248158040088) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 141303619682340) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 909805195020877838) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14966841503) (lf 837761900606865448) (lf 1126010965704982602) (lf 14966841503)) (node (lf 47834058006599) (lf 9150368779262130241576) (lf 47834058006599) (lf 47834058006599)) (node (lf 23757471850) (lf 1157555961688080488) (lf 23757471850) (lf 23757471850)) (node (lf 3473695) (lf 127550328553492) (lf 3473695) (lf 3473695))) (node (node (lf 91277957943850287122169870) (lf 954862087988478004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 8043708259921224646714) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1098953083654029320) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 8781559990880253329434) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 40134926016521) (lf 3473751) (lf 127550328487972) (lf 40134926016521)) (node (lf 11879702701) (lf 1116992774085738550) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967695) (lf 9372062994310682837068) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255348851) (lf 8781532959386884407304) (lf 8255348851) (lf 8255348851))) (node (node (lf 96217938911371) (lf 3441023) (lf 1071967769371164710) (lf 96217938911371)) (node (lf 12416622761) (lf 1144034165206794330) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 141297579147284) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641107641) (lf 78070828662798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50031738724379) (lf 819744752848519196) (lf 130849266352178) (lf 50031738724379)) (node (lf 17114325175) (lf 7600842268271616311320) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 17247649834) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 1125977980356149262) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 819749701120606252) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 9371729710346070769708) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 639585917232857096) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 135247849734164) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294115631236) (lf 3162467) (lf 1044942872669356068) (lf 900812294115631236)) (node (lf 63225878470707) (lf 1135009371618508858) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092016033906830) (lf 141302814277665) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 639588115719241740) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 114908697059469) (lf 878304191582781456) (lf 5503336490) (lf 114908697059469)) (node (lf 94905178124558541550665754) (lf 8855121781696298680336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 141303216979988) (lf 8120901719) (lf 8120901719)) (node (lf 67627683373115) (lf 78068681310222) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 981886983818403978) (lf 774708756708950046) (lf 9076689904751377694788) (lf 981886983818403978)) (node (lf 1564857) (lf 7822320292945868685340) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 891820487016497220) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 107756703219732) (lf 3293449) (lf 3293449))) (node (node (lf 127555161366664) (lf 1144008874291871788) (lf 127555161366664) (lf 127555161366664)) (node (lf 8560226109437932765320) (lf 8855337970971087274030) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980517037) (lf 1044909887320129544) (lf 16980517037) (lf 16980517037)) (node (lf 3506491) (lf 84667898576922) (lf 3506491) (lf 3506491)))) (node (node (node (lf 86321394720907) (lf 3408241) (lf 134148203888676) (lf 86321394720907)) (node (lf 93091568025198314593222676) (lf 954875284275494988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 76974471151628) (lf 14027432137) (lf 14027432137)) (node (lf 69826975260759) (lf 1107962482066096140) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 417819) (lf 878288798956634136) (lf 1071967769371164714) (lf 417819)) (node (lf 8389107765) (lf 9371873810140984098832) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 17247322148) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227422780) (lf 1125977980355788814) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10551960966121102983182) (lf 1116982328389730334) (lf 9002920943954426413126) (lf 10551960966121102983182)) (node (lf 46734412161093) (lf 6641611579735509680158) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 1157552661139882058) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 137447141064724) (lf 3473689) (lf 3473689))) (node (node (lf 103365905588364) (lf 1116988376039227438) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132458688581) (lf 9371765743541136310324) (lf 51132458688581) (lf 51132458688581)) (node (lf 13503584176538449985582) (lf 74772293910536) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3211591) (lf 1071941381091901466) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7527046286980775231620) (lf 3506553) (lf 108856349179942) (lf 7527046286980775231620)) (node (lf 135252682408119) (lf 963886881576763476) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327135158341) (lf 78073982910478) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 1098955282677383180) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14362591384) (lf 954852741401444376) (lf 1107993268392067122) (lf 14362591384)) (node (lf 4228341815) (lf 6346391613663047041048) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 10804871206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889919) (lf 1098956382189010958) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270365) (lf 918826693899681832) (lf 9076870052035007725642) (lf 270365)) (node (lf 963883583378350274) (lf 9297996775047603634216) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15705063586) (lf 1157562558757945448) (lf 15705063586) (lf 15705063586)) (node (lf 3195173) (lf 137447141163028) (lf 3195173) (lf 3195173))) (node (node (lf 104465417232526) (lf 981891933230809140) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 8855419042361449857082) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209264) (lf 882780298319052808) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3440973) (lf 1125984577425915930) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 1335429) (lf 3440975) (lf 2818883620) (lf 1335429)) (node (lf 1450033) (lf 1144021519816441908) (lf 1450033) (lf 1450033)) (node (lf 52232104534031) (lf 9372062984415078187066) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175194321) (lf 882780298319118344) (lf 16175194321) (lf 16175194321))) (node (node (lf 43433863553039) (lf 3342715) (lf 134148203626534) (lf 43433863553039)) (node (lf 8120639543) (lf 1135023665269669972) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 882794047180668942) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 1044912086343893004) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774804) (lf 1116982327987077144) (lf 1071965570347876402) (lf 10330573028833030774804)) (node (lf 4228309023) (lf 7600770210677578252312) (lf 4228309023) (lf 4228309023)) (node (lf 137453853434058) (lf 127550328455201) (lf 137453853434058) (lf 137453853434058)) (node (lf 140204310388927) (lf 9076680867865308987406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319065) (lf 963862690173468712) (lf 1108013059601662034) (lf 1319065)) (node (lf 44535120453701) (lf 9371864816135868874792) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 1157562559697469558) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 1098986069003108372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454789) (lf 3440987) (lf 107756703334436) (lf 92918464454789)) (node (lf 11879686289) (lf 918836589504331834) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 9150666037728258162766) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986896947) (lf 1044909887320637448) (lf 7986896947) (lf 7986896947))) (node (node (lf 927837190414786698) (lf 878285499884830736) (lf 1071984262045827110) (lf 927837190414786698)) (node (lf 16711622809) (lf 1144050655733727352) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 3355713556) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 693632410759413774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008792731) (lf 927831143905607708) (lf 1099005860212703282) (lf 102815008792731)) (node (lf 516157) (lf 9372080980121890029592) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 141304022384682) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 9224443971639603740686) (lf 3219847) (lf 3219847))) (node (node (lf 26940786663433) (lf 918828892922937388) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125705) (lf 9371873825534146887724) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255266859) (lf 8559928836122088685576) (lf 8255266859) (lf 8255266859)) (node (lf 3457325) (lf 1099009158747635732) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624254603) (lf 3342691) (lf 1044943972181000228) (lf 13624254603)) (node (lf 31339638579237) (lf 927851485340483656) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 74769341095944) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 8781289767206029213708) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697043081) (lf 954852740864573456) (lf 909834881834975274) (lf 114908697043081)) (node (lf 137451705696443) (lf 6641539514444890226704) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 141297579343898) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 1044913185855143950) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127537679366701088780) (lf 819744752982736926) (lf 1071964470836346948) (lf 85837127537679366701088780)) (node (lf 1548449) (lf 9371873816738053865500) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 1157555959272161348) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 130849265975316) (lf 3244303) (lf 3244303))) (node (node (lf 1342130966160048171) (lf 900815593925050414) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 50033081294923) (lf 8043708253324154880046) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957100478636) (lf 693629111821877256) (lf 131957100478636) (lf 131957100478636)) (node (lf 3440961) (lf 882790193923702810) (lf 3440961) (lf 3440961)))) (node (node (node (lf 95117487743109) (lf 3539313) (lf 1108013059601661988) (lf 95117487743109)) (node (lf 134153036562613) (lf 1117004868713644108) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948497) (lf 882794047046451212) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 76971317166092) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3557007381) (lf 783715955561054232) (lf 1071984262045827114) (lf 3557007381)) (node (lf 12685107373) (lf 6346382606463792283672) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 141300532297764) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980549821) (lf 1044913185855193102) (lf 16980549821) (lf 16980549821))) (node (node (lf 12819095707) (lf 878296496611885096) (lf 1126008766681727046) (lf 12819095707)) (node (lf 117111478853765) (lf 9297996769550045495326) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 1157562556744679498) (lf 1827025) (lf 1827025)) (node (lf 3440925) (lf 130849266024468) (lf 3440925) (lf 3440925))) (node (node (lf 26941189316623) (lf 837768497676632116) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 9372080995515052818484) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411798191) (lf 74770146443272) (lf 131407411798191) (lf 131407411798191)) (node (lf 3424585) (lf 9076680874462378754074) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 106663500660868) (lf 3391829) (lf 127550328455204) (lf 106663500660868)) (node (lf 7583703087) (lf 918834390481076278) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 9371873840927309676616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 1044909887320375304) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1216014783430770703) (lf 3441021) (lf 1071964470836232230) (lf 1216014783430770703)) (node (lf 3825541145) (lf 1117010366271782998) (lf 3825541145) (lf 3825541145)) (node (lf 16376332501) (lf 1044913185855119374) (lf 16376332501) (lf 16376332501)) (node (lf 136905775554777) (lf 1125976880844521484) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563877001) (lf 878288799225069596) (lf 111056177938482) (lf 14563877001)) (node (lf 8523341855) (lf 9297870665461944008728) (lf 8523341855) (lf 8523341855)) (node (lf 137453651968154) (lf 141304022384678) (lf 137453651968154) (lf 137453651968154)) (node (lf 9445881521099733975230) (lf 909805195557945358) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 160531650773029) (lf 1116985077504344104) (lf 1126034055449444434) (lf 160531650773029)) (node (lf 57729259986953) (lf 8043735271623384268840) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 630578717172793352) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309863) (lf 1098987168514752532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111941) (lf 3375457) (lf 127550328553508) (lf 110512261111941)) (node (lf 16174686353) (lf 954865386523361338) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 9372081013107238862932) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 9224416946743304585224) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 756694357259911184) (lf 1108016358136594470) (lf 82208726765350394861289480)) (node (lf 67624059232307) (lf 5829855753602429288464) (lf 67624059232307) (lf 67624059232307)) (node (lf 14967038151) (lf 107756703195156) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979451) (lf 693632413443768334) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073885339) (lf 981874339434151964) (lf 1108016358136594482) (lf 120409073885339)) (node (lf 499769) (lf 7379409283991684235292) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 17247649842) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 84667898478612) (lf 3449251) (lf 3449251))) (node (node (lf 89462576903014139050622984) (lf 954870334929666092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906181) (lf 7822230230848925761582) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925323) (lf 9224011622776840503304) (lf 1925323) (lf 1925323)) (node (lf 3391797) (lf 84665751076890) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3342697) (lf 111056177938468) (lf 1155085)) (node (lf 29140480991253) (lf 981894680869027912) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 1157533965012746248) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982617780) (lf 76968632680460) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674566190327676371080) (lf 1080953530431176720) (lf 1098986069003108394) (lf 7674566190327676371080)) (node (lf 1548349) (lf 8043492064049366286352) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 909811792090505242) (lf 14564384969) (lf 14564384969)) (node (lf 1135045110511911098) (lf 882783596853903374) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 103914386186381) (lf 918823944785068062) (lf 9076843027138708570180) (lf 103914386186381)) (node (lf 2105521) (lf 6420223629252828135454) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 909835981346619425) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440913) (lf 3355754516) (lf 3440913) (lf 3440913))) (node (node (lf 26941055131685) (lf 927848737299611694) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486246157188972619) (lf 9371873826633658515502) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69826572574827) (lf 8559982879317617229832) (lf 69826572574827) (lf 69826572574827)) (node (lf 3547567) (lf 1071941381091835930) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293049477) (lf 3252619) (lf 1126030756914511908) (lf 95118293049477)) (node (lf 65425170161715) (lf 963883580894396494) (lf 65425170161715) (lf 65425170161715)) (node (lf 7718215763) (lf 1157536164304470028) (lf 7718215763) (lf 7718215763)) (node (lf 139654621749462) (lf 76969169731596) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 46732801155093) (lf 878301993096364056) (lf 1126030756914511914) (lf 46732801155093)) (node (lf 12685058205) (lf 7526974227183351070744) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 130849265975329) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634747998) (lf 1125977980355821582) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 122608365592731) (lf 878300894658461736) (lf 9224480031222948347974) (lf 122608365592731)) (node (lf 954873085387358340) (lf 7379481348182792060968) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2105553) (lf 141303619682386) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 108856349179924) (lf 3359007) (lf 3359007))) (node (node (lf 61027123585067) (lf 918833290969448500) (lf 61027123585067) (lf 61027123585067)) (node (lf 112713566560397) (lf 9372062982216054931510) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913600174) (lf 74772293926920) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3162443) (lf 8560181047596826542106) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1122313) (lf 3359063) (lf 3355787300) (lf 1122313)) (node (lf 3288670225) (lf 981884785264377910) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 9298113888429124780108) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 1125974681821003784) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96217938927759) (lf 3359103) (lf 1071965570347876390) (lf 96217938927759)) (node (lf 12416639145) (lf 1117012565295038554) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1157555955648282638) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 78067875872782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 32437673631771) (lf 783715955829489692) (lf 1107996566926999602) (lf 32437673631771)) (node (lf 17114325179) (lf 7822176175558769311768) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 141300398063658) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 1071934784022396942) (lf 1056895) (lf 1056895))) (node (node (lf 161631296618535) (lf 783720904101576748) (lf 9224471046013926146158) (lf 161631296618535)) (node (lf 99135754527527676485861384) (lf 9372080988917983051816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355549880488) (lf 639585916293333000) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506473) (lf 127550328815636) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 137447141163044) (lf 110512261243017)) (node (lf 3959857203) (lf 981891933633462330) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 9372063014101892137072) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528305913909) (lf 5682236762817187397644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 810737552788455440) (lf 107756703334442) (lf 82209907429036952849055752)) (node (lf 67623924949035) (lf 7526956208386795044880) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 10805198868) (lf 1777753) (lf 1777753)) (node (lf 69827243696187) (lf 9224065669270903930894) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 120409073868939) (lf 1144003926019784732) (lf 1126035154961088562) (lf 120409073868939)) (node (lf 401441) (lf 9150296715071022415900) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 141303753916466) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 2550431764) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160329) (lf 1080958479508570156) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 8855274920576303972398) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980517099) (lf 882780298318872584) (lf 16980517099) (lf 16980517099)) (node (lf 3359031) (lf 1125984577425539098) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217805837) (lf 3309935) (lf 1126010965704917028) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 1144024267454660680) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027448521) (lf 1157559253780561928) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 1044912086343385100) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 221205) (lf 734172511369134104) (lf 1098987168514752554) (lf 221205)) (node (lf 8389107771) (lf 7600842263873569800208) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1157562553523453978) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084797) (lf 1071934784022036494) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103364831715468) (lf 981874339568369694) (lf 9224480030123436720196) (lf 103364831715468)) (node (lf 1630403) (lf 7895963155152276619294) (lf 1630403) (lf 1630403)) (node (lf 778273) (lf 1157559257941311558) (lf 778273) (lf 778273)) (node (lf 3375385) (lf 127550328455188) (lf 3375385) (lf 3375385))) (node (node (lf 11068316686594672508940) (lf 981880387217866798) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8634058124478159274122) (lf 9372026949020989390894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856700463) (lf 882780298319003656) (lf 62129856700463) (lf 62129856700463)) (node (lf 3293509) (lf 891797393312727066) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7526974222789667537028) (lf 3424633) (lf 111055640805414) (lf 7526974222789667537028)) (node (lf 11437512784544570728486) (lf 1135020366734786638) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12470512453668972429395) (lf 1157562552583929868) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2039929) (lf 76971317280780) (lf 2039929) (lf 2039929))) (node (node (lf 14429905049) (lf 900827138058944536) (lf 107757643006002) (lf 14429905049)) (node (lf 16980091037) (lf 8855139800492854706200) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 137447141048353) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711701987074490430) (lf 78070828908558) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843104910) (lf 878304193193394216) (lf 8781695125257353756746) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 9371729708147047514152) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925315) (lf 1157559260223012968) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 130849266090004) (lf 3490079) (lf 3490079))) (node (node (lf 91277957943850287122137102) (lf 954870335466537012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 8855364999165921312826) (lf 14027432077) (lf 14027432077)) (node (lf 62129856913489) (lf 1107960283042988040) (lf 62129856913489) (lf 62129856913489)) (node (lf 3342667) (lf 9076707896060143026202) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 40134926082057) (lf 3490135) (lf 130849266024484) (lf 40134926082057)) (node (lf 11879702697) (lf 1135007172595253302) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 9372081008709192351820) (lf 122609439695047) (lf 122609439695047)) (node (lf 7852679251) (lf 8560181037701221892104) (lf 7852679251) (lf 7852679251))) (node (node (lf 113811198697611) (lf 3473791) (lf 1098989367538040870) (lf 113811198697611)) (node (lf 12416622745) (lf 1117024659922944112) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907527) (lf 2416189460) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360920) (lf 1071934784021889038) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959676955) (lf 837759151358033948) (lf 134148203888690) (lf 3959676955)) (node (lf 12819226783) (lf 7822320290746845429784) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 141302814277674) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 8781695092272004923406) (lf 2105599) (lf 2105599))) (node (node (lf 26940786663461) (lf 837764099630121004) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 6862999537914772619308) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 7231763262812585050120) (lf 8255299691) (lf 8255299691)) (node (lf 3244331) (lf 137447141425172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652502148) (lf 3195235) (lf 1071964470836232228) (lf 900812294652502148)) (node (lf 7717969971) (lf 1144016570873266234) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 141303753916449) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272185396) (lf 639588116256112652) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 97316511015049) (lf 900809545336029200) (lf 130849266090026) (lf 97316511015049)) (node (lf 94905178124558541550600218) (lf 5829873768000938803216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 134148203487252) (lf 5973401625) (lf 5973401625)) (node (lf 67627146502203) (lf 882783596853886990) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 981886983952621706) (lf 878296495940796446) (lf 9224263857341322543172) (lf 981886983952621706)) (node (lf 1564849) (lf 7822338307344378200092) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 1157533969039278148) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 108856349065236) (lf 3326217) (lf 3326217))) (node (node (lf 127555698237576) (lf 810743601377476654) (lf 127555698237576) (lf 127555698237576)) (node (lf 8560262138234951729288) (lf 9150485876150976970798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16174915757) (lf 1071931485487005704) (lf 16174915757) (lf 16174915757)) (node (lf 3522875) (lf 1071941381091803162) (lf 3522875) (lf 3522875)))) (node (node (node (lf 95117487743115) (lf 3441009) (lf 135247849734180) (lf 95117487743115)) (node (lf 12617973941) (lf 963882481382768716) (lf 12617973941) (lf 12617973941)) (node (lf 16174948557) (lf 141296639574028) (lf 16174948557) (lf 16174948557)) (node (lf 65428660084791) (lf 693631311247785996) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 679963) (lf 756694357796782104) (lf 1107996566926999594) (lf 679963)) (node (lf 4094009373) (lf 9372026932528314974224) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 3355738145) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498824769596) (lf 78068681359374) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10551960982613844549658) (lf 1134996726899245086) (lf 9076707920249398837318) (lf 10551960982613844549658)) (node (lf 178125984563269) (lf 6862999530218191224862) (lf 178125984563269) (lf 178125984563269)) (node (lf 729121) (lf 1071967769371164705) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 3355787284) (lf 3490073) (lf 3490073))) (node (node (lf 1433647) (lf 1135002774548742190) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 9297996781644673400884) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 1044909887320260616) (lf 132507192090831) (lf 132507192090831)) (node (lf 3227975) (lf 1107970178647736346) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7527046286980976582788) (lf 3539321) (lf 111055640870950) (lf 7527046286980976582788)) (node (lf 1515577) (lf 981901277938794580) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 141296773939214) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077785) (lf 1107962482066341900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14362787992) (lf 954870333587488792) (lf 1126007667169984562) (lf 14362787992)) (node (lf 4228341807) (lf 6420178589958019465240) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 17247322150) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824415) (lf 1107963581577969678) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 270361) (lf 918841537642201128) (lf 9076897073632771997770) (lf 270361)) (node (lf 113263121064130) (lf 9371783751342576058408) (lf 113263121064130) (lf 113263121064130)) (node (lf 1908841) (lf 1157559260625666158) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 891820483057057812) (lf 3227941) (lf 3227941))) (node (node (lf 130854635831471) (lf 1080962877555081268) (lf 130854635831471) (lf 130854635831471)) (node (lf 44535523139655) (lf 9150566947541339553850) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323012656) (lf 891787497708011528) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457357) (lf 8781695098869074690074) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1597573) (lf 3457359) (lf 3355754532) (lf 1597573)) (node (lf 3288719405) (lf 837769597188259894) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 8855365006862502707272) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194289) (lf 891787497708077064) (lf 16175194289) (lf 16175194289))) (node (node (lf 43433863667727) (lf 3375485) (lf 135247849472038) (lf 43433863667727)) (node (lf 3825639465) (lf 1144030864524427348) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 1157532865903755278) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445145505848) (lf 1071933684510769164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774792) (lf 1134996726496591896) (lf 1098987168514752562) (lf 10330573028833030774792)) (node (lf 8523341879) (lf 7822131139562495524888) (lf 8523341879) (lf 8523341879)) (node (lf 122060489179290) (lf 141302814277670) (lf 122060489179290) (lf 122060489179290)) (node (lf 140204310257855) (lf 8560181040999756775438) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319057) (lf 981877088682983464) (lf 1126027458379579474) (lf 1319057)) (node (lf 48933166964805) (lf 8855364989270316662824) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551554600) (lf 5239505895649074839560) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211559) (lf 1126007667169984532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499205) (lf 3490139) (lf 108856349179940) (lf 110510650499205)) (node (lf 16174686381) (lf 918841538850160698) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 9298239990318203011150) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332435) (lf 8781695088973470040072) (lf 8255332435) (lf 8255332435))) (node (node (lf 927837191354310794) (lf 734172510832263184) (lf 1099005860212703270) (lf 927837191354310794)) (node (lf 9150418326558640242840) (lf 1144052854756982908) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384967) (lf 10804936724) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 693632411296284686) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 954852741669879836) (lf 1108013059601662002) (lf 120407194837147)) (node (lf 516145) (lf 6198817663272125448220) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 111055640870945) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 9076897040647423164430) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241161) (lf 918841537910636588) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9298113870836938735660) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 8781289765007005958152) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 1108016358136594452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403045515) (lf 3178857) (lf 1071965570347876388) (lf 10403045515)) (node (lf 33538661834789) (lf 954873083104755784) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 141296371286024) (lf 5436448841) (lf 5436448841)) (node (lf 139104664330421) (lf 9076437672385918910476) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559501) (lf 954870333050617872) (lf 107757643005994) (lf 114910844559501)) (node (lf 1126004373065261210) (lf 6862900443329807499280) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 891797393312587802) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 1071934784022020110) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736280084) (lf 837759151492251678) (lf 1107993268392181828) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 8043735265026314502172) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 1098986069003108385) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 134148203511828) (lf 3293455) (lf 3293455))) (node (node (lf 1342130966965354539) (lf 900827139535339566) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 58829979623499) (lf 8855364992568851546158) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554170245292) (lf 693629112224530440) (lf 138554170245292) (lf 138554170245292)) (node (lf 3473729) (lf 891797393312661530) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293082253) (lf 3178869) (lf 1126027458379579428) (lf 95118293082253)) (node (lf 1499191) (lf 1135019267223158860) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 1157532865769537548) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672183) (lf 1071933684510392332) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5704687637) (lf 878297595049787416) (lf 1108013059601661994) (lf 5704687637)) (node (lf 12685107357) (lf 6420169582758764707864) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 141300800765988) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 1071934784022069262) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14966579355) (lf 783718705078321192) (lf 8781695123058330501190) (lf 14966579355)) (node (lf 954875284611965122) (lf 9372080983420424912926) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105567) (lf 141302814277714) (lf 2105567) (lf 2105567)) (node (lf 3473693) (lf 134148203560980) (lf 3473693) (lf 3473693))) (node (node (lf 34637770743847) (lf 878304193998700596) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432139) (lf 8043618185729653817398) (lf 14027432139) (lf 14027432139)) (node (lf 140203773255855) (lf 882780298319020040) (lf 140203773255855) (lf 140203773255855)) (node (lf 3457353) (lf 9224254827052323602458) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 9463472261) (lf 3424597) (lf 130849265991716) (lf 9463472261)) (node (lf 3288703017) (lf 927841589735833654) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 9372081006510169096264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145169) (lf 1071931485487251464) (lf 16175145169) (lf 16175145169))) (node (node (lf 87420906365067) (lf 3473789) (lf 1098986069003108390) (lf 87420906365067)) (node (lf 8120639529) (lf 1135024764781297750) (lf 8120639529) (lf 8120639529)) (node (lf 134154915848388) (lf 1157552657113350158) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905775554745) (lf 8781695091172493295628) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14564139161) (lf 756694358065217564) (lf 1044946171204288562) (lf 14564139161)) (node (lf 12819325111) (lf 6346436649659320827928) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 3355787297) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099197104318) (lf 8560199055398266290190) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 160532187643941) (lf 1134999476013858856) (lf 1126035154961088594) (lf 160532187643941)) (node (lf 57729259970569) (lf 9298140890235679752232) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 630578717978099720) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326247) (lf 111056177938452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 130849266090020) (lf 92919001391241)) (node (lf 8855234388183685070992) (lf 954870335869190202) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131406606491791) (lf 9298239996915272777818) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727329415253) (lf 9003083039456151584776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82209907356971112272592904) (lf 878294295977984016) (lf 1126030756914511910) (lf 82209907356971112272592904)) (node (lf 34638576115755) (lf 6346364587667236257808) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577716439) (lf 108856349040660) (lf 16577716439) (lf 16577716439)) (node (lf 68727732068411) (lf 8559982882616152113166) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 102815008776331) (lf 1080953531236483100) (lf 1126030756914511922) (lf 102815008776331)) (node (lf 499745) (lf 7600770212876601507868) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 141302814277682) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 1071941381091704852) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678582280) (lf 963864889196724268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 9150395804158429397038) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 74769206771720) (lf 16846282987) (lf 16846282987)) (node (lf 3424565) (lf 909811792090529818) (lf 3424565) (lf 3424565)))) (node (node (node (lf 24740957921293) (lf 3211631) (lf 1044946171204288548) (lf 24740957921293)) (node (lf 64324987412517) (lf 1080973872671359048) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 1157536164036034568) (lf 5436416017) (lf 5436416017)) (node (lf 136355885252788) (lf 76969169551372) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 7674638256168252850316) (lf 1116982327450206224) (lf 1107993268392067114) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 9297870661063897497616) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 1157536165243994138) (lf 16711885015) (lf 16711885015)) (node (lf 1144052309766652090) (lf 891790796242862094) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 87971467575436) (lf 927831144039825438) (lf 9224416979728653418564) (lf 87971467575436)) (node (lf 2105505) (lf 6862945487022662680606) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 1157536168196784198) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 107756703236116) (lf 3457297) (lf 3457297))) (node (node (lf 33538124898341) (lf 954858789453594670) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 9150539919346505515054) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 74769341120520) (lf 62129856929839) (lf 62129856929839)) (node (lf 3178821) (lf 1107970178647670810) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112710479093893) (lf 3277175) (lf 1126034055449444388) (lf 112710479093893)) (node (lf 65424633258023) (lf 981897979403911246) (lf 65424633258023) (lf 65424633258023)) (node (lf 6107619411) (lf 1044912086343491596) (lf 6107619411) (lf 6107619411)) (node (lf 139654621749430) (lf 1125976880844193804) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 46732801187861) (lf 837759151089598488) (lf 1108019656671526954) (lf 46732801187861)) (node (lf 16980091061) (lf 7600761203478323494936) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 141303216980004) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634747966) (lf 882783596854001678) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12819095695) (lf 819747502097350696) (lf 1071967769371230282) (lf 12819095695)) (node (lf 954875284410613892) (lf 7600842277067709333544) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1153043564894748832) (lf 141303753916498) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3408159) (lf 111055640870932) (lf 3408159) (lf 3408159))) (node (node (lf 61026049810447) (lf 918841538447507508) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980237) (lf 9372080996614564446262) (lf 13758980237) (lf 13758980237)) (node (lf 1144046262788145326) (lf 1044909887320277000) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3195211) (lf 9076689881661633511450) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 22541666230281) (lf 3408215) (lf 108856349114404) (lf 22541666230281)) (node (lf 7583703081) (lf 981891933365026870) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967751) (lf 9371927886321861476428) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464106941382832) (lf 882780299258789896) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113810124972175) (lf 3383707) (lf 1107994367903711270) (lf 113810124972175)) (node (lf 12416639129) (lf 1135026963804553306) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 1098956383061966862) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238745) (lf 78068144308238) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50029859676187) (lf 878297595318222876) (lf 1126010965704917042) (lf 50029859676187)) (node (lf 12819292335) (lf 7895963151853741735960) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 141300532297770) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 1098956382189273102) (lf 1056893) (lf 1056893))) (node (node (lf 161631833489447) (lf 810742501865848876) (lf 9224480053213180903534) (lf 161631833489447)) (node (lf 114912455614661) (lf 7600842279266732589100) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033337000) (lf 639585916427550728) (lf 131957033337000) (lf 131957033337000)) (node (lf 3522857) (lf 130849266352148) (lf 3522857) (lf 3522857)))) (node (node (node (lf 756688309946753156) (lf 3514795) (lf 891820483057057828) (lf 756688309946753156)) (node (lf 7717953587) (lf 1080966176089964602) (lf 7717953587) (lf 7717953587)) (node (lf 8781650092566125297806) (lf 9372081028500401651824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329169461) (lf 639588115316588556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 819744752043212816) (lf 108856349179946) (lf 79724190736521)) (node (lf 67623924949019) (lf 7600743184681767469072) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 127550328414228) (lf 5973401685) (lf 5973401685)) (node (lf 69827243630651) (lf 78067876003854) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 837756402579759242) (lf 756694358199435294) (lf 891820483862380612) (lf 837756402579759242)) (node (lf 96718788214909369626001440) (lf 9371657643955939688476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 141304022384690) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 2818867220) (lf 3178761) (lf 3178761))) (node (node (lf 101166882300040) (lf 1116987276527599660) (lf 101166882300040) (lf 101166882300040)) (node (lf 8560262142083443769540) (lf 9371783754641110941742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772262573) (lf 891787497707831304) (lf 15772262573) (lf 15772262573)) (node (lf 3359035) (lf 84665751093274) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1207006484530069517) (lf 3342703) (lf 127550328815652) (lf 1207006484530069517)) (node (lf 93091568025198314593337380) (lf 927853684363739212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948559) (lf 1157562552315494408) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 1071933684510261260) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 417813) (lf 878287699444989976) (lf 1126008766681628714) (lf 417813)) (node (lf 4094074925) (lf 9371729694952907980816) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 2550431777) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227619388) (lf 1098956382188912654) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1302559) (lf 981891931754414110) (lf 909835981883523142) (lf 1302559)) (node (lf 1663171) (lf 8043537107742221467678) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 1157562556476244038) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 130849265991700) (lf 3408153) (lf 3408153))) (node (node (lf 11879686285) (lf 981891932828155950) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 891787497707962376) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342661) (lf 909811792090644506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7527046280383705464964) (lf 3449251) (lf 5503270950) (lf 7527046280383705464964)) (node (lf 16577405111) (lf 1144027565989544014) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 141296773791758) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 1044912086343630860) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905055) (lf 918823944382414872) (lf 1044942872669356082) (lf 14429905055)) (node (lf 9298010295745849426076) (lf 9371648634557661675544) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357961290) (lf 137449758998564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578889967) (lf 1044913185855258638) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1318945) (lf 900812295390167080) (lf 9076843030437243453514) (lf 1318945)) (node (lf 179226167279687) (lf 7896017203845363302440) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925283) (lf 1108013059601661985) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 134148203626516) (lf 3522847) (lf 3522847))) (node (node (lf 131403519221903) (lf 963869287243235380) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 9298086856935755857978) (lf 13758931085) (lf 13758931085)) (node (lf 62129856913457) (lf 1125974681820905480) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375437) (lf 9224281848650087874586) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1188989886728896521) (lf 3539287) (lf 134148203560996) (lf 1188989886728896521)) (node (lf 11879702673) (lf 1144014371850010678) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717255) (lf 8855419053356566134862) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 8781541966586139164680) (lf 7852679219) (lf 7852679219))) (node (node (lf 113811198828687) (lf 3506559) (lf 1126010965704917030) (lf 113811198828687)) (node (lf 16711622837) (lf 1135039058432458864) (lf 16711622837) (lf 16711622837)) (node (lf 12617996333166656897094) (lf 17247272980) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9445854497302812360888) (lf 1098956382188765198) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107160603) (lf 878304192388087836) (lf 135247849734194) (lf 6107160603)) (node (lf 17114325167) (lf 9371864807339775852568) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 141303216980010) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 9076842997451894620174) (lf 2105597) (lf 2105597))) (node (node (lf 31338833174565) (lf 878304193461829676) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 7822230229749414133804) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960523) (lf 7305550239107557474312) (lf 7449960523) (lf 7449960523)) (node (lf 3309867) (lf 1071984262045827092) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812294652559497) (lf 3228003) (lf 1098986069003108388) (lf 900812294652559497)) (node (lf 7718002739) (lf 1144021520219095098) (lf 7718002739) (lf 7718002739)) (node (lf 5436465229) (lf 630578723279699976) (lf 5436465229) (lf 5436465229)) (node (lf 13724936101522781667380) (lf 7305550241306580729868) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 114908697059465) (lf 900827137522073616) (lf 134148203626538) (lf 114908697059465)) (node (lf 138001394393243) (lf 6198817656675055681552) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 141303619682324) (lf 5973385289) (lf 5973385289)) (node (lf 114248139087094465260372026) (lf 891790796242845710) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1286173) (lf 783715955963707422) (lf 909834882371895364) (lf 1286173)) (node (lf 2105535) (lf 8043699236229295472668) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1157536168062566468) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 111055640756244) (lf 3293453) (lf 3293453))) (node (node (lf 1044936280432255112) (lf 878300895061114926) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8560262142083443769480) (lf 9371846805035894243374) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980222125) (lf 1098953083653881864) (lf 16980222125) (lf 16980222125)) (node (lf 3350935) (lf 1107970178647638042) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112709673787531) (lf 3457393) (lf 137447141425188) (lf 112709673787531)) (node (lf 134153036562613) (lf 981896879892283468) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432081) (lf 76969169657868) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 693631311784656908) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 679987) (lf 878294296514854936) (lf 1126010965704917034) (lf 679987)) (node (lf 8389107757) (lf 9372080975723843518480) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 8657453092) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980599029) (lf 882783596853936142) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614550798350) (lf 1135014319085289502) (lf 9224281872839343685702) (lf 86441664369572614550798350)) (node (lf 178126521434181) (lf 7379508364282998194206) (lf 178126521434181) (lf 178126521434181)) (node (lf 663585) (lf 1157555959674814538) (lf 663585) (lf 663585)) (node (lf 3522841) (lf 107756703268884) (lf 3522841) (lf 3522841))) (node (node (lf 26941189349415) (lf 1144009973803499566) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493458500) (lf 9371864822732938641460) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203907735759) (lf 1071931485487136776) (lf 140203907735759) (lf 140203907735759)) (node (lf 3260743) (lf 1125984577425653786) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171471) (lf 3187075) (lf 5503336486) (lf 1171471)) (node (lf 3825655861) (lf 981901280086278228) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158293) (lf 78073982959630) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 1125976880844259340) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14362787998) (lf 963859940656201752) (lf 909835981346619442) (lf 14362787998)) (node (lf 4228341791) (lf 6641539518842936737816) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 141300398063654) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578824383) (lf 1125977980355887118) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270353) (lf 927833893154439208) (lf 9224480033421971603530) (lf 270353)) (node (lf 117661167575234) (lf 7600959370658021179432) (lf 117661167575234) (lf 117661167575234)) (node (lf 66528037642313) (lf 1157560360137310318) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 107757643005972) (lf 3260709) (lf 3260709))) (node (node (lf 130853696299150) (lf 1116991674574110772) (lf 130853696299150) (lf 130853696299150)) (node (lf 61028197556295) (lf 9371927876426256826426) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991730552880) (lf 1044909887320309768) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490125) (lf 9076870025646728658970) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1335435) (lf 3277139) (lf 107756703236132) (lf 1335435)) (node (lf 3288719401) (lf 900819991971561526) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 9150512912042392404040) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074449) (lf 909801896485994504) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1216014782356914191) (lf 3391869) (lf 107757643005990) (lf 1216014782356914191)) (node (lf 3825639449) (lf 981902377450422358) (lf 3825639449) (lf 3825639449)) (node (lf 134154915848388) (lf 1157533965415399438) (lf 134154915848388) (lf 134154915848388)) (node (lf 113643749955257345633878072) (lf 1098955282677645324) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107194376) (lf 1144003925751349272) (lf 1107994367903711282) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 7895918115857467949080) (lf 4228243487) (lf 4228243487)) (node (lf 137453853434010) (lf 130849265991713) (lf 137453853434010) (lf 137453853434010)) (node (lf 9445881521099734106334) (lf 8781541969884674048014) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29140078370853) (lf 981891932425502760) (lf 1099009158747635794) (lf 29140078370853)) (node (lf 57729259987013) (lf 9150512894450206359592) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598065704) (lf 630578715964833800) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227943) (lf 108857154650132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325701) (lf 3539291) (lf 111055640870948) (lf 92919001325701)) (node (lf 11879653521) (lf 927843788759089210) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491847) (lf 9372062995410194464846) (lf 131406606491847) (lf 131406606491847)) (node (lf 8255332403) (lf 9003056017858387312648) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 734173610343907344) (lf 1108013059601661990) (lf 1187857)) (node (lf 1531963) (lf 1144052856904466556) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 8657453076) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979507) (lf 7305604285601620901902) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 102814874558603) (lf 954870333855924252) (lf 1126027458379579442) (lf 102814874558603)) (node (lf 516129) (lf 6346391615862070296604) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 141300800766002) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 9224480000436622770190) (lf 3318163) (lf 3318163))) (node (node (lf 26940786647049) (lf 927836092177694764) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 9372080991117006307372) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958123) (lf 9002650693891923230728) (lf 1958123) (lf 1958123)) (node (lf 3457327) (lf 1108019656671526932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624270987) (lf 3211625) (lf 1098987168514752548) (lf 13624270987)) (node (lf 33538661834773) (lf 954873085252239432) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965261) (lf 141296371318792) (lf 7583965261) (lf 7583965261)) (node (lf 138555110105300) (lf 76968230027276) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 114910844559497) (lf 963859940119330832) (lf 1044942872669356074) (lf 114910844559497)) (node (lf 137451571470490) (lf 7822131135164449013776) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901657) (lf 891797397272313882) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663447770) (lf 1098956382188896270) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 85837127663781805736280076) (lf 878304192522305566) (lf 1126007667170099268) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9298113862040845713436) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 1157559257807093828) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 135247849357332) (lf 3375377) (lf 3375377))) (node (node (lf 1342130966965370923) (lf 918829992434565166) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246156383649867) (lf 9150512897748741242926) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 138554572898476) (lf 7305604282303086018568) (lf 138554572898476) (lf 138554572898476)) (node (lf 3506497) (lf 909811792090578970) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112710479126669) (lf 3195253) (lf 1099009158747635748) (lf 112710479126669)) (node (lf 31339772796967) (lf 1144026466477916236) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033618231379) (lf 891789696731193356) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 1098955282677268492) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139004497941) (lf 810737553325326360) (lf 1099009158747635754) (lf 29139004497941)) (node (lf 16980091067) (lf 6862891440528599253016) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 5503221793) (lf 67626206978075) (lf 67626206978075)) (node (lf 2089087) (lf 1098956382188945422) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 878297596123529256) (lf 9076843028238220197958) (lf 105014032031887)) (node (lf 7822338331541218279556) (lf 7895981175048344272936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777873) (lf 141303216980050) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 135247849406484) (lf 3490077) (lf 3490077))) (node (node (lf 25841409253391) (lf 900818892459933748) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 9297996782744185028662) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374734) (lf 891787497707978760) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3490121) (lf 7453376403172240179226) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 13221568645) (lf 3490133) (lf 134148203528228) (lf 13221568645)) (node (lf 3288702993) (lf 954863187500105782) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 9371873843126332932172) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175145137) (lf 1098953083654127624) (lf 16175145137) (lf 16175145137))) (node (node (lf 96216999387275) (lf 3506557) (lf 1107993268392067110) (lf 96216999387275)) (node (lf 8120639513) (lf 1144031964036055126) (lf 8120639513) (lf 8120639513)) (node (lf 16376307908) (lf 1071934784021995534) (lf 16376307908) (lf 16376307908)) (node (lf 136905775456473) (lf 9076842996352382992396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454280) (lf 878294296783290396) (lf 1071967769371164722) (lf 972878685320454280)) (node (lf 12819325103) (lf 7527028270378879615000) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 10804936746) (lf 6241869901) (lf 6241869901)) (node (lf 9445881518900173848766) (lf 8781559984283183562766) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 160532187676709) (lf 1144006675268616232) (lf 9003083092232709718120) (lf 160532187676709)) (node (lf 99135164195684672269221896) (lf 9371927866530652176424) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 8559919828922833928200) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375401) (lf 1071967769371164692) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110511187435657) (lf 3440993) (lf 134148203626532) (lf 110511187435657)) (node (lf 32439284441139) (lf 963872585778118714) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297862) (lf 9298276025712291807322) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 9076870015751124008968) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 774708755769425936) (lf 1126034055449444390) (lf 82209907429036952849072140)) (node (lf 67624193450027) (lf 6420151563962208682000) (lf 67624193450027) (lf 67624193450027)) (node (lf 16577650887) (lf 141300532297748) (lf 16577650887) (lf 16577650887)) (node (lf 68727731871803) (lf 8781343811501069385742) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407194820747) (lf 1116982328255512604) (lf 1108019656671526962) (lf 120407194820747)) (node (lf 466977) (lf 7895918118056491204636) (lf 466977) (lf 466977)) (node (lf 6376054815) (lf 141303216980018) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 1098962979258581012) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678565896) (lf 981879287706239020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 7600896323561772761134) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 74769340989448) (lf 16040943819) (lf 16040943819)) (node (lf 3473717) (lf 84667898560538) (lf 3473717) (lf 3473717)))) (node (node (node (lf 42333143965709) (lf 3244399) (lf 1071967769371164708) (lf 42333143965709)) (node (lf 64324987412501) (lf 1117002669690388552) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 1044909887320236040) (lf 7583965201) (lf 7583965201)) (node (lf 138554908508340) (lf 882782497342128140) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 7674638256168252850312) (lf 1134996725959720976) (lf 1126007667169984554) (lf 7674638256168252850312)) (node (lf 4094124077) (lf 7895963147455695224848) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 141297579606042) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 909805195020779534) (lf 2072701) (lf 2072701))) (node (node (lf 103364831715482) (lf 954852741804097566) (lf 9003083072441500418116) (lf 103364831715482)) (node (lf 9445588753034933305504) (lf 7379454321087469649950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 1157552660871446598) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 108856349081620) (lf 3490065) (lf 3490065))) (node (node (lf 24741897609229) (lf 954870335063883822) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 9150666020136072118318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574799) (lf 74769609555976) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195205) (lf 1125984577425588250) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 3355787302) (lf 112711552966797)) (node (lf 65425170161703) (lf 1080977171206242382) (lf 65425170161703) (lf 65425170161703)) (node (lf 7718232147) (lf 1157552656979132428) (lf 7718232147) (lf 7718232147)) (node (lf 136356019486902) (lf 891789696731332620) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 12282224793) (lf 878304192119652376) (lf 891820483057057842) (lf 12282224793)) (node (lf 12684992669) (lf 7895909108658213191704) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 134148203511841) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634616894) (lf 891790796242960398) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966579343) (lf 878301994170105896) (lf 1107996566927065162) (lf 14966579343)) (node (lf 1630279) (lf 8855220874082240544808) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 141304022384722) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 5503336468) (lf 3440927) (lf 3440927))) (node (node (lf 61026049777679) (lf 927840490224205876) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432133) (lf 9371864826031473524794) (lf 14027432133) (lf 14027432133)) (node (lf 1144045712696787118) (lf 1071931485487153160) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3244363) (lf 9224263834251578359834) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 40133852274697) (lf 3424599) (lf 5503270948) (lf 40133852274697)) (node (lf 7583703057) (lf 1080963977066709046) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 9372026965513663807564) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395))) (node (node (lf 113811198713999) (lf 3408255) (lf 111056177938470) (lf 113811198713999)) (node (lf 16711622839) (lf 1144034163059310682) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 1157562552718147598) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641238713) (lf 78068681179150) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 810737553593761820) (lf 127550328815666) (lf 3959660571)) (node (lf 12819292319) (lf 9371702677753190219800) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 141300800765994) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 1107963581578231822) (lf 1056889) (lf 1056889))) (node (node (lf 161631833538599) (lf 878300894926897196) (lf 9224480056511715786868) (lf 161631833538599)) (node (lf 119310502125765) (lf 8855220876281263800364) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355079848104) (lf 639585916695986184) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162411) (lf 134148203888660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900803498022609028) (lf 3539297) (lf 107757643005988) (lf 900803498022609028)) (node (lf 3959873587) (lf 1116994973108994106) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125265038) (lf 9372081032898448162936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681428) (lf 639588115450806284) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 97316511015053) (lf 837759150552727568) (lf 111055640870954) (lf 97316511015053)) (node (lf 67623924883483) (lf 8043465042451602014224) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 141302814277652) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 78068144439310) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981871590655615114) (lf 878294296917508126) (lf 8560181070686570725444) (lf 981871590655615114)) (node (lf 1564861) (lf 7600842270470639566876) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 891820483057057825) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 3355738132) (lf 3211529) (lf 3211529))) (node (node (lf 127555698294953) (lf 1135001675037114412) (lf 127555698294953) (lf 127555698294953)) (node (lf 7969930299079227113608) (lf 7600959373956556062766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980517069) (lf 74772293779464) (lf 16980517069) (lf 16980517069)) (node (lf 3391803) (lf 909811792090546202) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1207006484530167821) (lf 3375473) (lf 130849266352164) (lf 1207006484530167821)) (node (lf 93091568025198314593337364) (lf 954875282128011340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448465) (lf 639588115115261964) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 1098955282677137420) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 679957) (lf 734173610880778264) (lf 111056177938474) (lf 679957)) (node (lf 4094074909) (lf 9371864802941729341456) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 17247289380) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 1107963581577871374) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551816850933027127310) (lf 1080953531370700830) (lf 8560199086184591867974) (lf 10551816850933027127310)) (node (lf 1613893) (lf 9297915704756752678942) (lf 1613893) (lf 1613893)) (node (lf 761889) (lf 141300800831562) (lf 761889) (lf 761889)) (node (lf 3424537) (lf 134148203528212) (lf 3424537) (lf 3424537))) (node (node (lf 12684992653) (lf 1080959579020197934) (lf 12684992653) (lf 12684992653)) (node (lf 44535388921925) (lf 9372080992216517935150) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 909801896485879816) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3162439) (lf 84667898675226) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7527046286980976582794) (lf 3473785) (lf 107756703334438) (lf 7527046286980976582794)) (node (lf 16577454263) (lf 963886879429279828) (lf 16577454263) (lf 16577454263)) (node (lf 48933972369477) (lf 693632416597884942) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440393817) (lf 1071933684510507020) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12215107736) (lf 927831143637172248) (lf 1098986069003108402) (lf 12215107736)) (node (lf 1564735) (lf 6198817661073102192664) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 141304022384676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889951) (lf 1071934784022134798) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270367) (lf 900827139132686376) (lf 9003083075740035301450) (lf 270367)) (node (lf 179226167328839) (lf 8043618178033072422952) (lf 179226167328839) (lf 179226167328839)) (node (lf 1597603) (lf 1157560359734657128) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 135247849472020) (lf 3178789) (lf 3178789))) (node (node (lf 131404458745999) (lf 981883685752750132) (lf 131404458745999) (lf 131404458745999)) (node (lf 936861435992506508) (lf 9371873833230728282170) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577380161132323209296) (lf 74770146476040) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3391821) (lf 1071941381092163610) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1188989886728962057) (lf 3359067) (lf 135247849406500) (lf 1188989886728962057)) (node (lf 16174686383) (lf 900822190994817082) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 9298140911126400680014) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255365235) (lf 8560199052099731406856) (lf 8255365235) (lf 8255365235))) (node (node (lf 783713206245908618) (lf 3539327) (lf 134148203888678) (lf 783713206245908618)) (node (lf 12416524441) (lf 1144046257687216240) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822162) (lf 2818842644) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854497302812229816) (lf 693632410356760590) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738740763) (lf 900809546141335580) (lf 137447141425202) (lf 50031738740763)) (node (lf 17114325151) (lf 9371873814539030609944) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 141303619682346) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 9003083042754686468110) (lf 2105593) (lf 2105593))) (node (node (lf 22542605918217) (lf 900814494413422636) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 9297969755648862617644) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 7453124191697502322696) (lf 7449960491) (lf 7449960491)) (node (lf 3326251) (lf 1099005860212703252) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 1107993268392067108) (lf 9597722763)) (node (lf 11289920815357227335731) (lf 918844286085726280) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436465225) (lf 141296371138568) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 639588118403596300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114910844559503) (lf 918823943845543952) (lf 135247849472042) (lf 114910844559503)) (node (lf 138001528610971) (lf 6346391609265000529936) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 84664811528218) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 909805195020763150) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 15944730714125) (lf 878297595452440606) (lf 9224281871739832057924) (lf 15944730714125)) (node (lf 1548473) (lf 9298077833243826683932) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 107757643005985) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 5503221780) (lf 3326221) (lf 3326221))) (node (node (lf 1044936280432255112) (lf 819750800632234030) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8560262142083443753096) (lf 8855355985369596788782) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 138554573144268) (lf 1107960283042840584) (lf 138554573144268) (lf 138554573144268)) (node (lf 3375425) (lf 1125984577425555482) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293049483) (lf 3482023) (lf 1071984262045827108) (lf 95118293049483)) (node (lf 16376070325) (lf 981896882039767116) (lf 16376070325) (lf 16376070325)) (node (lf 16174948553) (lf 76974471397388) (lf 16174948553) (lf 16174948553)) (node (lf 13798732086666477846582) (lf 693631313932140556) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 3556974613) (lf 774708756306296856) (lf 134148203888682) (lf 3556974613)) (node (lf 8389107741) (lf 5829873772398985314328) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 107756703219745) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 891790796242894862) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960982613844549646) (lf 1144003926154002462) (lf 1071965570347974726) (lf 10551960982613844549646)) (node (lf 178126521466949) (lf 7600869293167915466782) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 1157559258209747018) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 108856349114388) (lf 3375389) (lf 3375389))) (node (node (lf 26941189349391) (lf 819754099167117364) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249052440094493458444) (lf 9298113875234985246772) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735727) (lf 1098953083654012936) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293511) (lf 7453367395972985421850) (lf 3293511) (lf 3293511)))) (node (node (node (lf 25840603766799) (lf 3219847) (lf 127550328553510) (lf 25840603766799)) (node (lf 3825655849) (lf 1080980469741125716) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 141296773971982) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 8781541968785162420236) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1253401) (lf 981874339165716504) (lf 108857154650162) (lf 1253401)) (node (lf 8523341883) (lf 6862900447727854010392) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 141300532297766) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578693311) (lf 8560172033800502018062) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1319071) (lf 954855490918711336) (lf 1071984262045827154) (lf 1319071)) (node (lf 117661570228418) (lf 7822338313941447966760) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642281) (lf 1157562559160598638) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 1044942872669356052) (lf 3309861) (lf 3309861))) (node (node (lf 1071961176731410574) (lf 1135006073083625524) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 43435743043599) (lf 9298239979323086733370) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161131920359472) (lf 1071931485487185928) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3359055) (lf 9224443978236673507354) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p41908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c2944c2df029146d63189288989346d46248d3b07163502956c55f015e1cb441852ab8ed620aa954c75710ea20ba396c72d0e99209e3988826a54f215c3b5c8950ed54a96048800a8e67157c41587330ed6056a951c1070ec20522950c71f0e3612bc335529f8b2206da94ec05b001546d6624838d23694746021800aa36b0e246a751ad8eb6040a698c3af06d134b61af8c4b9a62063260cd1ad0ae1305e020814e982b09a49084c0f84f209b45ec4bef9aca03746964bdd8ae247441e3472b8e562f0638e8b838e42312c2e34b4186b62c76698818a95af1c7c38e86488e57012c38e87210b8e1cac0098b830e36305c388856b0aca0d2c19e85bf24f216a42d58b1d1682019456b817d042e113c05991b50e9e07fc21a872f1782303c43085d30bf52e0e38f871b18321c745c18c1a8ec31d8444487548e571c7c38d8c190e3a306c3958b838c624a745ee472b8e360d2c1a48bef037e1cac5c14bef8e3a1c842e3804b0e36305c388856b0aca0d2c19e857b0b7e49e42d485ab163a2d040328ad702fa085c22785ff10c21cbc3a780af00fa07fc21a8bc10106303a58ec71b0e3a306c3888565068a0cf40bc851f05be1b6c447872f0ece051c08882c50a122fbc08c8c148e571c7439085c70e3e1c6c60c8c1b182e1c4414682150afe1cac0328b410a3e0b7c94386db0ab222342ff88738e5a2172395c71f0e3630643908c170afe085414687110ad20d341a48ad7089e17fc42d872b10e61a1c263810f16394a761a483450c56098a625c34b068a0762624cc4b18920e1c62847e590ee217c3f2529b8e621e5294cc71f0e3a191a94bc04900154a56059874b0e561d5c082529386ea4a461ae928fa3761f5a946c4f31aad4a2e10b844f0bfd4a2616c86daa50f0b7c28f86870db64a1643888879112221a93fd1a7038947f61af87d523ce063a8e9d201032934c63bf87d390521f4a3c0c78123fa0d7a5f6c7310eb92f661a283490e3e1c748e98bd8805700ac0054beb9b02347c1598d3097b31c6c38f8beb0e3a2fb41a4834504c62f643188cf199e249fc65e52838ae21f34940c87d107149fe1258d30a4fb35541fe8d7ea4f7011409d52798e421c742d385bea4ef010400551ef8ad615a4008800d077d2b461ed81cf01522b4239ac87d0e691e363c691ef06e949d6022800aa4e709440c7527199720354697526f8e3615142b6526d862204b40b9526b8b161a8a934c2210369499e19a868524cb491c3e1437f86a60dfa92ac45924a9498e9228148824f049c0055261808201d2920c55f2482120a92ec55f24ba1bba92fc55f242a497691c882aa4a70604929489391262254442525b83020b94186834ea4b30d1c92bc33903f149561b083b6a4a714e42b6524d89a2122a632c35108a614e4926856d079a13441b64c6398c631941a7525186c20fda927c3cd08611f063e08334a34b15c48d281c2a49b114c926856c86d70d441b5523ba4760cd2926c3970861492e0208070a4931cc441b4b918e261c5c5c852478e5621ca922c55f0ec222244165223a44605023d0c8890f41094e17c8252a48706040378150a48320b4405c889101520ce39788330abd48fe2b084308ffb20d43fe523d866a485491dc7bf247322544495235879a1412829d05d09de414a129c2cd04fa08bc19a923504a51eae44487aaa46f0cd491ac7ab11121f02919c4d70d4148c615a90b2a45f16a42e2522d8b1e1a8a915c22105d2076267accf519ee0d3a3d6c8750f5948a6174825ca44f0ba4110834ea44b16a42bc52238ece0cd439787c69a1f3444687834e99f333e467d834ea4430c3416051c7a38e07123c2c5710f0a064a90fc08b0e861f6a90ec08b0f0e1d0e43587428de71c4c29686f2a4371bd433847b5912a1ed290cc5ad0af1485e38985310de5485638986f2a42722243b052118e3217f4907c33510ba217c3e24813912a204a906c8570fff22543ff520ba38e0f22904c7210e3a1c6c61485d11849481e0f481ef18fd1f7e8f583728f3720a43ef47258e4a1e6a902c1e7038d480e0c9818d2403475c3c151ff807e4762394c7290f3d47f639487d4a3f716948fcc3cb23ef471c0e351f5a3820dca8f9c7290f1947c63c6837723df1ca43f0474190fe1d028f6c7210e3e16442c9838103320dcc0c991eb8fbe20a43c551e9801e002a8e5d1cb0ae11fbe43587eea3cf1ca43c051e58e421c741f585bea3c7475c3cb519f8b3e467a404c8291011201e4288806a3c307a40e151df8ae21e163c2887f107547760d0818ca3b707bc0cb51d98022002a64ccc991986034c65451d790fa1dda8eac71f0e3a0d241a291d384b61922393c727079147468d187ee8f5321443d451cf816a473601f80a2a39721048e4c7f10795471e3ce87f190521fc2393c7f10ae21c9c42051c587fa0f2c8e1c37723831f643f651bf879246f61af87eb237721f43e651b984ca46de3368d7d04da34ba391c7990e461e140c951b5801a15d42b991b3807e002a8d8d1a1038d46be2b88377235b20ec3ecc87f0fb11e6e3cd81c4a35715c48d281c6a35321ac3cd483d907a15c28cfd19f234f15c48d2c79b234721ac41e51a18f3235ae43f87849a5734ac314861b1a6134ae6b5861d1a55467e0f481c69933035406c8c98a33b0d2c19e81f8a337112c10a85810bf946661a58349036d) (ReplayFast.packedGroup 6 0x85c1048bd28ab305e416d804d02910d0e1a1834108ba019c06843638e2a145c31a86da84c709341288f6a827f0a3c263806b8abe4aa4081402b84c600ac035803f027d00ae015800d0ab10d366b881e91a09098e38e8b830ad60d2c015871d0e420d141fb85ab254500ae035807d0e3a1c6c56b87210e3e1c441a6856b0ad20d2c1a48345005615ec1cc8263027e00fc0228151169205e43a680d115ba085c227928b10c220d43a780b125b6013c60d8363021e2c8c00b80e9181a4954615474d875e16421b1c06b04c604fc01f8c5b23aa32f438e871b008a0d141a68151169200ac1cc871f186e15ac2b4834b069203440878c3f15ba2c8c00a8017009e01345c98c0d18362e9c92a922b25c5098e8ea871d0e361c7c61b834d0ad615a41a58349068a003c008815301a2098c0878b4915ba2f8c59180e7197a30fc319801718560d8c606413f8e3a1c6c5528aa7001501b63c6819480571c7438d871f186e2a945538ad70ad615a442e813f00da15f42bf8c0d172600ac1de413f90ba01ac03e871d0e361c7c61b8ad7069a15ac2b48345007e01140a88b4902f204fc2be857f181a2e4c1de803100261d740198add1646113c14784c701621d3442f87590eb6041a09fc71d0e3601ac01f8345069a04fa42ec06b0e3a1c6c38f8c37154a2a9c56b834d068a2c74606857d10ba47fc005813f808a054409f8b4890bb003c42e4b1d8736217638e871b0e3e30dc56b834b069206fc5c9857f00d90e66390871f073216422f1cb1d06b904160ec83f70b8d01ae03581050bc60e941cc8559a3aa1c7438d834d0ad20d241a28263021e4b942488be31646156465e45e3820a01ac8ea871d0e361c7c61b8ad70ad20d2c1a4834504c601b45f1857f172606fc1cd803310ba1244591855981d630aa082c71d0e361c7c61b8ad7181a15f4969806da3aa35cc674871d0e360d241a28cb680d71c7438d834d0ad615a41a58349020a033c56e806b021e2c8c3ad8c5b187e02a463a406b820a1c7438d8aa5154e0d342b2833d00d62d940b9806d24ed01ae38e871b00d62d242b5834b069a04140678add0ad215941a4810f1646305c2ac8c75195e01fc04092e717ae30a465c84310bc647923a8c7510f961fa260bc71b0e3a0d341a48569021e2c8c8ea856b076e12446068c2b002e03a461f406da3aa1c7438d856b0ad200441db92e518a63032035c71d0e362a945538c17001601b403592e1174d041638e871b0e3e30dc56b8013020a15f42bf8c0d17261d74019803116462b740bd828f098e113c64e92948ab3475438e871b06920d142ac4c9d80962b5c38d871d0e3e30dc082857d181a15fc5c9803316461d6c42ed1d50e3a1c6c1a48345197a098c64e8be3049a32a23add1d50e3a1c6c1a68349068a054c2acc2631692039c5f141058e3a1c6c38f8c370eb64b443ad875d020a0ebc2ac871b0e3a4bac42e885f10ee1c7c61b871125d22e4c0198b23098e4b9434352eb95ae1c442ff52e983323342970c71d0e4207242e3479581d214645f045598026475438e871b0e3e30dc56b834d0ad615a41a585590aaa113c2238add18360334018802f00d2019c0258b9316462e9c5a4828d05b62f8407492e0820b1d6c3ae8ad70e3a1c6c388834d0ad615a42b2834b191a0ed46a792e7020a17f42278441088e2b746148c1b019a0fac21841058eb647546b9875d00261c7438d871f186e0d241a2885d10c6217c3e58795020a2c8c0198b93051a06bc65bccb704c609445f141058eb230e438e871b0e3e30dc14784c702091d7656b871d0e36085410b8b9300622b723adc01323aa1c7438d871f186e2b5c3888c0d0896130c3ad8b2325a635cc6468d4f196e1d741c987e7106a218497385fd2336085c5c9802d15b94b9e38e871b0ad615942e48407086e30a23aed1d50e3a1c6c2b4835708fe4b823adc71d0e361c7c61b8c0d09862b5c22580130e2205ec14781050eb61d7441a87cb10f21fa4343839306ae4b968ea871d0e361c7c61b856906920d14131849125c72f8c3198c2aa5c3124461552df90c24b7641a874ea5b7085c22780aea5b321e441a875b25af05ec08252d38e3e4b4a96ac71f0e3619aa969c7210b214b46146828f172600cc59152cf84821922966c353001e0e6c1b452cb88ea191a95bc17b051e131c08192b70d0d35b628f82df0db60514688c88f0ecf20d43b34cd381ba35b2668c7210e3e164a09fcc6f19a204fc65b4cc19982334c15a82b71a21334e69182b11a69330e448815d0e631cc43ba4cc19982334c1598cc2a5931c8438e85c0a58f15fc1468c03a41e17fa5bdcad70e3e1c6c601857f16f54b0e0bc92c2a58b12fc0bc828f01d24b0e083876102891f363e6835ea54707642e0528985be147c36b92850d05354e318828904b133c62b48488986b0a240bc84c701ce040a619c17b0a3e039c9444be182f64a8a3e1c335020a1f0c3abc8750ead2b5e390871b0e3a30d438f8c3306920d1412d8be10c622b5c6784c5398a6354a960c7c3066949969328334a57f05ec08380b3235b1d5c43a874a8e5f05ec43c872f2359203e397880ea57b07b468447b3912a1eca60bc34d068a305a95dd245028d4ae61478683020e4ade43c92b5906a1d6a959c20b0bfd351e67f8d1503d23542629cc530712351a958c04700154abe6a78d5907fa)) (q (ReplayFast.packedGroup 6 0x2c7638a9288827f05ec09f48958e2a4a1a444c717257121fe2e4920a8f2b13043ca487d8a324b1243ac1791ad921a638c8b4890cb1c5c95b438f888a0e3a42fc2d91aa51d3e0bd874e904f145441348518e2a2c72423c717236920d638c92b290531c7c93548258532489a3e5c71f24591a1e38b86868d0b1c5c34246818e2e1a0233fc7170cfd051e0bc8146828b05e40a2414182f205020a1c179028505260bc81488ddf1c4c37746f18e261bc2375c7130dd51bb638986ec815705f405540ad82fa02b2341c7170d051b5638a86d4816705f405940af82fa02ba2fcc7190bf117de38c85f68bff1c642ff410782f6041a080c17b0201040e0bd81028daf1c5436b46db8e2a1b6a36cc7150db117ee38c85fa8f771f2c3dd47698f961da240dc83510491f9e41a881a8f7b20d43f34773906a1dca39fc7bd0e7d1cee3de873a8e7b20a439e473990521ce2402c85f10091fee42f87fa8f4f217c3d347a390be1e8a40bc875102d203643a880c8fc721d43f14821911220823fbc8890fed1ede44487b6903f225440f484590a221a2420c87f108d1cde43f8736906f21f4432483190fa21122b8c8410ae1157e41b855e905f20c42af482d905e157a415c82d0abd1f1e415855e866b1f1c19a47c58f8a0cd227ac7150a4e1aa428884f4a57b1ba42cd85d8a3ff0d448ff415982ee05620adc17702b505760bb815c82af05dc0ab40b182fa02c20afc17702bd305e2258c16972706045c94ba78a722e9a5ebc71b17ad2c8e38e8b22a4671c7c9194c0d830a30325b2c18516c90d8e16c8362a55705f496d475d8a261d72945c719251549b60bf926ca4a30a64934524988b24942904cc53241103460c280d08197061406540c9830a0322067c185019d053e0c0814e86d30d441b440cd830a03320a6c181029905460c08150879f0d541e746158e4218521b3c35106cd0db61a8836ca33716941e443d38e32466a1b2c35106c90df61a9837c86f30d4c1bc437b86a60dea0c1c35507a5043e0c1810e87a30d541e846a38e3e1a8a387c71b0e1d1a8638f86a08d3f1c7c34f469d8e3e1a7234dc71f0d3505ce0bf81728e1b1c6c386470b8e361c2a384c71b0e111c1e38d87068dcb1c7437243bb830a0eea56dc35115b5490e17792428f2321d43c847c9866a157c92487c88f7f1efc19a52a9866a1f2c3e4529582c20282948c4df1add468e215837ea26700fc05a8074993306840ca484f808a326221cc439109e44cc314918c909f1894313911c88731884311861f223d10ce2b891a3109d080621c8563086507f60fe833b04011e9644a87a4a51b0dcc940c7d90ef149563bb818a907320e42b8524f801e0ef290ec71f0e362b5c613857d1815482e5b883fd191147068e083ca8f9b1f5c43e87cca3f34a441b951e5a51e0d6a8d3c59b0b4235725f8c71d0e361b225cbcb9717ea2fc2612c0dd1a4d2fce56b87210e3a2fca5f8c71d0e362fc25f9cbf30d5630926b7c16124f530c60069276831309340c44c2384ca124c6104c07a43a065a3a2c8290e89301668a8d1b070e344a40cc80510be20625bec72116fa301c2c1857f1809301e390871f184616046034c2d834a0652436c85110d92206428888096db1c8438f8b6d178e15fc5e24b8995ae309c2bf8b88977730c46be4b6b8e3e2daa5bec7210e3e2df25b8cccd185a35425b7d1a724092dae5b78bbb16e215f45b54cfb99f6079c0f78d1c99f74af467d4ccf86ee1f643cc4ccd880a101c6a64c319aa212646b34c2d87fe35725f4c18f0eef15c4940877697cb2f949468cce97cb13c42768ccc971f1c7c38d8ad7186215fc5c74bd997ca2fd438e8bd917ca1aac5f44bf98e421c7456b8c2d0d562fe23edc3770bae21ac3ed44f589ea1bbc4128835113930ae390871b18551f7e3ef819690d721ac4274d359ad61f3a698d28306bd330e2cd91ae96df1c8438f8b6e997b12243234cb78b3e46aa657c79b06ed2eee2bf858117752dbe5e78b6f0b062ee2654c16101f92fde1f483b49107314c390871b17e617445fb479f8f3e1af43de8882907f20fc2b84ca19a6a03746b74c9da3be0652607cd2106960cf41a4834519f2303c6874b878b4a1c7438d8bcb17922e1635586a923f12df65c28b870afa2df25dbc7210e3e2f1c5e2857d176d32660b080a498eb1fb42ec884d90fe2132610d1f1032d210e4218570907720ec2b84c1f89260dda5f3c61f0c4e34ca5f2c71d17b22f943548be697eb1adc357802a8d5b1acc356802a97e32e5c61086ab183d2e5e38e871b17e22fdc3548bf4972b2e5c2e78b9498b7482c0e34c538baa174c56b4c3f9a32035c6504c3787ea16fa615cbb7181617446024c29808a326260dc017041e013495f4c178e3208542c085fe981b088c0664be38b3a175c1e388538fe2214a5ebc53b0e1d2f4e2a084b08777118c11580ce87730ee42b383ba974f11449274b93801a05325c1c4590ad917f638c85fc96cb11840664b49841617ea591c6450dc9054e0c08152963b0b7c36c4add8a221c54294817705a61abc08f82fd19861b6256dc00f1a612b56265853f08a615b2553c5a70bdd21762c4858b0071209e1ac844507c11e362af92ab02bd1dd608f86af045e3f721c7c4bd06b20e3a3aec17905a204640a2475b82b613dc41387748e9f12ec081474d8e9a2b541058ada8e9b) (q (ReplayFast.packedGroup 6 0x2edc5dc83bd001e0d4438f871b069a346c69186a702662e22353cd23177200c4019813319f61c8438d874d2412004c1a2833d18fe473c0518b1f008a0bec1628882826748243908345067a17443548a6f17e604cc60e434d95a607a42b593610aca341421792090ad22edc5dc83bd0b3a2efc38f871b0e560d3468586a717111cae0f681e103d615ac9b085651a0a10bc90480130b3a0d5c38d803100662c643538ad715b22c7c227804b07ea02c439587490a361fdc1f04b1f8e3e1c6c388834515ae309c56c8b1f02fa113c058828f25ba0cd416f815316852c660f680130e360d2c1a28ba1192e17448e78c7303b233dc0e78ba295a72efc2b5856926c21594682842f176e2ee41de800f002616741a887210e3e1c7438d871117962f145e48bc719062db42fa803100662b4c58c817d051e131c6978bc3166e2ebc16982ff0f852cde69189c906a20d1419e82a7058a071c093879d166e47643f88c73009e0f1a5e1c71d17921c6c5e589c9068a0cf435586a9175e2f0c099c2c50266002a697c56b26c21594682842f13923232641c56b26c21594682842f0b3a34f25dbc59d1a0a15ac9b08565085e0e0464183fd1a5e2edc69ecd1b170e31246bc4d2fa6c234bc1a68d1a9a5f15ac9b085651a0a10bc9048c8307fa0e042ce8bbf071648742e88d2f17421a9e35386a923952e86390834b068a348c62a81ed192e473c63981d919ee073c5d04d2f8e4229bc646c3512449320e1c0856b26c21594682842f1a9e320c6a38bb6990734542ce87210e3a314c5e7857d15ae2f446248d550d4e1aac8d54c63a352071a624c7210e3a16a42df85c107aa072464681c2979f314c390871f0e362f3c2e78bd4977f15ac9b085651a0a10bc2b483b51a5e2ee45df8d591a9a0e1c69e4bbf9a5e1c8438e8bbf07aa318c1fe8c491a824d8c6bc85a90b7d31262b4856b076a4d842b28d05085e34bc5dc8c49176e4b3c6414c638ad215ac1da93610aca34142178d2f177231246a78d3b26ca2edc1ed840518c6473c6434bbf8ad215ac1da93610aca34142178d2f177230142cf8c490e3a1c6c5df8d490b524b2c8e78c83191a071c15386c8991b1c7438d879d0fe2466c26f86c6990715a42b583b526c21594682842f1a5e2ee460281ed26ca320c1c38c8ca59715ac68287210e3a0fdc2df4d499aaa35241c38d78977f15a42b583b526c21594682842f1a5e2ee46028c490e424b2c9b19365170e101464391cf07ee1cac2e78bbea6cb15a42b583b526c21594682842f1a5e2ee46028c4903da4b3c64353638ad215ac1da93610aca34142178d2f1772301462483fd070e2e1c0f68c8d259f473c08252cb8ad215ac1da8bb9180a167c69d8d4107fa2edc90e83c724121fbc353883c9a5f4d846b88ced26c2350c6a883871a3a34146ae85a50e3e1c746978d7b18de359c3bf87d3251f4b2c1ae4d678e3e1c74967818c9a5f359c3e985710c3a34ba6b3c35d08f2359a082c7210e3a15ac1a58345020931be0d08d0897334a3c5cacb951731318e1a58349068a0cf46378c69070e318a947cc530e421c6c5d085d1174549561c38b40a3cb16ac02183ed079d34162d587210e3a0d2c1a285c10b7e0fb40ec4c2b900a226a5dcc7210e3630ac6298bb90b9e2ef2674c1cf24a931461c38c5099b34a3c1b94c51a3ca0dca5b5ccd719d233b466c81e916d531166828c5103423112682c19f035234129b0c7210e36169c2f4535f8b4e179a9aec5ab079d4d6e2f2870ea6b30a5c3505357863605ca642c033053e043a641cc83190a15b29aac3810b294d4e18a9351852a09e29a7c0a501424d3610e80d0a697221c3e05349810602c29a3c0d31d354d161368194a6870c441604ffb9ff60364890534185821b3299fc2e105813a1e728847f1d0d4836206920d0bf93e4e06a8f92837b0e6c0de533d81ae3daa99dc4791ead4ce606a8f7ca66f07240e2533587fe0f1a999c3891b954cc624c8374a65f11541bd523ba4761bc2996c0dd1ced4cae249837ea65317ac11580a2a64f11746065305a60a1fca42ac72910a94c061d7930080f70034066407780f6000403b5325801a00ea991c2970d3d4c861c0819916814c7e06a8e508e4b1c943bd531d81aa3d0a98dc4df07aa466a3adc5290eb548b61c0922ca63316542c882a10d3d4c5e0d08d8ea62b00441b45313a3ae4c0a234c83d0ae21fbc3e98468a6230e041bd4caf8ae20ffc657530f8b5a49aa0c0c137030215b2986c0d71ed14c2e3a2879ca6130b343e447d586b6015439f87d4a60f08740fd53058e52070a1cac39506f54c0e0cf818aa603003c1b552ff81ba3d2e06b8f4aa5fb1dcc19a52fba48e226297cc7730f714bde0f38196a5eb035c72652f3900a20ba978c4cd0d3d4bbe13c92ed852a03e2975c83d03ce46a40e152e9833e1e12973c38706e911a61af846907914b960f381c2a4c7498c37852e381ae3dca6e3c38d1b8d470e1ff91c3078d4b860b0809ea58f0af496352db87f22f72968c45d019d4b1e15f834ea58b0bcc0a952b990e2221c36b52b787120dd2916d22d06f54ace06b8f36a51306a40c551d980824762943d1e3031549ae1a88578a4c720cc44e522d87f20f1a913c35324ed488e120818ea4170ffc1bb51b5805e033a3adc1770eb535b610a92c69aa705e49314c1b82f2488a5a4c44d1835) (ReplayFast.packedGroup 6 0x1c46390871d06960d142e383690022076233ec5a70af119de2cf81c28be71e7c0e341bd87aa0d6a015cd05005504ce30d847908e500ae099835326c215ac2b4834b069206f42f9802b0b5219dc0da8cd1077e2dac62285790e421c6c33cc989131e17444b246778e361c7401585a90d921b1c2b28505026206f408280410be604cc1a993610e4215ac00692770b7e1704034809f086a2b4c4e4865f93ba173c4eb402b805632822fac1e9032517ce01593610e3a1c6c6ae8d1d1afe16a436482a719da16942fa92c9039213a694381c4805706f49b091a70056357468e8d4309d20fe467685f50cbe07242f98cb88cbf062c3bf8b730ef517d69b0819918de2c7a2f9c7210e3a171c1ea83c70fd646ec1af847508fe4a646bd44e980564d842748cfb19261a942b285f3109e14222f9c02b26c21a941a48345067a0b0c58c85f504f22f62274d361005634749b08d5d234e04cc9508d7d0c3e13a4390871d0ae2210c3f887292336166620081c289d335f430f8bf5235510060e4874c8733009406842af910e20aa0f5d28b25be4aaa0f0d28306b900ae19e834506920d2c0158d0f01ba3462015c6a5068a0cf4161802b0bea4d848d38d331ac22f9c159840109d106fe8e4879c80570d140de936106921ba40f081bf04ba00ac3528345067a0b0c38f871b0ad615a42b284870a062d0c6298b97086a35bc6608be517f9078638f871d19e2191a0dfc6e90c3e1a941a2833d05864d848d3871b1abe2fac2f941bd837e197c33b81bd04ca0abc0f091d51a3e04cc1a985790b3207ac8ea8d5e855f4d8493841bd8cee04cc1a981bf0af216a41a2833d05864d842b281bd1632140c5ec41bd8cbe19dc30f83990ca204cc1a981bf0af21ba460781bd18a607a4157467782660d4c0df85790b5232820f0c65f0ca20782274cb3709d1197e2fa8cd31a6517d69508132873304cc1cc8bee8be72ed4200cc5309d10abe2d4859906960d241a2833d1a1634042748cf883d71ba430f813309d220fc1fc886d265619820f0c13306a606fc2bc85a90b320e640f082af1ac207ac6b142af82660d4c0df85790b521664390871d06960d241a2833d055e360c30b867510862f3c8f38bdd07aa171c96681c918aa4a2467a42af8e421c7430c81eb18763484421872909d2314c5e78401038e19f433d82af0be61aac2e78bd08be71c4456b802b0bea17cc36886d30f9113a62b887f110861ca4390871d17ba0f2c1ea8bf5266e171a0f5c6190cea1ba432f886d107d07863888c391ab2346c6bb8d790c3e1ba441f8ad7005621b436886d30cbe198433c8677092607841fc837e83c3187c41e886b0ae21fc45ee83cb257a111c27481eb03c21f225b9c7f123520f2c5fa81c496872dcc5a18bcc96e718bc31a8bac837b0e6438f871b17aa2b5c1a583490afe15f45b981bd17792dc61e6850296db12bc1bf4b378e421c6c59b8bb4968718c45d54ad386960d241a2833d240e2b4c67c4b378b9e2eca2e5c5cb0ae12c7e6688d7096333424132871f0e3646da441c5a517b921fe8e9818a8e5720ec420858682671c7c39081330b26164439593611a1206641c0871b23723544036849325aa2eea395c1330e421c7c2c883811a0a15ac9b08565085e1c741a58345110621fc0ec85c70e560f5458f83fd16312c7e68a8ce3039e31a258cc59d23ea0f1a569c1ed03d231ea43fc8830b3a1c7c39081330b2606642c883811a0a15ac9b08565085e1c7456991cf075e2c64903819310fe1e2c3c18d151a76321c67187d323ae33341ae8d6718922e1c5e48bc70c5e360258cc1330e421c7c2c98ad30ad64d842b28d05085e473c441859d06960d241a2833d19fe33e41fe8c7b03da2e1c6248d0a95a70d2c1a481b491071c7c39081330b2606642c883810ad64d842b28d05085e0d2c1a28d4d1a2e220c0ec8ad318a607b464491cf239a3134053801d06e61cec3f04ad3868a3414099834b110607646a6856b26c215942178d0110ff1c7c390859306960d248f681b5239e21fa441cd050266339468b8d4d0e3e1c842c8856b26c21594217871d0ad2171c2e085730b52358c39581cf18d60fd41db8d01239e00340f4887f17851cae390871b173104ce5df8351037e04cc2bc45b583d24692099cd050ad64d842b2842f177e06fc0998d5d0e5631ac44185b515a52b6641e82b718c52b4e68b87210e36340467281e9039e2e52441cbc10e574d846828bbf037e04cc6ae8d171a9a0d442b58565085e1c8438e856900220fd42df83690b520ef46b191cf191221fc0f68bc2837f1c8438e8575186e1caa099d36102662efc0df8c9326c234145b88d1d0ad615942178c8d1afe33ec5c341bf985206fa3a6c3d50b8d0b16439889a837f4d840998d71177e0d442b585651a0a10bc2b4834b06920b146498b710016003c1de81bf16f90b169b08bbf0ad61594682842f0ad20b148e7801107ea0ef41b442c58ad64d842b28d05085e028c1a8834b23d20342099cbbf06a234142b593610aca10bc2b4859d176e2ee41de800f0266101462983fd190e473c162800b0e571c8438e834b068a15d495142c59a2a34149b08565068a0cf40228cc90e5649f428482c509e60adc5d8472b98923452099cbbf0e421c741a58345026616a4353c5bf0b820d361fa81d882672b4c5df856b0ad24d842b28d05085e)))) (q (q (ReplayFast.packedGroup 6 0xe6c1be4cf58a921c2a678c5af030533b600691b299cb14e41e84ce385fa0aec97c815c830b1bd42f3417f830a05fc20f80a096d7067c5b5930299af48040c54cd3a33616948e3433d867a0512668c1030eae4b02666c53506160572664c2df0dad33063448596997346ec8eb835d01d6063261bc457186d328629b8504992f01140b081530269324e1d2837a8fab0f6c3ea4c89807600d426584610591321e10d821f0b25320e10b844f0bf931fe18d85490bbe1c3a63dc28f098e31ce96b91ad016131be1a984cb096131ae03f830702bd31a61a9835508a610c2632c4490a2a20b2631c3d707b220b262dc28f0d05315626884c906f9314e18c8541189b19a43874b2385da2c8a625c047083e0f3a624cc0b265e1852623cc0b0c2a118c01c4c458b5e10941e74c3f88c2033a61ccc39187e101420390fc987f443c1ff910298770c7c2a4817298733bdc77783fd1de130de10e8097019930be29d86c50e152fe618e8bf898530c643854bf38a6e2fca613c3db06b530962a19356983b0e341ad4c0f808e16ac1e785c107ca1852605c45f0c293026880838921e9301625780fa9803114421a4bff8cda19c426686a297fb15143864bfb87120d6a5fcc54526b52fd614f80f697af19a45eb4bf389962e0a5f8c40507952fbe1fb85c297d70b94095814e97cf151c2a485ee97cb088417182c697bb11fc1ae4bd987aa0d7a5ead3130f052f463bc9302979f2f3422a8615085e08041158547013d2f3622a85e1043e1852424c3870b0a0dcc3cd8848979714fc16447378dea19aa1bac7d90e6e35ac1ba801f032a124c07f826501f52f2601f80b5001a1c840398bc785de053a5e2c5e7012e17a25e1c66726452f0626686a08f970a843e54bbf81ce1d3a5dec2f904fa1f025ddc2890c621a0a5dcc541063219a43854bb787d24d725dac4db17670a8c0874bb184560342425c1a50b0e212c0ca4baf8996136407d4bad801a054a246c10f15b612325d5c76102052e8e26d86a297430eac2cb4b9987ea4c525cbc601172a0c742f34b958c0217aa5c7c07900e6088c06741818c02170a015c02b03012e3601592c6970700ac5c14ad580562b525c4c02b18c9209601592528adb00ac412434f8056496a164c02b0ad90b1e015834e84c30b1c19b82c884bf098419f825e970f00340858ad6886710cc2ec4b858e4a063a5bec2c50bf92dee625835c96f30fe41b94b438a6a0c2c92e4b4186161bc259bc53506161f2258cc5750d8e04c43644ad7816a00da569c14725561d9639687648e4f13b4393486b851e131c34287f38bfa21cc43b47eb834a064a3e8c2b7038d1e7e2fe92df01611dde15991aa8ea3011494a4721801a44ca38fc7f10efd1c763a883908e231ddc0c646ad87b62f72353d2471059192e8ef91da8b33067c036456b838e4c2c0454569802e4afa1a5c86f24721bba19ec33d0ebd0d260bc82db00a64aea19ec76b02b5026e10483488057341458c833d00560d2c04d842b233910062d3834d86a615e204dc33d06960fe41a98401070200ac0ed809b069a21ac38883d507ea15e42d485690ad61dec1e387f30e52071c3568cf7039e31ca2b5cd230c4a34622b4c09b08020e0438883d5069a0cf496d834a8acb47dc1e3434d8b4a167468e434982ba02c41a2c72d0ee104160d0819281370cf4200838106fa0d2c1fc86a7095e026c68d8d651aee18842cc409b867a00ac435834b0ad634142b2843501360d4c005833d08020d2c68283f90e3e1c742b48349068a0414006834d0912096c3258d2b0b310d36689838d188d0d2e9888400867b1a9c200802b03b61c8438e834b068a0cf40fd85a7168649e42e083f907aa07243bd834d18091a9e200838125a51006390871d06960d1420086a700560d2c19e8b368e9b09440c6471b839e49ca200c02b0fd61c6c1a9886b08020fe45a1837b0f3e002c015834b067a07fc6828ad288031004682874d0fd6356468d8ad71ae51006682874d0fd6356468d84010fa2350438f871d251d2b5e56b85988803169401581db0e421c748d487ef038610041e34ad78c36359238dc74d0fd61c6c68283f916864aba38dc74d0fd6346c6828d590b4a00ac0ed87210e3a1c6c2e08ad70b7d1c6e2b4856b0fd60ed43a68d1b1a0a35642d2802b03b61c7438d85650b4e16a42178d7918162e1460447eb8056076c390871f0e3a0d2c19e859303321fac0fd85a7168649e42e083f907aa07245bc8b4119ae47b46714b799a7647b467e4b778b4a46923a6c02b06960cf43a68b378b4e07ea3a6c71d0af6341401581db0e4215942df83d5187e46643a684df0a062fc41538b3701ba349c2d28c5a966f341459b8d568e9b1c7438d8345067a1b1c161874d19411dee2d2877a96e706840c58b6ba402064a425d1f31095166601581db0e421c742d2884317ba1ca42cc4b438e421c6c9af4b378b5200ac0ed87210e3a1c6c96485bf0d8e07241ea84df1a32466c2d29304963f16948d54b199aae34146124ad787aa07243bdd305078d1d363a6877a95a700fc08247eb80561c8438d834b067a07ec0fc85a70fd521ae390871b06960cf42ba919d03f61fae21585e68f3f34148f781048ef72dec5fa8b8e8e9b1c8438f871d0e9a2fd43548bff180215fc5bc474d8e3a2fe43a6857f171a1aac5bb474d8e3e1c7461786ab17f5) (q (ReplayFast.packedGroup 6 0x4f1e1d98b8697d3167c5f453c58dba17029aac7d91ad60dcc9aa8192a7871b3c9bac1c90b8916c62d89374a62716c49895113a226479473d53c18f6a0aea9dfc387034201b29dec4c90cdd4eee2d78578a77316ac2bc53b789de43728aec4f122b94ed636e85bea767089c06753b18a821c1a2f9c6e90be54ebe2d2859d21754d560cc9354a75b0a4c13c53ab863e1c3a9d4c03b006e089c0db46618b3619822ebc5f10bad4e9e0e485c2a7171b749c58cfaa74b1b7432753a383b62e529d0c1ed038d4e7e27682b323f54e7640984a0a13b13bc84e5265a4ca1a0a9cdc5410e19312e2448c4aa6db1f9c250417f86f605fc1bf486da6da19aa330c83f10da19829ccc58f24654e5e90a939582be46b6398889e98971a24326417f82fe107c8d68c4aa7271a243355391891219329c7c42b19254e361598fbea7171b1c9c4c3130e1d343e2d78d0ea70f0e040de502185620ad481053858b6215e288ed11d0c2e446a823c24f208d4e0e25791a2a7030c742f28bfca6ff1a143f2c7e507214df61f982c8902311fc7b047698ed22042214c429082e0b223bfc77f245b1f4c3f8922d06b54dee2808d56a6f3167420291caa6ef12a4213837ea6eb14041e853738a0a1b2a66bc1a103d2335a9b8c3a306f94dbe15a90d4a6db19bc18c8bfca6d7141436651c1852e1a8a3fcc3ff2382482a1c9c3930fc61fe29b4d2d91ab92036406848096f32de48e74c1f87f2307a985c78323ae4c2a9b3c6f50d994d960d08d0299af335c0825363806a2d9401d531588f64c529b0c47b08f23e7a40dc81b111d4d7623d84791cad4d6e5f68890a66f092c72b532f87a64cae0d69325a536218a991c24d04963d9298ac4791ec9487e90f8372a3171874313918aa62714040c1530b849606328c2c29104b52fee1c48bfaa1f7445c31391848fb7101c3ed50cfa19e3f9415890fa8f2b0b443ca530584da01b266cc4a70e6d2fee66c8bfaa5f30e1c6ed52dba056069480252d587120dca969cef30c4e3c6277ec6250c523bf2968c4790bc534b623d824b1a594b3e30d86291df14b361c48bdca597087416352c988f211ec7c552c78992122295ec14f00e14aee1ea8d30a55f08941158074a547060c950c5370a0d472603892d100f13c468e48f110b463b8294cc2e104b94a3e77b928781ba3c4a59bc177166d2dee1c48b7aa4fb0ec401c527985ce0b0293bc30d058d49c61cf8036a3df0b940a751eda3da47bc78751ed8b3a47b25e5c18319fa2f2a933c0d91d4d49762b08490a4b7159c24852558dea1b1a753cea91d5e0ff475352539dee093478f521d843a033a8ecd1d91d3a092c77c520985c601da903c31d0e1948060eb81d5058d3bc677885a51db547de267803aa3eb1bd433651ef8b3e3b828f6c5a51dc9469e1c4835ca2030e84252837c9e2b469c8808f14a3d316941e551a788f2469a8efc04308220f9c1e751db83b6064a8ecc24d04a23a5a687c41d079e343c0c151d5874a0df28e6c4af06f947262d085a51dd51df6422877ca38f0e1c0f051b981b23a828dbc0d71d2d46b65f98182a34f11fc74c51a5843e07e2880c47908f63a7259bc713166d34ae0bd8d2a8907130424147c382f61f0a601c17d1805351e0bd8d46891b13542464b4382ee2d0a1a4c51d069117ce2d185f2805701040154d6d8e2e35b26bfc2f91afd202e0be880a9a3710fc68d4c6582fa31925dec2cd17792d262628b48827f1c5c09f488982f62222786c451220135f610b8f0c9acf082c6be4bbf850e2efa56bc00d15ad21d638a88749abb131c6b34d13889e3572664c51f199106ee2d58d12837306ec1a381b8830b16b40c24c5b898e316a5cac5a717292e5e2d38b9697af0c645eb43c78b4a0f1a428c51f10a120a615088289a2f0bbc68b417f808e05fa67ac31f19e91f2e26b87ca97470a8c5d14bc3899a2f0a5d8c463176130be1898c2e990b1364642519d871a0d728ccc457019944ce3008592a203114c1b4503d8a2a0f7a786c44f015e4b7c6ae46618c3e19826c1c4c30afa1a126c0c21903f135fe166827d0f8935f62e985fc9af73c1478d83fd1e1935e610d8d77862a07e26b9c3470f670d0412d4273a5ae09cc3d987529ae30f8c1b48453079d359e147868490170b3c10792a8890703a4083848310161d523e1c4c7051e1f0a601c217089e300a6b2c2b104da28125f4c1cf17d116d62cf85b48f771eec4484d639ad608dc0cb4d618b4e18042f44d5f884a33c242ac8550bb1357610b85fa9ab334440a345b38b6615e2330c6e90cc1355e2d5804307da0f426aac7650165354634485909a9f0a1c3ca4d4d834249526a4c1e70ef5351e14784c724cd350e44386d8968314d45a04d41a5721a1a69ec04b016509c63df87b304e134ee4168d33902e127a697c72d0f8934ae1408d27a5fa057a691cd211e8a11ec81e4d2188f211f479c4d03839e062a595c17902fa05dc55d802f1655313e26a810e9887340c62781a11885340e0cf81a91a05347e25f862f0d05347609281509a3712dc295855e9a33033499280ce9a2f01bc0a94d1584460342242c4850591344e1f483d09a1f0dfc5f9837a9a170df4229837e970b15bc5c24d0985d2096a682cc0d08ae118c2f64d0185e208640ec4cff8b521b3267ec3d108a2060a67dc5a90dba1b2a1b3c00f06cd33e622a861499ef) (ReplayFast.packedGroup 6 0x18647688ef0015017e0068021062e1ebc0bd817502fa228c658803511422ab41498d79155e07045588123069e30ec0b9800b045214f42a3806100862ae42f68ab7156a2acc2e983c31ab500860bd802102ee049c02f8041001a236446b800a824f05dc0bd802111b2235c02f87af127e251c57c888b024e0b9417982eb15fe2c2c57e81c115f6257457b8187193604a440d8cdb19e6093c67d8cee92bb2afc6bc41278f5e017c010817702f624fc4a38af91116236446b81270f5e017c010817702f624fc4a38af9111605f455588d911ae05d457f81c115f6155c149895d16022d9455fc12924f525761c0803a928f0bbc0ec488b82ee05ec0be8aab00462bdc0128b01001e00040ba801311162eb417282eb15fe04ec57e81c1030e2bec64d8937186e2c245818463128e2c149fb8b0706f20dc4670494788f6339a49fc17d02ee05ec0108aab0f5e0d04111821d15f22bec0e08aff175a017c0bb817b0042236446b8126927708840ec493786660cbc2c08c17264a06ba2abc3152595009e22e83f6804324fc9628027004224fc02f855702ee054c1a082ef127601142e3c0cd195611742e348a9844607622abc2951092009c017802d004224fc079829500be1ebc0bb893705ca155c5ae8b6116b607045ac8c3716be0de44544937927e054a2abc17705ca155c4ad895d16ae2d8c09481871936336c12782b319de33ec679455785ca05dc2ab8b4d030e326c06a8cda8aaf0b9419b81110aae0cb419381c110361b6444287b5057224dc0c38c9b19e6093c2d48cef04f2192433286c8926f05dc5a78b4b16a630dc1bc8b5111530dc463381cf19c1206e0bb82b30d5e336c0c38935126e04a45aa4027927e03cc02f817d02ee2b244a38ac102a60d0417782e505e60bac55f8ac5004e135440d800f0911206e0bb817d062a22a4453927503f1009e0bb817d15862b3445488a70222155c1968ac70c6a009c0948acb0d5e35a440d86d6825304a4005402782ee05f45618acd158e18d40138abd030e193c6774d698aae154c3578c6188ce13da4a3c93f0f5e05f40bb815305de0b9455f81c1158924fe02f8041001a318402f82951ad242740a587af02ea05dc060834f058e0c5484f8947038224fa84fc1770f5e01040068c312142070449e509d8082003484f4d6980be05f40bb8065114e22a461847e185d6053a02fc7e100be053400680b518c305f40bb88a71152002a445cc61039e337a12cc88b0f5a09623f0c05f007e053202fcd690fc2008402f87af029a0164060909d052a0d3c0bb909f038242864a289470015427e0bb893b927224ec005509d8fc205346b4802100b2030484f829502ea05dc16383152139427e6b487e100420534060805902ee0cdc0fc909d927e24f40054cbf86d212223f0c17d02ee32fc3f08ac4997f017c3d7817702fa2afc0e08ac11af22af40a782eb197e2b0a02fc17d02ee0bbc84e88a711520544006805f001535a60bd817d02ee2aac6b4909d85de01940a84d6982fa05dc0bd8aab0f5e2be43f08aff03822bec18a8d45843a07e265fc187197e0ac466d4d3f85ca0b02662c065181932ee033815080f702d4060807a99732e4c0054cb1806a0a4c3d8407b862e05cc2b1807b001532b694286869957118c65c4c9f995a034c6624c5198a234fc658847f1ad131466288cab08fa3512628c47908f632ea424c2eb04b51ec617782c704421ec2407c1230fc30b9491047b1844600d23d7cd0d01aa327a2e6c17b02f205f40bb8adf00422aea2c3c1a1070e3144424837323f2111c3eb87e10fb214548eb883123e606342c3819503260b5414184bf0c6608c407282570f5e1ec4439880f10d212042e6846b10751e8e10887a310e6074c0f48868a12f0c1c0ae5053852249da825c6dd0b5233ec364853b0a093f9624c93049fc314ec1644fdf833e480a01ec0c703620ec401e4f199d563c2c2798f189f5f3ebc7ef84ef09e244fa7efd14709e644f27d7cfe51fc213b47ef4fada0963ecc7d784ed1f59412e82984f309e2412a846d0ad1f7613cc84c4fb79f6e42847dc84f3212d3ede84684f109da3eda846d09d1f7d300629c8c00a10f427c843908d08fa3d3284fd09f26763d4284fc47f08f6427aa02c6311129500e16693fea803118c30a53ff850a1efa65cc22b01991cd639a819f1972007a9fec315043e0b1a9fdc10f01ed4fe62e185bf05e21b9292ac5ad24a94fde264853705914fd622b837aa7e7191c176825aa7e3133434593e8a7df0f6c1e453ed8b2e4fae2c8822903694fa634c84db01f603e49f3c31704f14f9667e926f03054f8e324866f05d646129f0c26105860c4409b53df8a821b329eec299053a165a9edc9e713de0dc44fa5075a0ea41ba9ecc2ed04b94f5e1b5877d89920b2231cc77d0c71432609a853d027141d606e9074a0e343240f79070902311e440850bb83ce07bc85d459987121662695c3031a55120e28c848298071c646014b438e262d0a9c2c3552709462e314918a8fa3168c3e84d678882359a2d8c0490b614c4e0249312a3bf16bc8ef53d5801a02d401c53d3853609729e8c08b09be0a9c0aa813aa79f13f40c151b386a646ca9e6c2e305814f2e36e86c6a2fb068443f441d883a0dfa20fc4ef22f905fe023841f02fd4ac61aa92b08baf175c9aa522f8dba48ba9e4c6010b21))) (q (ReplayFast.packedGroup 6 0x3f8255bc71d27ed2ad638e90528f631c743d84ab38e3a4df2214c71d08512ac638e8d0e955f1c7490044858e3a1212556c71d19112aae38e8bf295531c745f2495d8e3a2e3249fc71d170524de38e8ad492171c745c448e58e3a49ba2b6c71d0ad90b2638e82c8858f1c7416348e187c60da246cc225181523560238d5e912701a468a488b82c232a4407c0f9052a043a401c00f256115962d285648fd3011c6224725839e1c9468147bd87b6466a3d2c0e716351e4e0cf818c8b9b1734902471d8e3a34a406b8ca48f1f0fa41b4478188f22dea38ec0dd01aa32ca2f9c61f0be519662d281c28bdb0f5466945dba5ca17368d092f6837f06fc0e145c7836a16522aec1e716e5156e939847f0f010e4609b82c086f3079c0c9432f83d20ff43bd4327870e4a4a162c3b5077a003c1b641ff9d9e3b4c1fe8ecc835f0adc1598faa835b05cc19b814e82eb0ce4097c33704b504b618b80fa824314c438982170b9e48f2048c66f0e15023e3608cf4810f14b435586ef11261b5a02ec4c30032160c38e80b080b7016c7f3915d22a9016e02d916309e63fa202dc4ef09da3fba02cc355252d01261e1850f1056008e41084f88043008c0778049004205e40be817715761734485890900b2023c005405982f200840bb802302fa2aec0168b25009202f405d89091656242c2e6807d0f5e15742ad8333065e154c0098b2901222cc4090880300b6021c02e8058810f2424485807d07221fa494d81ad03d2103402c405b852a15ec02d80870c2a2cbc59685c902530dc4206412182ee05e40108013004601242e68b2b02fa2aec0168b250aba156c19792470fc604b4596812902422cd432886651666160c342412d82f205dc484890b02fa4a9455d40879212242c2bd808682531f8c923802102f205dc594802302fa2aec0168b2500922cac03e82950aba156c19783270aa6004c2ea81210ca2485444d8805081a0dc4597805b0cce1a14599412180ba0e442bd85831666136c9ac409182f205dc5948909121605f455d855d0ab60ccc1978581025206b40f485fd001602440908b2c82531604484890b0f22216c6b38059a54a2cb2024c02300421ebc2ae833302f205f40bb80130092016455d8b2b005a32ac5928b310b0204a45969199186e088c5948b27025a1e4442d85fe825b0ccc19781ad035e079c0e78c56825316040be817702f22aec2ae855b02522cd418c81211ace0f4c59485c9043a07fa094c58102ee05e42ae855b0666173c2fe812190c21ef41c8805d86e2017204cc55d06660c9c2a985cf0bfa01ee16286f08093008c0778049004600840bc817d02ee2aec4858b2b121200b406180c1164a01ec2bd85811662021e30a85db0af101ee0bc802102ee008c0be8abb005a03040178b2b00f6012400687af0026021c6bb8b2903ce07a46458c8f011b18042ca408782f205dc5928909121615742ad8333065e06b43c787930f2248e43d287bd10b60e441b7808723a20802043c17902ee2c941fc8333064e154c0be85c907a62cc42f085dd16522cd40f986f1242a168c32c80870e8620f2024c04900f705e40bb8021004603bc02ec0f3165d016e2bd85831666199c5e0404989260124011802102f205dc02c8b2b165a0dc4010817702f224244858c31193d016607780228093008c0108379070203bc595402582f205ec5768af502fa2aa465580cd181a2bcc10e8ae30b9e17b463881cf19d5008e3d7802100b205e40bd817715be03d45778023062e234c0be8aa911aa002c0128ae30446016c066919916ca158c22e8aed06f22ba40b98aeb06e201240978d4b07862bc2012c17b02f2008446988d502ee2b7c3d7805901ea2bbc011800b02fa2aa4012846100ba03341a0821d15ca0704573812d244101760bc817b02fa008455488d311aa05dc56f87af00b203d4577802300160c5c618805d008605cc575853d0a8e2bc457683c319960364692402582f605e401088d311aa05dc56f87af00b203d45778023001605f45548ae90076089c6bc8ae503822b9c93685630a7a151c0668af115da0de402e804306e22bac1e18d4a804705e40bd817d155215742ad8013001a008c0128cab15c22ba4579858100f62b8c49b81cf0b2a31b203dccab15e61604111919915da305c1b888610f7a0e4202cc17902f60084469817d155205dc56f88d5012a023457680f502c2002c577802515d20de41b88c9e80430164010812111b20484094807b00421ebc0bd817d05ca05840ba88a31142203c04c8cb882eb04a403d80210f5e05ec049808d1726206a090c12900f601643d7817b02fa04841a082e505e635dc2e3880e82430084470812900f6016418b87af02f605d44458151058e04845d68061024e087410d803491c301ec02c8021068e0cfc14988d9175a4d8a46cc16102a1222e091815090370184093c1271036002a407caaf155a0704558412980f60164010831702ea0bbc09487b105de2eb2094c34703b101ee077802080bf06b494d887a80b30084077800d02f605f402c80b5007e228c450800a80b3003401083170f5e05ec0ba805f00ca01640608067101e222c163814b05e6018446c807b11be35dc09448d98ae61712445c7af0042017c060880f00b20194006831702f60184445800b03f2049a445d2591037237c094c1c111c5049e47081c111c9) (q (ReplayFast.packedGroup 6 0x4a964be897506e2260a94dc015003622ea94bc5410d8d49be9378c0924d94a4e2ba928588c649ee22e85bea4ef0b5c0a0527189821314522479592d2279c48b89f100361e526fad075056637d2701cc091c0638141c38e0a981330241c5838d21dd49be6e89025071640aa936cde30342382a91ec965030e264a206c699052e0a8c206845d228d480e4b6801b140d44f689e82c8881b1a3434c8297054610341bd80f701f648062a184b0a3f3269c1b889ac9867247c494837112452b7607580e7124910368aa86970d3218ac00180070aea0a7414b82a3067e0d1c19c84610592034406783bd077e012c03e836f06fe0d5c1b685370a86150431f86c7014a0b0c0fd813b0b92053c8fc8c33081a23fc46b8add00c130ce4fb894115ba278a206c2d92402200420686db111a223c3fd876718662484491843d07c110362aa851b081a2952900c2d9110e484c36d8c330a3624828fcca1b13fe241454a895b147224c4289830305a2044c073833ca3bf012c0ec815311be014c46951bb812e49628d6c8db0322238a3cac8e70f2a278a8cdc99300ca244a8aac2a305421a6414b91549257244448b890d1256061c65651639e7e457606e8f36a2ab000c01d803508c2451e164913f81f644f62a180f6a24708a4267829f0592181c0db503782b646b437750018e3208543df4fc98a5e14d45474f278c660a243414f1781fa03e418693508ff3001c130830f0c9505c67b380070aea1fe40b885370a86150478b81fd0bce087c0fc830f0d9a04ec7938c8909563fb2793c4ab22d53c5e0b887f91e2e12ac7844f178aea05c42a085ef0ff23d9c0f389c9080a12ac8b441718ff23d9c2ba837f1e12079c0b889c9080a45a42f786fb0a7645ac4e984ed22c11fe678b817103fa3f240038575092614dc2a185410bce087c0fc830f0d9a04ec79383ff0ff2253453a8a270d6e047c8004f279ece3c9c6448eb082e307f42ba90370a9205c487bd1a50bcd3c5e7b390f703ce3bec06e8f16a1ef15d44e483ff07fa3c842f786fb0a763c9c4e984ed1e2d432e0c682351075427e9858194a13b0df42528428a0a735cc0ba81faa06f15d4819c0f91c4e03f42f79021852a0c6413c4ff994220dc45034fe9843607e27f3c6bf0b7d3f861be837b0a7e10541644fc98b4a3d9a7d9c3f506d93d9e85f80d51ecd389e07c935301f9383e0098017002a279c4b48ddf8b1e06e26b4c4490a3602bc36c88870e91357e0f381e91af9352e0dc8003000e00b414f810b036e0b24110845100e934a60dc89689a4b03b407588d287cf000c003857507ce0f3c22b80729a472a84541863313fd347e12f829b27e5344622c845b0b21343e0dc84d9053e4faa679cf331e7236b47a0838d034a25d2677c3b919ce33bc6e98dd5070e33aa677cce7034a401c1c68ceb949e15fc5264ce79312262c2be897499c3000c01b890311e2236c2c18ddb0032228266aca7106e2293a669c12d02e5332e0038169026e029409a84ff061e32e617382c2996728ec2ea89c0995b001c6564cb1a56640a2656cfad171a04e20d7c1af193d3296691903720b211fc79f4c9fa06640847d94c9b8bba2ff2647d0bb1ded32262798c889917035c88d4c89856e28c2638cf5b01ae42e2408c811218a11f47ae4c6da62a432a633c0d51f2d315e06e8f74912b1304147862f112931161108c4385c60762620c29f0006001c03c8073044230de01681b4981b004c0dc4bf397e6092c128912297e73e7c1268f7097cb03ac0834bcb8512211c3188cac975b111c2ff4b939ef209347d44b8d800e4f825c4c43d0786102a5c1c9ff01da2a0a5bdc9bb01da27325b1c21903f52d8687b8b5f88f6446a5aec64f1ead2d6e12689e296b3079c0cf896496af4edc8704b559f8e13b47e44b5382320ad415b88ff01d23d6a5a8cd1119912d360038b4c969f0b8412d4b4d85c24f825a5cb351cfa0ac47304b35856e0acc72e4b3380fe244a565cacb1f912cc651c8a370c5e28aa597c92506b22482596c03303692cae4d4805314ad2ca6026804f13452c9e323829d04b52c962ba8b24901b148c23384b5101a20b2592c5bf163708940ec4b0b80264b5a584c2c300c12c1e04a85dd08692c162928b03887a0122580c5e103f52bfe35282c295fb0c4499f47dd80061f723d9c4a518aa0df426b83a309b206e44b08afb175e0df426c88df09ae26d414783a306fe31544d484b30ace0a4407c831704f219443d988af002a4b5c95a88791a3e316c4db862b27b11ece04a87b3019d2bee0dc896111be26d44d489950c9a18cc0758ae71e8a06a47cf4af99bda38a41368e0a95ef15ec0108c4319aa06946204af5851a15fc3424af3842e02c2578c53905912bbe0b080f895db073c0c7464b826e0b94161459b8b36192a575c2f3029d2b9e5728dd11bbe093c6d64ae595ca383c1288db095cb09341258dbc95c7389c6ed824d1c152b862d6936695bf11441d3836895ab14fc1b4845115852b3627691ca95973fe41598fd695932b240308865146d2b265638127038221944da4ac791c621944ec47dd873e4fd493843c58c36482c3eb87dd0fb246ec403883b06be0f140994ac5a3e2064a520c45308be061251fca3f148215e238ed1df0591155e38e855695871c749eb477d8e3a1df2560c71d27f92afe38e93e495771c745e54ab98e3a) (ReplayFast.packedGroup 6 0x25a414b896d034e000c00382a3067e0ce489e931500761184164933b0dee14ec2a486e50586261449a898d12e204ec3ba533b8d2644f4151800305424c5401d846105920a5c2568670a62b09c414e82a112d24c160d38ae6a4a70934716513d854209c414e8969034e000c151803515cd09c615082a311b605ec14e8969052e25b40d3827b067e0d1c19c869722aa25f489e86510d224c14230845908be22ac4bc8989042e1c649298663130612ec9848971045e0be41668270a6130b0416186c502221a945828984a4a72624455897d000e15d44c785e70b9e07ec4b280a30106494c762530591b645544be817b12da000c1bd8975098a005c455846308ba26244bc83690e323024117897105820b0c08886a5160a261409880f6a27b0a8415188db0d2e45544be8563077e0a744b4829712da069c1a383390d361a640fd870f12ca263c2ea913d0b2a25d4231933ea27b25944be80070aea118422c839d1156028c1e7808318723b4c1368f208d3315ec46d817b12da15d419f83390b92181c2f589892632496407b871908c2058445582c1042e320c4b888731afd1a5e151829701f60efc151829722790efe1518297099a03ea0d3c2a1052e0a8c34c81a7077e236c34b88f522ab115c2298d3d91561b6e00b89748d2f0a8415183bf11b6069c34c82970db60b2421d84570d2e114c26289748d2f0efc15088ab053a25a415188db034e15d413d833f068e11542288989042e15440ec85bf009618fc95f80eb12fd15462ba85c2877f069c8aa868d0d2e1a6414e8297054609ec19f83470aa223d421d845708a611541df929b260a4a6c93688b5140e285c10984c50b02376c0c3824b13324afc02581d8985f092c6ed455193be239c47a845708a6115494d89e70aa227ea47ac2c90db7151c07b45518b022be21dfc1a708a2115c21d82a30db623d20d3c68d0d320a8414e8339077e148416481a712fa14c42958525131e260c4c2870b0d7e193c25883950911069e34c83bf0a420b242a985510a9a1a34315829d052e09ec19c81a713be27bc298852b0a4a28044fa89f70e1630bc35f86a513c627fc17c82d30dae12c4448837b2552118410988b2834f0ce413d82a3052e0a74150862b0d2e1a348aa83bf034e1a6429082c9261234f49828a0c9a7b1a5c8aa829705421a341df86990a420b2419c827b05460a7431581a726124c542308d3ca62b0efc295829705421a5c34686990a420b2419c827b05460a743159155034e4c241bd930509622842984c01b002a41fc96d85310a4a4c24230920314a6292c1178c2f143d4c2645a88d1119208bc61788b6a5b7290c23088c0a3bf06941369062a0ff4b6c0cf81a920fd069e2a985510a9a1484001800711d2239c46d88f70a62149448388ff0e1630bc35f86a500c2241411782f9059a49b436b92db1122069c954440d803223c21dfc2a105460efc46d829d11ce103447b88a108861b6c47a829711d2455434686970d32477c982d36324d9477e00c88f108b2451a7a0cf33034a3d0236dc2a311420a8446d829d11ce0a5c47491550d2e18ac001800704f60cfc1a3833907aa1b6c31f88f923be4c1446f8075030e054c6928e46a60b000c00385b90dba24041618061045e0be4166926d180606a496d46db9142084c0be827b067e0d1c482871505b2146c98288df03b2012c36d888d11221cb495480af060201f492c88e2a60b0f542ba9374877f10348aa86970d3218ac150829d04f60cfc1a39305262a25a44be88ab08864c240ec896105aa083c1df897900a24d9c31f933aa6cf25a44bf8153098203ac28a890d18b2354a1dfc45905920efc1de836106fe25fc55585430a8213044c28935131e143459b530985424c544be840d1156110c14b930522aa1a5c34c82a326124d9c4bc530980960a84455829d12d20a5c4b6817b22aa1a5c34c862b0006001c13d833f06720f5403a933b0c7e1b742dc897f05862624260851512e21c6410b9308a6770f542ba85bf276e263298ad315260a10348aa86970d3218ac00180070aea0a7414b82a304f60cfc1a38339002a22d445988c12676012c9b388bf00ea10f49be863f119e16fc9dbc2d90a36117c36d83bf111a0d5c3fd83e0a6fb22cc0bd864f11861b742dc84c10a2a0b0c46588b70e320854984c2f926114d9e22c83bd227a0dfa99dc8b303b222bc0c392db045e22dc16082c326264cec45f924927494cee1ea922ea62b4c142068d3ca617284c4fb822f1461375e0d08dd69a7b455434686970d320a8414e829704f60cfc98a863f1a7a25b44b4897f26c603ac6d84d3da4da34f49b1933b141e03ac6dc81a11b5934f693688b313de4c2c4f88443042636bc26080e925ae245c3ac81530e5a34f298ac64f262a25b44b4936301be36c29b1d33b04da36fc6f0533b9b9a092c6d75315891249b499d83bd262a158c6f98de71b9a36bc6f584b1049612644fa533b86fe0e5425582c8a60b10348aa868d0d2e0a8414e82972676281c4ba929b260a2be498a93538342374299dd33b00364cfe00b88aaa6774c1498a93259b62035c7045315a6164c546df824b12da06846dc53159b5a035c6ec530b93be25a457c826d03423782982cde301aa36ba6dfc24b04da36fa97cc1a11bca0e1c6f352cb834236ba958cdd525f2374a936d26d1ba1380615a82b11c01))))) (q (q (q (ReplayFast.packedGroup 6 0x185c33a872aa8bf073c32c467783d219da946c29104f20cdc12e528987164a3494451d3847608d48e9545d8342515e41d88391ad6475ca2b8194a8b7023c13a866e9e57035479554598a8e03e2865c77921951dde3138776a667035406e80d91e55371e6e38feb870e4cca6e3cdc71fd5515e118818ca8ab0ec401b5451833e5142a29c03b006a11841da545184da474e8e9818ca89f09347c5544d86820d1c12e544b81aa03747c35371894a4dc2a24c0d501ba3cfaa23c0d501ba3e32a22c0d501ba3df2a21c19301060072a20c1a122fa062c8eb823b107150fe05e80a0a87b0dfc68588e4987f087461f543b83824062a05c52d28154fde29693f6a87308a414982c6975703a428c8baa9aab15640268d548aab1bd42d685e8813701fc183854d0aaa026a094c43f025101ae0bd851901d201aaa09c6332825017e2bf805f15e94cae60b80190b024caaa1bc535010a17549cb5435853e06d2348cd67010a0c1c348520d88824832a19c527060a195437792fb0d09051e28f82df028d50c60748519028550be181853302bd3ec600b8281098a4b5a730c31d0e15396e125824f1f612cd672d8b351cc150b62df8d010b85493e136909e86cb0db49278364a857132c1645429861a2aa2a13c2e7058d509631286291fb9508e1aa88098a76140a2b7c44d098a005c14380e7257d11ce02780e71b0d0f2640487f108e615bc1e4542199064b7c579541f8a8e14fc07c529580124a52198c74b0e5a1d5c417833125ad507615082c6a8371c4c2e8844724bd50660bc851f055e2142a0bc2290b1a302a920c4bd06b24902a0ac3ab06d51f962be87e51b05504e1448686a27718fc35150c1a1de44ec15990c0a8230cdc370870ca81f1a541644bab97560512a06c2fd02b9502e32986ee982318fc34f4b4580fe08240584b3d98222d1459d850d16792d1628785151689304628c851d0a263042793c4bf1e4d50260bb84430102319269dc4670a4634ea632c5330f191f8e089852f06910e3e63287e3071d501e22e8892a4130b9490453fd89b60a8c34f53f78cba1bba9fac4470bf504a62958128a7e705ec2638832a7d70dc425053e58cc64bc2579c44f15e52f961438be4a7c303ac22682870ad14f6629e80f8904b114441253d783de07a477553b785c20c3c163537d8c4a1c9a566c62515994d9e06e80db1fa94cc6300935e83772edc0dd890b0f1d480e1fe81e923f530663108c1926611af60cb91a10cb109c635e81c70dce076c553408f852e0a8c89f808e834f19744e8408f811e0a8414b82a304e223a41df9203034d0efe26b84530591069e14e829704e2277c15181a700060a8401d8ae684e3023c13881a705420a7415183bf059210ec22b845308aa068c2ca840d15ce22cc4fd93670b02279a9b3c2131bda094c0c889baa60b239c48088f10b022b8a206d29b081a2282953d0a90342463c1269120a15342a41269080a35b15d438085e6a27b085410689b2a0a3272453785d114e9383e61c822f196533362ba8007030629b49858c389037000c003881a98e728340c889c88d2f46b4474408f811e1a5a5bbc4a906fd2c2616682d91471290644e877319991e7e2ef81fa8d234a9c0af408f84e20a741518691011e239c707801b116611844f3469185460a840d1856704e2069c001829d260a1e7c4f3869108c611744fd859506d227ac2c08e1706b2121c4f8469185460a7415081a3260a239c3cf89e7098a0a5c4ef843b04e209ec45986910426496403e8c728f3f0a8c14e82a103464c1414b89df0ace10ec13881a70aea0d1c19c846108be22cc4fd82130d2207ec12985e70af61a6c33180fa8d2322cc4f780071376028c0c880831b29094e1a3833924b207ec03e85c90f3d068e001803508c200ea047c43b04e2069c003857505420a5c151827b24a644f42e48b0903b649649b3846108b2117c05083cf0bce29042bd8691011e067c0d1825316ee4144136902696ef08c48189013205e169430b91aa84a708bc17c82cd19b63374908825301be2402047c575000e0f3c83a808f045e420c842900520f6185c0c38b76811f023c00a937c811f15d40038003011e01829bec575116e023e04785be948311841518297054209c49298567034e000c003833f06721a6c83f8a41045e0b0c45b801500c14d9e89e82a3052e0a8413892530ace069c19f833926ea1a6c83f822f26cd4dd63038594a6cf4d9c00d929b143e118c0c282c2a6cf000c00388f100c2006416188a108c60612584d13d05460a5c150827124a6159c0d38003000e15d419f83390eea17ac2f7869b20fe118c22f86f5045e4a6c584513d85460a5c150827124a644f4118907ea67f238c00a88b0a677428c0d4900ca27b0a8c1508271068e0ce40fd829724a644f4003857526760e042308459073a028c1e7933f25b608c461c533f802a23dc98a88e2a677001c2ba859506f6118c22d929b01460f3c47b88e311424c5604181fea4a723a4901801508c222d289ed1ad0322006c00a89c308c222c247aca1703d622d23bac5750c0e17aa34ccde31be209346e64271834e000c150829d052e0a8c1a3833912d209c43ba83bf0d3623d44be86970ac603ec34c8aad03f61c3c4b2898f0baa37749298e0c91eb0efc3ba82a1034e0a5c15188f50ace114c22a85950d351dd6349829d0542) (q (ReplayFast.packedGroup 6 0x962dc80050076265c0048351154e185411592af01464b140128a25024e204453c892711f629644f9851d28e1049e16780050012049c0e08967122a26f44e782851755265e1a889ab132e258c514d47915cd009601287ae944b26745108a25147a28a451688b900a2374a656c2290c2a0b1c13b921a993f1c4c92f4c6b81561906176864096a709dc91d4aff940227bc4a090a5137516ce91e8187127226e485289a6815716cc04781ab0b72000c0558aff16a6133426984db09ae239c46f88db06fa0dac478803b16292d4e04786a10592198c332854901f92bfe04780ff15fe1a841648665227d2c560c38be495ff1334047900701fe1334495c66501f502ae2d9808f0356000c86f80ab01fe2bfc49584d309ae1a2c1be836b00762c5458b8ae713e2279c65292f91c2e4d847114b1780060dac00d947914892c56001836b12d225fc4ba80eb1a4216dc4bc492ba1be2bfc0bd80ff011e06ac2dc8003000e15d4351913b059218ac58b8203068208ac01a80f90a8e059429e837f15d6060c9e585b7077a24ac93887e7160225a44bf88ab130625e458a8974962f0b24338817b01fe06ac2dc8003000e15d430a923b0b6e1b743719377062a0c3418b836d058a17bca2992710a7210b4210813b1a322bac49587e7160225844b4897f1156260c4bc8975041e2c4a580d29b16d12bfe86f84cd0cce0b242a183648fcf039c07489f086cb03fc07b40ab8b66437c1b284db17460b2425680aa86cb16cc86f808f035616e400188e711be236c0c38365043e08ac01a87e70cce02ac3518ae709ae10323f3c003006a236c0478bff0ce21a5c3458dcd0592103425483bc86cb16dc2d985b911be239c04781ab11b6061c86f8003000e15d43f3866704ee0d9405580f9058e2c040fc86a30dc20b9c17983cf01262bbc0b784d309ae01844698035081a14146e18c9f16a623e23f3c08f227e2ffc3c8c68b05910d962db90df0b72023c001866704ee02ac16386a305ce134c40d88f906da20420d5c229036d02ae86f86710ca2023c345863f0592148413b923b0456087c05588b313ea27c450088e7137612d40778309128231aca1b876f13de205c29c849f08ce27da055d23b043e08a41158203059214842dc8007015626e44c789dd11a2241c16a8187050a05f4077809f12be0c1c635807f0ed631e43df40ab8e2648ec114822b0682080c164852104ca16e400180ab247a264c4e88965139a22c447182d5096a0a140be80ef021e24f4009803906160e0419a92c115fe1f9c3c8815f094206ac04087de81571c4c91d822b0682080c16485210b72001c184836501de043c0098021013e02ac1428aff195a0b540c38b1725521e4444f81ab242a07a40f78eb6995b24e463588ae95ff0a14389876b0ee6500c44e94770dde2bfc4cd40ab845208ac1a0820312c232b445589350ee201fc39680ab009601340a9890ca4771b8c1634cad845608a44558c6b12690d961648003000e15d407c8be70a8e059429e861506fe23dc5758183279623fc1a082290b6e0d94a2985d5195a423470c88daa1bf023c5e086a1200f4fa434e4dd3887e1c4c298917e97cb2ba4958838d0712410a5bac4c117c92ce6103801526912ba66e99039034a401a3d2c1871b5a1e9459c80eb15d11e9607687a496d336e49658dac96cf111428a9240962f1c4c18492c0962b2c54589c05116252c5628a844516d22c34389852d01d64902589c515088a4f844138b170fee1c4c296882a959f2d9c58a8b7521be2b3a588c71324752c3e0bd8b1116262c3c58a835906e234daa58c4bd098a2c4aa57c4db05461a828c7c2a1036d45fe28a84bd105e1fec41350df80a24f82852c309286d403e0cf81a11bf937c68078df103524292716ce19267637ba70cc19f034238926ddd18f1f3a11f48bf4c6d9c3236ec23f8e2c9023204463690dea95b3dbc7ba84791ed134861ac8f691f063df41268d20a66f32945f981a1210d39e62338e679e7e3e5c1268f6e8de70c143794b8b830e32925c0ce67266e39e25bfcb7f0a1e14545c54b7f970214345bf54ab8e2614b432e925e8c830a74320825c96a30c2c377414796a2051aa54c3cf09f60efaa53caab0a6e00441f88ac2a94b132c26693c8a94715049e554a188b60b22a4fc38717b937ee6fd83571b9e41d46fe81b907720684a4ec38712e9526e29c853d01494f2e2d493ca9aab083c6aa54999ae62ad2a4bc45308c20282a4ac4ad0591524e20983ce959b16845665491976a19baa47c37d1a162ebc164521d88ae4872a46c5ad030a17bc10f8d76a91714dc284548981ba382a03bc0770b8a498457554878776033ca42c45d0b85520e4278c1f1951520627884f321ad31d62ce8c7517e148fe2b3923ea8ff14f42834bf18b3a2fc2a3ec53d26ad2d861258b60977b0b341178bbd28f71edc15c5479a10e067c6525477841a0b5419a434581660d140ad547589b213542b3836b07ed51ce1878aa8987f00bc61f4ab585c22ad2a38c0e705ae2efc3b08144a8df14e422882c884b318d41b180ed04b151b626b869ea8d714fc5615469801e47549808c93099214fc56f82c8a77b134c9de546787ea2b6aa32c337068207e2a31c3ff06e5518609d813705ca054a90ec0972439495e6ab91e50a720fb4008878f1e1a0db426882c88e57086c92b81b48c2f) (ReplayFast.packedGroup 6 0x249e5748e170342379248ecd5d098e1cba48ac4071985243e00691b291f70fa43c784d106d923ce5c0824f049a391a475c665185123762c0932e8e47079c39192e491b3086c18a81fa918b12bc33748bd8bea468433b48b98dba0da491788d90b7d22b60cf81a91ea5228e82c824f205121d60d48bf29053226440b84a0852f145414b46f38cba1bca3d6c7ad173e0b3c5ed47ad85ba0b641698b9a8f4b1e945d282d517bd1e9616e82d917391b8e2b08b708d3b1134415469b81aa3cc21b1cb7526b60d8a349c3ff273d1a3624182d701da2c8414392c2852f111414b44838c6a03b443a447388e6120c28b8519167d120e2398b3b0a3e304a239c5150a3614745a3429786b20f72093c2bd0d9100960498c24800b23ec635800504aa135c26d84cd0b6e16e4004803b004a08ac68c80d100f22bbc575402584aa136c26b8c6b000a00ec32084d3004a16dc2dc800900ea1b8c96281270d36120c23982968907001401d8351114611dc3d6862b12d625ec652824b1a410a5e14b869d0c561eb44b588ad11ba243c143848288e7135c26984db000a002403a92c50d36049c371803b099a12cc17383510d161a4c3728c510d8219c418682c70f5a080c4b5897b1052258a12ac02505ce31ac1a885b7000a19042dc835300120ed447d869904aa1b943158473007201d43d28bb3258a049c34d88a30d1a4d62451c7ad12d622b44b788dd121e09f4241c01709051a3601282e704aa1b943468c6b0c820d4434c847306a60ed400280090b7223ec01c8bb306aa16dc03a92c5024e1a6c25e87a50cca199c186923b040618145e787ad12d625ec4b18b0f105322b45898ace8f5b0d441a98be50f5a4be470b47ad8032006c45147a5800a00e417386e506a21a643d2868d021e1b8e002800900ea00e41a883530dc51e96002800900ea00e41a8869906a652bc371d2c50d36249c4d28be48d37001401c89e9134225dc45e87a5002a23ca239c02505ce095423986a106720b0a239c22b28020b2401282e704aa1b94346870124760c3418786710a7e2a9a12ac6dd04a90a8e0be883284ab009436182c9132e148463583510d3223ec1a983b50b6e001432085b90d362e8c351865128a60d1c14b86150b920a8c4f489f313da280c4f08c51097a111428a825485470d4445c88eb266e314425e897b16fe26444b7844504ab0c1464f4025804a0b243718c6b06a216dc012869908e623ec2dc86410dba095487a9039218e4534159899d13ca061c4b942558dc6009447d8c6b000a0d4c1a883b50f5a00e411586dd05461a84a00870124761a6412a85b70b7219040048573122a0c5418b85ef0a7204ec41489d513f2261c52f89b114fa255454c820705aa0a142228515097a2cda3d6c0250dc618ac63583510b6e1a6423988fb04aa19041a984770f5a231448e92b0918b14841a888c501ba3852462c35106a606a41c5898112d625ec69b8d3904962d9a3d6c0dd22810a8e1518297227d1b8e63583510b6e009434c847311f60d4c1da8641000a2e8c3519453052e231448a89f312d651e470b46998c7e121a239c02511f60954635835306a20ed400286410b72249c4d284730d461a64115803917c911ce151829708e51a6601282c90dba1b8c30a8c6b0c82095447d85b9134a00242b983550d4248ec380869915820c5c2f7853902763eb452f835914f91a6647d8c6b0c820d5434c89150ce2413482a90650a6e13b43d649a5924e26940c389f306b227b24d2c9ab06b22692493c98106b225ea48ec35106a60e2c1c6903488e700141a8835328a62f94239896a922b009434c82c904aa190463580090ae624744de89c5122a04ec2a4854317ce249a48acc6b004a1a64164864104aa24744de94230a6e245449349c586aa20a428587ac937b15cc4cb86cd0a7214dc2f789278ce2249a4cbc6f70df6249e35083470c2920a61a8835306aa20a248ec69904aa31ac0128641043e18542ef82c9122b2454a57913e922b0d441a9800906aa19c42a1853715c204ec3d688299f5e0e1c02d47ad93f228cc1178a148d3331ac002825506a60d4401283b508ee514c01c82a3174652bc115940124761c0ca4a867088ef0d441a98e0284ab31ac1a98351004a0ed43208005144227a448a8a09045e09545d1882928a625dc83f8ae326a61a6212acc6b06a60d4401283b50c8227a45108915141208bc166863f148e23ec315835306a20ed44f48a0904fa15cc1aa89770b6e16e451f89a10592061c290902319b60954814902719ba11dc3d68c62922b31ac1a98351004a0ed432089e91442001414b93590d4623ec4bb8915044a087c11589a1138a00e40c381c12876400c0d28dce922b0a5c5a9447386a20d4c5f292b108e62372475c35106a626ac58a8980804b23ac01288ee91f708a48c748ef899a4fa2475c02509b6133434e829701f52316002803b06a20d4c57388b9181211cc475822f11dd22e61a88a47266e25da239c35106a6302400d8973045e25ba012c64118d6135c26d84d3099a1a2c349892b001216e400285b70ac20d441aa80250dca140c1798079027206ac01d89971762049c6528811039e072c5a5891d144223bc4f2856f1171049e002803b124e291c47d8a5913e62604462801b08e500961aa85610ae61b34282811117fe12cc1a986e1158232b40128aef247d))) (q (ReplayFast.packedGroup 6 0xdf426b83bf0a721b3418682c102222d9c54789dd060e056c3b78817094212d42a5ca850c7e122a168c66b04b202641688199011e001c2ba82010a960f4452c94a90ace1654351913b053916ce1ac8a5e8a973f240bb80990cd6096432086710ca215d435283cd0d9a0c34160811116ce28044ee8a9f050a0c1c38c815b0ee651dc27fc5bd13710b4622a80050b120df42db8a58813319ac12c8641011e19c432880070aea1a941bf80990d9a152c0c182e7061a0b0408880f909b60b2457b85ef014a13fc57f81771f922d9c53a89dd18720c1c042815b0ed61dcc168898f050a20a42dc89b90b6631e4a3b4829850a29d44ee8085060e15d42f78b531052091476242d18aea17bc18682c7040650a4a1c89b916a60b5464882d11d8913fe00380a50aea17bc18682c703060dfc4a9895112be25344a08523127a13fc61c83090baa24d4a149439044e24e44ab88a705aa05f4041812104863b1257bc0070aae2b04050818503f913fe4a6895f0876080c00385750bde029449e83090baa1bbc44d872d10e613fc453808301623b144d0c19f1da513fe1158b3b07a6255a04cc67104ee0262168c2430f7d026612c86c30cd6190404786710ca21a94168809902ee3f2427f8af70e260c2c5a8889d24721dcc0af807d291a07f44d08aff05e60b1c1018b3f214a289ca01897c967f2704a01896495ef19440038a3b14ea2804499898f05fa0b341798285105216e456089b913ba02942d9808503823ada414ca7502ee061454f90010ed6057c03e808503fa277227fc09904b219ac0478671000e1a944148a3b14ea24cc17982c72872088410d818516a626e44ee80a5010a13fa414cfc90ce219445b3830b16a2044444e877302be01f46bc8aeb1341026633582590c82023c33886510006001c35290a112a2257c484894d12820bfc29682f30dde0b1c91c8099126a50e4110821b044e061449c80a516a624f4453808309ff0704772409984061c4c17f940302fa2bdc04c88a70456255a168c6710cd603e412c86c30ca2000c00386a509fe0b4459f852d168e20a432886a506162d44089889d144e1dcc852815f138201f4a4681fc968f1a943288b3f0a5a13fc07c866b0ce2000c0038b671053428417f86ef11361cb44a68007176a3214009802f126a229c0508443042652340fe80b1010624f2168c65104b21b0c335808f0d4a13fc07c84db151e257c16884b5150a18fc89d8bb5075e1242168c6c31476044c17e86a505a22a3c297815b0eda1edc15c876f102e19442a6c0dd093d13fe27f8a8f12be28ec53a8a530a5e0bf40898371096e056c25088170edd13fe2a68b3f09fe287c4148948967f2544517882982262d9a27fc003000e12dc27f90a1129a0bfc1b888290ddd13fe25b8b6716a2044c44c8a27102e4faa12cc66b0ce219442ba86a50d921b1c18680f909b62cfca37837f04b2153c27f854d16ea2d1c5288a8d12b629cc25b837110522d425bac90912521534619891f16a212dc414454f825634fa2a6c54d0a9d2d1e12c85750d8e19ac33886c9061a03e426d8b3f28de0dfc32886a50a3e13fc5ba854f8a9e14b42988b4714912dd633585750d921b1c338830d01f2136c59f946f06fe13fc28f82df02f2096438986510d4a2dc45a88d43112d2dc64a8894d0f8e252227fc08f08b224fc27f82c1279a0b845b886a312f60d843274b718aea2cb62c485c084b315d4363866b0ce2023c364830d01f2136c59f946f06fe1944547895f154a29d429781770e2a2dc416093cd06820b2c17082e513722804499851f0f8e294c22c8b2d131e0a140c38259150a0d84243939312f51f1e25b8371087e1f1a5b8c71528de29d427f812b127e0b244998a530876147c25b83710f8f4e743e34b699296299c5b3cfc9061640da58ac989149a26cc58a89fa96a7414432fc65f0baa174c54f4b4794d6253453a84b716852cfe2ba866b011e1b24338830d159e171259dc0a708ae118496d894914a642944e14b3787622ed2593c3cf0a092c864c78a8513722e2c5004b13897a12dc53b4b0f88320b22567c2e3155e2c9255ec51b0a3a24c254cc20d162129f6465857d119929e638c87171535297e5f28a5f0352067c8444a5f944a385a52cc0070aea10dc6728200948f1bc45a0852d12a128f62bc81d912f225f44bf8975131e012c6e94a338c2a159c3504a2d863a0c3c3644a25a5f24ac2510c53d062204c40b94a158a824e22504c5d301063a6a501c1910ba63b4a4fcc6cb0a761b224f9c17702fa2af24f6c30d04f127a600d858113cb522471149e19c46036c6e549d5863e02924e7c3072811271629588870d3926f606e80d71e5126c60959242915b2da44568f40935724b4619891f1226248c2e9858122c9269603f8f1a934324cc48990a5124526762b383f6932f089430a49918a6a4e5437649878a0a158c1fb469d82fa12dc34e429d8dba191c9d2829d1a12183a37fc5a90dba08944ae82c70d921bf437f86f9130e159c30686a0930f503c30a49818a6e0b224bdc4d7076925ce85d89ca92df14dc07e460f8c1e4e9436e85a90d920b84593460fa45e16a436e85c108b6191c9d2860f0a761e469f882c88c1f48bc2d486dd0b82116c14e8cfb05c20c4c163860f0c0a25bc3c8938a92df15844cb496b8a7248d24b1c52b087e1c54a0c49558036) (q (ReplayFast.packedGroup 6 0x254404c80fd063203e414a82790dea09644e883070cca2a2c35282a9145e1b043629499151a2a1c4fa851105b218c4294812f0512046a154c01308762a2c38b895102ee0a9c17e82b1055207044d68d0913ea0a2444882c70406031c3e288c70e5a2d12448c9f51516001c17882ef151a192409a86311cb63cba12cc25903f5221605e809e8f3f42ec76d42a383d23bda12cc0c70006001c0fe821b292e00e20efc207042a27443cf8a8882371c540bb86d7110a22443b592a902ba080c03e81df023504be088811505820b94494411b858e51944e8409982360a8c44b8a8f061609647e480990aea1a9471380fd01f2274414a89ed0d9228bc15881c102b626b43b985b9113a2a242e886f08237225c08d8259013241d41368a1101f20a544f68a2f025e08cc4fa412f852a04bc13c4b47a02a126480b4b4393ba194c4ec4b3f9476194c51b4affa7821efa44bc0990aea03f407c829513da1b2436e889695e328ec4ee81c113712a1651b81c113b1225e08d809901f24ff407e928d14d60a542ba89ed0d9a152c12c849d093213ee27d824b289d13ee8238f3a893b399c451824b1ccd096608d809909f6127424c80fd01f20a544f68259112e4a34814911b1ede0944535ca010ca627f2514c3ef06d1225e04c80f901fa0a544f685750dba1b2212cc57504b21b22414c6530cae28723f1caa30cba286224ec4fb02360a8c7e480990aea389c07e80f9052a27b413c86c90d9a0bdc2a5849d13ba194c12c89d8893b41e485a857503d2079c881815f1dde17bc216876f08320b2440b84b3267a127227dc0990aea13ec71380fd01f2274414a89ed0d921b34517854b216a41e40e081e9135a0b4488142ff86fa135c17f44fb951e02642ba87e31046389c07e80f913a20a544f682790d921b3451783370676140427d82c9105226b42dc81d90bd22a248f285d10826323c8404829838242e406d8fc09047000c41147e380061f8c411c0f909aa136408584db1a3e29dc1b58d0f13ea193451489828fc7026471382a30fc627441b78a8f06163f243528823010a01fc53588c70402115c2e482c9168214e444e8a870ee604740ad4823951e0c2c7e486a51db63b240f4939516811f8e04c80070aea389c07e80f9014a027c14a845713da20a4164411b823603f227bc4630bcd046e04c87e3217e421415186a51c4e03e414a89ed04f20bdc411811b09ed208e07c829504f20cdc17b89ed1f922d9c0ad8a3b0eda096c3db8a01059a0ae23f1c09901aa03747cc454b86fa136417f44f7947627040f481e713210bfe6858af106fd0a8e151894f12be254429680990006001c2ba86a51c4e03f407c893d052a135418489ed0d92428460889590ca612e4a058899102e127c06e9085217e07a40e0912b12720b462dc85e8854702642ba82d105463c5c36642d1813215d478b86c8854725444af8003000e1a9436190a105fe0a8c4ac8653281622649238f27128203e423a8d1e8547026407c82598dba4ff204cc003000e1a9432886710cd6096404c82d112a2257c29687130a96253c25a84f70d86428417f86ef113a2cfc29c946f0592252c21d84570a2a0a8c45344f7896a257c29685750d4a1b344a982e7061a0b042868467022213dc69988228a970964335863f091b134c24542d181320964335808f0ce2194435282d101f2136c44b87e30a9614e4a3782c9067a1234542850502222d9a246c0f909b6023c31f848d2275152e32886710cd6023c12c809905a20c5407c84db112e1f8c2ba86a50d9a0b9c160811116ce152a44bc3150aea1a9421d82c90a721b3417382c10aae2b040888b67153e113c46847e38ce219ac04782d1062a05dc12c86510aea1a943f186cd05ce0b04560811116ce2a3c54b8a9f096a143438c8d3a8fc719ac16880f909b63f240bb809904b2194435286c30a7251bc1648455067a14140888b6716d22a3c51d8a9f0a2a12d417e87190e650cf6208841303f90b467e480990cd609643208651000615d435282d105960bcc17386cd01f214e426d83bf059251bc21d8cbf168628ec5008933150a0bf4089851901da0cf2168cfc904b219ac04786710ca2001c35282d10fc61b0c18682c1058e044409b820316ce27744c783072872089c0ad8a9f11a21dc403f844f0e5a02bc02592c48fc70b44335825901322bdc7e48177011e194400180070aea1a943668539077e0df459f82c928de10ec22a845706d2027c10083c10a021a6457f87e30af6170c11081d924d2012c0098b4716a2225c44d87f70e5a21cc5ba903d139a2d144614b7594c220d44e34b47953e294c5338a850e3245fa3f1c0990aea1b3429c82c908aa10eca37866b077e023c33886510d4a03e413b82c70442352c0a88b43151e28ec54f89b914ce2a1449984b50e321f8a5a1cb67168628ac089892496872cec5a18b13896a2c4c5244b3b8a3214544904aff9f9205dc4b8898f130625944ba897f131225e417e84b70a2a506a414c5390d990b4604c8007105219ac12c8af705a2027c22b807d0c82023c33886510d4a2bfc59d8cff0a720b2459fc4db01f12cee7e48177061a0b04163811104462d9c0ac8a0113ba2a7c4dc8773050a0c1c38c947695ff115c002822b0d1e0b1c164830d0a7233fa57bc55508aa180400248299f92026412c866b0ce219442ba86a506de) (ReplayFast.packedGroup 6 0x7d405f80a296632a244638a8d190624a442c88871991299630385930b220ec40da49cf800e086c0da943f03f126ae10d81fa905b146c38c82af0db11cc6398893d0106229a399c459079d1cc6042808111610d961b288da8b17023c2c546f788c6023c001832310ba06aa2c5c58b0355157e0d08ec489c7001c2ba8943127a0644271846108a61164453894d079e4c52271c95720ea25242ca858105523b42191c00308c6117c01c413d86e2020c6ce409986e24dfa036c007013e115c052404996a21bdc6858567087601b404c85750d4a03f407c8319052a09e437a8665027a01243658323169e1c5432484e312a62a4c4fb81770a5e12e45dd88791066145c2458a7a89c7159c21d851109c61cc425c84b50abd1cc60bb85110a461c544168d3b248e157c5dd848b13e1157e2458a8089c725644a084b905b22eec31892b8809315d40038cfd06321a9436087310092115422b8201013e2d8c2e140498e62001c09d857519fa10ec0018823014a138c231845f0b7201d4024895314da292c4648a5d135e0dc404080511c79012600380a50abe01244ac894b1292253445387170a1e05f43e340499212012438b8a3719aa047c66344e38abe001c09d857519fa10ec27184610e6612e45498959146e27645388a631536047c1e185d31fe11cce53c8007014a04ec399895314da2a4446489d31872174c04092868e67001c0528049129625344ab88a7127a0f0c36bc5d301063c3a271ca79000e02942af813b121226ac36b8049129625244a68957127a143c1e185d31ab61f1a024c1770092289c52a811f05fa143c399404982ee138c4e089c7023e01224d5c007014a2a4c4ac89d909c629c2398c575000e33f421d845108b2116c22e8d1110461cc4484c4b9096e293a398ca79000e02942af813b12122a4c4ac873114e1242600380a50abe04ec36b8909129225344ab88a7127a15f41b880831e0924263988a27118227245378a43023e01fc2be8eac8e63138c4e088b1023e020475344e382ee0c1c042878d1d4e13942718f0a8daf254c5368a4b152224244e9469193562432191c567087615d43658a9515422d3c291871709721924191845108b2116c4118b308647256c0bb8a650a1e34ec2458a82827b026407e831901f20a5413c86650dea2d4437b856300da001c2ba86a50d7e1b145b38691064604f409a87308d231b5c2b38563087624fc228845b08ba208c2af8a7916622dc40bb89cf0d222a045ba8a7096e3253c453851702fa2dc2348c177139e1a4453f8b7514dd273e52289c3148622ec28b89ce8d2305dc2be8691139a27245bac5170f8d1a460bb83070d2229a4460851716d301fc3c64b3192b62a845288a73153a276c484c57d0d210c8e36b80fd01f20a5421d832312b62a0c4988aa114ca05dc297851510921c5c41689ff248e3c9a191c6d701fa03e414a8b69064614bc2af895912121154229884912ae25244a0857d17950c8e07e80f9052a158c21d80070aea0c8c08887318a0a2d141e743238c8e15d419192290b890c8e5b4832302ee0cb44ac894f12822eec31792b88daf12e425a8a808abf14bc295894c86471c545b4855f105a20cc3989247111e0c8c4ac8bbb12810c8e0ad832305fa2cc436b4b698a2e146c52b4b678ace158c0038b670a0a04d49f1848a96cf159c00180070aea35c42444b518132194407e902101f12d162ba845108aa16fa37bc6f701f9225e1c489749123347c32648858c5e3502411c00703f607f410e80a08f77000c9d447b5874650f237bd2ed0ded1e7e0f4900e8def026418c800304f203e437b86650592136426a810b06fa347c1b58d0f0c9a165c12c898b12d225fc4ba8ae7194a18cc5f98b61071a3e0a12cc64d00060dac12c8ca517ca291212cc8ad0c9a000c1b5825913ce21d457342598c9a49bc52f824b13e227f423f847b0b06460208dc00306d6204452289f112fe2f94991926e80db026407e80f906320a5413c86f700da208c164406d813203f418c80f9052a09e433286f5023601b40f1861304b206d20f1d0750372260c097d00f1b9e069480c406d92a20c6413c86510cca2a2c09789d1060e10ec38b8177000e01b416381b50596260c14681df0f8a4aa4396887b0c261e7c54481e31b061ed4a4b8a488f3f500460588c7149200645a246138b2e117c2c9406d93a201b412c89830f3e1ed430985928f6b0a8c0f381ed26750a8e15181a503523ad23cfc007017e027a154c1e703da428a151cec3033e3b4212cc3410aea50e411081b91a22170a036c34113a2342c1328951000e09640cc9439044e06e4463809f0b2201fc1c08d9500da367212cc9d10c22078e4c18a8b1512164c2bf8e2503d237b2097c43b04ca001c0ed81fd11b207ec10e821f00fa525c05089830406231c5448a4907f20a3402e84c30032308402f411b813203f418c80f9052a09e437a825913a2046c097815782ae078c1518ec883c7079c0f6908082af1e7c83a412f800e221208dc09901fa0c6407c829504f21bd412c89d10cca2a2c4a886a502360aa451781570222044c4948aeb151a21249f1812e82af41d4183815713ea096c175825f05960bb4494862b05762a343dd8cc882af0c1c38b817705120b3415d87b90f6a1dcc3df81e302ad0aa654586c129322a34324812f93ea18c4991901c8237)))) (q (q (ReplayFast.packedGroup 6 0x29bc2fb852b16fd296e1ea85752859292619f834715124aac025805103b226b225fc4b9097e122c53b49c590d20f5402e885b248e012418f85632756216415781df011e0d1c6858567000615d40fc85eb08a616441b48863090e00e412f89c504b212e44c149c58b22097c12c896919ce504c4bf486980ba2184196817d03be023c53c8049063e158c9d58859055e159c21d857507c221a452d84b90b7e1afc52e8523106614342458a5690d3218496e88570ffe023c2e4843b0aea114422c8d110bd6496403e89c510c621a44c148638006218a4e2c33f068e084c05780b1009600640ec899e87c3218496e832d0092158c9d581df011e0cfc21d8575041e0f8422884591a2217ac92c807d015e02c4025804d002606e40b08151121a006448f486992fa04a44ba433382461b2a02ec32d0092158c9d585c900ba344c544405d865a012418f8563275621640ef833f068e17242b384b90666017443481d91566344c53048699366268c64184590afa267a02ec5c9041e344c047843b000615d4530845108b234442f58a6f149a49641b8807d00ba2624431c29f0ff700dc0dc4333865a077c0478a790092158c9d582af067e0d1c2e4833307aa344c2fbc5751fce2a421f0c575274d0cce1ea817d087615d4291850f105e1fec9d3850f0ace10ec68989b303b2012c1f083df06ae0f0c2438a6f14fe114c1ac8a4c865b077c0478a7900920c7c2b193ab10b20cfc1a385c90ace10ec2ba88c71196233425c8863115e076455985bf117e1afc46485230a1e0cb443093f510d217dc19988b10afa49645fc92db00fa2dfa196c08f119a12e453c843b10664fcc19688a1052a0a7c3098b9f1155218e46585c9087615d40e482110b8617ec228845910ae17ac46088bb0ffe496403e812890b3118c42c42af8dba0aba343c7f30d0d0abe0ef808f0c920a4414d80fa83bf158c02493ab0b920c7c352827903be181c42c88dd0c56218c61d80fb00fa10645a782c714ca1b7c524857b087611642ca81b500260abc92185750b810abe59889c51196229446788c111761c640bc851f199214ac25b82ae938b50844968a9d14de293428f8cc90e2a2712431c56300924eac0ef831f0c0e15d4431845108b217ac2ca821b166f05840fc48638ac601249d581df11ba0c7c303857510c62c7c16386df0b7d2c7e10c82210eea114c9ba4a49966e119224dca0b14c2288c24d89ea90c7158c02493ab10c6077a46ec6070ace15d434f93190b262994229821b0bd5218e303855090b315d422b85fd012617aa416ca0d14de289c4f7849b8e320d2617c8bbc83bf012418f82790ace000c07d81df08c6117c0d5826f8072043a135c98312fa25e448689610a560d220efc049063e09e40ef80fb187604442b386a10ac64eac685843b0d4a29e413585fd04de285c54d88cb0506195c25c817d09362fe40fc8d8114de086c4d9852b131220b4526845914c22c141a48a91024a24b2416c4b906e200642c1937e8937159c3508a9b0aea17ac4eb8453149a126c4c481910b06429a24dc45114c2000c22983691536159c2b181b71a9608846b98cbf272226cc4fd8a7f00a218cc5c0426f8bfa159c35082790b9215d424d8a19119a20b42f589d908a2114c2a88a4f04de262c11081b684df085c0c8827f04dd20b6466800317f207e46c0821b1316154422c8a4f19aa00e42c080191c3517f62ba84571a8a17aa24dc5670d4215d424d857f0bfa339c0db82210436202e2f5865b88a2170a2fec57508a611642f585159b02170a24dc5670d4229e413c85c90876000c2ba85fd116a05f4641885b10e6491c32d85eb08a2114c1b48a0b140e126c144828d13be25b46b981b6893712e434386850c56121c507851506b220bc24d91368cb712e40fc94651b02086c4cc896d051a2bd4343862b04ba277c0c390550932410a2fec4b90506195c78e90a721ca1a140f3887710e6320c2fe88b1040607e2135ca7901f617245088a8b15120a0c1358983037206dc1108033005a080c10d89ad1ae6292446389d113ea15f40be8c8306020b54907426b85062a242e4843b0aea15fc10a85fd04d617ac4e8845308ae064452488c704df006446e426b90b2221c431804918760c7c0fc8d81043a26b4463826b145e0be4405426b80921a943608123151a214449441df8ace1a84024831f04f2158c9d585c91a1610ec03e8419169e06dc16382cb16a2076c63f809316e209bc5088a8b13062a24463828303be15fc5c5817d04d509be53c843b105a2e6c50c8a9b119a09fc10a817d16ea196c137826ba4225084135907e84df05f410a827f000e15d42c08a4f08b20f3c5d287c505f209ac1379075163e41ea5d2c8731a252dd65ba8ba5210a03647de4ba582fa085413f81a1034a40c45798b9d84d234ba5cdc43b173e2e745068b9b14dd2e7e14688b51196195c2bf82151aea429c60a9124973b10ec5ce8459173e281c5cd8a4c973f084c1b8805c973b001c2ba83cf173a282c5cd8a60973b05f429584b90ac610ec5bf850514262a445cdc657171715fc5bad0a720c6067ca10482d94f210ec352896d131625f44c488ab0972195c295817d16ea11644bc882d131a2dfc35f898496ff2e2428792f296eb25d4673837122cd2dc60b0804896cf004ca104b518832001c2ba80a308c617aa5a7c419000e) (q (ReplayFast.packedGroup 6 0x19ac4c7898b1156260c46d8ce712ea194c00b8e2880670124003831f00ba194437a82af0066199408c87b1187603bca2d879f00be0fe4484888c923b0a3c48e4a7d881a1fec53e83fd1bce386c0d08dd494fb387c6eb8de88ff7377470c8dee8f3f23643cf8461044e4a7a3cfc003000e028c22985910ff5017e02f807d0876001c2c981a3121221a4051879f131622ac4c49155042e31ea3cfc07d1a1610ec001800701461144229836925361d2c46688cb117629f410a8be50f3e21aa484c0b9017e251c564479f80fa10ec00380a308a64a6c3a588bb116229f43cf8dec8e970a2c10980b118f61d2c545875712124b5a02fc00311fa240c48088f70972114c22b809d0b2200dc45088e30372085c46d8ce1081a0a34716879f00bd1ec602481610f612b7e2288550959315d4a4248b98afe21aa3d8c11900920ccc1798575000e049467e82af00ba00cc33286f5063e342c2b3800301de0804a2d82c71592088c2de87b1044211942c983b906da122c00185930aea22e22a9c98b1156236c4bc8985098e154a504c1fd115a22ac4c48965141225f2564c11900920ccc179831f00ba516c16385670ac6000c56480c515664982564c11900922af6962833294db000c0038ac8823301740198665055e15d408c8d110c2616441d8829324d2170a307c00714d9046608c82af00ba1bd4024831f0006001c2ba860f157a2d8c1f785bf06d21afc36084530272028c61d4abd8c1e0abc1f7855094db1afc360813894b7005463d4a499222265407388de8c1f017401982af0092342c2ba860f08b20ee413a80ef034621660db87678442170a029c05100a62442307c11900ba00cc33280491a16159c307848704be1b5e00180ef006e06e412c869d915625d44b488db002e2b9a307c05d006619942b3939100ba00cc33285670522096c36f8cbc8233046435f82af065b15d493d4119855e11742ba85bf00ba012418f80070d8204e461d945b017e1b84163403380ba01242b380070cde023c19686bf0d8200cc09c8c3b01f61d9c024831f000e0cb435f86c1006604e407d8c3b00ba19bc320808f055e1bd42b380030d4a183c08c8b6305e2028c16384530d39046636b855108a2248c4608a6f144e283453689ef02f2083c38c811906911b5e4d989991222266c4578995135e1c6410b82f902f204645de460f80920c7c003832d0d7e1b04019813901f630ec02e866f011e0abc37a856700060fe405181fb16c6086c34c810f00720ec4307405180a2013442c4051914a014449040338aea001c19686bf19fa017433786410d82023c15786f500920c7c68586a505e60b1c1018a4903fa30ec1008111199a20bc38c803304461a644168c390b7a296c532817d09362c141e186d713a212d44e64a65916a08bc45b4a5b93ea22cc4f589f1096a154e0be8b0480671a94157832d0d8201743378641011e012418f82f3058e080c2ba80070d7e33f468586f51492080461d811103fa333452d82270d3200cc41785670876154c2bd860f8c1e1a8a416c8c102fa20b2417c20114de285c51a89fb045e30e22a9c7190bfe215c439881f0aa629944f845538a1a2c4c417817d0aa63184463482f905a14944174a65918628ac507817d1afd296e047831f05e60b1c11680c502a52926024832d02c22baa4e2c98912da25c44b487191afd233e001857507e62abc03b4699811e159c001913b0d322b7c1d383ef08c916ce001836d117e22ec2d988c287a70e240cf9090865b017437a8049063e0cb41998c3b07a6233c05c814c919f000c003888f00ea0532447c00708a22236051886983f60d040a743d380922f1c199c575024a0cca196c05d0cde0abc19683d290b322fc029cb2900a622ba3b3c0bd021d0cb60cc808f0ace000c2ba85bf08b2117401c832c8d3b088413740339bbe00cc07d43d3855e15d41e984590b7d0f4e5a283d28bef22bc00b88de87a70174337808f055e19441e9845d01f60f844c4898312f225f44ba890d0e3214ac55e81790f8d0f861138c3687a7012418f805d0dea0abc1f08007014630ec0888049063e017437a82af07c219bc04785670876000c35283d3002600e434e82c7036e0b2c2bd868904be122c2fb8766906b02cc10b820913ad1d9e4528923125a244c04185d3284117de00380a30bee2a744678a7313b62e0c50445f78e2a214428f888d111e221c4398767028a2dec41a8a89119629bc2fb8a4c8d3b000c01c8575044217022fbc52b0d390f862ba8b630b810f4e02e866f011e159c196c10f01f50abe02e80491a16159c308945b055e19bc07d86f7021d0abe003846308aa0c7c37a81df014630ec33280ef08c6000c22f80370222116c1b485670aea0b1c0da86130dc2171417482ef0c92121c12c897f131a2434241896883bf087c0fd405d8092158c9d5860300920c7c2b193ab10b20abc0ef808f068e342c2b380030aea0174196807d03f217ac22884530b220da443184870072262c12f8258865b077c047805d15360cb419f83470ac601249d585c907a626d40ec804b1af90f4e0ef808f00ba2a6c1968049063e158c9d588590b9212fc53183e108b234446418a4f10c60f4c67344bf80a235f202ec1df065a017443092dd10d2271403e8a490ac601249d58b5108320f540be808f14f20abc2e48567087612fc52d804b2556) (ReplayFast.packedGroup 6 0x1e3c58a8add0bf12e2e21b870f16a61fea5c1c597000600ec46d896912ea339c455801715c52e0636e864896fb28645098a0b0e2e2c145064b7b8e2e2c12594ca8b0afe2a2256ec59319de4be46754885812a34623d6c08f04f6262c4b4890d131a339ca0247338aea14f42a486cc8daf27f448b89ff0f5a27c428c88848d33023c13d892515062a0428f86311a8119ee6928add11f10d2e5949190865b0a4c07d426b81ba1272029cd8b262e362201ec33f067215d436486c702620b02019c003007a116c22f83690aea001c22a83cf08c600cc68585670ac610ec024860d0c22180c02e85b90dba1b8403a8053174619ac3f186eb27a60cb419c829f03f60c8c0518173069604443cf84871642014444682590e263a4433d826a865b00cc01e860d00921154231860300ba1b740298ba30cd61f8c375800308b6001c2dc80750dc218442ba83cf058e0c4418d86cd01461ccc0b184df02a201447488e7b1d02391430e937880a70124019803d08aa118c301805d0dc21b74029825d025b0a4407d405d8aea1b24188869880a700f430684630006117c01b81b908b60da4685856700921b74029808f054a121c36b4053807a1b843088049025a0b1a01ec57500ba023c01e846108ba0cb40298595044e06d406185c30dc20762029c03300920174047856700a50cb6196803c915f38b43fd900d034a417a01ec049006601740478567007a15ec029c0530d4521a63cf8aea8d33001c2ba86c90d8e04c451093430146017e1a081fa80a715d45688b75278900f6024803300ba0dcc0478d0b0ace10ec00385750d4a014c228845907e621a45ba85c10c821b74370869f0d4619443388595062e03bc08c82c7007a2d4c05182030d3222bc46888cb00be2302457cb7b186622bc0268e7696f7387473f80a91e0d22be9ed8c33009a23ca34cc699115d2dd62ba85bd0d921b1c1888131279926e62ba8aa904421b2417882c690d3114401985630092001c3cf8869014606b2434c04900661e7c1b9831b10d11a665a989b9135a26cc4d3899f132614b410b91f901064832029c03300ba023c2b386990ce22b4434f405180a2014c4d1469980ba023c2b38049000603bc2a8869908a600dc93485950d462b462ba93b48d330124019805d06e60c5c2a88b63011e09e432885630876000c00385750d4a0f3c5a980a302e61e7c2df86dd0dc2190434c82c706da080c447c88f221e03748b6488f8006001c039888f14aa2dd41ed8ad120763e048a7825111652dd65338a6100bf14c402f4ad187b6013c81d8f81229e094448b4a55924623040278a54911f4cb4742479f8aea049409186cc86e715d42f485e708320c6c228851480bb00cc024857500ba17a42f38419063611446c085508697000c003807521ca418c7148e8f22ea3c74568914a80bb00cc024866b00ba1f8c37585750d4a1e7c1b9834b16a60c6c5b1888f166311642e14a1194e215fc537488f809200cc335805d0fc61bac3cf83730d4a0d2c5a981190b260c6c5b181fd0006001c23280391952223c0388a111652339c1578aa30b9e2a6a594d0a721ca418c7148e8f1627067c564c1cf11792846003800300e2248c4608a4314e229bc4d3804d0afa3a3a1a5c66b0fc61bac3cf83731a161144229834b135702740fe434b8b22000c1b486eb0cd60d2c853908f212a0e1c42cca53149a12fe2e889c28697000c1b486eb0cd60d2c25f903f2092407c1c381e913850d2e2c886eb0cd6449487281e913ba27444ec89d7137e270c296828304d20d2c6c144bf8b2215d40d08ce7053e21621b9cd0b000641a48b490ab097e1ccc1fc845108a60da42c8915123220e1c2c381a106e62426940818a897f42ac834831b03fa2d8c08c807d0b2646440d088ab1312339c4b08459097e25e2399c00701461cca3f1c31726a11cce68580070aea3c8487491692156079c4e889c906e20ffc4e1873322f11bae37587e31515231e12593da911b2a2c53889fd19aa13ec61c479f88ae20a45a9879f053e0f823cfc575000e117422b83cf000611841b485910cd6342c3cf87b1017a030c3a5919122e64484871914922ca3c6c74685a507fe188c356479f8b2219ac446405d806619ac6858049000615d402e846108ba115c2c883690bce1e7c0d1882916a61ec4446c98f1316260c6738653232120a618d93068f6338b4677905e80bb00cc335804900ba1e7e12980fa8dd720a454786551421094e18b93ac82330c6c4d5405f96fa1baa02ec0330d4a068c02e84530232017c4c788ab1312260c4be852d0ca6173c3758215974a226a02fc0330346017422981190b2619ac10a8a9f1512232c48086530426005402f8de1034237ca10ac0330346017422981190aea179c1c085930cd608542bf87b100be241c129879f11ed017e00a805e8f63234446392db0ca61e7e2e79190823315d42f3859315462a6c4668903131629c400a85cf0ff501760d1803300ba04643a5c2af1536160452742af8afe160c52641198066068c02e840d0b2619ac714811904a723f44838653120504666ed8ded033637f4019866b1c522be421d804900be2a6c54588cd14320c5c13c874b04a6079c5a1405f9c5200cc02f88d10ca6231a02fcdfd1bda38a457c843b0092017c5448a11062e09e41298c7b03ce274202fcd0b1c361264711405d8b26))) (q (ReplayFast.packedGroup 6 0x500234ed41709a207f41dd869d0756212a34ed41700060ee4605836d068208941fa85b702a62bec2418bdb17bd0abe024869101f604b418f82790cca1bd4989837f111a1a742c887bb0372211c5c1840d055e2b72423c0490d2203ec096831f04f2199434e85910f76000c019817105921374247836907ea032a34ec0490d2203ec096831f04f2199401981710592137424780030d3a08a40d581b528ce033401b469d8006012434880fb025a0c7c13c86650b2e00ec1dd8b8b0d391a461bf803302e20b2409680490aee1e7c60886710cd61a2ca4684db0d1e135c26987bb0372097c08d869101560eec02e4691837207f41bf8b530d2230844568f55108e3a6a610c67b0fce239a608c0490f3e00cc0b882c9025a4f9c5f04c0986d2123a5f0c37f000603ec5d784db09aa042c1b58d0f1a3e165c3268259130625a44ba897d121a25fc1b880ed09f652b2399c65109b61f8c3754171809215d429e85490e661b1c18882e702ca0b0209ed0ab02e245e2096c13d025a00cc024810d166f0594164413d825a0cfc019804926861ccc08682c8825b023c19f834700660124001812d268603ec1488293170204f401d8b37173203445a3cb030db7103445586db11b52cde047812d00920cfc9a180fb052604f42cb800300760df41488b81029e2c0c53b8b2b11b625a44ba890d09f6039c1c58bf319e52cae4568b0711e2279c073891e960f006c5f2887511cd2c0e2cb8ae713fa25a44f389e324da160c6fe82b11b9529de604907f12e9225606e8e22827b023c096804906720cfc9a1873301f60a445c0829302e600cc16483470aea13440a7813d007a1b3444a850514ee25ac2db85e703f62e7c5a9867b1ee603647964a77800613440038575079e1fa404a809d006a212e5cf8bbd186e2b9a09ec12d067e012419c93430e6603ec148800300660b24268814f011e2e04a2d8293096605cc13d83470e1e44cc8d1813d0d7e235444a83b91096004c01a8093016a07641fb8b3d0f1e32944088bf313c626540e089ba912b1344001836d0b7a3042425c00304f60cfc1a383b9002600d404980b503b20fdc4068b3d0f1e329440881a1103625a44b0890d01d60b540e78be08f1f27c447c89250cf60b5c5958be0827b012419c812d067e4d0c3998173234603ec149808f22660a440018033059213440a78b8128b60d1c2ba86a50d9614143f488fb07da0ee40ec8013006a024c406884b027a1e3a425c8db12d225fc1b1898c901b41d48438a2b135207044e6413d827a06846528a77145626a44e681c1168d1e3e26884b3011e1a345848bb30d311a364fe88e713fe27c444a8916827b04f47d080d7230504f60d0905b01ae3d1a096c033009204f409686dd053a00f42688549059104b6096813d065a04440478347067200cc0248165059213443468c110f1e26544f8887d1022048c4f181c1166e26ea3c7cc2126f600cc196813d0092023c152816505921a34608800309a212cc1328111000e15d43528c250f3e0494199878f00ea170c583880d11f22a0452b8a6914f605ec5bd480d896631445d9898b130626144bc8b0312f91e3e00184d10702019c2db803514f2164c3c78ae7186e3144652908717662fcc42588db130a22ac4c4863301d61434227880c986f23e44bf8015118530966108033065a04f4024816505921a3460880030222001c038807902c2134433d84b3011e09ec1a383390aea07e4a438b2900260ecc2db89290f4a2a0c24189250a3e4b0a610c033065a04f4024808f02ca0b243468c1109a2044419f834702a621f433d8c1307ee05845b28051182b23cc7264c1389a219ec73381110a02304c4c1897f08ce2612609c4d1176629dc47c892514f6144ca38487d93fa239c4b4899513e2245ca3c82db10f9304600184d1011e0cfc1a38ba106da0eb457d83f501a2054c5ed88e717bf25a448b87e711592f6e33d88ad131625fc455890d0c66013472b468d827a00cc02481650592134419f8347000607647d9868c979f3e8c8948bc78496419a5dec811210e2ecc46d898b12ca03ac31981e91f452ece8438ca528f2068457383b317e52e7e2688969137627c4a3c8ca51022421c0d081e91b760ecc636468d827a00cc024808f065a059416484d1068e0ce40b081f90d1a164c59489fd12d227ec4dd89f10afe20448438b9b83ce3c5477f4b298b2624a44bf8a81139a29fc2bf8bf3201640640f38ec292533294408908717e647640d0884783ce25923c7c5931516260c47e8a7713ea2ca431980eb1f3d1a360248161067e0d1c0ec804b027a00cc0b282c909a212cc0888003000e16e42dd833308e62e3c00984830f1e29dc4fa868d1251120e47388f911a6120c482478f811e09ec96b8755110e484c3c78917286227c23c7d471125e211c49845f991b6260c4b49471121904f6047833f068e00cc024816501f60b2414884dd170204f40ec8b99091d04f604780fb05222e04019804902ca0d1c19681611a320ce40fc945b0b2e000c01d837d0bf218543c78b8b11b6260c4ba897d12ca22ac00b813c97172e042068add15ce27f42c189e6960714ac38b8b0295bb0df470d8ae327b51e3e0198049086217742d885b7007917e616484b3068e346419c81f9011e165c001803b04f615d45c1840d227a4c1496b875910e62e2c2e485eb0862) (q (ReplayFast.packedGroup 6 0x6dc3aa8759256a0d0411092130e5a21e40a7867b0ab23c9c53f8af311851566540892f119a26d428c855886870a1c18f82c903a61ed433780ef18761944259800309a20d0c3db8013006e2e1c3dd81b125ae02540a6857b058e4ad4a0888790d0a1f9a3dbc1b5037208a42c843438ca2000c01d85970f72293c4ba87b7115a1034073891f029e2bac1a193e318111ee612087b9003622b457387b701ce1924575892e8f73262c4c187b7002e22ac04a897d06e214ac250881d10262fb44378bbf17762434575898c8f6f0a1c57392d70c564ad443c8c5a8cff01243d986a5025a05c401982c903a61ed433780ef0ca212cc3db87b909a219fc4fe88e713ce0a3c40a92d7256a21e4342857b0b061eec69448158026006c00b89691166089c0da467f806605c416484d1009202ac352812d03a61ed433780ef18761944259800304b6526412f8d7320a60b2c17582ed0c5619fc01d8597182220544108a4f131627a454d482198b621c444386d514a22a744f4898c902b240c47188f111a6236c48088ed02f2112c17d8d6c8cff000c0db81b50af6004c01b80950fce19fc3e08871120a221c36a47e7951629c4527892f12c62a823e0c67f051e4b623dcc33513e11ede02487b301561a94096817100660b240e987b50cde03bc3288475066a19344fe84dd11ce1edc46c89bb0f7206dc0dc834104420eb49a18995102207044f147b98af60ecc48e81b50fce0d040a789168f6f04b4024817100660b2435281d30f661ed419a831f0cde03bc47384dd0c9a25a43dc87b71742164c0ef8b9e8f73000c1d6803510522e7a3dbc0ab02e2000c2ba83b9115a0db43f38917029e053457582e507d64dca3dac4db12551ece3528049025a05c401982c903a6000c338866b01de135c269868f0d160dac3d7c7bb04be06e40f189e713e225a44739087194a22b44aa81a108f611fc8c041e38372097c001836b15ce29dc27d81e3148a2c1c4bf41e3994a51e45f9838b12e9074e9f393ab01f62ebca4784db09aa042c68f87331a1e165c12c897f131625b44c18969131e3c9c18292fb27ed03b650689bf0baa2872055c03302e20b24096804901da078c26b80ab0e6e2672055cb71006605c416481e309a2135c09680ab1a1219340e98437086a0e841cb83a30b6206e42dd88468bf315d434885e883c70df407680ab03a600cc0b8812d0092058c0b080fb1b0210dc21882790b6216ec2aa40ed815604b4684803302e20b2426c837d0156012426a84db0c9a000c26c836b02c605840858d811a1e165c12c897f125225a2055c1d3006605c4164804903c605843d784310a0202ac26d84d909aa042c6878d1f0b2e193412c897f130624344b4898501da39e2055c00703c605c402481610066074c3d784310a0204e415e843702c6044416484b3025a15dc00180fb04f2194439b925515ee135c269868f0d1619040558d790aae00dc1b58b1518c21c642fc89f513ce27c44fb88b3089a212a2fcc67b15ce22b461b890d0a3217e23d7c04902c2058c0f181d3022200cc0b882c9025a0df462a9101291e0e5c1d184d909ae06e413c83350e6e193443e8c1308690cd612f825b0dbe191a15dc9191332281c50788b5089a03a428c80171aa90ae646988df009a22820f1c1d3006605c416480490f42078c26c837d02c210c49bd815283c701243cf831f025a1e841638203024604940e98111006605c416484b30d4a31ac26b84d116e2309407d836f22021ed41cb87b304f206e432886f5135610d41e087af0f6e0cd416781c105f60ae415d81e315261ee4291936c866b28bc515833514610ae616782fb05711ede4e889d3139a0cd6291850d094213e4410881485730a3c38b817b040612cc19a87c125524ad43db887b02060ae4341862b049e35cc5cf47af9206238c47688db10361c5c17d82cf051a1ebc57f4c6182fa3182635c049024604940e9837d02c23092630c17b114130960b8812d0066012421b8ae1133b4f9c07d41d3809205840e947a185e60cca34ec0070446086405141278aea1b7c09346918aea16e4112895d0d910abe003857503ea4ca20e9c37f022200cc0b882c9025a012400186a50d220c7c0e984db09b2135408580ef06d6343c68f8be10b2e1934091833304b20bcc4b6898b12d225fc4b882c70e2e3144101834883a70124348831f262604440198171059212cc09686a501f609e432886f50cca07f4157869d04be18ac608857b04b6526468482cb28220bac14e922f090a26740258c250cfe21c444387a10daa26dc4ed8a39040a07040e94c259542051c4974c11806635cc30a488d83de07b483a469d855e097c024869101f604b418f82790cca0abc989803302e21a74323860f05e6096a34ec31f04f219941648003000e13442428591109235cc68487bb23920fdc2a842af8d2204b4024831f01f609e43328b810d2204b4024831f01f609e437a81fd0cca1944989837f022200cc0b882c909660abc268869d111a2f7c53489cd14fe30e42e98bcf049a093c7a14bdf83fa2f7c53888f7139218cc0758bcf1eca07b474e4bdf9872127427d8add179e11f45c5c24d1e852b7620383fd23b23afa446ca7913ea27f447389f113de27ec147817b0a5611040358917024a27dc425c50d1a75211e26881fd16522e7a34ec003282e1a7401a83b30456) (ReplayFast.packedGroup 6 0x183c0a386311209216e00b88a51166039c423882120ea39240e78f32908f393479b81cf1eb52086136891c903f23a445a891913be039c5a447fb8fea1f9c261871718c21f6c45088d3089a1cda3fad0751b9a073c6c547e79ba237dc0e78d8c8fb709b49b447b9800600dc4da899f1492265446f85f71b5a36c4126886485bf000c01b8c61131625b44ba88db1156243438b828f002e113439b82df12c11cde16d820f009a02cc6c58b9d1b190b7e2dc85bb131a25e428d82df10a2013c6ac4053820e017400180370aea0664206859700a61cdc3d78583123e22ec027804d147e16ec4cf47af919a24bc027804d14c616ec4da473780ba000c01b81990b2e103402981070be20d0c6fe8ddb039e1cdc45a89191332013c2dd8a0a8e6f017400180370332165c2068dfd1bda0d0c019849315f2064433686f50ff623140b0859f1c361f6c6d1410780ba000c01b83430066150c2c884170aa610343a5926d00a637b46fe8ddb033a073c3d78737182e041c42d890311d2491c1368d828e6f37b41a18a07133e2be40c88b750dea1cdc4e147af9bda0d0c50b89b315f206445ba86f513ae1cde18f8b62820f131460b8861256a03540834553800600dc2c881b912da25d446d88ab19ce26249458861256a3ec220bc003006e16440dc80330aea16fc56885c30dc20764a268b83115a19ec1efc12d0ef901761a180330a86000c00385750d4a24dc26582c908be116407887af14f20f7c02e85530e6e044409c85bf0b8650b43608c450bd619b45a98aad0c26105c3fd8e2d2676494c8ef907e8e6f01741ef80330a86132c164845f0aea001c49b84590f724d0c366873718751ee62a184cb0592116422f8937000e15d419b81730e6f50b4051455387be126e55e814c80bb00cc2ba854309960b2422c845f1fce00cc2a184cb0592116422f85750b8600cc49b85750a86132c164845f0bce01741ef87af0e6e03c422c800305e207646808b811a3a088434e8aad0c262824245836d1652154a1efc0330aea001c2a184cb0592116422f800300e616fc4348003000e00cc2a184cb0592116403a81d508be15d42df807305de012c3d78a790e6e03c4630843b126e0d0c352831f0d821afc16382a507be05cc03e80a30232172424d87e71afa2a6c4808a6f0f7229823f3cc61119a228446088bf0f73131c2928b7e893723246be8a9087bf0c7c0788c610aea001c1e78543022205846c085eb0e1e12bc666882f09f2126c41683c307bd13e6105821711610f7e24d882d0a1e14941ef84f9103e1fd23d7c575000e00cc49b854309960b2422c83cf08be000c3d780750f67023c01985430aea2b4455793e50622058c9b547af811e1cdc0198575000e24dc2a184cb059211641e7845f08761a942df8ad10b8650b437092f127ca1a8c0ec85eb01462d4c328857b074e0cec10181730f3e223a39bc0330a86132c164845908be1cbe568825e8cf719ec2a9cc21122d1376331870e882f154c4be4147920a051c46943a3863607ea1a1c0f5006505c64be8b910aa504b60018a2924b502ae20b837a81331934024c25903c625a2019c003009200cc09681710592026426d84d709a603ec1be836b062e09e4347868b0f5d0266024812d01321cdc9f3803302e20b241a18baf01550d0e024812d01321cdc9f3803302e20b241d186df04b60d0c32643a38686191a055c049025a026439b93e7015600cc0b882c907462f840a78aeb05ca0e8c024812d01321cdc9f380ab006605c416485750d921b2c61d850517c21fa41f6814c874702640558171009215d41d184dd0d921b2c61d84250a0913761d18049025a026439b93e7015600cc0b882c90006001c2ba831123de4f340b980fb084a025403894750b890e8e055804907460c4493c43a384be0df4024812d01321cdc9f380ab006605c41648003074613741b5810b1a1e165c581825914ee25b44b8822f12d10e8e0198171072f0b241a1c4d501f5098e27d910504c640920e9c25f11fa240c47388f1120a23dc318837109f6441204cc6a5009204b40b880330592074c04c837d09ae19ac05584d919a60e8c1d081b906fe26aca47839718aa194419a864d173e0d0c3dc467f851e1cbc62d409980921ecc05586a5025a05c401982c903a61ed433780ef18761944259867f068623f448182890f72137447880990f6e165c46d88ad0b061f9c83f824b049e2f9424290608fcf30bc936409991e2000c00980370f7602542bd88f7087e02623dcc903048201f426888f90c9a3c9c3198877179e1cb43dc88d9282e238c48085d311ee02544508af32556004c0259269029a0ae23dcc90309a223e431982410c9a236c5d98ba1075a2b9c6f88875034a41821a1c241009202ac352812d02e200cc16481d30f6a19bc0778c3b00fa19442598003050e0d0c26e864d0f721f9c00983b3075a00d496b80bb10524ad46238bbd10f229fc5408af512fd1f9e096803302e20b2405586a50092074c3288c3b00fa1ed433780ef068613743dc82410c9a001c2ba8ae70fce19ec075814f029a2bac1728c3700ce1b2c04a8b268fcf0a1c2598103256a21e43f38f270d0a25fc2bd88ac8fcf09043268a8113162ecc5d088ac8f730a1c25994170f7206d40dc92690682089c2bd814f0cf6040c48e8755242615623dcc2870966004c01883b325ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c09081270ad305b416341278aea1b7c09385050d8d0d2e2c8866d03721ec44c7896d1316339c32a834a8ab315d40038053012a00cc2a182c908ba0f3c230809316a202ac05e80b908c60c7c26e859101e20584282855915fa1b2c17688a90b8515660dc800306d24e4465f804887bf001c163895d0f4204e2029c03301e2014a056c0ad03d61d245268a7f14c21fdc413405d916607ac4fd405380a601741ef82eb029e097c32283328aa74f749f643df80ba0a7412f42df8006001c2dc85b700e904b600180370aa610343a58af911e90176029805d000600dc1a180330a860b7c17983df0f3e0c7c096849b0ad2156416487370dea52940dc82a5058e2abc302822d0aa62fe41bd82588ab3000c01b88cf0ab20a943c0c59110c51cde2a185c7894e4eaa2b4c31f0a86133426e86631fc24802096c05d0066150c3be856902591566308860d0ab20b1a2b4c6dd05bd121e56f846487bf014c57582df80a6017400180370066150c2ba833305be132416483df0c92023c8f786c9063e30ec26e8663169e1a840da937487bf0ccc1ef42bb89920aea1efc0330992000c2ba814d23de124436594a706d10b7e0018037006615d4327814f23de0d0419f86c9036a4f945a3405380ba000c1a180330a86001c029804b00e601c416f8569090e193c2dd867b0b8e080c11083de890f121c0194569800e000c02980710b7a01ca1efc595000600dc33d88ad11b625b44c48975115652c4140844b0ad10b7e003800300a601c4039805d0b7a00cc2a183df05be041c243c4c915650f7e01985430aea2bf436583f305922adc26681078c8e097a029c053020e097a15dcca111c2121a029c05d068600cc1ef8053057619ec14e85c7800600dc09085910ade15660dc82a48243023c26681208577000c02e80330a861324164810714521242090c5c70d45041e01985430242072434b405380060174019854300a61324164845b197d014e14e8107024207241a1805d05760a04001867b108e0f7c01b857500a60ce4188831f036a1b242db805111e61e52029c0530066150c00381730ab20b2422a80a30c06077a2acc03302420724083834300ba0aec33d8003006e133425285590332165c58045598cf60a0493881030eaa484c0e485590006211c1b580370e6e06e42bd882110ca36bc7998f4f1e9a3d4412687808e6f000c01b85970c0f2f6c4b443df8006014c02e80370066150c003833b02e60f7c114821f0146115484e82c90992133404cc59701310f7e0298341268600cc2a183470242072402e80330aea1a5c2e183df000600cc2ba836b0cf615bc26693e505921b341f289868adf000c01b87b70b2e0ae64568b828243014c02e8003006e00cc2a182b9024215bc19d8221044a05cc2ca869d213a17dc26484cd053a09645c145f7859211445a2841715a21cda15cc05d068600cc2a18999000600dc34b85f712c20ae430345f78d2e097c2fb4697806615d436e829d245e170426494a08bef267c2fb8003006e29244ca8607115a36bc6d88dad17021a246df456f820e014c02e8003006e00cc2a18575024207646218337067e1b840da86c90d9615bc9f28b03081a34f22b7c03317020a74266866309ba2adc9ba86a0820f014c02e8003006e31841a180330a861a9447488f11142234c08388df0242239c13e82d70ade0764621833f0dc223b40da890505f2236c38a885104264d2a2b7c2030442086411288db0d2e4cac480412185d235cc0ec410791e2228422688d3000600dc630804d020e0ae446d840d04fe048215cc2991ae606d2083c8a111a6013410781c911e21134001803718c2239c15c840d11b6041c0da8339067e023c0b99343120601f44768717015e1cb46bf41078682086c9a1881b11da08bc735405380ba000c01b834300a6023c16f810711d2228446988e704fa0b5c2b7804d0572103446d858b036a06e410d89010af6238c1808c028adf000c02e805305be00cc26680370add041e001805d00a60b7c01984cd006e0d0c083856f8ade2c6436e8737811e000c01b86a30c0e16e493485948c0f000c01b899f132a17dc573456f8066150c26682c9011e01742ba8663063e137430786a126ea181c93485c085bf00cc266808f0a86190412d8b19066e198c26e81479fc212c2083c543099a0b2421d808f000600dc630810713ce277c48b88b3102a0a040268121987a1cda083c08f0222000c01b81070242247c02688ba8243150c26682c903920144228845b05aa0a1c21d8c61103e13140a38017009a1f9c3fa9363124624b4134826d0cc60484499414785aa044445288cb1182039c38c884714ca04c446485130a4a49140a2410785aa0a1c0018037028e207c15c801b002e22ac45281b501ce080c08342b98fce36241258d86828f0b541438a07123e22ec073820f020f31644238e4904d2306a029c11100ba000c01b83430d4a041c02982df0f6e06e4114833f053215ec0ec87b9028e293c4788a07123e22ec4f3804d01ce211c4108e48828f0d0c02e86a50222041c02982df000600dc3db8299037215ec114833f03b21ee40a38903119a24bc3d789fd041e15ba0a3c34300ba000c01b86a50222041c02982df0f6e09ec14c81b90af608a419f81d90f72207c630871709861fec42d88a10572239c107834911da04c447f9433120e) (ReplayFast.packedGroup 6 0xf4024802716320c7c6a280330a860ccc07885750d96044400186a50966132426684cb094e0dac083870f0cf617ac1dd8cab0456004c025895d04f6120c0bd92d70eaa221c90987f7016e01a423982f50286247c4138920816f041c241867b0c8e156405b87a50282249205bcca5102250c40e68917126224bc31986d4804f15d400381830092014c0198543000602dc30782a508ba019c164877d004e132c1b542a5807a02dc029831f1a8a00cc07886c1009204441a1854300061a941528463077632ac11585b905921df40098aad00620d9c02583df096613342538199053209ec3a4864d101a126c471890311da237c47388f9040a1c5c6288348893719342ba8007030605ec96b8755256a1fdc43c849b05ea32942b4824d13ce209c4f54569a95a11f423f90f28937126c1368c8b1ee9126e8bd8f2521da316c2d28a850e450a9602480b70c1e1e840a980330a8602dc18f8053007a35142ba85eb2756129c16480490c1e03140618065290d02de2ba8049007a014c1a180330a86000c36683111a8a02dc164846108ba118c1b482a5018a030c4ae808f017d0a96029846308ba15d43ae85c2816f014c01e85750d9a0c446a2803301e2150c0018567016e049e06680cb044e2ab205bc0490f3e000c01e80330aea1b3418880f10992150c2b384a5094e13342598007030604441a186a50bde02ac5c780790e922ab42dc856d16a619ec7b98fa504da3d52055c5750bde00cc264849307aa16dc14e8b5304be19ec74d8f8f1ec63e242d291c2809300f401985430aea05cc61d83110d9900f602980330a8615d404a8093015600f402480b70b6e17ac2e340b7806602ac09384cf09962b5c0248003099a001c15285910b2e16e43db8079067e02da17aca5714d229ec5bd8a80854b014c04a8575000e00f402486bf03061b0401980ab099e132c0938ad70a86000c2b38ac3099a132425986a503720a944c5897512fa236c4bf897112f2261438b817b06b20f0c58290f10562430a152c0330156133c265812715ae014c04a803d00921b0435f837b099a132412c8cfb04bd02de0b0814e809300cc05584c9099a191c26784cb024e2b5c029809506f6097c05b87b70b2e012205bc03301561324266864704be02dc26784cb024e2b5c2a1803d063e000c2b38ac30966014c04983430d4a0cfc13d82a5037215ec0b0814f058219ec36b8b090d32329440894ad049a29b205bc033015613242668053024e02dc26784cb15ae150c01e831f0686041c24d82c7054a0bd40dc449b806602ac267812700a615d4003809509962b5c2b38893079e150c17186cb02c21412093c0330a8602ac01e84cf0ace014c00181271a2a22a41118aad067e06dc17ad4a50b8d049e01980ab0992133409386470a8600f426580030ace2b0c0298095000e15d42b4825f09360bd43628183004e17122b4c0330156132426681270c8e150c26580030ace2b0c26784b306861a9437081070dbe15a446f8999136e26a44da8911132a0a04318908704da2c722b4c0330156132426585430006159c561803d063e13340938647099e1b8408386df0cf619d425980530126025400385750b8217141158bb1004e0b1c0098aad0366060c60786c50dea15a233acf3510224c8c4f84569820e19ec323881b02021d543d58a850ad2394c72b86751cb115a62b481cf13e2217c54145598ab22652370c33302a11b7e32381070f1d049e0198543015600f418f8053012a132c1bd80030ace2b0c26784cd0992001c2ba86bf0306049c39b86e10eba1b7c163822701760abc2cb8a771bee38343f3926d11791b7e17982ed0dbe1e3e33d834a8ebb0bc445446e1804e41d483d90771cd240141ed81cf13461b844544737824e00cc05584cd09920cd439b474991d205ec5be4737824e014c04a8575000e00f435f81830d8200cc2a180ab063e132c00185671586133c26684c901260d0c326849b261619ec30784a70e1e17ac5d885b90f7620342bd873704da286447489df141e18cc432412780a600cc05584cb0a86000c2b38ac3012a15d4003803d0d7e060c01386c1099e133426484b301260d0c1a3833f04f603444548013155a0a64326849b101a19ec3078b3d06961e3c98584a71022206c08087552426049c13687379e623e442778f98824f24643ae8a04807b014c04a80330156132c1bd85430006159c56184cf099a13240498343092615d42f7866d007a2ab405a81270b222d4c3dd833f0532054c33d8f9d1f4a3dcc7aa8f431f123e04322c26d277d049e029803d017602d400180330a8602ac26780950aea024c2f784cb0ace2b0c26684c90c2a15ec14e825f093619ec09385b70b761a3473380dd069515a665281cf1021156646f89b706c626a21a5c847295a26a2093c03d000600cc2a180ab099e2ab402980950aea024c2f78567017618540d981270d9217141888ace824f15d40298095006602ac01e80bb012617bc2b384cf0006150c556861503661b842b4403d80a602542ba80930bde00cc05584cb0a86000c2b38ac3099a0d0c00380bf04562ec430a85970f6e00f443485b90b6e01e205fc66d0aea17bc1bd859116a606e43d8896d1316339c4c78655232102ae0298093012a0d0c01985430006001c2ba82c908c2117423180bf017202f40558b5106d20f3c2ac8b530696)) (q (ReplayFast.packedGroup 6 0xf42de82a50b7600cc26484cd020e05460018033099e00dc2668150817f088c45482d1128e0ba405f42b9807a16f4152803300060ae4199940723ee0b42199c2b9007a16f415282f5004a00cc00180070aea105c2288333079a1b1c36583130e1e2d8c04f83de857300f42de8575188a48ac15c86ca882f001c01280a103fa00f42de82a50b7600cc2ba859507de023c26686a30d420a74331864305721b1a152c03309960a921f7c36700a50f7e2288437074f128c1644367800600e42c98007013e08541a489651312174c4be433395860fda15cc033007a16f417a82b90666251c19d870f0cd2137401282ef1152001c10c809f2486044411082030b761a944d885011556300402980030072164c003809f06f620b441787310ba625941a4c74b01510cce01e85bd0aea1b1c4d886c885eb00cc2ba8537252d0ae605f82b9007a16f4152800305a20bd401c82c907de0f941998c4306870d1c0874333804a001c2ba86cb026a261a17ac03d0b7a16ec0198575053e311411089f90d9207640db833709ba1642168c03d0b7a15d4111845d18860b4215cc03d0b7a02fc15280030aea0ae401b803b08ba3114168c9f905910ae601e85bd054a16ec0128033280e054404792690b2a1a8433380f682a32e040a842a5806615d422c8aab252e0b220a8c59103722e0c36d811d915a035493640bf807a16ec01985670992133426784cb053a164433d80bf1a2a06e415c40bf80061eec01b833f115100f60128033000e15d401e85b9044a2c946218947066e27e436586c9023a02fc2318cab0592029426785dd17ae03da08ec5df16c502fe2ba86c90d9627e40128033000e027c05f83cf168a1774164843709461c3a05fc025000e04d4282403d804a00cc00385750b7e50b43ae809f007a14fc2a085eb16a64a3c027c731129a230403f89c8807b15d42df82f10eba00cc01e82c9099a133c2658153082d00f656885750b7e0bc40ec944d04420d1c101833b004a50b4003875d013e0724019843b0ace00f49e68151017e047402781ad054a0b4445388b1119622cc0bb82fd111a1c6417a42d1804a1cc4019817d05a20bf403f89131376275c4e482d7050a24dc601858113850b4601280330d4a255c4a0894d0e3224dc2fb834901e6250a152c2d102fa0a944ab893d12821c6444682fb05eb0a14166920f0bf50b46453811311490a960898b32835b251445b807f1381013e2ba85bf05e2054419d93cd0eba50b40d682a51c6a3ae475b82b1123622dc0278a22854b51341108347054a0a8c0cf86130b2a2c7c76993e5126e2d4a152cd991b2e369c1588b5a835b3a846c8819f1d3d047649a88ab12ca25e44c4896912e2243403f82cd022614740278ad2817f159c0128007013e00cc001857500720e7c49b83b1079e17ac35180bf126a22ac4be8971121a02040898ea6817f15d42f58007079e009404f8033017e1afc387866909c620bc666811d035a0856398888d139106b62ba85eb000e0f3c0d68a1114aa39020d6c5d31d4e0454489411d8aea17ac003809f024e1cc408e8ea6817f15d42f58025000e027c5a981270e623a6c0698ea6807b159c56885750b7e0bc40ec944d04420d1c012942d000e1d7404f81c90066000c35285b1004e17e405b893716a602fc01e8aad07622e8c09381418e623c6c2af8ed2824f27bc50892a720bd00f649b8381000e027c45783a70c2600f45e180c50e6227bc63990a8818b26846d240bf96a624d4455898f131208545a040b7800e027c00180390b2a1a8c02986790e9602a444689bb138622c400c8ae281530a8c6d140538b2a000c01c80530e9638b482f40538b2a001c04f89351156259467389a4807b3774827903b1cca3b1405487d4804f009400386c10d7e04ea012c033000615d42a18053007a0094655804908ba009c055c75d0b7d009e2ba8053000600cc2a1803d004a012422e8cab0b85009601e802700a600cc2a18003000e02ac164845d004a01e409281ac804b15d4003812700a600cc2a180ab059211741e7800308c20da40618463007a0d0c05b802518761ecc05f40b780a6049c019854301560b24230837b018a009c1a184b102c602dc35f82f10cda023c16340b7806602ac2a1805325260b22055c04b024e009c01e80330a86000c00385670966132426784cb06d60dec0a08111024a058c25380ab00f22e3c0098aad0ada19ec05b860f028711cc33d848302021d5490987f70286247c4908827124902de0cc8053007a35140938575163217bc4dc85b903662d4c7aa8fa51f3a3e047c48f731f2a0e1c7f240ab8096014c03480270282049401984cf0992000c265836b053a097c33d8111099a12cc01e80530d4a02ac1dd85b70026120c0808755110e484c05b40ab80a600f40a081631a8a00cc25384cb024e4c4c013812506f6133c2a185750bd617049d580aa828300cc26584cf099a159c093803d004e28840298543000e15d40b98c3b06720cec3648505019e0f3c3dd85b70b21049e01e80271442014c01985430006001c2ba845705920124093802502e630ec25283370d92053c4b5843705a201e2093c0330a86014c01e84570592009c28084a5247d009e00180330a86014c01e802708ae012416484a51aae10c2024c2c9099e049a013c0530066150c2ba802700924a14164404980a6) (q (ReplayFast.packedGroup 6 0x27642c18964817f132c00184cf006e15842b38ac3099a12cc093806f017e165c36d83f91bf20dec6fd4127800600dc09381b924d249442bd8591067216e42dd81df13b6271c4dd89d90a362f2a093c003006e165c36d8dfd1b9e37e40d08dfb19ce089462440bf8996000c2678037099a01bc2cb86db1bfa02dc8078dce816f25f44b285e119cd01bea5281b8804f00f40e480250066124c0038575017e1b3c2dc802700de0f3409381db1b020c745cb830f0dba0fe449b853f0d9a3f842ca859109be1c740cc8673037e090c56282d1031242d405b90d285a3456405b90fc848741d40c4909b016e41ea0dfc1bf158a41d40c49008837f410480a81898b4a06fa093c0330aea17ac2f48555126e239498c845115a101be0128007024e062403781db111a027c0a3ceb703d23ad2037c189006602fc2dc802700de24dc2c885950dba2f0c04793e524d2004c29f82c908a210ec320819907f215ec01e804b092615d41c7947303fa0cf4366807d0852137c02e88f504862b1483a9009028e4012121d041204a051c80a4189824e00cc05f85b9004e01bc49b85910b2a1b745e1808f27ca00f455782f7000649a400980070a7e0b2422880730876190433981990af61b3c02581c9004a062405b82d1071e51cc0fe807d00ba23d4121822f048a29946018a34871f275c45889c709f22eb496f883485a3001c0ed888d013e07ae77381e91da906262ba81890d9a0afc8f74189806614fc16483f9004a124c26f86c30642076c0fe833d0852062456290fd216a16740df4189a0ea41ec2cf818b0e3e0f2a093c033017e16e4013806f126e16442ca86dd1786023c9f2803d0a7e0b2455786410ce606641fc857b0096072401284930aea049c03e806d0852104c02e88f503b651cc36684df031242a40f58ac5220507ae126822f21ce47ec8bb4189a09e406c8168147845e47ea093c6cf004a07f419082bf0282049c98e41419fb2036c88c4127816e03748c340b78c3a093431c818880df009400380a103fa013c05f85b900de2d4c77b8ec5004e15ec01e804b0dba3c7c126825f00b901be05f85b900661504164806f0b7a1192037c0070aea00cc05f86bf1576150416486c1004a02840fe804f004e16e401e804b0762116405b8339189a01ba05bc03324d2164c56893e480df0e741d883810af6023c3099251105e07ac20b4027804a009c11081b705262fd2013c0bf05e216e401e81c900660b440a3806f06721b743519229004e24dc29f80b7062a07f418e8bff085212c205bc003007222bc19c86a30e960094003809f016e0d2424186c1063222340d6907f137e08bc4dd4027804a00cc0018007014208540fe8039004e2d4c0a0812680df051c16880bf05e216e401e81c9004a00cc00180070aea2d8c1c782150072009c1ef806f155604dc9a043df828e2d8c05f85b903920b441c7803d05e2009410a8003007200d40138b53000e012c0198575079e0f7c16485210a6e1b349e6811101e612ac10a80130936128c3a3876b097e27244a6807f212d12fe003809f0e6207fc2af8f1a8937001c04f88b109362302251c8350886113c53743df8aea001c1e78003007a2d8c05f85b905e200e401a802716a60e040098025013e012c01986a508760e7c07984e307be1d1c41a88b125b6126e45a81910e6207fa20bc8b325b6299461c43dfa4721dac5a08a1d14ea1cc4a1740278066000c0038541004e0b2422c83de871f0094003809f0066000c49b853f00720b244578451082e0e3c151888d116200644e1438f80060da4003809f09061d2c047913b0936255c4658a61149a2a7c53f8535144a1c4c25e836f071d126e2c084bf14a5120e93680a91bfa37b42cf85db047616d220bc0330a7e0b2421d88af126e0094003809f0aea1afc38784dd157619441a48201111a0dbc4eb88b11386276400c828d09861f920a3c0bf05e216e401e80250006001c2ba8147079a36042f585e9004e239422883df829e01ca1e6c0a1085a2c3a0a3c0bf0b7200cc2ba83390dfa17a42f386dd062a24dc29f86a30cda051a199cb410dda256432a894285a302fc2dc803d009600944f988ab1312085c19982190dba16f416889790b924fd46be887300fa360492c8d77061e48a44e243339312113c10b8025126a1a944b2807f015e1d1c91c876b06661b0435f8971130a14a408f9096866719e45a0898e85d33b4478d81e91dc50b4605f85b9131222ac0128935007a012c019800703aa1b74168896516c607f419c807d01421a8c0f5893719cd0b464c488ab000601fc0f58d7d0ba625f449b80390242339a05fc03d0096009400180070d4a0bd416480bf08b64abc22a845f00e6028417786030c1a07f416882e90672218c15c8c47042a27cc4c68979131625d44be83330e2a130c9844215800e02840fe88af042a0a8c0548d9303423652199c935115625944c6897912e2082403f82d31ad10ba605f803d05ea0b2422d845508be0dec0198aaf05d21be45e942e9800e15d41e780330d8e1a4465042d185ea0b2401e800708b6000c957860d0c0615d422a83cf0066023c51986a30cc61bfc65086c6817f0bd405f803c857315d4363854f0d91049e2c98053126e049a05fc575156616fa01ec025000e15d401e85bb0b7a0bd415c80bf05a20b245a280a10bd628b46c042d1817e) (ReplayFast.packedGroup 6 0x48f4117902a807b00940138575007a170c00380a5000647bc03c8cab009e014471d80d91c6500f601e803300a6150417a85b716a5014e01e802500660f7c22e845908b62d4c18984dd058234441b38341067e06da01ec007004a02940198575007a014c0c1838f1302117402781be80a700f4029837b000e0094052803303ae0894054804f08ba08c417a83df85920e3e26780f68463001c052837b03ae089417382c106724a6411882a5937627bc0428940844b0364757403d800e00940528027000615d42e191ef00f232ac01e41798aea009c2e24053804e00940bc834105ce0b94152805282f3009401382c10676001c052814f00a611640df8179009d06fe9a38eae80a7001c052800300f22d9401ec04f00a2390a013c0250066001c2ba803d004e088c0328053126e132c23082c90a6e150417a86cd026e0bc41609221061e02940bcc0cf029300bc07b40a99286283404289be80a70094054800300a600ec0a482250f7502a601e802700ca01a402980c3029205e405a80250066001c2ba84cf18820b2429f85370a820bd405481370b7217ac5a982431ff505e6019808f099a52545e04149807a009c02980b50186000c034836900ca00cc2ba81490b2a164401684cd059214fc2a082f50152179c5a986410dba124433d8f7301ba3e520a4c57b007a009c02980b5018601a401985b905ea0b242668597036605e40df8149094a29620a4c033007a009c02980c305ea0b2426784c9099a0194083868d0966004c034804b004a0524a1480f683af30e40ab89c88293041c33d864d08e62c240a441bf807a009c0298033018616e417a94a5059105260018369037e052479c8f69049a3e0a0dfc8f1123e353c5224149965e05243af87630ed6491c0df894f139a29a451580850a66044ca0641bf86b20f7a0bcc1fd0bc202a2029c05302f206e493483630672023c9e481de82f300f40138053243a02a405c803302f216542cb85b9099a0bd41644179807a009c029921d015202e41bd800300d20da40328223004a00cc2bb80070aea05e4a008b63066e0ce4187831d145a1b743668135024248a429b8ab704860b2458184cf0cf62cac65a8a3c82f300f40138053243a02a405c800300d20da403280330aea06fc486897512f205e45e285410592132426684cf12fe090c46d80e906b23dfa0bcc03d004e019402981bf121a05e490e80a9017201a411180330aee15d42dc85df03ae1b1c55b8a3c837f009c90e80a903ee00f405c8065006615d40df85b90bbe0bd455786c70592023c55b84cf020e19ec45641bf807a009c05c806500d200cc2ba8bc50a820b2426484cf115a1cbc33d40a9837e07f2029c003007a009c0348369044607240128033092615d405483bb019e014c1b1859508ae0dec2f5838b1386275c4b28be50b02297c45783d309050e2e44688af12fa021449a40a9807a009c03280690096009401980070d4a01b4052853f0592132426684cf01520f9c2cb838b115a19ec083825f0b722b421c5c00306d224344bf88db12ea25e407483591efe36cc1c7838b08563dea1f3c003099e132426684b306d206e4934925100de0d8c2bd867b0b7211cc346838f07ce293c5e58a50871f0e3c7a643e788e62cbc16b81490d321d8c1ac924707bf504c531438f9f0207a47ae40a9800601a41b481c92336271c4e189cd13b2238c1ac80e91e723d346d98f69003625945b9926910420a4c4df4053800601a41b48065044607242ba83bb019e115c1f3837b0bd6014c16889c3139207fc1b189650b2a02a40d28a2486c706e4934808f0b210b461bd80e1016e02fc1c48ecb051b07a476e40bf9d9a07a476f40b7949a174c52140539b4a3b147698f011e0e067c0c59281256d009e01280330006009c2b384cd099e132c01b80b7017e014c2cb9269044b0a4c07b40e19b2e07a46ca4053800e076c04f81b9132e014c121888d05d102fe0128007016e076c04f8033004e132c00184cf006e15842b38ac3099a13242ba806f0b2e1b6c070812d048616e405f86470b762a9c1bd83cf009e1bd46cb8d9d1b36364c6cf8da71b520e1c0d085a50c2d04b66fe81e71b4503860198027099e132c001803700de1b6c2668597004a001c05b81db013e37b46ca804f048602fe001803d000e15d42dc85dd0b761b1c3648beb00e502de01980270996000c2678037099a13242b38025000e02fc070806f044a165c36d80b71bd90386001803701c2165c36d828d1bd903860018037025902fe01980270996000c26780370ace133426484b3007a012c05f80e1025b06e493492510b220ce42dc81df13b622c44e189cd11c626ec00b836281c3165c070821916c607f430a8315063a01f4336812c851b165c09382190c2a090e3a58ce6817f00cc01384cb0006133c01b84cd004a001c0378225017e02de05b81270e96178405081be817f08940198027099e132c001803700de1b6c2668597017e15842b38ac3099212cc01e804b0392009424980071c2e0384121807d0142109421585e11c3e386c3bd8ac507aa0f5c05685b2848708640198027099e00946bb80f681c31b6c45889c3139a276447189650426113414680e1257d089601980270996133400184cf006e01bc2cb8025000e0fe405081bf12ca1cc409380a8837f15d46c08a2d0dfa16e42f341279386)))) (q (q (ReplayFast.packedGroup 6 0x4043a9876b05b624f40f890a085b714d40af40af8aea170c001800700f2013422a845f009e02ba0bcc03d057a00cc5e18025000e15d419b8279095a03cc25382c902f20b9c17986cd026a1414245867b05b60f3c49b845708aa15ba0bcc03d066e09e401984ad094e0b2407982bd17860ae4245867b02f20b6e22e845908b615ba15ec0330aea5134148928d156a097433482ed0d910a3601280f684fb09445b041ff812e07f2057c25f00a2000c1b48e4b1c9a395c72a8e471c9e167c479861d107e265445989e7122e27ac42282db03960d646b4863c807b00cc01e80af0a7e009c01283df0aea07fa112c88d1c6e07a471c4211843606d419c81fa83ff11542e141b3a036079c806411388aa121a057c025006600f429f845107bd00f601380250066001c2ba803d03fa208c050830f055201341ef4053915a33cc1218bf312d101362319484807b009c0128007014a00f40888053022607fc4c9893d139226fc4588177060614cc221820f02ba1dc43b5872d015e013448980f7036626ec16a827d0f7e3254640824d18f107fe0898053007a04440038025014a009c3528157028e06fc0ff82bd01ee4f4c4f7894113be26544598177060614cc1028443212e1dc43b5872d015e073c0e8907518fa099c3df41ff800e02940a381bf022204d40a481b301ed07c60e089388293278c4f78941029226520d9c2eb27a5044e029803d262604440038025014a009c01986a5022604ec15484df06ce0dec0eb81f10366051a0f8c9bf090627020d9c36706f647b409081bf0c3a06cc0f881ff23963b3a0f8d1ed03221c420f5c28d1e0106ce4a18999141a28140a4c533059e07046714113804a00f40298111057a044c13d808f03660f9c0a441b3854e001c01280a5007a4c4c02991ed03663adc7638eb9028e18748d541b38226023c029803d000e00940528027037e264c49e89c9137e06cc4ec923d05aa14cc38b829f1a56238a0dfc157049a04820a4c007004a029401389bb13de25044ef899513fa051c0bb83030a66081438b90970ee21dac3d387bf05ba07344ff81f10d821754500411380a600f40888007004a0294013929912ba089c11580a9022604840a3824d13f627bc4ef8a0312d1051e0a38ec4824307ac78f4113932624f44e489bf137625944eb8177060614cc13e82d520021dac0ae40a99d72055c91e89ba80a700f49898007004a02940138033009e02a4029815703ae24f44e4837b06060d9c2a082a916ee06cc0a4812125322574152822b04fa197c0894121800e009405281570066013c1b3854113ba0aa449e830313920d1c13d808f16ca044c4ec804b080a19548894053804a02a4029822f0241014e01280a9009e00f400380a5004e014c49e89c913820c0c0df81b30292044c13d827d25320a920d9c0271326080c106821112ba25944eb83bb036650020dfc0251392270402793130066101c20281bf05ea0d9c1bd915921a2187465b41bf804a013c00380a50d822d4c1dd822b2802324c12f84fb054905264c982d50243097c1524113804a24f4299817700661a9458889dd0a82285436086c50cc60d9c4ed89d313b2270c38a8511087e130c3e44053804a02a4027803d2626009c01986a5111a0c040298113129a24e41028121126a064413f90751a0e426480683ff080607348498b1106f6257c2a083668243009c0128939009e00cc352822712ba09ec047829f0532256446b82a50e2e05ec26382d50f7e4b0491c92470666257c50a86c10ca22eec4ad4113911a0094054804f007a001c0528027010a269c089812112ba023c0a48473019e06e42308590829325f42c981911422428a090c88d009e089ca26897d054a06440c3900c8227009423183bb045618544ae808f036605242cb40538242251201ec007004a0294019803d0552014c089804f0152118c1dd822b19560d9c164861523ca0dec26484cd03ae165c0d98335054a08bc4a289c1024302145134113807a0aa40038025014a009c0898eb902ae3a9476d8993127a270408f81cf13a638ec8f28504822700f40038025014a009c11281bf0242264c49e89c9137e14cc11789bb06423a8c08987e112250c861818177059e0ac47508e9f18ee057413381cb25f9048609082b103d23a820dfc9c1237207a4090c0d91d45014e01e8007004a02940138053024206fc251849b044a0c8424889a7139228340e0822f20ea27bc0c8829912f9128e0038025014a009c2ba8ef702ae3a94190893d023e274c35f85c0893700f40298121000e00940528027044a0c8424889a71392253450681c1045e3a8c4f7811304ba0bac491449194f212444ab8a9b1366285c4eb81770a660c0c14182cf040a349a248c5d3137e120e117825f13750c8651a89c10ba6289a0dfcb530cda3abc77b8ee51da635947904121800e00940528033011e4f945a981be80a700f415480250066013c1b3812100a6023c26693e50d460c842ca8227058d014e0128033004e00f4154804f06ce0484029859108e606e2029c5910152090c02982a507cf4f4c07b4121804e15d409082ed0b81048619f8341006600f41548025009e0d9c0548027054a0f9c26681210d461654239c02d01ed0f9e19f83410b2206dc121805286cf132c23082c8855300cc2ba853727bd014e0298231911a0aa487140539382) (q (ReplayFast.packedGroup 6 0x1ee03d8d12872b117c2c480048433086410e92bc8723003c67b839b072251ac1bd43919e1a0e52035c4c100d50cd623c83c4866305ec19842d3896a212a139c28104e5021e169808684ab123c12a40a988a602a20ebc20103ad0cce315856886530c2c4c843218b3a471218dc28528ed0bd62608baa85b7101463a42c18b461dda15ec5a126f9044e23a81128577110c59c42b986aa4eea135c30b05b50896371946e843f167c9d041ff88560dea0f8c61f0cc100c62308031276506fe26682c88367092c762417186360c5407b4151800600dc3dd81ff0bc21642090c281051e2862080ca5f07a62f92057d25904b5014e98083af0c7e165a01ec30f234900ce12d864c804f37ec6fc4025911a06ca011c0230066009429b94a2804b008c01386968047009c0198575007a014c1358023004a150405782c90452202a012c02304d6014c01e8025006615d40df85ef0a7e07c2011c26b00a600f4012821b004602bc0df812103e102be1358053007a009401985410dfa1bd40a8402380a6086c135803d004a00cc057814f0202008c2a086fd02a3087c16440238066014c10d80af029e040415c811104d600f42e480250aea1a940df81f117d625740a885210a7e0bd4112807d0b6e008a080c26b00a600f437a81bf12ba023c14991f4815f09ac029803d004e0cfc08080af0dea05c2146c99511be03ac4d4426b8066133c01280f704d6014c01e8033275a0cec14640af866e02ba089c1131a4618bc4fe41718006001c2ba82c902e2182c1a0821b044e17ac228807502a50ae604792f083e3001c2ba82c9055205440f842a9883213dc1e64151861e3fa2090c0330aea14fc080815102410a3614994a5036d09ae01984cd19b200f20dfc2a9037e0b2212ac25f0cea3d6a10fd3ad17ea05c646e81b680a7097c02940778e2a1c5c55040238046252c5338a411681014e01e85c9004e009401985750d4a014c49b84cb00ee158c29085370a820bd41548101044a17bc187821f266216dc16382c103f2095413d811100fa008c0b889ea8047008c135815d0ee21dcc402889d0de229d45c48a96804725344a9850f17120f0c011880084d705dc194830b060629d45518a97143a10f45bf8295098e241a0b8c94b1346299c4bc817705aa0c2c54c40778066014c26580270aea0b2422c8076822718d46914053807a044c302817100a600f401280330aea0f7c112c53f0a82179a0b8c113068e0cec029803d004a159c0bc93fa822700f40198113099e05c419b833f02020b240878179800600e419180bd0bf905c60198113099e00f42ba8179058e1bf411282c90a7e05c2112c03d0dfa06fa0f8c5e908aa17ba0bcc053022600f401984cf1fc200943528339011e04248fa8179096106fe01e80270aea180c32d85e682f3165c7f085c90aea14fc2a085ef091609640fc896d126a262c4c7807d060a19544c84121804a00cc0038537024105c61548151861e17ba089c0530519040617a82e7055102be17982b88153115c228811280a700cc02984c90915014e001803301e600ec01e80531786165c132849306d602a44b4898b11b625fc57380eb0c6633cc7ab8f8b0b323e0a054c03304b2014e2528fe0807b00cc0018575007a2f0c15e8c5300a60ce41a38293052a02bc05482f505721b1c55682c9156e12cc265867b0b2e22b430a87ac815302bc0298347067207ec01e829505260cfc0198c53057a2f0c0138025000e15d405481010b8618542cb893706ce02941e7948715b6324c92e8b2102a20a945ef89cd129e0214534415183ae4a3c135814993de17544dd410183f6009c01280330006001c2ba8101014a521c0668d19155a019c555812187220aa2080c003126e14fc01d8d1901a20fb484e842e8153014c0578347067207ec01e8295052600cc62982bd1786009c0128003006a04042db8593015224dc29f8151059102a6003809f009e2d4c10a80a91d8a3c7c1268968820300940298347067207ec003809f007a0a4c14a8003006a02bc19f803318a60af45e180270aea1a942e180750c2a165c49b84cb009e0b24054853705520b04088817102024cfc0a38121037e03140cf861d044a2fa483a41019b2636146d28d971b2a369c0e7861d0b6902be0298347067207ec01e829505260af40198bc3004e00942ba81a30c2601b4057804d0202170c22f84550db6013c10a8d9312d206fc4b241018b6e116422883ee81930fcc03a40af804a014c1a3833903f601b4019803d17860a4c30982950346159c62982bd004e000c00382b923920324245867b15f622b43034053806600f46298bc3004e0094029833b04f212b407984a705920cec00185750c2201342e184591a2200dc22881b910460fba03bc45f0b85014e0bc8575007a0b1c18686c90d9a0aa418a82f7057a00cc5e18027004a000c35280f300a6053c0a981110a0202bc2e1807708c60d9ca00877d0b2e06d405a84351926075c0808bdf09f62734534894f15ba05240428e9a8293093c5e3410193760a940a440af800e2aac2db806707e6164404f81b7086a0fba029c0f31786000c0038135020219ec0578aab0b6e0dac2c881b70f76014a080d24d05762ada057c5750b86000c003807901e62f0c33d836d015e0b2430a84cb0b2e06d40098037009201f42598003000e0d2c33a8af11036) (ReplayFast.packedGroup 6 0x3ac4f141878b22000c01b81b904861b6c70541418046034c950802301a61a5c0118261030e13ac51d80d3035e0bfc21a80070aea0f3c513839b08b20fa44bd8589146a179c2e781408737061c0118261144e28bc06981af05fe287c1b88fd301b643fa0d7c02301a610740118261030e28bc06984350d0e19ac59f8fdb217e1f443cc879d1ad61f4c34b9085206228bc0038575079e0dfc51383d5220e0dc40c98105143e0d6c0cf912521f238441b09300830f034c27584ff0d7a0e6c29e8187035e197e3358e26835f001c21a8575079e0e6c2b0856306fe1a1c0d786b50b6e0dfc01182610cbe1afa35ac58917ed197e01184a9056e1aac3608a8c856f2a3c1b88a52835f034c2ba839b0a7a179c411831501f9061e01184ff0d7a0dfc2548007086a15d41e784eb035e1a1c2f789c913ba04fc15b86b50d661aac4ed85bd072a19044c9865f1376061c3c290808d7b034c357c0230d2f14e428342b789fe274427586870cd62d0c7ed82b7217d13fe0698023254113ae06984e78046107629d85068837271c4e6835913850e6e011850701a504fe4e489d106e2270a069c4350d0e008c13080070aea060c1e880d3027e1b2c20e8a31150e06bc1cd82b7217241bc3128499217e139c9c0841b13a5139e54b866b0ce21ad43558265152a16f432089af13ee061c64e441b8046107421a80d30aea001c0c18abf0a8a13fc20d80f9084a177426d810b09b2172c2c886bc8737008c130841d146206bc21a8575000e0f440c186871f823ed41cd89af0b7a2a543558a97157e15149c0841b13a610940f38ea4883b008c1308687086a034c2ba800707a20f540c1841d09ce168c51784eb03b64e0451d86b10d5228e42de899b0d2e3f5c7d58467039e34c472e83f51fa11a5e2d18ad889d7139c21a841d0aea001c0c18687004609844e084eb09e241f40f481e72232109477944ff863e30ec2128bfc89d7139c0118261138210d420e8fb503ce07a4752855f1fb1139e21a841d0aea001c1e881830d0e008c0d786b70d5e0adc7da839b09ce2afc2a293810836109475281e713b616f44c944e789fe2a921cdc023039e355c1cd441d8d0e3f0427890b88837034c21a8575000e060c011870717fa21b418c831f02ff136c07b413f8aea001c0c1802302fe107420d837d02ae07f41df89d3138221b435b870713b9034e21a80070aea33f4343802304c2034c365817f15620e9c36340d38aea001c21a8abb099e13340c189370a7e33f40018ac309260fe4343802304c2034c7eb8fc1284a168c8d740d381a628c415b869681a7000c00384f109ce13ac87990b9056e287c51b80610706034c09f46cb8d0e008c1308fd3095243fc2788a308d8f4ec40ab81fd0d8b27744e986b713811b0e01185390a111b060118261147229441b884a88d7f289c53a86ab14e51af60dc907f13091a46001836b06da132c49f41af804606bc80944358d7a10d434880d301ae3f5a21ac687004609847ea90b7056e10d451846bd8046142a34cc25f00460984254826313c51a5e0698f5a8d231a1c01182611e5232247ad468d8aea17bc0eb468780463f740698f788ceb073c39146698cd6470433846619bd6388c0d08dd88cb7117c164464386261c3231dc01100f1121e20984868c7318e40f781ed20e518e676781e91dc1010e0088043037518de2b0848a8c5f203c07e461f81264d5a254c4a9216a4dbc7e244a98c3e12a415b91088c3f3f4c1598fee89530ad415890d4874f12a41d3461786da2aac1b545ab8b560f944c08aba8c1f011ca494399977233d407b421da4ea011442780a1043a0e62305c4a505910ea61d483688ba716940f386bd25ee173460382cf0f160bf43f891e9078e14a4287815b0eb61db406e947a8743342c1d0837c8353249c57485d303524222201c6290805182606c860781a63dba2fec70b03f217ba2fcd0cf0bf20adc1598fd08bf348c47e145f780464e122f6c2511145176e06b80dd01b63ca22e9c19f15d116160d285848b9737dc6cc81e71bc5171e1bd837f095624fa1d0c3a1059116ee1aa8ab1000e19f22d9cf9b01aa447a2d8c57d09861a1a2d3cc571f2d160e14792d68adf086c0db4569844250722afc04711aa109442780a502de141a2acc499241510ce2ce84328a9f4bd47394449895614e41bf42d58342079c3c2420f832e0fe40ed884e803f0e340d48785108620ec2b8873b23ce47cc42087d3003a007c9818c2d0b0a30741078449050e0b543d183010f89146e2c392888a23101c667821e8a0b168c5b743d78b4609b4195c2b30b990b660119218851314141eb8c631056491c44382d90d0a0cac14486d90c790b6631d863705b21b62282c7150e2e18da280c3db0efe340a248c00d092113de267898089df0c3ca1344e3896e52aa26ec96712ca002a25fc4c5020501a60349326896b14cc0ad406391b62c34031929c89470114052449b8c9e171423a8bd889072e540c083f9090506062d3818089230d548e8407180e201cc0e485ec891f33d4404813a890f108c164448387aa0f1a1f5c3eb0fd111ce3a285ca886b10d488f84f3221510d627784f12229100e30d86252261100615383f389be2b820f5c3f303d63b2a1f9d07103ce07b484543e7804610021efc54719a50f4e3048592878b134455c439b96962cd473582b51cd9))) (q (ReplayFast.packedGroup 6 0x5cc2f4833906760c5c10081b5180a165436d86a10486278203dc0810aea01ec2a38c3b26ae03bc078948f035a0adc10084550bd106b603d8c3b0102151c07880ef0ce24d5c0aa86b501a606b420a823905921ccc34d423987f2008c003857508aa33f420884df04723eec7df84271f7a22342f9423981a6008c13081e71382301c4eb808b13ba13fc11c8472835b01ec61d80810a8e03c4077867126ae1ad406990751d463f3421a826d08221a5c4df407b8d6a0204069802304c201ec20f83e920ea3a8c7e78627086a115c20881ad1f9608dc2cd443580463f3c83a83f904c2001c2ba86af086a2afc16484211f9607bc36244358aea001c1e883d50006133c26a84d906fa0dac7e28fc302162fec6e2441f80f6020401181fd27020cf421082c9099e136c32f43e980f61ad404084150546008c13089c1035a079c44684571f761abc2108a3105923ee426784d507d1105635a808101a6008c1308eb31d420acc4e081e91d5e108420886af059228c426784d51d560fa65178467145501ee35a80810046098436182fd146201ec7548eb309da3c6203dc3e900f6008c13082fd1382079c20e43e98046098404086c305fa13ac51842fd8d6a0a8a0adc0810d863a8c275895313a601fc464407b8d6a02041fc80230006076c0fe946524b2056c20a923f0952109c03d82b70a7e03f41328d790aae1f7c1c080390c5d01ee213802303fa172404085e127021b0c22b8451083e22fc52e894b14ce29841f482fd00f5109e0698023271a41d220fc02307aa000c040845306d217e422b843b095207f42e485e12702076c1fc80d3083e109c11c82f901fa124c1bb8ac50fb206649ba80391b8e20ec5258949149a22ec52986bb00f714a403d44279286287450987df02ee0bf429487130d6e143c1c29262883f020422981fd03b60fe413283151af21f7c0bc93751fd510562138415056d0fa606982b309d50b06025942c82b7008c13080810d8628c400380032142076c35a83f901a6056c275856505823fd20adc02304c202049c08a3b061605dc0fe85e1146a1b0c518850f088e0fa40ad88b687d3008c9c08a3b03fa172492c946508ae30fc2ab82b7143e281429f84e3145d056e011826103fa02042f08a35270228ec18585c90d6a085c011826101021b0c518852902b61dc443993f4876b22dc01181fd138206b40f5841f07b613cc6af8ed8856f0b2421884cf09b20df215ac023000e15d42b1850719f902bea3280ae8103034c06c80810547034c0118434823f0adc2ea813e822b162c001885d076a00e2040c0070aea02040c1811f004609845138081000e15d40c181151382034c001853b0a7a17bc65990a1010a4a1a08fc0230a0d04562ba80070102060c1e7811f03fa139c2f3811508b613da08ac0070aea02040c1947d0545020601182b501021424343853b022a0a8e35f80fc822b020401185090a76047c343854b000e098400182b52142289c0698575138217bc04292668103001c011826100060ad48508a27023e28c41f484cf022a150416480811382021415187070e1a198c19c833b083e0f0c5118d1108b6117422c81b707dd107e31c8f0e8547133c16480030aea17ac891877508b6117c4b8832305460da41bd8a1f144a368a040c541000e000c8508a27004607f492c85df1cc20c742e48a350cc635144e78a370c26020445b4115804609845188a27000e000c15a90a10a6628ec35e830b03fa1afc2e48a05029e22743b98114829f008c1308a3101a648541368fb6822b5194185802304c212d408a814f12350fa6003802304c2000c15a90a101fa0fa435f86bc87d30fa40118261144e28bc518837f00b60dc450f811f056a03f414a8007000642843328a37083e07f4a328c3f1aee2b046bc85c9116e0f4c51a808192e20204151857f2841107e1f4811f004609845138a2f14620dfc02d8371143e1364275841d0aea27040f486cf0bd61c0432d43e9823e0ad407e8295000e008c13080032142389c13c83190d790ad601182610d9a28c408f84eb187628ec51380f101de0dfc5178671140a016c32e83e9056a107c8c643e99d620ffc7f942b5991213c48b7411f8046098400180070aea0fa408f86c70d9617bc15a8a272142270465986cd1462423436790eb21b213cc7e546cf804609840f38eaf1e1e322479146cd804614f428446cb8aea07f40b890f6856b1b1c1f48575056a17bc27f46c7804630ec360c0f9177203da15ac0d300461b1c83a86cb056a437477593d70d81047e1f480d3004615d40aa80f901ee1a1c5dc86bf0bde1af427f86c7023e0ad4365cfc71d462234360411fa0ea008c7e793d7023e274a363c0d300460ac41598ff51f7e3acc0f486c1880a272227fc0d3004613fc15882b31ffd1afe2ba81fd28ca496456085e68d7b008c1308a270aea27042f78cb3010a3abc7878f2319123b9235ac0d901a51a5e4468fca8d0f008ca4544ff81a6008c7e582b521d513ae01184eb16aa3f3a275d48100462d5a21ac0dd15951076011850b01a609847db907514620ac49c643e98046001c2ba81830a0e4a8c9ec439b96a6013c6d242ff915a36e46da949d1b6505067fc8a0c81d303a448d40d3804615d4069814103b60bfc0ab86bd083a17ba17fc14103b6034c0118507000e526a146c28d03b6070440d81af9456) (q (ReplayFast.packedGroup 6 0x1c08c8a3b0ce219ac081831701de01840a6861f11b2077c45b8971006a09ca0a6c02304c201a407f8119147603a45178a270a5601f400389c1014632cc1849215113620140948a1f08c2135c16441198046001c386920713a903fe07480690046046407f886d0ce24e042a28bfd063e01b40bf82c881ff046407480ff0a8e03f207fc02304c203a45178119140a0ad451d865d0a5a1c4c10880ff00d201f41df8a1f096e0c0424382c90d8608e421d845708aa114451889c1116e28d4511814d02fa085c28792ac860303a426d80fa856b1514383421180460bdc1828bfd147503fe0118261023228dc07f88ed01d228bc5028657050612e403480d301fa027404a89c1116e05f410882390412077424382a313c508e601182610d86107411c8a308547135468f4211a02241a40f4901e83bb1c5c126824524c903fe07480ff01f50466011826101d228bc03480d30006001c08c809d012a0c5c4e088b717fa03bc1048a3b00c21c4c18481dd04f24eb4047829112e200d451b8b3f13c600543e182451bc10776011826101d228bc0018007023203bc03084bb00d202744e0831717fa28ec184852d012a22dc104854700fa194443683bf143e113400b80b10e8e0cc491c88130dde127c27085071461046613283f9004609840748a2f00d201f40698003000e4284297811917fa28ec185826b0ede1dcc40b889d25de1944436921501f2136c24384290d86107451884eb00b607a43ef84b70a990466011826101d228bc0038003214214bc034807d05ee0cdc19c833b06320c540af8a3b1382027c3b58773113a046407c86af07c228c44b881dd09aa136426d810b06fa165c68f825883bb01a4011848708521074275805b047207a424c8a471fee13cc8b6411994761c4c517852f02ee008c328886d242a174451a8cf90b164e4c4b8825d0dca081c4f18b0927fd040e00380a5062a208a074c1030a6e15842ba80071576107401182610206150451d806900fa001c0018543214209ac3b9889d0ee220143b792470eda1fdc29f80e91382208c19d8563144e04642e78a350c2a15ec18a8a050e260cdc18581770a6e28c429080d304da099c37786a914721b942db862b14461a0421e83c30a1e28dc20483dd18ca16241c28a1e8233008c13080e91382040c29f854310460c5450285411476001c00190a1061614dc2b0857515761484034807d029e22743b9826a8207008c13080e9138201a49038a3b02060b240ee8a270232118c23080bd146a08442e789710b2a22ba08cc02304c2077451380e91382481c51d806900fa000c00380a1116e05b408c80f103be2ab44b8806104e728d400a85cf284215ec45741dd82060b24011826101d227049038a3b00d201f4001800708ae115422889ab116e28d4850814d25561d1c3b5826a829b15d416041038046098407489c1240e28ec0018007099e01840818a05060a05ca081c02304c203a44e0831501ea077441140e980d201f401182610006001c2ba81db029a2ee407a8a3b014a01b404f90a102b624dc29f84b3099e13242668061145628dc14781dd066e4274135842f0a0e1dbc1e88757197603a408141dd899a1324267853f126e01a40118261000642742538279275a0a4455689710b2e09620a6c1db00d2008c130814d11da133c078815b800e0294036853f059105360118261140a0c040ed806901a603fc0bd828101ee44fc0b6939b14761c4c0b982c9029a056c284826d032228c44b88527047219b42758fad03d2077490a889f25520b2c0e68569133508e601182391ece07a48ca84f31ff908e686d81e922f105ce069802304c212cc25284a70992133426585070d2228dc50f8a310caa05cc13982391fc6454c278914484e73fb48b584f122c108e61408389070e1f6a0b9c273211e0e2484a415b8046098451d81db00d205342848a31211a32cc2e88a2708aa28d20a6c0070aea183c209845d01450206313850480f7112c2be886a80d301ec04082a302b6020429f8069081e182a034c15b056a0e9c040853f00f601a407b817306760ce449b82390d8e008c001857528d60b244428437099213342f4850702990e9e040853f00f601a407b817306760ce449b8003036a06dc01b845705921294266833da79210da034c15b056a020429f8937047201ec363802304c2000c2ba82c9094a129c26484cd086e17a4034834705220a4c3268d19006a2d1a034c15b0aea001c040853f0046141c1e882c9099a132449b800328d60994249807b07f2098413c8337067605340348d190332096c3268699101a0ade8f88194829b056c2ba800707a201ec0018037036a165c36d8d570b6e0534083867b05fd08e60ad807b010207f492c833d02e210840b982c901f203dc0d6c4a704f1056e03d808102b606b40b88d81015106b60408239010201eca2c80230102056c9c0807b035a334c713415b80f602040ad823905470f7c07c42398a7e182c21841ad88620e9c33583bf06f9056e03d86c7010211542ba85e9035a01ec04084570006114c01b86c301a6008c130823909d6056c51888ff1496232400b8e00847310740d6808108a6000c228836908aa115c361802304c208e415189c103d21b3a11cc0810d86034c0118261056228d451883b5144506b603d808108ae000c229803708aa159c2b185751876) (ReplayFast.packedGroup 6 0x28dc14180e90bca289c2ef8a350882076c380865100d201f40698003000e15d40a6809301e2141c95188b718c2018463d8a31083a131c7d6826903ba3f7a03dc02304c2016c50280ff0ca203a42e480690006001c2ba8a3b0ce219b43898119060a023c4e081f503ee0b1c165807b012603c404e88b700c2289c2f392170b1625c46308281113e084c954407b8046098451d81191382016c07f866d0ce2133450283050ca203a42e4806900fa000c00390a1079a14d404b9215144e22743b9942e80b703fc32880e90b9201a403e802304c2000c003807b064a016c51b814f177203d451d90a10a6a4e5a02dc0ff00460984332805b1475053e03d80ff01d2008c13086730cd6053c9c085dd1382082c51a414f8046098451380ff01d219cc3358701145e12e403d86510b9201a403e800704ea056c50f814f029a03e4a4b84d90591053e1018575138217ac10389710b1a06da0a6c0e900d2008c13085df012628d410b88b680f703fc32880e90b92008c1308003000e053451d8bb90cca28bc51b814f01de018413a807b0bca177c5138a35088221ac2bd857f0ade25c203dc28f02f61c5c25c80ff01d21c0c38086510b9201a403e802304c227045a882c900f6289c157852b058e0b2c0ad8a1f09a2141c2af8a2b1462107423384eb093e0794954881c82b714ac1b881291032128203dc17b0e2e03fc32880e90b9201a40118261084a177404a86c3146a22dc518844f00f60b4c50f84d11455053e011826101fe053451d8665146e2ee451784b900d203a48d18701000e053c07c815b16a2029404f82c90bba0f8426a84d902160a8c4b8859304b1056e07f865101d21724034802304c2001c2f285df144e028451a83e1088225c457a857f0fe5053e003802304c2000c85080ff029a28ec3328a370e2e2ee4517865101d21724034807d01a609ec14a8291052601844f18971029e0c1c4e085e50bbe289c51a84411171053e297817702be1dbc3b587570f7e091c3a7414d81fe194407485c900d201f401182610006001c373805b0cd603d485085350299016e07480690046098413280ff0ca2172403e8003000e199c517852d00b605bc850814d86164e5a02dc06901d2468c0118261145e046437380070aea141c51888d500b63edc0cb87890f520534164841905520dcc513845f06e2287a0a6c0ff01a6008c13084d30d1628ac8c58467093a08fa08cc6e701fe194407485c900d2008c1308003000e15d40ed830916a217bc2f48425085a1b0c1648a310a4e485444c9247023213341df858b09b6134c347868b145e25c401d806114562c5c23386608233008c13080e900d210943618a31085a0b2421580ff0ca2000c0038a370cd624dc2678ac3143e01847d7805b070e357207fc0e900d2034c01182610aea03fc67a8a3b023227045f38b510bde0c241648425012a12cc36188b7146205f4104814d140a03d49f38a2f04f6023c1488fad146e2cfc0ee89e2829b008c13080ff19ea28ec0748575023217bc03484250d8628c429389c1012a22dc104817d17ce2d4416484b3061217a438985c901a605341368267032248544b88899113e162c1149247255228dc34286830af609240db829913c5053601180ff19ea03a42ba81190bde01a4212841c8233008c13080ff00d202745138093116e110c03e8003000e04643f193e704a601840478971146e084c52d41198046098407f8069013a289c67a8a3b01d2172403e8a05023205341648baf143e053c51786f3185604a20a7c02304c203fc67a8a3b060a000c00380f102e601820a6c02304c203fc67a8a3b060a01a404e8a27012622dc221817d0a6203a42ba85e70e26172403e800708be116c50f83cf14461b34518850f16fe138c2628a2f01e223b208cc0ff02de01a207fc02304c203fc51d81191cc2150471341198046098407f8a3b000e000c85080e900d22704052809f00da109421685dd11ca1b0c614870b146a12cc51883390676082c294802304c228144e0830701d21724034807d01a6000c003815f0ede1dc43ab87a703e6099c0c8897107c206d4585806081ff001c01182610006428407485c900d201f42ba86e70a6a0c2c07f811904d61dbc3b887730eae1e9c44e86f1029a2704052806d0bd2109421686c3059228c43548a390b72266c10281f3029e28bc07c84db167d053e0748069085a0b24259802304c210943618a31085628140018007092603cc49b84cd00c22b0c51b8fad00b60a3c96b85991f5d0536003802304c2000c850806900fa03fc08c8a0504d61dbc3ab877306161c4c0bb80e9062a389c0fa8279275a03cc19f808f052225c40308a3713c6131c2c1831b186a00544cd891b116e01940ec4119800e008c130800321420c2c29a86e701d21724034807d0aea197432a826b145e28dc3b984cd113a056c1e682a9012e0b2429b8cf1029d03fe003802304c2000c850830b0a6a03a42e4806900fa4e5a074c06901d203fc08c810301f904660118261023205343838a3b01d228bc0bf8b3f0cba023c9f38a0482ff0464011814d0e0e03fc1308a2700d2034c0b6817f01b23ff20bfca3b1966173c0ef8a34829b01a40b780e901fe053407e411981fe03a403480070232053433885490e0a208c052414d80d205bc08141198ca2008c13080ff144e03a4034807d0006))))) (q (q (q (ReplayFast.packedGroup 6 0x25c1be809d09aa0a8c1b5864d04b225fc4b48bf31949027604b807900620fe400c8aef01f2055407f40978062000c09680790072090c2c880eb099e07ca03cc0eb0046025c03c84cf094e0e6203cc09701d615840118079185233d407e407980620df40118097270204b407585670032000c003866f10da09dc04e923f03e200ec68c80f901960d0411182c300f22e9c033813880f3006400180070aea0f44092807883e31644001810b09aa0a8c1b5864d04b22ca44b4409d8ac200640118007012a1094281864b0275025e075809d006204b4121859101d6006401180030aea07dc04a8bc5012e4274101803b15de03dc2498ad504ca082c33c8859020238ac0f88e28841722bc7129149112e4592101c2430b22042c26a82a304b219344bf86791b7507de07585610ace00c42ba81f7099e042c1be921d0bd210da0fbc03101d604b408685910ac2159c2ba87bb1a32487419d85e904f210dc25280fa821b159c1a3810d1a3104b6018859101d615842b380190046000c2ba81b902164dc401b87bb23760a4c07b80fb02c2129c21b8cf50bd103ae01883f90032008c00180eb02aa058c0b0816505921154228845706d203fc07880ef06fa024433786eb02520a7c018801901d6059416484550b220fe40aa816108ae03fc001845106d203c41be80ef0cde058c01180910dd604a40db85750ecd04a62c88003048600e483190a72296459c714819f112d03fe2c88023000600dc0c381b904861b6c6f68e2b1bfa368c09685a3056615aa075c0310032008c001800701d60cfc0698119026a04ec164882508aa115c09481f7053632fc32686e5168903ae01880190006001c0758119026a0b2422a84570b2203fc01c810f03ef000c01c82430b2207ce0c386db112903fe01887b7036e1eec1a08d4b02a503ae018802301d614fc164845508a2115c2c880ff01ee07cc0db81f586760d0416141f3800609ba0a6cc4306760b0a07fc5910046000c079830d006e0b0c0dc82e505c6482412186db00a2363a075c02301fa0c344f682c30cd60b9c5a288e48063006449b845300622394164866b02ca3c5c08c4031926e006408880230006001c26c84d1175e2bbc07c816302ba03ac14993ad006219443358c61193605345458903150207cc1128131024a01cc59d80ff125e48aca3889fc829b006449b84d915de03ac0fa923f09a203e45d782930062058c9d68651004619ac64d815d0006001c101814d044a04c403981f7076606dc1108d7301fe014432689f10cf630520fbc4d109b206e40da926903ee15ec6b988f90cf62472101ca7909a2136400c80070aea048c09283d11a2e03fc53f8a2b139a23e44d4820b05f60b3c6a387c30af6303207fc4d109b212cc01181f700260ecc1d681b7068235cc32686e51022044c08380fe83ef134426c8023037206d42bd83ab068235cc32686e51022044c0838a6c83eb15841d09371037107ce53c8a8b15022a6c54988cd089e0b4a075cbaf09a203ac0efc29103bb018412d417f80460b8416140eb926e2ebc00c84d915de03e40b1815d004615d407580d3058627b417182e70cd6326c2e0415d80464e0492c866b04f103ae268864d003224dc26c80f902c62ebc577802301d6326c33593e7067e1b94043c08702ba05ce0898d230c622a020aec66b0c9a057c0b9812f02ba2d0c4e841738cd619345178b3f11da06bc7d3415f9eca42f4125901c82bb057484181e71df1057601182b301aa3ea2097c023225e465c15990ec810f27d44f189f1137629ac50089ff02260bec28b808681d7134432684d9003224dc57784b314f2164c075812f165226ec4f88ca5210e20440d08b9a825f134400184d9003224dc577800712160eb41b68139115a04bc68b810681d725c44bf898911b625944b4820b02f60a1c17d82cd01d63342097c12f20e9053e0479398829b114c00c8023000e04e45c6813701a60d042a381b5036e0ecc1644149852e0d641c94129811e115422b878081030acc04041198032001c29c85470275041e146881b139a03ac4dd40179386238c00b88b081ff206c4448a85136903a62ee870681a7008c19c833f05850276253866a8127008c2ba85e70b221a3c385407b9312263c2e7897c80d3094c07d810d07c10186176810680b70524500401985fa01a401180e901fe016c03d87010e0600645a882c9094e1ed4048401981fe03a403d87030e02008c130805b140a1724034807d01a6001c2ba85e50bbe07d451a871900c2024404782c7059602743da814d01260b2445b817d023204a44b8827f0f8a09a400c8581143e11641e7841c8033008c130805b01d201a40fa80ff00f61c0c38080610122023c2ef8a35013a024c45b807d0b9204a44b887b5059215d4641942110c2006496e8a1f255611641604129836e06d42bd8b668233008c1308069013a024c45b80e900f6177c51a85c917490276011826101d201ec2f28a2700c228bc29580ff0e02016c3818091140a1724034807d0006001c850830302be1dc44028129143e135ca4b82c880c3008c13080e900f6179451385df146a110438c80ff0e02016c50286510b9201a403e8003000e198c51b828300c2428405081770a660c0c1b38a1f1b06130c43788790ffe1dac419840b02ba0f04272850914610186011826100b6281407f807b0cc6) (q (ReplayFast.packedGroup 6 0x6e41bd801903fa08b4163816b0e0a0854027807b00c2259203cc57500ce01942e140518c82000c018863f06d6006c1bd808f003219ec028868b0d120b243dd81b9000a22b42908ccb05fe25f446d890d12fe25a44ba89890db610fc262851905ae1c64065804b1aa50146018800300da023c00c800711de0b243508051007606c4163816b00e704dc29b80f880a3006400d8641006218fc33d88ef0592332c04786a100060dac011806d000e15d402881b5044e162c934833b2496170c16183f709fa04e2028c003000e16541dd85b90b6e01cc02880fe80db00c400c800705e60b9c09a81390a7a1e42018c641011e006c00c80230006001c2ba86e5066e0d0417982e705e204d409c853d0592135c26d84d306d619ec28183cf23ca16dc1a5803101261a3c38481fb16a603a45c58fa28063006c1bd87bb03720344056401b8032008c2ba8031011e01e4036809b012e006c05482c9099a03ac1be8aef01f203ec372843728ca4f9c3328d61000a17a2054c0f3015103fe36d8d8681e701e40368003013600c400d8641012e023c01185b905e216f437283690c7e19ec07582c908ae00dc1b185950db61a848e682fe81d74fc4018401b8136025c03c806d0062023c00c800300362d1416484cd09a60df457780f901f60dac21b816327ce19946848aaf1b021a3c33d8d050f7606e4056c6db05fd006e5a2809b012e01e40368031011e006408882c909661334269837d01f203ec9f3868f0d161eec0dc81e304be279c473899513fe245c4f889690cf60a2c00d82dd0a2e4b0a04dc0eb013614fc01884cd0592114422a8575015903ae03c806d0006026c29f8031099a0b2422b803708a211540478019000e054c03a83630b2a1a8433380f702c62aba04dc07900da00c404780190046000c003857506fa03e407d8165024604949f386650ca2026c1e08cfd05921a3c269868b06d603ac3dd81e304ba1b940dc89f513ce278c4ff89f713e225a4500811b24de0ab423384f481d7000c03c8031003201b407c8165024a001c2ba809b19fa0b24269836b011e03ec9f3868b0d1e048c577837d0682052c17782eb28ca466401b81e301d1026e018808f00f201b400c80f901f64f9c332816515de0df4218820108aa0dca03cc031126e01e41df406d8062136c00c80230006001c2ba809b0a7e03c4164845508a2115c0368073026a2d142e182e7029901b601884db013614fc164845108aa15d403680ad85de170a036c031011e096c0368152812b15d42f4838d07124594080867880ff15d42f4859512ea2164457406d8aea00c426d809b0a7e0b2422a84510b86072404a801901e2001c036813b09be115c21d80f300062b5404783f9009607540878013007206dc2bd807f1176230c46588bf1166299425e812d06b205240ed8189216501fe011817d00fe4e0405682170bfe02ce96f80b2815b29fc54f8a4d12ae2984389853522fd01fe056812d12ae01fc4eb406d8062136c04d853f0592115c2288455087603c40018ad5011e006401180070aea0b9409582c315761fe417b833b062617a40368201239a2f042bd8595286a004c9638153009604b453f8a9f149a2a444ab89d7119612f428687130a4e05dc5b4409b8062136c04d82c900f3046403c82e5012d026e07f800301d6115c01c845106d211542b1843b002600c426d80190222008c2ba8b450b86025417992c50c821b942b4804b1a96312c17b81630af6389c07e8319004204b45448a9f149a255c4eb88cb096e1c4c296807f01361e32096c4f90bfe218496e87fd016622ec4618827117d03fe00180eb08ae00e42288455000e15d40398b450b860bc449d40eb976a00c204bc019000e059429c8136812b114422a8031004615d45a2863f27f101e600c802302ca046407e830d058501860f588af041636941c689748093000c1b580071386137420d8a5e806300c40758049099e0df404b404980c203ac25985610ace00c400c81110046000c04a801300764dc403c833f05260a6407b80fb02c21324024923f0c9a012c1f68d570dca04940a1407981d602549b88003006200ec03c8061045615842b38019036e03fc0b0833c8227044c0b989f0823b2b1c74e81e71ead03fe03080030062025401d8151033203ac9b883f90032001c07c80f709262b5426484a704ca4eb44f68337026a096c326815300ca203407482b704c50256030807901d600c400c83bb012a427457780f7099201bc0ef809880df0a4c3db406181d615842b380310032000c07f84cf094a00dc03087b7052603dc0b0806f086d03a64f889e3137626540e0881080c303ac07f84a7004601e42b080e90062000c2678037094a132456a84b30b2e1b6c5e6809900c2047436d8597000600dc4ba898b11b622ac4b2898f17224ac42c1844d04120c243ac87c30e5a02cc02581d11636258207fc07901d612cc2b0856700620064001800706fa025c01b8aef01f203ec91f843702c605742ee866b04a64f9c36d80d3052206ec04ec59713ca049c2e5809d1b2637340f38dce813b165c1be8023013a28940d08df5143d02764c1898b11b625a44c780d5049a194c33f409781d600c41fc8003021613541518d0f06d619342cb8259131625fc4b48ca5210e098c3198ae704fa2fcc28d8f8280f303ac01880030b2204b412180790072) (ReplayFast.packedGroup 6 0x6c2ba83cf006601ac036870d03f202762db85ea80f7008c019806b00da1c34003801b0aea0f3c00282c90e16012400186e511f616dc2f5807b03f2351492c84a71ae6086c1e9866f0c9a03bc1e280738f7601ca03dc03300d601b40248161003101ce36d82431c2d012602980190046001c02481350a060bcc00d91e502a501b62a4853b009101ae0198053000a006c00c80230aea01b4039866d013a02b424985430d220b2426584cf06f6058436585ef00d601ec87c8f03219a44e48a991510566144203dc00500e619b400d8575015a01b42a182c9099e0064019809d0996058436585ef0d22014c035807b01a3462406e912a80f70014039866d015a124c0368543013a1a4400d82c909960dec00c8033099e05842ba86cb0bde008c21c805300d601ec5a985b7083607a47b3407b804642c484a8ed7122a42aa035c01b0aea17bc011805d02ae07ac035807b04da41d415990ad111a3b62035c01b004628344748a19143a283c50380ed087e048438b853100d60d6448c8a0b05e616f42db86e51332285c31582050b6102b604e807300da001400d80190046059407d82c905462f8432682f30dc90276039806d003203140b2839680e701b40198053000a006c00c8023000602b419f8293052a0a4403986e5018a05940b086cb0592121425984d10076043436d809c818b150c3be40ad84f203d4335407380460cfc148864d0dc901b60198053000a00640118007026a0bcc3728073059201b43be864d015a0a440d640ad871e01b203dca370caa28ea039c0330092001429b806d8cd64bbc07e4053804632e2024c0190046001c09b813b05e60b0a019c019000e01240298033059203e429b813b00c30c3489f405d93ba276432a89be8067014c0248033099203e2019c023066e1b9419c80050065014e0b18018809300640b18023066e1b9419d800500360064003857500920144164809700a6018409a813b02a614dc29d844901fa122418a8b9928ce0fd40528aa7005e302c2e1805d0d19018619c8053012e008c19b86e500a20cec00d8019000e15d4277830d0626029407e8aa70a6e12ac0eb8489026e054c5cc946707ea00bc60585c300bb013c5a981c91e223b4c76294411e35014e011833711221b92024c0490592014626a82a30c99012619c8561021d00c600c81650046001c030400580a6001426b82c9004601b4018863f003600640018007009214f42a1816b06fe0b0c1db813906da0fd40a9404980a200c431f806d0046001402484d70592025c1ca808f00360064003805d05860b1c247813526be054c4118aaf00f208b202ec053000a023c028923309ae0b2404b839500360cec5cb80ff00ba02a40fe804f16a63b4c762813d1dee3a6c13680c5213d0176029800509ae0b241ca801b0032033c06880791995014e002808f00a248cc32080310c7e01b402484d70592025c1ca80190006001c029805d006a03cc03d833b015a01e4039407b8032008c00382c3058e01ec09a40f38032008c003853d02d60b0c163813900f703040a9405d811e48cc1d2801309ae0b2400c802f02ca02a42bd8097011e006c011857500ba0fdc056942d067617ac0eb804f058609e4384882f16a6508453288b280bb02a404b808f0032008c003804b00ba0186161827912de04ea02ec57b00362e5c07f81fd16a61a3402780f300b90146018863f00da008c002804909ae0b2404b8395011e006c00c8b770d1246b41de82c512f60f542de83f500a200bc05481fd045a0b1c0b58705009e2d4c7918f13057a3c3a028c01b0032008c0018007006a054c6658b6506760b0c864404989ae0b24047801b0032008c003814f0b1e06dc5bb897b06760b141fa82c302a64322002c02300da00c431f808f0036006400180070aea0dec1b5805109b60b2404b807b0d1200148d68049033206e401681b701520cec110821b03ae0b0c2e183d502ca013c09d853b16a63a6c7628f011a5a3c4a024c4db0592006c8d6809700060dac1bd80190aea04041fb80ad285a170c34e88a9007201240b2838b05a20182080c08f0032000c5da8165095a00e406080fd04ee0b1a03dc05109b60b2404b80310c7e000c1b5801b06f601b4320808f003252bc03d810100721654046822b0b7216dc163816b01fe046465581531995046604b852100360dec02593d503fa075c08c812da50e046e00d82a50236092c91e8f6303ce3d5208dc023209e0094822906b20ae1a4c80d411980060dac00d805b023222344ee89c30836271c4e6923d13921c4c66f843d22fd0466001836b0232051c20d8eba8233092c91e8e9503d23a4a07fc0190046001c07f4101a95e15ec26d82c9012e023c00d80190046001c016858b036202a4163816b172e07f402781d7015a012c02e80f316a603fe189848e81e706cc74d40ad8aea07645f74097803600640038575279d01ee5da8051803601b4018808f0032000c2ba805102a601ec04b8695059202b4033806500f206042c5822b00760b1ca43816b01d7040c07b40ad800600dc16f8595036a0cec13c913e812f01ec018808f0d422f049f4407b800600c431f806d00a2054c1b5801b06f6023c00c868b0d120b243dd81b9000a46b403c80a903fa025c2de8aaf009205ac382838b042a01ec03040a980360064003809b82d2028204bc01b235a))) (q (ReplayFast.packedGroup 6 0x133401b87bb00761a3c034409d8032001c049813b0aea006c0c180510042023c001809d1bbe162c0da81b924d20dec10d82270bd6028c0eb81650592134c34a94150d1e02b4062409d8032001c049813b166e024c01084cd0036135c1bd84d30ac20064003813b011e008c2ba8d6f01f623ac9f386bf0d161a3c2f7825f00f6078c02d88ae81270144010808f000a006c00c80790126049429e82c909ae134c5f093e70d161a3c12f87bb03720266327867b013201ec7ab819f1e890266327867b1b79024e010808781f201e629b81be80ef006c76281471d7e3af41fe89c880a30084028862b091901be0b2801880a301dc3158021000a0064088802304be01e44ff88e713e2130428b80871f363d847b786d30566278c0288917028a1d7c409809300de0a0417a4093803627bc0478bc313da27d4328852b093d014600c802302460142043c62b04be00144ff916313e218b400d8003000e11e404380dd1eb63da45db85a306da3db41ea8726810f097c047802300063e147ac836b09ae1f2c35189692602067c6e040798042023c315800300ee001400d80231cce01e40438f351e723ccc7a48f3706d60acc26b946d05921a8c5bb80970b12098c79e91ad09da480c7a140878c56008c7338403000609345c98f5b1ed2168c1b5836d09ae0f5416480970e4e3db203cc62b0046399c201801b000e15d41ab847904aa29a447c8a8322ba09345c985a30da220fc69881e1100e0f541e780791eda13b453d40798e2a0a1c0bd862b1cce137c25f813317da346a03bc62b0042097c246807711f2037c4f84077804218ac246825f00ee11fc23e85ed0042451c00d800309ae13341bd836b27b644d203bc62b04be0084246867b011e006c00c8003000e15d45e1837f01f205849f3812502ca19940c182c90d961a3426b868f0bde093c1b593db0f7606e402d89f112d206a4964915e80df277c50d8635141d00ce011902f20da0acc80e40218126001404382750042191c0ee81130b4e322c013c0dd18cd0086011807901260c5c00c816501ea021c335870d04ea194416484b300360dfc0b0800500ee001c2ba847509a2026412f8d73156a02bc4248d090c5612142f581390a060f3c1ea8027002600843dd857b00de1f0447e88f711e2241401988d280df01dc00d8a71125e2a2c5278aa1006714ac28f87c6804f2ad412080230006001c03785530776472436d806d0066009c09385cb03ce1fd46fa899a8133024c04382750ca2006403c8165059212cc00d80f506fe058418b8005000619240e9809d28ca35145608d79006e1b6c1218ae70131027600d809300f203d41bf80050c92074c011831700320594043866b0e1a0b242598161000615d42f5809d007601ec1dd828b081a4b5c573875913de26ec459872d0575027600d809300f203d41bf80050c92074c04382750ca200640b282c90966058418b8111000601bca1c82290356004c01b857b019a012c0a5809904c60a1c61992d701ce1d8493b409980364f6c4f789fd13ce0a3c21f937e810f006403c81650592024c07a8161000a006c01180030aea33d412993e70d960d1c06982910bde192404384d10b2e00ec03d861516a622ba049c079000a006c00c8023000e15d40b2816101f60b2424984c9094e1294323869119ea097c36581130bde0264092812303061a340628093025e017404e90af27ae464a062c0231eca3d5c7d48e9d07ae3e9a04cc64704be044c33d8b5d1f163d947a28f751f063e9c322811c80cb0bbc03288a880f30064011800700f204dc09d805185ca014203cc005003600640118003000e15d407c8537156e185c03c82c90c8e0dec12f811301ee169c33d812b094e140c1e78d17015a0c549d6803b013102b612f80e9020e057a04ec09d04be09b4159815f13bd027683a82b32105024e0d788ec80f7097c00d837f12d24a9413140798a6e50aa036c0231b2e36146cc8d931b5636546d181cf0342168c035c2b309d1014e00d801901964d34251405185860c3407b40498032001c86440339b1e376c6fe8e17039e47f2002c03300d601b4164807909a231543be80230e164ef45918005000e014c00c8051026a01cc09c804906ae1c3400d857528b6058428183cf279247942db87bb019601bc36d818704860bfc70d88c71bb501e6002803300d601b416480230e16001c029801900a204d409c870d003615d4253945b02c2140c1e781dd0c9a1b94a32809c80e7133c077866e80a300cc035806d0592001401182f30dca0144002803300d601b416480230e160bcc02483570e1a01cc9de877d18aa13449e492c528b60b1c3dd860500de01e412186db1c46035c17f4073800a00cc035806d0592008c38582f30dca193425391850cdd0126011806b006601b41648053000a0064003807b02720bcc372862b00922c8c12d80230e161944259870d0036000c13d829905360a4489980910d22132c55681a912fa262c46d897f12ea261421f87170d0605ec28685250d4d0126011803300a60064003807b02720bcc372800500d601b4164870b0e1a012400d864d09a212149628073018a4ef462a84d527922b5c03781a9254a43044b84073803615d4253866f28b603bc16386050bd6024c03c8d7900e501ee019806b00da008c281803300d601b4024801902c201ec1a08023000e) (q (ReplayFast.packedGroup 6 0x14c35f805106fe042c16480970d1a15d42f78073009e01941f0811a80cf006c01d80530d7e01441bf80310042042c16480970d1a006407785750bde0a54002800704f219ac034813500de01c4424864f0cd24c0403380e900da13ec027813f07c2223408d40738076006c028837f0aea014c35f85ef0062008408582c9012e4a1c346407180de001c01080ef003201a409a805100a60a5413c866b003600ec1bf8031021615d400280031a2e33141b681150b7d01be003802101de0064034813500a2014c14a82790cd6006c01d86bf0062042c16485750bde001431b868900de345c4cb85be80df00c40108019021603bc244800700d204d4001806f0682054c06083f500e901be028805300420a5413c866b0062042c164801b0c6e1a2401d86bf0aea17bc0028003036e311c2e0406980a2014c010829504f219ac00d803b0d7e0dfc018810b0592025c34680ef0aea17bc0118003007a2ad416182e300d218dc34481b7188e2d4c096406980a2014c335801b00761afc1bf80310042042c16480970d1a03bc2ba85ef052a0014327866900ce01a41f0806d054a046c27d888d027d01b6018802102160b2404b801b0aea014c01d86bf0bde01441bf807723b24f6c02d8f0680d300c400280030aea21742e040678aea0014596405380420a540188019000e042c07782c90a7604ec09b803d069d00c601880510042516c087805100a6006c1bf8021000a136c26c806680a70144018945b189e0082018c0510042006401884d500a500c60288021003200c426c805385920594317403180a2006c1bf8021000a014c19d8341068e00c416484db00cf0a8c68785970c8e01c2029c00306d600ec0109435019e019c5da805280cf014401d801b0aea40cc030c01b0032008c2ba816502c617f2029c597003601441bf803b0042008c0fe861507de04a467a80ef0dd501460288021099e0b24256805280a3014401084cf059214dc2a18019000e04ec09b82e502a62e6496340538076006c028837b0aea008426782c90a8214dc2a180230032001c09d87f90bde025c030804f00a601da030c021099e0b2401d85370a860064003813b0aea04dc01e8005019a019403385c480a3008426782c90a6e150c0118019000e04ec3fc803d0076006c02891b5009d014601084cf059214dc2a18019000e04ec069810f0076008426782c90956006c2ba85410a6e150c0118019000e04ec3fc85ef012e01dc02880d3026e0b9412d800500a6122c2448649075e52ba029c0190042133c1648543000e14dc09d80d3026e0b9412d801b0aea150401187f90bde00ec002864f27fa4764089805b1e3d014601084cf292900ee010801b0032008c003803b099e0b242a18537094601263fc813a8077008400c803b09b20b240b480a9005e18ba01dc021000a006c00c800700d200ec04784db059214840248169015204ec25183e10a76389c00d80190946019403e86510ce2040c2ab85c905960bac030871500da01bc028894914a6287c3558328807701a4010801b0032001c01d866f0cd60a546b78161109e1d4429d81350aae0b240a5810b00a500ee00d8019000e01cc01d8167014900ee0398315007501ce010803b052a4f9c977406980d201e403d406980d2008400d80190046001c05281690592021c0398cf4810f034c00c866b13da32a203dc03d00360c3c1d1882280f301a401e80d300360dfc01080050032008c6548161109e389c3a88ab50ff219ac1f086490a76177c2ca82c909aa042c038c25900f501a601e80d300fa0084002801b0032044401184db0592148405d81690b16128c18788230bbe4edc16185c905960b8c01d89ed0ca2018438a806d00de01444f3894914a625d4034899e80df006c00c811114ea25344f7897d00d2269a036c0190222254454789f5135a260c034c17702b20c2c142820d25f9018600d8a7314a22a34028c4b702b500ee6548018804300840478069007a0064003803b099a01e41648543026e0d3c89f403b807601a418880f8807701a4010808f0076162c2ba80051552170201ec02303e900ee034805100420014030803d0592133426980f9000600ec00c8023024604c45a68098807b01a4010808f015a01a4010801b0032008c037803d0946021c3fc403d804201bc04b800300c200ec03482a700a2006c00c8023000e024c01e83bb0db6013c6d38d9f1b56365c6c98d951b421a242768da300da0684038812b1309024e037806100d2001400d80230aea16548d6809d01260b0a04ec00300c200ec034801b06760c34067821506c9018603480510042006c01184d70592018404e8589017602bc344806f235a07f406582e505860cec18980cf16a6013c78f40cb8042023c034929900a2169c246867a8177006c00c8023000e15d40b480a109460c3c3fc88230a762f12057c02109ae0b24034808f015b27b489f409d89ae0b24047801b0d422ddc1de40618042135c1648069011e001400d8003006a027435086a316ee25ec05680610046001c161817f06820b94171864f16ca0d8431d40ad8042023c26b82c9013a01bc351809700d2001400d80190aea128c05a80bb276e310c32792490b890276010858909ae0b240348023013a0184161409d800a15d4049c2e30b8101a604e8019000e024c09d8021011e000c0b282c909ae) (ReplayFast.packedGroup 6 0x7f441480ea805f15d400284610b2a1644113808f036a030c0268023800a11742ba80aa802f00940168021000a10ec00d80190046001c2ba8c610ea207f45a98017039200bc2bd803908b20e741d883cf03ae00c4019804f002a058c46088ab1162234445088cb1ace081c29883090516215c908923905961bc416182ab116d00ce0fe81d700463c8c7728f110c4e0acc93f4015803600544e48965267e38741ff8e20802b006c04188f712fa00546f781e71bfd00c6012801b00321d44002802103fa00b45a98017005e00e41ce80070aea11641e781d707620e0493480330ada08842c7833f01a60a4c0ec80f7105e19b420b804b02aa00c46be805100ba09b40418a0c8073000c01b83630b2900be0fe801b0006001c0178037037222bc36d88ab12fa13740418da4805f07240fe80050036008c00180070aea11641e7802f037222bc455897d09ba020c0ab81471e463b94788806a805f001c00d8575000a11641e783810876004c0d187dd006615b411081b7067e034c14981d9105e105c0258217016617ea00bc01b004a00643a881fd005a2d4c0108005000615d40178017007206e45988036807307f40118003007200dc2c88da51bde38346ff8e31011e079c15981b5007a270201cc0050aea2cc2019c00500060ce419d81b528aa06da016c0050ac6008c386831f0059005e0178199004a006c00c875103fa008c5a980171e463b947628ef70b460acc01987251c8500ce0028003000e032200bc01b004a00643a881fd16a600bc00981b90042001400180070aa2344404781b50682032400b80230aea170432086e50c7e054c028867b03ce3d8a00bc1fd000a15d45988016805f00840028575005e2cc436d402f804200140d18025003600643a881fd005e058c016839a805f07f400285630036008c3868b531b4a37bc6ee8e0d1bfe38c415981e7138248f40bf89ba804b006c00c85750bce17ac18e802d004a058428a40258036008c00285630aea179c2f580210032000c22c845d0ea200dc39585950db600bc07d826511d6090c0c380251bda38ac6fe85a3065500be002845d0042116400d80190ea215d42f58003006e1cac36d85950bce008c2b18e610cc6090c44a8186805b008401186c08043001400d80030aea00840248109005a116422d845d007200bc2f385eb063a273a017c005005a0f94002802d08ba008400d8007014207f402785670b8e116c02981d6805b012400280030752008402481090066001c00d8575079e00140169497005e0e7c01d81fd03ae013c029c05316a64a1a029c021000a158c00c8023000e190c281813a8077006c00c80230006001c2ba85e70bd6519418e82c31b0204d49308152805b001c00d8575079e001423280bd005a00ec2f385eb063a05e201dc595003601840f5803b14de290c4be858104620ba201dc0610b2a006c1bd805300ce25d449a8387010a00ea033c1fd00360dec0338949016e021476981a100ed019e1c38581007602144ab406183fa165400d837b1392275c4e189650b02014e6bd805322e60ffc8b24053880e10148ab403380660012024c0210092001c00d8575000a116c1e780050ac6008c28180050ace00640038068809300840028019000e01b402483e307e2019ca304049809201840fe802100360014036845d009e159c2e3845900a60064003806f027616ac033406f83fa00142b1801b004600f4321943516a6165403f8da5012a3c02036c021000a159c00d8019000e15d41e7806700d304ec069810e80cf00142b180230a0501860108005003600644278751104601ec05c8337192d012601080050ac6006c00c8023000e15d42f580610ea211741e785030091018600d85750bd600142b39259021d014e01080050ace18ba01dc0bf1e0d0096121801b06fe0d249528f04804300142b3802106860092018c007003615d40028459079e0e048558f2121d245a48bc81e707fe487a012c02101e203bca48801902c605840fc8021286a006c078837f01de00140118cf500c200940188ed71da63b6476686e916a629d422f811e806300640b080ef01e20084a1a816303f2008c67a8061004a00ec0284025806200ec02980672176079c012826d1bfe067c4b6406793ba069c4df40539c5e43a45ac90688077006c1bf8005000e15d45a980ed111a117c22d89dd1392274409f83cf080a19748ad403180360dfc00280070aea00c45a980ed08be116c1e7868d04da3c2477481e9027d00c66d28f211d8a3bdc0cf826d12d9008600d80f106fe00640b180ef02c2001408480210ce200c40fc806100761baca5786f707622d4c2ca819900a2014c7838ef704da0502029c01b06fe014c8228f89249e440a029c01b028204fc13690ba80a3420406a8f548077006c00280d116a600ce191860d035500c63388005003615d430885e703fa2d4c01894af0dd60342018c005018e000c0d8927c8043006c0028563004615d4048870d0dee17ac0fc8d8104362cc40bc4005803200840288031000a03f40858b36800b006c2ba805300761afc2f78021052a00c4028837f000a0064003810b01de0b2404b868d00ce0cdc19d830d04ee096c09a815300d22d4c02d861528ce122432793fd09f6044c56e80c5144e092c0194069800e0084077801900ce0c3409a829500620cdc12d801b0076)))) (q (q (ReplayFast.packedGroup 6 0xf6c0e7877a81072e540418180812b073c11e823517090086064802101860252035c5a5108615c439f91e70fa61fc403540c981ba0082061c0c90bee0084a238021014a1a94061802101aa0374003c0071f0d033e06a8f8c802b45bc00a916c81930084062c0dd016d030e1ff85d30b4a079c11d8237235501ae0e783db0f7a063c02b835f06b614341268245028a12f43b48480804300842fb80e7018a3bcc77a81a10b523b6c77880c301924b3c1f3829d00d63bbc23a8eed08de0c9a064cce90ae220e471d87d323ae06340c58241039247642d486dd245e126c1fa8eec8187068477b8cd703d2072406180c901964b3c04e40cb8b5248bc9e283d50be22f8a064c3f916da30e2061cef701860272062c0e70042031488b81a1019e032437a804d01be42e40f381050f06475c06540c9a172079c2d2855d05aa04140e4878b0f0e1fc48d481c7054e032488e40cfa22e06849d790bb020a2dcc3c587830f0e07243f891d7235242e40e382a70192032e88d874d1edd032667d931b245d031607380c50192032c37a804d01be033c2d282d50c36035c7ba40cf8196013406380ce81bf16a41f386dd0d920a9c06781e70b4a037a067d0b3019e42d2065c1a1275e42ec3c2810516e6186c3c581c90fe211ac237847107922fc41ea922f2251032601080c0818f0d4c01d40c581ce008406080ab03ce16942ae82d5020a0724065846b08de11c43c5922f07aa0f22060c0d71ee102fe8db8ef280674cf487f402181ce17dc074802100663bcc85c802387fe18040f385a526aa1e643f68022806718042d4857b0d4a00cc32886f500a201ac2aa8185017e3b6c68690b303b60fe485e847926aa186c19a87cf10ce125424b835f07b20a22019c60100663bec0618ef10182306441d83811ad60312060c5a9053a1b7403884750b7e4aec77640338c020ffc01980c70f321fb406081e70b4a008e0e18023078d030685f90bd09320cd403890b280670ffc2d4829d0dba01c49e284750b7e07241ea8d49217e42cc3e68558804316a401980211ddd00ce2d480eb0bee029401780e701d218042d4803300761bd40358555030a008487781db28ca0fe485a80bf220a11e406483d5030207240608189057e0fca064d1bd078d02fe2d486dd27264f2c6a88aab0b7d02662d4829d0dba49242df40338bee039c07485a90042026485a81e70b4a4ba405f92eb0ae21e1406481c90fa6066401990ee81d303a40038201187216a402e8ef703fa3b6c0f489ca81d303a41b7820107fe16a402e81fd12e503a62d480e901d503b62d480eb804243fa074c5a900424cf2073c5f701c3038488540c19b0203046b08b950df631a2070c0d71ed9037e8d8810481a747ac96a40d19ebe51a47ae40cf83420ffc1c385871212518a066c6892726308c33640cb8c42186c89740c99cde519c70240c586de02349e4819905421a7c0628192818f0ffc3ec80c70702518a063c36f011a4f2430082a10d3e4d54062d23f274500de0cc8036809f101c0f7804e818718843148efa818302342b493c8817f16940e792ea800f0d4c00340bd801e016205dc0d51e7d02e685c80b781aa3d82059c1cf033e2f541bc40af81ae03747ad40ad8f3a19da055c0d71eb500766af801c8147076c05140a9833e4b541c49442814b036c304409d83d2167c3c240998c4218a488340978b3e07a4974409581aa3a62024c59f039e01240c74093839e1572047cdc9011e3aaa048c38925aa1cd43eb408f80d2397a043c3db039e0cba042c1cf0b69020e0e481db0cb101fe559872080f735ac3ec86f50b5a06540c9826503b6486c60f85ee800b0d44007800480f3475c3c9407787fa016c3f691e880eb11ac1ae400380060872039c003121d01c6001930e80df000c15c406d8006200a02cc00300b101ae001926a80d3000c6764067800630c2032c00324e9018e001922680c3000c8ff405d800615e202dc1e907fa013a029c58716e501462d286f50c024cc46b083f903b64d543cc87ed038e10041e5404f909a175a017c9bd005d013600183510cf901268f191e0807b000c646403b800619f201cc5a103d20ff401c803b0d661ae42ec885323d100ee1fe81e90b42480c0e386b110a900e60f485a12356472c35b8432806f0724019c08d270e0602018c3db1a61008e1ea8022805f3cac7eb402d833e3272012c4750539008e0e481808043000c1a6401ba5064b3200cd19d1a6a1faa00bc00306aa4ee200ac6f52661002e0018490800f000c91240058016000e00280170c06001c00d8575000a005c22d83cf0032118c3a880210006117c01b837b03fa005401186db004a27244b2860d14f9009644680e08047005400d8019000a005c2318751000e15d422d83cf08be0dec0fe81d7005a00840018037045206d4149829901a603b402d822f1c1e289a00ac005002e118c22f8021000600dc00a860d0371005600d8019000a005c231875103fa001c2ba845b079e0084001845f006e0dec36d8da51c3a388400a83ff1181005e01080050ace10ec00d80190aee000c0038575004a00b400b846108ba0dec1b483cf005e00c44278b53006607240328023018606e4457820b00fe0184031890d12f226244be898f048613140bd851d0e3214c4184808f0d42194492f4033802e15d402680048063005c01280210036) (q (ReplayFast.packedGroup 6 0x168c3128843107e2b343948881005103ce1ff91ca814b029441e40f19ef2168c7ad40a58e860292077c1cf0a9d03b68ec818e81d7189c8b840cb81964462074d10b0c4a4452063c403018d0306060911681cf38243128e1281cb013488c405d8b5e017206dd30d21e5034e00a807681a3002c73940cfa236014c7b7825124e64f0c31e40cd88de11c41904035816a003401a40cb8c52189489640c7a316447c30c911a818b141c023856308464d3a061c5390a05029e053884e8177042c2538aee816f1174a378750814b46a43f780a4815f512465840aba40a46841bc40a7a69a1d42051c0a7014502965f8840503da4f4410f4015802a038403dc391002a01ec052802f015602bc05b83db057a007e00f80b981ae3de205bd30d015d02ae05580af86a6019c87990291ce6001c1ed911f0b4242e40e780af222e324c91683f90f3a030c972938f1de502b67a5907c80f74bfc03d40ab86a6019c97a407b802a41f2035c0c72231005606e80cf0722037400a4019847a08ec2e64015818a1694a228079014a02ac00c80ad07b601ec00a905d20aa0acc64983f90aca079c0f48ec1271e415a00ac06b087243ec8c583a51982066400a407b815e4174313807a815f068400a40ad9cc63a2c31382b3233e3a140568e8323aa4e3c2578e3f07ae3a22056c62728b902ae052835300ce00ba048c0d51f35021e06e801880f70f6c2d2857111061f4c1fc9311184d01e606e807581aa3d42039c1cf038901c60738f6c80530fe4014405386ae01c2022c341043100a62d1827080430d4c03284af239a2bbc01484d91115007e00392b2803b06941c687eb003a161200cc007017640a2003c0210032007c0038f928043007c2fb804500423e32022c0210032007c7b081a10b4a009a010c0d50033006400f80070042445c0d090b900e639cc03090f3070e01140298e091ede146c39a83f90f06476c4274045803e0112039c01f0bee442c2d28007222e06840109365039e2b24674877922fa2dcc27491190fb201ec13281db054e4474a41904a808b181c01740198032007c87f83e72231000ea4b80028033007c0038021008a07a488b8cd7039e01cc7398e0900c243cc7b78fdf01ca0062022d0b9003f037400f403d9cea01a4705402584ae329c6519236803f0084012801f00c24bd200fc0ab008a007c01081cf26ca45f45b9877904ca076c3ec80db290600ba012d30d008a009400f8021070e036c01780ab0b4a00f43ec8d6b25ce014464c403d8f9e01d441d4025803e001c01085f7216e443487881a1070e0094738803d00a6381c043837508f61f3c8d3405382c200fc03480b5252a027c1fc81db00a500f62fb9366804b43c40e792d10bc60094888401f807a007a022c007018100160228004803f035c7b48087000e008400f8f711ed63d6c0d08b6d270600541fc8f7301e207a466b8db1003207240658070803f021c048819f000e3dc47ad8ca719463ddc2d2862119d220e400f80788123021c00380211ee23d6c7bb8db1034216943108ce901e1021e2fb8f6c80e352b41998b5e80934b8c88c4027a3a6515a003c0490042037c0228007000a17dc0388087019e169404e819f01aa01840138e50810f01c405b804880e30374024c00718e2012401080df008a00141a88e09033e01847398ac905b24462024c02100c2008406f8045000a01dc0cf80d71c9a073c45e80711ee5009e0e78ce9047621fa00ac5a50a01000e0b08002800f009c0248087267217dc003809d002a03540cf8f610b4a034c7ca90cb00f635ac9a28f98802b3e3486b824b012251447ef83f903d20052003c0d5000d027606a8db6810f012401390f301be00840768e09033e0e247b787350fae1e0c95b819500a3124c1328ca8809303749868027009203ac06e8077033e0e2405585a501a6306406b805080ef035c6d84049804e008406f80af01ba035c7b583531b62067c880888b095e3ddc310809d05b23dca013c0df01de01240438021008a02542d28077015a03547288161278e019c05a809f03b602e4311861d1f32009c0668c4a817320ec6b191aa815b01dc2d280451ce6019c05a8161252a027c1fc81db015a1e643f681c707960a9c94840ad83b60fe42d2805b26aa178488c40778b4a011406e80d71c9a058405a80a107f20264310847100ee014204cc83b23961f64236837680a33ddc0288f72812b02bc05c4087815a021c99c8111016e0254035c0d500d5021e02585f721e642e47b783db039e021c2ad91192236180414e80990b221a5424440ad81ba4c341ed80ab0b4a11a42358471237d0126077802101a2012401080e901aa01ce87f80731ce5012602580f3015a44d48628f7d271e092c0249142815b02dc06a81cf0b4a0f6c7c3938f245a02b47ca40f3a1e643fc85c938f19260fe406140d181de008406880dd0042035c078ce4d00e63daa068c0d1039e03c406b8f691ef618a49c785b51f0103c606e80d707b6073c2d28f6b271e48b40568f7281a303c485980d501a103c606b8f5f1eb64e3c64986291ec60fe42ce86ac81df17dc07580ee819b1a240228161252a027c1fc81db02ea321c06686f503f503ae2fb80ea81df3e3406a910a81d7035c06e8f6c81d33e1c0398e5081cf39c438d911081a70ff406985f481bf176c064c609005d030e88c8e7303d2) (ReplayFast.packedGroup 6 0x12b45598bc8803b00240068019808a07ea00ac0b500120d549708751018600546b7400b802e004499980bb0015004600b80b5003204240858011003a058406f401d86a6002405080fd0a7e12c200cc0b5006a2b5c00e8c6f01f60064008c01104f10076004816f283e028200dc00101290066084832c802f02540258013001e000400380170032013200bc00f00020d4c1aa94472896035406e80891d310056187805f058500460048315062e027a007c005001e001e00380ae801f03ac04a4005a5fe0012005c0b5007e05841e6400580ea41f2001c09f239e05bc217845117910006002800f0b76000c0008cb101ae004400580970091002e726800b1b61004600780050b7632c40018030801f32c4001884323ce0004003800501a6067c04b93030f0a035c0e080e11ef200a47b940038002189400f4001996200140018001221616ec88c8097010a034470440019962000400188391062210c8f991e70ae21fc439c800506de01ec0cf8097260633a43c29119039200740ed8483222d000e00180172215000e0028cb100063bcc0f38007223e0dbc03d819f01561acc35c82db00d5000e00384390042037a000c0db000a004400283910002003c65880d70a9e01dc07b8e9680030014000806d0029000603e800f196200141a980650bb6153c03b80010006067c5648048801f00140078e730023004403180de801f00141b7801b00f63824007910a803732c40cf8ac901c9001600d80052679006e87f8005800a32c400d862b0056008c012802d107635ac2b887390f36002c019807701ae02a474b40339c1202a4779402d8a9e073c97580be804b18ac0118355004a01a401680de804b18ac011883d2352001c2a781cf010a070c06480488047009406f80330082038405f82d5014a03040118048806720e48eb85710e7a03842a7803d0071009601280df0066072401680b50e420f5407080b7110500b60169324806720e48eb883d23524c0c0c581c3032203d4992402581de20e48eb883d235215c439e818b031e070c93f819d0336079416680e10a9e00cc012402b802e32c400280370056037a01bc007009e03a402683ff006e161c0118042806f001c074804d07fe079c027855d031211c401190fa805732c40038005009e00dc01581c90076001c21c8047013602ec03f4047800e0d5c0738047071201440c087cf037900ae003843902c2014c07380b50202026c05d802b0ea1014e0288bd0809f01840744047800e039c1dc81b908ee067c4bb4037803632c40038005006e03fc0e78047009a024c972879900860d5402e804f0195013677e92d2808f00dc1ab80df000e03fc0e78439008e070c5b58b7301821e5c07380bb23ae488c625404786aa07a401d80ca806f001c07480ff07b6073c1978d4d019600dc021d0fb0c4a449a01bc4390d124f2499091328037006c0028cb1008e00dc2b887d300a6469c0059324806f00dc077883923ae4bac07640378086153c018c0850091006e0028cb1008e20e48eb85710fa6097c01880371eda44443a68bdd0036527c12881990702381c886808d27aa30e4887820103fa07a45d44037800a32c40238031107220dc8eb883d235215c43e9883b00a6037c8e38d31234e03041ea80370ae6016c02480cf01060fe404c40378096019c658883923ae001c0628ae5006e47740118e0a806f0014658883923ae15c43e98007018a2b948ee818f006e0632018c83923ae01c402980310a9d00f641d8d6b107a46a42b887f10e8a1e6c0f392eb07fe03cca319335240a4bdc1bc945f039a072c045850f0a520e141c182f904fe317c62e87c8807300cc01c4037806e00f2023ccb1000e031a021c047107a46a42b8873d084a1fa41ea8d310086073c02a80a30385010e9ae8e86807320e48eb883d235215c43f8873d039e33a435683db00aa015c9f780732606063c0cd83fb0162045c28982d70eca0512015c419005500ce0e783db00ae038c0c7400581b600cc0268005015e00e402180df0a9e02f40599324807302bc026805905aa001c07083ff0182008c02480390132447a02cc0af014e01bc05c800f801e0162053c351015e001c074803b00c301240668102809b02fc002c0af01b600cc026806d014e03c40308004817302e4078d1191c12067c56492571ce5029e00383eb014d0136003804d020a0334078400581be012406b854f000a2c4c6d840cd81d203340654105800e442c88c81038072447a078c0df01ae00140168db08173001c05c402d833e20ec01687850fb203c2080c50b0136140a07ac83b193a1f646b58199032e4f540ed838116f103c613280f480a31f640788051256d026e02080b5085a026a03dd0ff00f63822044c5a5107a1fbc8d4883b1ad61d043ec81e725d64bdc90280f3195e0ffc99a946306f209a415885230112022c222820d068903167098e0500723832053c0a711aa51fc06240b787f21d42053c4250fd2235405b80a680b3016406f40c983b6157a032c0c901ae176c0328e96819303240328ef281ff39f43128e728173189405c400382c20d4c0ff842b000503e606e931e80ef037403b40f18fb235ac10792d48123189c04840eb8b4616cc06b80dd01e100f601e8ef481d303a431480ea81ef067c33a40f583b6520a05bc567016d01ee1e0807a80b7167402d402989da))) (q (ReplayFast.packedGroup 2 0x3e8f3872915da08cc008400980124384007802e802b0204000400f81b20002003c007015a001c03c400d833e0032000c00f000100460078072801b003c013400b801e210a004c067000a000e007801b002e02d41a9800906aa0044043800b002a000c004800d003a09dc00c401d803a05b40b880fd0216) (q (ReplayFast.packedGroup 1 0x44005804b0006001c00a806701b2023a003c00700120012005c001000e004400780910015003e00080af012a003c07c401181ba000600280010129) (ReplayFast.packedGroup 0 0x578005000200340008011013a001404a80010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41908 : (runProg 6 (evenMask 217) (s41908,get4 s41908 0) p41908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h82 h83 h85 h89 h105 h110 h114 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s41908 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7488,(R u65 Z20 65)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4466,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1991,Z5750,Z1991,Z1991⟩,⟨(R u118 Z2867 118),(R Z6828 u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z309,Z3870,(R (R Z7584 u83 83) u89 89),Z309⟩,⟨(R u32 Z1419 32),Z4662,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,(R Z6127 u89 89),Z2159,Z2159⟩,⟨Z3074,Z7014,Z3074,Z3074⟩⟩,⟨⟨(R Z587 u11 11),Z4106,(R Z7699 u89 89),(R Z587 u11 11)⟩,⟨(R u32 Z1577 32),Z4927,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,(R Z6420 u83 83),Z2341,Z2341⟩,⟨Z3254,Z7133,Z3254,Z3254⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4288,(R Z7820 u105 105),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z5385,Z1818,Z1818⟩,⟨Z2647,Z6708,Z2647,Z2647⟩,⟨Z3496,(R Z7253 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z178,Z3735,(R (R Z7511 u82 82) u85 85),Z178⟩,⟨(R u96 Z1238 96),Z4516,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2017,Z5831,Z2017,Z2017⟩,⟨(R u49 Z2907 49),Z6859,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z348 u67 67),Z3974,(R (R Z7617 u83 83) u105 105),(R Z348 u67 67)⟩,⟨(R u96 Z1457 96),Z4722,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2214 u11 11),(R (R Z6188 u74 74) u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3103,(R Z7069 u83 83),Z3103,Z3103⟩⟩,⟨⟨Z646,Z4154,(R Z7719 u89 89),Z646⟩,⟨Z1624,Z5045,Z1624,Z1624⟩,⟨Z2401,(R Z6488 u85 85),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7168,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z993,Z4332,Z993,Z993⟩,⟨Z1852,Z5484,Z1852,Z1852⟩,⟨(R u49 Z2698 49),(R Z6741 u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3528,(R Z7281 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3773,(R Z7531 u82 82),(R u65 Z225 65)⟩,⟨Z1307,Z4556,Z1307,Z1307⟩,⟨(R u48 Z2038 48),(R Z5973 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,Z6895,Z2985,Z2985⟩⟩,⟨⟨Z391,Z4018,(R Z7643 u85 85),Z391⟩,⟨(R (R Z1513 u85 85) u89 89),Z4770,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6304 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3135,(R (R Z7088 u82 82) u105 105),Z3135,Z3135⟩⟩,⟨⟨Z692,Z4202,(R Z7748 u105 105),Z692⟩,⟨(R u96 Z1649 96),Z5164,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6548,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,(R (R Z7209 u74 74) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z1044,Z4378,Z1044,Z1044⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6763 u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3615,(R (R Z7423 u85 85) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z282,Z3831,(R Z7554 u82 82),Z282⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4606,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2074 112),Z6061,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3025 u51 51),Z6945,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 Z463 9),Z4064,(R (R Z7672 u85 85) u105 105),(R u9 Z463 9)⟩,⟨(R u96 Z1546 96),Z4905,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2301,(R Z6365 u82 82),Z2301,Z2301⟩,⟨(R u118 Z3193 118),(R Z7110 u85 85),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u75 Z761 75),Z4254,(R Z7780 u105 105),(R u75 Z761 75)⟩,⟨Z1749,Z5241,Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z6624,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,(R (R (R Z7231 u74 74) u85 85) u105 105),Z3452,Z3452⟩⟩,⟨⟨Z1152,Z4424,Z1152,Z1152⟩,⟨(R Z1950 u54 54),Z5649,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2823,(R Z6804 u82 82),Z2823,Z2823⟩,⟨Z3651,(R Z7446 u105 105),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3704,(R (R Z7493 u82 82) u83 83),(R u65 Z30 65)⟩,⟨(R u32 Z1209 32),Z4476,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1999,Z5766,Z1999,Z1999⟩,⟨Z2873,(R (R Z6832 u89 89) u105 105),Z2873,Z2873⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3875,(R Z7591 u83 83),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z4678,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2184 u74 74) u105 105) u110 110),Z6140,(R (R (R Z2184 u74 74) u105 105) u110 110),(R (R (R Z2184 u74 74) u105 105) u110 110)⟩,⟨Z3080,(R Z7020 u105 105),Z3080,Z3080⟩⟩,⟨⟨(R u75 Z599 75),Z4122,(R Z7704 u89 89),(R u75 Z599 75)⟩,⟨(R u32 Z1581 32),Z4933,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2345 u110 110),(R Z6436 u83 83),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3259,Z7143,Z3259,Z3259⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4298,(R Z7828 u105 105),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,Z5396,Z1822,Z1822⟩,⟨Z2671,(R Z6717 u82 82),Z2671,Z2671⟩,⟨Z3503,(R Z7261 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z182,Z3756,(R (R (R Z7515 u82 82) u89 89) u105 105),Z182⟩,⟨(R u96 Z1245 96),Z4524,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z5837,Z2021,Z2021⟩,⟨(R u49 Z2913 49),Z6872,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z354,Z3984,(R Z7627 u83 83),Z354⟩,⟨Z1471,Z4733,Z1471,Z1471⟩,⟨Z2232,(R (R Z6192 u74 74) u89 89),Z2232,Z2232⟩,⟨Z3108,Z7074,Z3108,Z3108⟩⟩,⟨⟨Z653,Z4166,(R Z7727 u89 89),Z653⟩,⟨(R u32 Z1631 32),Z5059,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2405 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3328,(R (R Z7191 u74 74) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1005,Z4342,Z1005,Z1005⟩,⟨Z1857,Z5513,Z1857,Z1857⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6746,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3559,(R Z7291 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3799,(R Z7537 u82 82),(R u65 Z238 65)⟩,⟨Z1314,Z4566,Z1314,Z1314⟩,⟨(R u48 Z2045 48),Z5992,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6904 u74 74) u83 83),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z400,Z4030,(R Z7648 u85 85),Z400⟩,⟨(R (R Z1518 u85 85) u89 89),Z4778,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6316,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3153 u121 121),(R (R Z7096 u83 83) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z697,Z4214,Z7755,Z697⟩,⟨(R u96 Z1654 96),Z5192,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z6568,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R (R Z7214 u74 74) u82 82),Z3393,Z3393⟩⟩,⟨⟨Z1095,Z4390,Z1095,Z1095⟩,⟨(R (R Z1896 u5 5) u33 33),Z5564,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2787,(R Z6786 u105 105),Z2787,Z2787⟩,⟨Z3619,(R (R Z7427 u85 85) u105 105),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z289,Z3847,(R Z7562 u82 82),Z289⟩,⟨Z1371,Z4622,Z1371,Z1371⟩,⟨(R u9 Z2090 9),Z6068,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3044,(R (R Z6960 u83 83) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z472,Z4074,(R Z7683 u85 85),Z472⟩,⟨(R u96 Z1556 96),Z4911,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2309,(R Z6380 u82 82),Z2309,Z2309⟩,⟨Z3222,(R Z7116 u85 85),Z3222,Z3222⟩⟩,⟨⟨Z765,Z4262,Z7792,Z765⟩,⟨(R Z1761 u114 114),Z5326,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2482 112),(R Z6641 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,(R (R Z7238 u74 74) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1161,Z4432,Z1161,Z1161⟩,⟨(R u118 Z1956 118),Z5700,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2835 u115 115),(R Z6810 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3660,(R Z7454 u105 105),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3715,(R (R Z7499 u82 82) u83 83),(R u65 Z68 65)⟩,⟨(R u32 Z1216 32),Z4490,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2006,Z5797,Z2006,Z2006⟩,⟨(R u118 Z2882 118),(R Z6837 u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z330,Z3879,(R Z7599 u83 83),Z330⟩,⟨(R u96 Z1440 96),Z4694,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6155,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3087,Z7034,Z3087,Z3087⟩⟩,⟨⟨Z618,Z4130,(R Z7709 u89 89),Z618⟩,⟨(R u96 Z1601 96),Z4944,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),(R (R Z6452 u85 85) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,Z7151,Z3264,Z3264⟩⟩,⟨⟨Z941,Z4312,Z7838,Z941⟩,⟨Z1843,Z5416,Z1843,Z1843⟩,⟨(R (R Z2675 u114 114) u115 115),Z6733,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3510,(R Z7270 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z186,Z3761,(R (R Z7520 u82 82) u89 89),Z186⟩,⟨(R u9 Z1257 9),Z4534,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨Z2959,Z6880,Z2959,Z2959⟩⟩,⟨⟨Z378,Z3994,(R Z7632 u83 83),Z378⟩,⟨Z1483,Z4740,Z1483,Z1483⟩,⟨(R Z2236 u105 105),(R (R Z6205 u74 74) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3117,Z7080,Z3117,Z3117⟩⟩,⟨⟨Z660,Z4182,(R Z7731 u89 89),Z660⟩,⟨(R u32 Z1638 32),Z5069,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),(R Z6524 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z7200 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1034,Z4352,Z1034,Z1034⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨(R u113 Z2724 113),(R (R Z6753 u74 74) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3569,(R Z7408 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z263,Z3823,(R Z7544 u82 82),Z263⟩,⟨Z1327,Z4582,Z1327,Z1327⟩,⟨(R u112 Z2058 112),Z6008,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,(R (R Z6910 u74 74) u105 105),Z2999,Z2999⟩⟩,⟨⟨Z405,Z4046,(R Z7652 u85 85),Z405⟩,⟨(R u32 Z1522 32),Z4804,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z6328,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3164,(R Z7101 u83 83),Z3164,Z3164⟩⟩,⟨⟨(R Z721 u110 110),Z4230,Z7764,(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5200,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2459 48),Z6588,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3399,(R (R (R Z7220 u74 74) u83 83) u105 105),Z3399,Z3399⟩⟩,⟨⟨Z1112,Z4398,Z1112,Z1112⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨Z2796,(R (R Z6795 u82 82) u89 89),Z2796,Z2796⟩,⟨Z3635,(R Z7434 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z294,Z3859,(R (R Z7568 u83 83) u85 85),Z294⟩,⟨(R Z1383 u11 11),Z4638,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u9 Z2102 9),Z6085,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6984 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u75 Z545 75),Z4082,(R Z7689 u89 89),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),Z4916,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,(R Z6392 u82 82),Z2314,Z2314⟩,⟨Z3235,(R Z7120 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u75 Z769 75),Z4270,(R Z7802 u105 105),(R u75 Z769 75)⟩,⟨Z1770,Z5337,Z1770,Z1770⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6660,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3464,(R (R Z7242 u74 74) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1172,Z4442,Z1172,Z1172⟩,⟨Z1963,Z5727,Z1963,Z1963⟩,⟨Z2840,(R Z6815 u83 83),Z2840,Z2840⟩,⟨Z3668,Z7464,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3721,(R (R Z7506 u82 82) u85 85),Z160⟩,⟨(R u96 Z1229 96),Z4502,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2013,Z5815,Z2013,Z2013⟩,⟨(R u49 Z2898 49),Z6844,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z340,Z3883,(R Z7608 u83 83),Z340⟩,⟨(R u96 Z1450 96),Z4708,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,(R Z6176 u74 74),Z2203,Z2203⟩,⟨Z3094,(R (R Z7046 u74 74) u105 105),Z3094,Z3094⟩⟩,⟨⟨Z628,Z4142,(R (R Z7714 u89 89) u105 105),Z628⟩,⟨(R u96 Z1605 96),Z4971,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R (R Z6468 u85 85) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7157 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z989,Z4322,Z989,Z989⟩,⟨Z1847,Z5430,Z1847,Z1847⟩,⟨Z2681,(R Z6737 u89 89),Z2681,Z2681⟩,⟨Z3519,(R (R Z7276 u74 74) u105 105),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3765,(R Z7525 u82 82),(R Z190 u67 67)⟩,⟨Z1267,Z4546,Z1267,Z1267⟩,⟨Z2029,Z5930,Z2029,Z2029⟩,⟨(R Z2968 u50 50),(R Z6889 u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z383,Z4008,(R (R (R Z7636 u85 85) u89 89) u105 105),Z383⟩,⟨Z1489,Z4747,Z1489,Z1489⟩,⟨(R u48 Z2248 48),(R Z6220 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3124,(R (R Z7084 u82 82) u89 89),Z3124,Z3124⟩⟩,⟨⟨(R Z669 u73 73),Z4194,Z7739,(R Z669 u73 73)⟩,⟨(R u96 Z1644 96),Z5150,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z6535,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3357,(R (R Z7205 u74 74) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4366,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1867,Z5547,Z1867,Z1867⟩,⟨(R u118 Z2775 118),(R Z6758 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3595,(R (R Z7416 u83 83) u105 105),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z275,Z3827,(R (R Z7549 u82 82) u105 105),Z275⟩,⟨Z1333,Z4596,Z1333,Z1333⟩,⟨(R u112 Z2067 112),(R Z6035 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3011,(R Z6915 u74 74),Z3011,Z3011⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4056,(R Z7663 u85 85),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1532 32),Z4882,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R (R Z6356 u82 82) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3182 u54 54),(R Z7106 u83 83),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z746 u11 11),Z4242,Z7773,(R Z746 u11 11)⟩,⟨Z1723,Z5222,Z1723,Z1723⟩,⟨(R u48 Z2465 48),Z6608,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,(R (R Z7226 u74 74) u83 83),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4410,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1929,Z5597,Z1929,Z1929⟩,⟨(R Z2813 u51 51),(R (R Z6799 u82 82) u105 105),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3644,(R Z7440 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z298,Z3863,(R (R Z7579 u83 83) u89 89),Z298⟩,⟨(R (R Z1408 u83 83) u89 89),Z4652,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2144,(R Z6115 u82 82),Z2144,Z2144⟩,⟨Z3056,(R Z6989 u89 89),Z3056,Z3056⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4094,(R Z7695 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1573 32),Z4922,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,(R (R Z6402 u83 83) u85 85),Z2319,Z2319⟩,⟨Z3250,(R Z7125 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4278,Z7813,(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1813 u67 67),Z5371,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z6672,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3489,(R (R Z7247 u74 74) u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4452,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨(R Z2862 u54 54),(R Z6819 u85 85),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3674,(R Z7473 u105 105),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R (R (R Z7489 u82 82) u83 83) u85 85),(R u65 Z22 65)⟩,⟨Z1201,Z4468,Z1201,Z1201⟩,⟨Z1992,Z5751,Z1992,Z1992⟩,⟨(R u118 Z2869 118),(R Z6829 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z310,Z3872,(R (R Z7585 u83 83) u89 89),Z310⟩,⟨(R u32 Z1420 32),Z4666,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,Z6130,Z2162,Z2162⟩,⟨Z3075,(R Z7016 u105 105),Z3075,Z3075⟩⟩,⟨⟨(R Z588 u11 11),Z4110,(R Z7701 u89 89),(R Z588 u11 11)⟩,⟨(R u32 Z1578 32),Z4929,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z6425 u83 83),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3255,Z7135,Z3255,Z3255⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4290,(R Z7821 u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1819,Z5389,Z1819,Z1819⟩,⟨Z2648,Z6712,Z2648,Z2648⟩,⟨Z3498,(R Z7254 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z179,Z3737,(R (R Z7512 u82 82) u89 89),Z179⟩,⟨(R u96 Z1241 96),Z4518,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z5832,Z2018,Z2018⟩,⟨(R u49 Z2908 49),(R Z6863 u105 105),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z349 u67 67),Z3976,(R Z7619 u83 83),(R Z349 u67 67)⟩,⟨(R u96 Z1458 96),Z4726,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,(R (R Z6189 u74 74) u89 89),Z2223,Z2223⟩,⟨Z3104,(R Z7070 u85 85),Z3104,Z3104⟩⟩,⟨⟨Z647,Z4158,(R Z7720 u89 89),Z647⟩,⟨(R u32 Z1627 32),Z5056,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),(R Z6492 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,Z7169,Z3320,Z3320⟩⟩,⟨⟨Z995,Z4334,Z995,Z995⟩,⟨Z1853,Z5487,Z1853,Z1853⟩,⟨(R u49 Z2699 49),Z6742,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3531,(R Z7287 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3774,(R Z7533 u82 82),(R u65 Z227 65)⟩,⟨Z1309,Z4558,Z1309,Z1309⟩,⟨(R u48 Z2039 48),(R Z5977 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,Z6897,Z2988,Z2988⟩⟩,⟨⟨Z392,Z4022,(R Z7644 u85 85),Z392⟩,⟨(R (R Z1514 u85 85) u89 89),Z4771,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6308 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,(R Z7089 u82 82),Z3141,Z3141⟩⟩,⟨⟨Z693,Z4206,(R Z7750 u105 105),Z693⟩,⟨(R u96 Z1650 96),Z5171,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6556,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R (R Z7211 u74 74) u82 82),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4382,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1873,Z5561,Z1873,Z1873⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6779 u82 82),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3616,(R Z7424 u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z285,Z3832,(R Z7555 u82 82),Z285⟩,⟨(R (R Z1359 u74 74) u82 82),Z4610,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2076 112),Z6062,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,(R (R Z6952 u82 82) u105 105),Z3031,Z3031⟩⟩,⟨⟨(R u9 Z465 9),Z4066,(R Z7674 u85 85),(R u9 Z465 9)⟩,⟨(R u96 Z1547 96),Z4906,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R Z6368 u82 82),Z2302,Z2302⟩,⟨(R u118 Z3202 118),(R Z7112 u85 85),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u75 Z762 75),Z4256,(R Z7781 u105 105),(R u75 Z762 75)⟩,⟨Z1753,Z5266,Z1753,Z1753⟩,⟨(R u112 Z2474 112),Z6628,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3454,(R (R Z7234 u74 74) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z1154,Z4426,Z1154,Z1154⟩,⟨Z1951,Z5652,Z1951,Z1951⟩,⟨Z2829,(R (R Z6807 u83 83) u89 89),Z2829,Z2829⟩,⟨Z3654,Z7451,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3708,(R (R Z7495 u82 82) u83 83),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u32 Z1210 32),Z4478,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,Z5767,Z2001,Z2001⟩,⟨Z2876,(R Z6833 u89 89),Z2876,Z2876⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3876,(R Z7593 u83 83),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z4682,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),Z6145,(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3081,(R Z7021 u105 105),Z3081,Z3081⟩⟩,⟨⟨(R u75 Z600 75),Z4124,(R (R Z7705 u89 89) u105 105),(R u75 Z600 75)⟩,⟨(R u32 Z1582 32),Z4935,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z6448 u83 83),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3260,(R Z7145 u105 105),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4302,(R Z7831 u105 105),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5398,Z1828,Z1828⟩,⟨Z2672,(R Z6718 u83 83),Z2672,Z2672⟩,⟨Z3505,(R Z7262 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z183,Z3758,(R (R Z7516 u82 82) u89 89),Z183⟩,⟨(R u96 Z1247 96),Z4526,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2022,Z5852,Z2022,Z2022⟩,⟨Z2946,Z6873,Z2946,Z2946⟩⟩,⟨⟨Z374,Z3986,(R Z7628 u83 83),Z374⟩,⟨Z1473,Z4734,Z1473,Z1473⟩,⟨(R u75 Z2233 75),(R Z6193 u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3109,(R Z7075 u105 105),Z3109,Z3109⟩⟩,⟨⟨Z654,Z4170,(R Z7728 u89 89),Z654⟩,⟨(R u32 Z1632 32),Z5063,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2406 48),(R (R Z6508 u89 89) u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,(R (R Z7195 u74 74) u105 105),Z3333,Z3333⟩⟩,⟨⟨Z1010,Z4344,Z1010,Z1010⟩,⟨Z1858,Z5514,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6747,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3564,(R (R Z7400 u82 82) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3800,(R (R Z7539 u82 82) u105 105),Z247⟩,⟨Z1315,Z4570,Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z5996,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2995 u121 121),(R (R Z6905 u74 74) u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z401,Z4034,(R Z7649 u85 85),Z401⟩,⟨Z1519,Z4779,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z6317,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u121 121),(R Z7097 u83 83),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z705,Z4218,Z7757,Z705⟩,⟨(R u96 Z1656 96),Z5194,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,Z6569,Z2453,Z2453⟩,⟨Z3394,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1096,Z4392,Z1096,Z1096⟩,⟨(R (R Z1897 u5 5) u33 33),Z5565,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2789,Z6787,Z2789,Z2789⟩,⟨Z3620,(R Z7430 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z290,Z3854,(R Z7563 u82 82),Z290⟩,⟨Z1373,Z4626,Z1373,Z1373⟩,⟨(R u9 Z2093 9),Z6072,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z6971 u85 85) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z475,Z4076,(R Z7684 u85 85),Z475⟩,⟨(R u96 Z1557 96),Z4912,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,(R Z6385 u82 82),Z2311,Z2311⟩,⟨Z3232,(R Z7117 u85 85),Z3232,Z3232⟩⟩,⟨⟨Z766,Z4264,Z7796,Z766⟩,⟨(R Z1762 u114 114),Z5330,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2484 112),(R Z6644 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R (R Z7239 u74 74) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1163,Z4434,Z1163,Z1163⟩,⟨Z1957,Z5706,Z1957,Z1957⟩,⟨(R Z2836 u115 115),(R (R Z6811 u83 83) u105 105),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3661,Z7455,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3716,(R (R (R Z7501 u82 82) u85 85) u89 89),Z141⟩,⟨(R u32 Z1218 32),Z4494,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z5800,Z2007,Z2007⟩,⟨Z2885,(R Z6838 u89 89),Z2885,Z2885⟩⟩,⟨⟨Z334,Z3880,(R Z7601 u83 83),Z334⟩,⟨(R u96 Z1444 96),Z4698,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z3088,(R (R Z7040 u74 74) u83 83),Z3088,Z3088⟩⟩,⟨⟨Z621,Z4134,(R Z7710 u89 89),Z621⟩,⟨(R u96 Z1602 96),Z4945,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R Z6456 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7154 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4314,Z7850,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z5417,Z1844,Z1844⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6734 u82 82),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3514,(R (R Z7272 u74 74) u105 105),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z3762,(R (R Z7521 u82 82) u89 89),Z187⟩,⟨(R u9 Z1260 9),Z4536,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2026,Z5870,Z2026,Z2026⟩,⟨Z2962,Z6886,Z2962,Z2962⟩⟩,⟨⟨Z379,Z3998,(R (R Z7633 u85 85) u89 89),Z379⟩,⟨Z1484,Z4742,Z1484,Z1484⟩,⟨Z2242,(R (R Z6206 u74 74) u105 105),Z2242,Z2242⟩,⟨Z3118,Z7081,Z3118,Z3118⟩⟩,⟨⟨Z664,Z4186,(R Z7732 u89 89),Z664⟩,⟨(R u32 Z1639 32),Z5070,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),(R Z6528 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3341,Z3341⟩⟩,⟨⟨Z1035,Z4354,Z1035,Z1035⟩,⟨Z1864,Z5538,Z1864,Z1864⟩,⟨(R u118 Z2762 118),(R Z6754 u74 74),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3572,(R Z7410 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z267,Z3824,(R Z7545 u82 82),Z267⟩,⟨Z1328,Z4586,Z1328,Z1328⟩,⟨(R u112 Z2061 112),Z6020,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,(R Z6911 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4050,(R Z7657 u85 85),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1523 32),Z4818,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6348,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3165,(R Z7103 u83 83),Z3165,Z3165⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4234,Z7768,(R (R Z723 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5202,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2460 48),Z6592,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3432,(R (R Z7221 u74 74) u83 83),Z3432,Z3432⟩⟩,⟨⟨(R Z1119 u54 54),Z4402,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1923,Z5583,Z1923,Z1923⟩,⟨Z2797,(R Z6796 u82 82),Z2797,Z2797⟩,⟨Z3639,(R Z7435 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z295,Z3860,(R (R Z7570 u83 83) u85 85),Z295⟩,⟨(R Z1385 u11 11),Z4642,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2104 u33 33),Z6100,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3052,(R (R Z6985 u89 89) u105 105),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z548 75),Z4084,(R (R Z7690 u89 89) u105 105),(R u75 Z548 75)⟩,⟨(R u96 Z1561 96),Z4917,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,(R Z6397 u82 82),Z2315,Z2315⟩,⟨Z3236,(R (R Z7121 u89 89) u105 105),Z3236,Z3236⟩⟩,⟨⟨Z774,Z4272,Z7804,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5339,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),Z6664,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R (R Z7244 u74 74) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1173,Z4444,Z1173,Z1173⟩,⟨(R u118 Z1966 118),Z5728,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2846,(R Z6816 u83 83),Z2846,Z2846⟩,⟨Z3670,Z7466,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3722,(R (R Z7508 u82 82) u85 85),Z161⟩,⟨(R u96 Z1232 96),Z4506,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z5816,Z2014,Z2014⟩,⟨(R u49 Z2901 49),Z6850,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z342,Z3884,(R Z7609 u83 83),Z342⟩,⟨(R u96 Z1451 96),Z4710,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2206,(R (R Z6177 u74 74) u82 82),Z2206,Z2206⟩,⟨Z3099,(R Z7049 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u9 Z630 9),Z4146,(R (R Z7715 u89 89) u105 105),(R u9 Z630 9)⟩,⟨(R u96 Z1606 96),Z5014,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R Z6472 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7159,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z990,Z4326,Z990,Z990⟩,⟨Z1848,Z5432,Z1848,Z1848⟩,⟨(R u49 Z2692 49),Z6738,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3521,(R (R Z7277 u74 74) u105 105),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3767,(R Z7527 u82 82),(R Z191 u67 67)⟩,⟨(R u9 Z1270 9),Z4550,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2030,Z5946,Z2030,Z2030⟩,⟨(R Z2970 u50 50),(R Z6890 u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z385,Z4010,(R (R Z7639 u85 85) u89 89),Z385⟩,⟨Z1490,Z4751,Z1490,Z1490⟩,⟨(R u48 Z2249 48),(R Z6221 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3125,(R Z7085 u82 82),Z3125,Z3125⟩⟩,⟨⟨(R Z670 u73 73),Z4196,Z7740,(R Z670 u73 73)⟩,⟨(R u96 Z1645 96),Z5158,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z6536,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,(R (R Z7206 u74 74) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4370,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1868,Z5548,Z1868,Z1868⟩,⟨(R u118 Z2776 118),(R Z6760 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3596,(R Z7419 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z276,Z3828,(R (R Z7550 u82 82) u105 105),Z276⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4598,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2070 112),(R Z6036 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3015,(R Z6934 u85 85),Z3015,Z3015⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4058,(R Z7665 u85 85),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1533 32),Z4900,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R (R Z6357 u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u54 54),(R (R Z7107 u85 85) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z747 u11 11),Z4246,Z7774,(R Z747 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5236,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),Z6613,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1148,Z4414,Z1148,Z1148⟩,⟨Z1931,Z5606,Z1931,Z1931⟩,⟨Z2816,(R Z6800 u82 82),Z2816,Z2816⟩,⟨Z3645,(R Z7442 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z299,Z3864,(R (R Z7580 u83 83) u89 89),Z299⟩,⟨Z1413,Z4654,Z1413,Z1413⟩,⟨Z2145,(R Z6120 u83 83),Z2145,Z2145⟩,⟨Z3066,(R Z6990 u89 89),Z3066,Z3066⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4096,(R Z7696 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z4923,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R (R Z6404 u83 83) u85 85),Z2335,Z2335⟩,⟨Z3251,(R Z7126 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4280,Z7815,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5372,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2628,Z6692,Z2628,Z2628⟩,⟨Z3491,(R Z7248 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4454,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1978,Z5744,Z1978,Z1978⟩,⟨(R Z2864 u54 54),(R Z6820 u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3675,Z7475,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R (R (R Z7490 u82 82) u83 83) u89 89),(R u65 Z23 65)⟩,⟨(R u32 Z1203 32),Z4470,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z5764,Z1993,Z1993⟩,⟨(R u118 Z2870 118),(R Z6830 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z320,Z3873,(R (R Z7586 u83 83) u89 89),Z320⟩,⟨(R u32 Z1424 32),Z4670,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,Z6132,Z2176,Z2176⟩,⟨Z3077,(R Z7018 u105 105),Z3077,Z3077⟩⟩,⟨⟨(R Z590 u11 11),Z4114,(R Z7702 u89 89),(R Z590 u11 11)⟩,⟨(R u32 Z1579 32),Z4930,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2343 u105 105) u110 110),(R Z6428 u83 83),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3256,Z7139,Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4294,(R Z7822 u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1820,Z5393,Z1820,Z1820⟩,⟨(R (R Z2651 u50 50) u51 51),Z6713,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3500,(R Z7256 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z180,Z3739,(R (R Z7513 u82 82) u89 89),Z180⟩,⟨(R u96 Z1242 96),Z4520,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z5833,Z2019,Z2019⟩,⟨(R u49 Z2910 49),Z6870,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R Z352 u67 67),Z3978,(R Z7620 u83 83),(R Z352 u67 67)⟩,⟨Z1463,Z4730,Z1463,Z1463⟩,⟨(R u75 Z2224 75),(R (R Z6190 u74 74) u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3105,(R Z7071 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z648,Z4162,(R Z7721 u89 89),Z648⟩,⟨(R u32 Z1629 32),Z5057,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),(R Z6501 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3322,Z7170,Z3322,Z3322⟩⟩,⟨⟨Z999,Z4336,Z999,Z999⟩,⟨Z1854,Z5492,Z1854,Z1854⟩,⟨(R u49 Z2700 49),Z6744,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3536,(R Z7288 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3793,(R Z7535 u82 82),(R u65 Z231 65)⟩,⟨Z1312,Z4562,Z1312,Z1312⟩,⟨(R u48 Z2041 48),(R Z5980 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2991,Z6899,Z2991,Z2991⟩⟩,⟨⟨Z395,Z4024,(R (R Z7645 u85 85) u105 105),Z395⟩,⟨(R Z1516 u85 85),Z4773,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),Z6313,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,(R Z7091 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z694,Z4210,(R Z7752 u105 105),Z694⟩,⟨(R u96 Z1651 96),Z5173,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6557,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,(R (R Z7212 u74 74) u82 82),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4384,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1879,Z5562,Z1879,Z1879⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6781 u85 85),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3617,(R Z7425 u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z287,Z3842,(R Z7556 u82 82),Z287⟩,⟨Z1360,Z4614,Z1360,Z1360⟩,⟨Z2079,Z6064,Z2079,Z2079⟩,⟨Z3032,(R Z6955 u82 82),Z3032,Z3032⟩⟩,⟨⟨(R u9 Z469 9),Z4068,(R Z7676 u85 85),(R u9 Z469 9)⟩,⟨(R u96 Z1548 96),Z4907,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,(R Z6372 u82 82),Z2304,Z2304⟩,⟨(R Z3207 u110 110),(R Z7114 u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u75 Z763 75),Z4258,Z7783,(R u75 Z763 75)⟩,⟨(R Z1759 u114 114),Z5312,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2475 112),(R Z6632 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3455,(R (R Z7235 u74 74) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z1159,Z4428,Z1159,Z1159⟩,⟨(R u118 Z1953 118),Z5658,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2833,(R Z6808 u83 83),Z2833,Z2833⟩,⟨Z3656,Z7452,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3710,(R (R Z7497 u82 82) u83 83),(R u65 Z62 65)⟩,⟨(R u32 Z1212 32),Z4482,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2002,Z5788,Z2002,Z2002⟩,⟨(R u118 Z2878 118),(R Z6835 u89 89),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z328,Z3877,(R Z7594 u83 83),Z328⟩,⟨(R u32 Z1431 32),Z4686,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2186 u74 74) u105 105),Z6148,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3082,Z7023,Z3082,Z3082⟩⟩,⟨⟨(R u75 Z601 75),Z4126,(R Z7706 u89 89),(R u75 Z601 75)⟩,⟨(R u96 Z1599 96),Z4937,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),(R (R Z6449 u85 85) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3261,Z7146,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4306,(R Z7832 u105 105),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5410,Z1834,Z1834⟩,⟨Z2673,(R Z6720 u89 89),Z2673,Z2673⟩,⟨Z3506,(R (R Z7265 u74 74) u105 105),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3759,(R (R Z7518 u82 82) u89 89),Z184⟩,⟨Z1250,Z4528,Z1250,Z1250⟩,⟨Z2023,Z5864,Z2023,Z2023⟩,⟨Z2952,Z6878,Z2952,Z2952⟩⟩,⟨⟨Z375,Z3988,(R Z7629 u83 83),Z375⟩,⟨Z1477,Z4736,Z1477,Z1477⟩,⟨(R u75 Z2234 75),(R Z6197 u74 74),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3112,Z7076,Z3112,Z3112⟩⟩,⟨⟨Z658,Z4174,(R Z7729 u89 89),Z658⟩,⟨(R u32 Z1634 32),Z5065,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),(R Z6512 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z7198 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z1014,Z4346,Z1014,Z1014⟩,⟨Z1859,Z5518,Z1859,Z1859⟩,⟨(R u113 Z2718 113),(R (R Z6750 u74 74) u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3566,(R Z7403 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z261,Z3820,(R Z7540 u82 82),Z261⟩,⟨Z1316,Z4574,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z6000,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6906 u74 74) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z403,Z4038,(R Z7650 u85 85),Z403⟩,⟨(R u32 Z1520 32),Z4782,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6320,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u121 121),(R Z7098 u83 83),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4222,Z7758,(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1657 96),Z5197,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6572,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,(R (R Z7217 u74 74) u83 83),Z3395,Z3395⟩⟩,⟨⟨Z1100,Z4394,Z1100,Z1100⟩,⟨Z1899,Z5569,Z1899,Z1899⟩,⟨Z2791,(R (R Z6793 u82 82) u83 83),Z2791,Z2791⟩,⟨Z3632,(R Z7432 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z291,Z3855,(R Z7565 u82 82),Z291⟩,⟨Z1375,Z4630,Z1375,Z1375⟩,⟨(R u9 Z2096 9),Z6077,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6981 u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z478,Z4078,(R Z7685 u85 85),Z478⟩,⟨(R u96 Z1558 96),Z4913,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,(R Z6388 u82 82),Z2312,Z2312⟩,⟨Z3233,(R Z7118 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u75 Z767 75),Z4266,(R Z7799 u105 105),(R u75 Z767 75)⟩,⟨(R Z1763 u114 114),Z5332,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6648 u105 105),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3462,(R (R Z7240 u74 74) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1164,Z4436,Z1164,Z1164⟩,⟨(R u118 Z1960 118),Z5707,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2838 u115 115),(R Z6812 u83 83),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3663,Z7459,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3718,(R (R Z7503 u82 82) u85 85),Z158⟩,⟨(R u32 Z1219 32),Z4496,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2009,Z5810,Z2009,Z2009⟩,⟨Z2891,(R Z6841 u105 105),Z2891,Z2891⟩⟩,⟨⟨Z335,Z3881,(R Z7603 u83 83),Z335⟩,⟨(R u96 Z1445 96),Z4702,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2191,Z6159,Z2191,Z2191⟩,⟨Z3092,(R (R Z7041 u74 74) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z622,Z4136,(R Z7711 u89 89),Z622⟩,⟨(R u96 Z1603 96),Z4946,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R Z6460 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7155 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4318,Z7851,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z5423,Z1845,Z1845⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6735 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3515,(R (R Z7274 u74 74) u105 105),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3763,(R Z7522 u82 82),(R Z188 u67 67)⟩,⟨(R u9 Z1264 9),Z4538,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2027,Z5871,Z2027,Z2027⟩,⟨Z2965,(R Z6887 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z380,Z4002,(R (R Z7634 u85 85) u89 89),Z380⟩,⟨Z1485,Z4743,Z1485,Z1485⟩,⟨(R u48 Z2243 48),(R Z6209 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3120,(R (R Z7082 u82 82) u83 83),Z3120,Z3120⟩⟩,⟨⟨(R Z665 u73 73),Z4190,(R Z7734 u105 105),(R Z665 u73 73)⟩,⟨(R u32 Z1642 32),Z5072,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z6532 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,(R (R (R Z7203 u74 74) u82 82) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4358,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1865,Z5541,Z1865,Z1865⟩,⟨(R u118 Z2770 118),(R Z6755 u74 74),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3589,(R (R Z7412 u83 83) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3825,(R (R Z7546 u82 82) u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨Z1329,Z4590,Z1329,Z1329⟩,⟨(R u112 Z2064 112),Z6028,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,(R Z6913 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4052,(R Z7659 u85 85),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1530 32),Z4825,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),(R (R Z6349 u82 82) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3180 u54 54),(R Z7104 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z724,Z4236,(R Z7769 u105 105),Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5203,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),Z6600,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,(R (R Z7223 u74 74) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u118 Z1137 118),Z4404,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1924,Z5585,Z1924,Z1924⟩,⟨Z2807,(R Z6797 u82 82),Z2807,Z2807⟩,⟨Z3641,(R Z7436 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z296,Z3861,(R (R (R Z7571 u83 83) u85 85) u105 105),Z296⟩,⟨(R u75 Z1396 75),Z4646,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2136,(R Z6104 u74 74),Z2136,Z2136⟩,⟨Z3054,(R Z6986 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R u75 Z557 75),Z4086,(R Z7691 u89 89),(R u75 Z557 75)⟩,⟨Z1570,Z4920,Z1570,Z1570⟩,⟨Z2316,(R Z6398 u82 82),Z2316,Z2316⟩,⟨Z3248,(R Z7122 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z777,Z4274,Z7806,Z777⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5346,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2517 113),Z6665,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7245 u74 74) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1184,Z4446,Z1184,Z1184⟩,⟨(R u118 Z1969 118),Z5730,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2847,(R Z6817 u83 83),Z2847,Z2847⟩,⟨Z3671,Z7467,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3724,(R (R Z7509 u82 82) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z4510,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2015,Z5828,Z2015,Z2015⟩,⟨(R u49 Z2902 49),Z6852,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z346,Z3885,(R Z7611 u83 83),Z346⟩,⟨(R u96 Z1452 96),Z4714,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2211 u11 11),(R (R Z6180 u74 74) u82 82),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3100,(R Z7050 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u9 Z631 9),Z4148,(R (R Z7716 u89 89) u105 105),(R u9 Z631 9)⟩,⟨(R u96 Z1607 96),Z5028,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),(R Z6480 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7161,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z991,Z4328,Z991,Z991⟩,⟨Z1850,Z5436,Z1850,Z1850⟩,⟨(R u49 Z2693 49),Z6739,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3524,(R Z7279 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3769,(R Z7528 u82 82),(R Z192 u67 67)⟩,⟨(R u9 Z1273 9),Z4552,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u48 Z2032 48),Z5955,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2971 u50 50),Z6892,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z386,Z4012,(R (R Z7640 u85 85) u89 89),Z386⟩,⟨Z1502,Z4768,Z1502,Z1502⟩,⟨(R u48 Z2253 48),(R Z6224 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3131,(R Z7086 u82 82),Z3131,Z3131⟩⟩,⟨⟨Z671,Z4198,(R Z7741 u105 105),Z671⟩,⟨(R u96 Z1647 96),Z5160,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6540,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,(R (R Z7207 u74 74) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z1040 u83 83),Z4372,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1869,Z5550,Z1869,Z1869⟩,⟨(R u118 Z2780 118),(R Z6761 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3613,(R Z7421 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z277,Z3829,(R (R Z7551 u82 82) u105 105),Z277⟩,⟨(R (R Z1355 u82 82) u89 89),Z4602,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),(R Z6057 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,(R Z6935 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4060,(R Z7666 u85 85),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1534 32),Z4903,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,(R (R Z6359 u82 82) u89 89),Z2292,Z2292⟩,⟨(R u118 Z3189 118),(R Z7108 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z748,Z4248,Z7775,Z748⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5237,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z6616,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3439,(R (R Z7228 u74 74) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z1149,Z4418,Z1149,Z1149⟩,⟨(R Z1945 u54 54),Z5624,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2821,(R Z6802 u82 82),Z2821,Z2821⟩,⟨Z3647,(R Z7443 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z300,Z3866,(R (R (R Z7581 u83 83) u89 89) u105 105),Z300⟩,⟨(R u32 Z1414 32),Z4656,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2146,(R Z6123 u85 85),Z2146,Z2146⟩,⟨Z3067,(R Z6991 u89 89),Z3067,Z3067⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4098,(R Z7697 u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),Z4924,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R Z6412 u83 83),Z2336,Z2336⟩,⟨Z3252,(R Z7127 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4282,Z7817,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5374,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2645,Z6696,Z2645,Z2645⟩,⟨Z3493,(R (R Z7250 u74 74) u105 105),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4458,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1989,Z5746,Z1989,Z1989⟩,⟨Z2865,(R Z6823 u85 85),Z2865,Z2865⟩,⟨Z3677,Z7484,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3703,(R (R Z7491 u82 82) u83 83),(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z4474,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1996,Z5765,Z1996,Z1996⟩,⟨Z2872,(R Z6831 u89 89),Z2872,Z2872⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3874,(R (R Z7590 u83 83) u105 105),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z4674,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2183 u105 105) u110 110),Z6136,(R (R Z2183 u105 105) u110 110),(R (R Z2183 u105 105) u110 110)⟩,⟨Z3078,(R Z7019 u105 105),Z3078,Z3078⟩⟩,⟨⟨Z591,Z4118,(R Z7703 u89 89),Z591⟩,⟨(R u32 Z1580 32),Z4931,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6433 u83 83),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3258,Z7141,Z3258,Z3258⟩⟩,⟨⟨Z894,Z4296,(R Z7827 u105 105),Z894⟩,⟨Z1821,Z5394,Z1821,Z1821⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6714 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3501,(R (R Z7258 u74 74) u105 105),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z181,Z3741,(R (R Z7514 u82 82) u89 89),Z181⟩,⟨(R u96 Z1244 96),Z4522,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2020,Z5836,Z2020,Z2020⟩,⟨(R u49 Z2911 49),Z6871,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z353,Z3982,(R Z7621 u83 83),Z353⟩,⟨Z1466,Z4732,Z1466,Z1466⟩,⟨(R u75 Z2225 75),(R (R Z6191 u74 74) u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3106,Z7073,Z3106,Z3106⟩⟩,⟨⟨Z652,Z4164,(R Z7722 u89 89),Z652⟩,⟨(R u32 Z1630 32),Z5058,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),(R Z6504 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,Z7172,Z3326,Z3326⟩⟩,⟨⟨Z1001,Z4338,Z1001,Z1001⟩,⟨Z1856,Z5508,Z1856,Z1856⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6745,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3540,(R Z7290 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3794,(R Z7536 u82 82),(R u65 Z233 65)⟩,⟨Z1313,Z4564,Z1313,Z1313⟩,⟨(R u48 Z2044 48),(R Z5984 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6903 u74 74) u82 82),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z398,Z4026,(R Z7646 u85 85),Z398⟩,⟨(R (R Z1517 u85 85) u89 89),Z4777,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z6315,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3152 u121 121),(R Z7092 u82 82),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z695,Z4212,(R Z7753 u105 105),Z695⟩,⟨(R u96 Z1652 96),Z5176,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z6560,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R (R Z7213 u74 74) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4386,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5563,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6784,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3618,(R Z7426 u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z288,Z3843,(R Z7561 u82 82),Z288⟩,⟨Z1362,Z4618,Z1362,Z1362⟩,⟨Z2084,Z6065,Z2084,Z2084⟩,⟨Z3035,(R Z6956 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z471,Z4070,(R Z7682 u85 85),Z471⟩,⟨(R u96 Z1549 96),Z4910,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,(R (R Z6373 u82 82) u105 105),Z2305,Z2305⟩,⟨Z3211,(R Z7115 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z764,Z4260,Z7785,Z764⟩,⟨Z1760,Z5321,Z1760,Z1760⟩,⟨(R u112 Z2481 112),(R Z6640 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,(R (R Z7236 u74 74) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z1160,Z4430,Z1160,Z1160⟩,⟨Z1954,Z5661,Z1954,Z1954⟩,⟨(R Z2834 u115 115),(R Z6809 u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3658,Z7453,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3713,(R (R Z7498 u82 82) u83 83),(R u65 Z65 65)⟩,⟨(R u32 Z1215 32),Z4486,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z5795,Z2004,Z2004⟩,⟨(R u118 Z2879 118),(R Z6836 u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z329,Z3878,(R Z7595 u83 83),Z329⟩,⟨(R u32 Z1432 32),Z4690,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u110 110),Z6153,(R (R (R Z2187 u74 74) u105 105) u110 110),(R (R (R Z2187 u74 74) u105 105) u110 110)⟩,⟨Z3086,Z7025,Z3086,Z3086⟩⟩,⟨⟨(R Z617 u74 74),Z4128,(R Z7708 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),Z4943,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),(R (R Z6450 u85 85) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3262,Z7148,Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4310,Z7837,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1840,Z5411,Z1840,Z1840⟩,⟨Z2674,Z6725,Z2674,Z2674⟩,⟨Z3508,(R Z7268 u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z185,Z3760,(R (R Z7519 u82 82) u89 89),Z185⟩,⟨Z1255,Z4530,Z1255,Z1255⟩,⟨Z2024,Z5866,Z2024,Z2024⟩,⟨Z2958,Z6879,Z2958,Z2958⟩⟩,⟨⟨Z377,Z3990,(R Z7631 u83 83),Z377⟩,⟨Z1481,Z4737,Z1481,Z1481⟩,⟨(R u75 Z2235 75),(R Z6200 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3115,Z7078,Z3115,Z3115⟩⟩,⟨⟨Z659,Z4178,(R Z7730 u89 89),Z659⟩,⟨(R u32 Z1637 32),Z5067,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2408 48),(R Z6520 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7199 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z1015,Z4350,Z1015,Z1015⟩,⟨Z1860,Z5534,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R (R Z6751 u74 74) u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3568,(R (R Z7404 u82 82) u105 105),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z262,Z3821,(R Z7542 u82 82),Z262⟩,⟨Z1317,Z4578,Z1317,Z1317⟩,⟨(R u48 Z2050 48),Z6005,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6907 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z404,Z4042,(R Z7651 u85 85),Z404⟩,⟨(R u32 Z1521 32),Z4793,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z6324 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z7099 u83 83),Z3158,Z3158⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4226,Z7763,(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1658 96),Z5198,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z6580,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R (R Z7218 u74 74) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z1101,Z4396,Z1101,Z1101⟩,⟨Z1920,Z5581,Z1920,Z1920⟩,⟨Z2795,(R (R Z6794 u82 82) u85 85),Z2795,Z2795⟩,⟨Z3633,(R Z7433 u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z293,Z3858,(R (R (R Z7567 u83 83) u85 85) u89 89),Z293⟩,⟨Z1378,Z4634,Z1378,Z1378⟩,⟨(R u9 Z2099 9),Z6080,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z6983 u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u75 Z544 75),Z4080,(R Z7688 u89 89),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z4915,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,(R Z6389 u82 82),Z2313,Z2313⟩,⟨Z3234,(R Z7119 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z768 75),Z4268,(R Z7801 u105 105),(R u75 Z768 75)⟩,⟨Z1765,Z5336,Z1765,Z1765⟩,⟨(R u49 Z2499 49),(R Z6652 u105 105),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3463,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3463,Z3463⟩⟩,⟨⟨Z1167,Z4438,Z1167,Z1167⟩,⟨(R u118 Z1962 118),Z5724,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2839 u115 115),(R Z6814 u83 83),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3665,Z7460,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3719,(R (R (R Z7505 u82 82) u85 85) u105 105),Z159⟩,⟨(R u32 Z1221 32),Z4498,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z5813,Z2010,Z2010⟩,⟨(R u49 Z2895 49),Z6842,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z336,Z3882,(R (R Z7605 u83 83) u105 105),Z336⟩,⟨(R u96 Z1446 96),Z4706,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z6168,Z2200,Z2200⟩,⟨Z3093,(R (R Z7042 u74 74) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u9 Z624 9),Z4138,(R (R Z7712 u89 89) u105 105),(R u9 Z624 9)⟩,⟨(R u96 Z1604 96),Z4951,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R Z6464 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7156 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4320,Z7852,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z5427,Z1846,Z1846⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6736 u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3517,(R (R Z7275 u74 74) u105 105),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3764,(R (R Z7524 u82 82) u105 105),(R Z189 u67 67)⟩,⟨(R u9 Z1266 9),Z4542,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨(R Z2967 u50 50),(R Z6888 u83 83),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z382,Z4006,(R (R Z7635 u85 85) u89 89),Z382⟩,⟨Z1486,Z4746,Z1486,Z1486⟩,⟨(R u48 Z2247 48),(R Z6212 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,(R (R Z7083 u82 82) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R Z666 u73 73),Z4192,Z7735,(R Z666 u73 73)⟩,⟨(R u96 Z1643 96),Z5107,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z6533,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4362,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1866,Z5543,Z1866,Z1866⟩,⟨(R u118 Z2774 118),(R (R Z6757 u74 74) u105 105),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3591,(R Z7415 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3826,(R (R Z7548 u82 82) u105 105),(R (R Z272 u2 2) u5 5)⟩,⟨Z1330,Z4594,Z1330,Z1330⟩,⟨(R u112 Z2065 112),Z6029,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R Z6914 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4054,(R (R Z7660 u85 85) u105 105),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1531 32),Z4875,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R (R Z6352 u82 82) u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,(R Z7105 u83 83),Z3181,Z3181⟩⟩,⟨⟨(R Z745 u11 11),Z4238,Z7770,(R Z745 u11 11)⟩,⟨Z1712,Z5206,Z1712,Z1712⟩,⟨(R u48 Z2464 48),(R Z6604 u105 105),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3434,(R (R Z7224 u74 74) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u118 Z1141 118),Z4406,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1925,Z5586,Z1925,Z1925⟩,⟨(R Z2810 u51 51),(R Z6798 u82 82),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3642,(R (R Z7437 u89 89) u105 105),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z297,Z3862,(R (R Z7578 u83 83) u89 89),Z297⟩,⟨(R u75 Z1405 75),Z4650,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2138,Z6111,Z2138,Z2138⟩,⟨Z3055,(R Z6988 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4090,(R Z7694 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1572,Z4921,Z1572,Z1572⟩,⟨Z2318,(R Z6400 u82 82),Z2318,Z2318⟩,⟨Z3249,(R Z7124 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4276,Z7812,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5368,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2520 113),Z6668,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,(R (R Z7246 u74 74) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z1194,Z4450,Z1194,Z1194⟩,⟨(R Z1972 u110 110),Z5731,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2861 u54 54),(R (R Z6818 u85 85) u89 89),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3672,(R Z7470 u105 105),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3733,(R (R Z7510 u82 82) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z4514,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z5830,Z2016,Z2016⟩,⟨(R u49 Z2904 49),Z6857,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z347 u67 67),Z3886,(R (R Z7615 u83 83) u105 105),(R Z347 u67 67)⟩,⟨(R u96 Z1456 96),Z4718,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2212 u11 11),(R (R Z6185 u74 74) u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3101,(R Z7068 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z634,Z4150,(R (R Z7717 u89 89) u105 105),Z634⟩,⟨(R u96 Z1608 96),Z5035,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R Z6484 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7167,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z992,Z4330,Z992,Z992⟩,⟨Z1851,Z5441,Z1851,Z1851⟩,⟨(R u49 Z2694 49),Z6740,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3525,(R Z7280 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R Z7529 u82 82),(R u65 Z221 65)⟩,⟨(R Z1276 u17 17),Z4554,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2035 48),(R Z5964 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,(R Z6894 u105 105),Z2984,Z2984⟩⟩,⟨⟨Z389,Z4014,(R (R Z7641 u85 85) u89 89),Z389⟩,⟨Z1508,Z4769,Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R Z6293 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,(R Z7087 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z676,Z4200,Z7747,Z676⟩,⟨(R u96 Z1648 96),Z5163,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6541 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,(R (R (R Z7208 u74 74) u82 82) u105 105),Z3380,Z3380⟩⟩,⟨⟨(R Z1041 u82 82),Z4374,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1870,Z5555,Z1870,Z1870⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6762 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3614,(R Z7422 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z281,Z3830,(R Z7553 u82 82),Z281⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4604,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2073 112),(R Z6059 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3021 u51 51),(R Z6939 u105 105),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z462 9),Z4062,(R (R Z7670 u85 85) u105 105),(R u9 Z462 9)⟩,⟨(R u32 Z1535 32),Z4904,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R Z6361 u82 82),Z2295,Z2295⟩,⟨Z3191,(R Z7109 u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z749 u11 11),Z4250,(R Z7778 u105 105),(R Z749 u11 11)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5239,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6620,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R (R Z7229 u74 74) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z1151,Z4422,Z1151,Z1151⟩,⟨(R Z1948 u54 54),Z5636,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2822,(R Z6803 u82 82),Z2822,Z2822⟩,⟨Z3649,Z7445,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z308,Z3868,(R (R Z7582 u83 83) u89 89),Z308⟩,⟨(R u32 Z1418 32),Z4658,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2156,(R Z6124 u85 85),Z2156,Z2156⟩,⟨Z3073,Z7005,Z3073,Z3073⟩⟩,⟨⟨Z565,Z4102,(R (R Z7698 u89 89) u105 105),Z565⟩,⟨(R u32 Z1576 32),Z4926,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R Z6416 u83 83),Z2337,Z2337⟩,⟨Z3253,Z7131,Z3253,Z3253⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4286,(R Z7819 u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5383,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2646,Z6700,Z2646,Z2646⟩,⟨Z3495,(R Z7251 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R Z1198 u85 85),Z4462,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1990,Z5748,Z1990,Z1990⟩,⟨(R Z2866 u54 54),(R Z6825 u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3680,Z7485,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41908 ok41908)
