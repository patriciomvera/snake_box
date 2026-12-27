import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39266 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3522881) (lf 9932668948) (lf 2113540)) (node (lf 1324087980348211239) (lf 7822347312344609701912) (lf 9224263834251578359834) (lf 1324087980348211239)) (node (lf 8486466157489704943750) (lf 9297996778346138517550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925349) (lf 1157540562485264398) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3424633) (lf 950340) (lf 13624270987)) (node (lf 130303739125925) (lf 9297996768450533867548) (lf 891806189405896746) (lf 130303739125925)) (node (lf 122609439695047) (lf 8855419040162426601526) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298226494919463764140) (lf 1044925284308811812) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519248516) (lf 7895909104260166680592) (lf 891790796243107854) (lf 954862087519248516)) (node (lf 1499287) (lf 9150485867354883948574) (lf 8560235117180634153034) (lf 1499287)) (node (lf 47834326425623) (lf 1117004866230616140) (lf 47834326425623) (lf 47834326425623)) (node (lf 138555311210682) (lf 111058459639841) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 10478020867438799962132) (lf 6862900447727854010392) (lf 8707610882799672016918) (lf 10478020867438799962132)) (node (lf 8523341883) (lf 918826691416653864) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 88519813791752) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 6051225685288554807304) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3539273) (lf 10067279894) (lf 11074084997)) (node (lf 1384489) (lf 6420178592157042720796) (lf 6272640672762163413028) (lf 1384489)) (node (lf 1044953874766045320) (lf 8043708253324154880046) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1908841) (lf 141297176838164) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 3441023) (lf 129756465823826) (lf 113809185431691)) (node (lf 91277957943850287122137102) (lf 6420223629252828135454) (lf 909820590599782442) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 8855364999165921312826) (lf 7583965257) (lf 7583965257)) (node (lf 140753663525072) (lf 141298385141798) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 819742003801809030) (lf 6346436645261274316816) (lf 909805197839646734) (lf 819742003801809030)) (node (lf 12416622761) (lf 8043555127638289121320) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 9150566961834990714964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 1126027460996972648) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 34636696870935) (lf 7379454317788934766616) (lf 8560181045397803286550) (lf 34636696870935)) (node (lf 499769) (lf 9298275998224501112872) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 11007172644) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 7748398197666958622728) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541129293829) (lf 3490133) (lf 111061680865316) (lf 22541129293829)) (node (lf 828755251310133384) (lf 6862945485923151052828) (lf 945846087204765732) (lf 828755251310133384)) (node (lf 8634058123378647646346) (lf 981880384734838830) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150666052579048063144) (lf 1157533965952270358) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842271574514024582) (lf 981891931620196380) (lf 675618013994729486) (lf 7600842271574514024582)) (node (lf 12550856885) (lf 6862972508620426952734) (lf 1125993373519216682) (lf 12550856885)) (node (lf 6107603027) (lf 9298276008120105762874) (lf 6107603027) (lf 6107603027)) (node (lf 16711999671) (lf 111055641018401) (lf 16711999671) (lf 16711999671))) (node (node (lf 7969714099905612644488) (lf 9297996761853464100880) (lf 9224110708565712601108) (lf 7969714099905612644488)) (node (lf 12819325083) (lf 7822230227550390878248) (lf 12819325083) (lf 12819325083)) (node (lf 16711885013) (lf 1080983765792981082) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 90169080578056) (lf 3195139) (lf 3195139))) (node (node (lf 270365) (lf 7600842268271616311320) (lf 7453223280784909303834) (lf 270365)) (node (lf 2105529) (lf 7822320301741961707564) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 14093533217) (lf 14967038159) (lf 14967038159)) (node (lf 3424553) (lf 9224263824355973709832) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110510650499205) (lf 3244397) (lf 137450094542886) (lf 110510650499205)) (node (lf 129204227498123) (lf 8855220867485170778140) (lf 1125990074984284196) (lf 129204227498123)) (node (lf 129757137707210) (lf 8855419039062914973748) (lf 129757137707210) (lf 129757137707210)) (node (lf 1639371844329504812) (lf 945840592800858138) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801187861) (lf 6862873421732043227152) (lf 738668411999256590) (lf 46732801187861)) (node (lf 12148056213) (lf 8043600158137004769310) (lf 129749754937412) (lf 12148056213)) (node (lf 102762089264516544363790356) (lf 9298239987019668127816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153058409375531192) (lf 1157540566243360838) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102814874558603) (lf 6641530511643681980440) (lf 6051225692985136201750) (lf 102814874558603)) (node (lf 8389107757) (lf 8043618178033072422952) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 725162012505718792) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178761) (lf 639585918440816648) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 8043600154838469885976) (lf 765696606833295386) (lf 95119098552453)) (node (lf 1468220762757857351) (lf 9150666019036560490540) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 16778535034) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 1125974681821544456) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 127553281785876) (lf 1138823)) (node (lf 100617059377319) (lf 9150512885654113337368) (lf 945840591928442906) (lf 100617059377319)) (node (lf 57729259986953) (lf 7822320302841473335342) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1157554856136638478) (lf 1925315) (lf 1925315))) (node (node (lf 909820593553129611) (lf 3539321) (lf 127556637229126) (lf 909820593553129611)) (node (lf 1062952877763674276) (lf 900805695837372444) (lf 93465870893098) (lf 1062952877763674276)) (node (lf 999913480378728646) (lf 1116992771602710582) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129856700463) (lf 141298250973220) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447000599) (lf 6346391609265000529936) (lf 78072708104206) (lf 47832447000599)) (node (lf 3825655861) (lf 8855364983772758523934) (lf 111058459934794) (lf 3825655861)) (node (lf 119311441748167) (lf 8855401038958056620110) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1044950573076250706) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958036) (lf 7822131139562495524888) (lf 7748398205363540017174) (lf 10478164998020239958036)) (node (lf 4228243487) (lf 9298086847040151207976) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 9529729038) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 8559982879317617229832) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 108861986488346) (lf 10134560903)) (node (lf 57727112241189) (lf 7526983236581629083676) (lf 7748380198661611896868) (lf 57727112241189)) (node (lf 181424653697099) (lf 927837189206294574) (lf 181424653697099) (lf 181424653697099)) (node (lf 66527500509225) (lf 909808493555621908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198713999) (lf 878285499884830736) (lf 129757942218856) (lf 113811198713999)) (node (lf 855780147877691534) (lf 7379454321087469649950) (lf 8707809052178392956970) (lf 855780147877691534)) (node (lf 14027448521) (lf 8043735281518988918842) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 141298653233194) (lf 958547) (lf 958547))) (node (node (lf 963870386419851398) (lf 7527046280379342618640) (lf 945833994858676238) (lf 963870386419851398)) (node (lf 16711622825) (lf 6862972514117985091624) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 9298276022413756923988) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 141303082811500) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52231030431771) (lf 7895963151853741735960) (lf 909809595483504662) (lf 52231030431771)) (node (lf 466993) (lf 7527055302971760164908) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 11408850977) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 765686711228645384) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 11006754852) (lf 40134926016521)) (node (lf 1044936279962452104) (lf 8043537106642709839900) (lf 7748524313849688014884) (lf 1044936279962452104)) (node (lf 51132458688581) (lf 9298276001523035996206) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 141297311449110) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090458612408334) (lf 954870333990141982) (lf 7305604285601620901902) (lf 10035389090458612408334)) (node (lf 1482805) (lf 7822203200455068467230) (lf 108859436351556) (lf 1482805)) (node (lf 981902380739748034) (lf 918844283602698312) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16644882614) (lf 127554154201156) (lf 16644882614) (lf 16644882614))) (node (node (lf 1269787) (lf 7896107262643771342864) (lf 765693308298412052) (lf 1269787)) (node (lf 16845856923) (lf 810740300359565352) (lf 16845856923) (lf 16845856923)) (node (lf 16711884953) (lf 9298276037806919712880) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 108860778528776) (lf 3260675) (lf 3260675))) (node (node (lf 1319069) (lf 9150368770466037219352) (lf 738675008666370074) (lf 1319069)) (node (lf 1663171) (lf 8043699245025388494892) (lf 1663171) (lf 1663171)) (node (lf 778329) (lf 15570108449) (lf 778329) (lf 778329)) (node (lf 3162411) (lf 909801898902110216) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 115460130095146) (lf 92919001391241)) (node (lf 1053944579064430763) (lf 7379508363183486566428) (lf 7453250308979743342630) (lf 1053944579064430763)) (node (lf 52232104534087) (lf 1080962875072053300) (lf 52232104534087) (lf 52232104534087)) (node (lf 130307900154029) (lf 141297579835418) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339658901) (lf 7822104113566684741648) (lf 7453232281387094294542) (lf 99516339658901)) (node (lf 34638307581975) (lf 7822257243650597011486) (lf 7748542346939895201862) (lf 34638307581975)) (node (lf 119311307530389) (lf 8855365009061525962828) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827377979451) (lf 1157554859894734918) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194820747) (lf 7600761203478323494936) (lf 6125057705276382412822) (lf 120407194820747)) (node (lf 12685107357) (lf 837761898123837480) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 1157516372826439688) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211535) (lf 8559928836122088685576) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499013) (lf 7600896311467144855576) (lf 945840589646626842) (lf 99517413499013)) (node (lf 118211393167559) (lf 1135001672554086444) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 1157507577135939598) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 93468018163726) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 137448886583316) (lf 1089541)) (node (lf 127005875314855) (lf 8043744270026546003992) (lf 1044919783730774042) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 9150485876150976970798) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 1125977980355747854) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863553039) (lf 3391869) (lf 137452242026566) (lf 43433863553039)) (node (lf 1433647) (lf 8855419025868775440412) (lf 7748524317148222898218) (lf 1433647)) (node (lf 999913480378695822) (lf 8043681238323460374586) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1648386740299874350) (lf 1157518573862993958) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252047979033067543) (lf 7379409277394614468624) (lf 7748524301755060109326) (lf 1252047979033067543)) (node (lf 8120639541) (lf 8855419026968287068190) (lf 115456506445906) (lf 8120639541)) (node (lf 14967038163) (lf 9298140911126400680014) (lf 14967038163) (lf 14967038163)) (node (lf 68727329366109) (lf 141301337931858) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730837) (lf 9150296712871999160344) (lf 765694407810039830) (lf 121508719730837)) (node (lf 12819325103) (lf 9298122875837170237480) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 17248190484) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 7748371176069194350600) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 129752707727386) (lf 11208351879)) (node (lf 89464347826477860678565896) (lf 8043492070646436053020) (lf 765702101170208804) (lf 89464347826477860678565896)) (node (lf 129206509478091) (lf 954858786970566702) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835899593) (lf 1157552657516003348) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 15838593132) (lf 113810124955783)) (node (lf 104465350049934) (lf 9150341752166807830558) (lf 8707908131370195288106) (lf 104465350049934)) (node (lf 16174948557) (lf 963872583295090746) (lf 16174948557) (lf 16174948557)) (node (lf 8121131061) (lf 1044928582843695146) (lf 8121131061) (lf 8121131061))) (node (node (lf 84628054252200188107210772) (lf 8043564121643404345360) (lf 1062927584767868942) (lf 84628054252200188107210772)) (node (lf 11585104751533025091626) (lf 8043564134837543878696) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901705) (lf 9298140915524447191126) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 17247928430) (lf 1056893) (lf 1056893))) (node (node (lf 87421577519247) (lf 9297915701458217795608) (lf 9224317875248083648534) (lf 87421577519247)) (node (lf 1564861) (lf 9297942734051098345516) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 1318980) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 74774173220872) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 11140628518) (lf 84122371432583)) (node (lf 163830319906859) (lf 6862963500321660567580) (lf 7748542328248197529636) (lf 163830319906859)) (node (lf 12249124504285802504266) (lf 8043618184630142189620) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 738678859909857306) (lf 16846250155) (lf 16846250155))) (node (node (lf 114359947894926) (lf 131954482593904) (lf 6125057700878335901710) (lf 114359947894926)) (node (lf 11363464596172608667668) (lf 9297942726354516951070) (lf 111058056986692) (lf 11363464596172608667668)) (node (lf 1744981) (lf 927851482857455688) (lf 1744981) (lf 1744981)) (node (lf 15436791990) (lf 17247879236) (lf 15436791990) (lf 15436791990))) (node (node (lf 50031738740763) (lf 9150512881256066826256) (lf 891794097462362132) (lf 50031738740763)) (node (lf 4094124085) (lf 8043600163634562908200) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 88519813898248) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326211) (lf 129751499767816) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 7379508360984463310872) (lf 7305658335394219212826) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 918828890439909420) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056861) (lf 17248911468) (lf 1056861) (lf 1056861)) (node (lf 3309867) (lf 8707809033486695284744) (lf 3309867) (lf 3309867)))) (node (node (node (lf 6198790635083801870468) (lf 3408241) (lf 11409457194) (lf 6198790635083801870468)) (node (lf 1417261) (lf 819740902544556060) (lf 91266847637542) (lf 1417261)) (node (lf 61028197556239) (lf 7896107283534492270646) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 1157516374705487908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136316053) (lf 684626316653428752) (lf 7305676343195658960910) (lf 117110136316053)) (node (lf 12416639127) (lf 9150422816960100646942) (lf 945864780781600838) (lf 12416639127)) (node (lf 990910679573217428) (lf 8855392030659290234956) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523833435) (lf 1126008766681628705) (lf 8523833435) (lf 8523833435))) (node (node (lf 981871590655615114) (lf 9150287705672744402968) (lf 8560027923010472411158) (lf 981871590655615114)) (node (lf 16980091061) (lf 7896107275837910876200) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 891801246032773128) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408145) (lf 666607516205088776) (lf 3408145) (lf 3408145))) (node (node (lf 810742502202318980) (lf 7822320290746845429784) (lf 84670180524058) (lf 810742502202318980)) (node (lf 118210990497927) (lf 810743598894448686) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 1157515273717448718) (lf 1810593) (lf 1810593)) (node (lf 3506491) (lf 127552879132686) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 2483200005) (lf 3342663) (lf 10066886678) (lf 2483200005)) (node (lf 1035927981531660455) (lf 1116976278928293912) (lf 9224434971037418749978) (lf 1035927981531660455)) (node (lf 128106595147913) (lf 8855355985369596788782) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 747686058761961492) (lf 15638257831) (lf 15638257831))) (node (node (lf 1216014783430656015) (lf 3506557) (lf 13556891722) (lf 1216014783430656015)) (node (lf 61026049810447) (lf 9298239962830412316700) (lf 891806192492920874) (lf 61026049810447)) (node (lf 5436465169) (lf 900822188511789114) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1157540564095877158) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118207768879239) (lf 8043492064049366286352) (lf 7748542316153569624078) (lf 118207768879239)) (node (lf 12416639157) (lf 9298239963929923944478) (lf 137447141703790) (lf 12416639157)) (node (lf 14430134423) (lf 1080977168723214414) (lf 14430134423) (lf 14430134423)) (node (lf 139105067180221) (lf 1157554862176436328) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990895282853224602) (lf 6420223625954293252120) (lf 1062931982679834646) (lf 990895282853224602)) (node (lf 12819226783) (lf 981877086199955496) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 10335035418) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 7748380183268449107976) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 91270471270436) (lf 13356032135)) (node (lf 128104447402121) (lf 711654511487467548) (lf 765702104391434276) (lf 128104447402121)) (node (lf 120410416439435) (lf 963865986225324078) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 738672804677034006) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600770206283894702214) (lf 878304192388087836) (lf 16778215534) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 7527046288075924013086) (lf 1062942977930657834) (lf 3288702993)) (node (lf 16174948497) (lf 981886981804605498) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 141298653626410) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119307280507029) (lf 7379517363785671557136) (lf 6125057704176870785044) (lf 119307280507029)) (node (lf 12685107355) (lf 783718702595293224) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 1117010363788755030) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 137447141703713) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104910) (lf 6715398552731947221016) (lf 6125057707475405668378) (lf 8191210140627843104910)) (node (lf 1548473) (lf 8043618180232095678508) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 13288874054) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 7748524298456525225992) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370119) (lf 3178857) (lf 127554489745446) (lf 110511187370119)) (node (lf 96218878664843) (lf 6862972507520915324956) (lf 945846089083928612) (lf 96218878664843)) (node (lf 1062970472298815690) (lf 8043681235024925491252) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930605) (lf 891801247240732698) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004497941) (lf 6198790635077291409424) (lf 7453223274187839537166) (lf 29139004497941)) (node (lf 12416622757) (lf 7822230222052832739358) (lf 115456103563332) (lf 12416622757)) (node (lf 64327403610181) (lf 8855401035659521736776) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872528070710125068344) (lf 141304022384708) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1270064576834289691) (lf 5829873772398985314328) (lf 8707809040083765051412) (lf 1270064576834289691)) (node (lf 4094074925) (lf 7379535391378320605224) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961290) (lf 10805641224) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 5682236760618164142088) (lf 3482023) (lf 3482023))) (node (node (lf 1315075283132653572) (lf 7527091320773662916632) (lf 7748398207562563272730) (lf 1315075283132653572)) (node (lf 1459212463857246212) (lf 927836089694666796) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 729121) (lf 950305) (lf 729121) (lf 729121)) (node (lf 3457325) (lf 1044909888126124040) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7379454317793767399558) (lf 3506545) (lf 14093533252) (lf 7379454317793767399558)) (node (lf 90673421238059478307651620) (lf 7822257242551085383708) (lf 8707908129171172032550) (lf 90673421238059478307651620)) (node (lf 100949364644900102929432590) (lf 900819989488533558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167116) (lf 891802890870751265) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 810733705035423876) (lf 7379400270195359711248) (lf 8707628892800135020558) (lf 810733705035423876)) (node (lf 12819292311) (lf 7822320294045380313118) (lf 9224416980828165046342) (lf 12819292311)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 1062960569982205985) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1286173) (lf 6346391613663047041048) (lf 9224110709665224228886) (lf 1286173)) (node (lf 1564735) (lf 9298059825442386935848) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1044923633363648520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522833) (lf 6272568599774962565128) (lf 3522833) (lf 3522833))) (node (node (lf 1026919682631049348) (lf 9298059816646293913624) (lf 8560181047596826542106) (lf 1026919682631049348)) (node (lf 8486466157489772093634) (lf 7600896323561772761134) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105553) (lf 141296774184974) (lf 2105553) (lf 2105553)) (node (lf 3408193) (lf 84672327663636) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 108861583835156) (lf 1106053)) (node (lf 161631296618535) (lf 7896134288639582126104) (lf 8560235090792355086362) (lf 161631296618535)) (node (lf 1646665) (lf 837765196658720814) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1044923633766301710) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3449251) (lf 16778215492) (lf 11476885643)) (node (lf 130304812884139) (lf 837755301054070812) (lf 909820588183814186) (lf 130304812884139)) (node (lf 113813078204559) (lf 9150566945342316298294) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007367613317292) (lf 1157552658589745188) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1237015) (lf 8043483056850111528976) (lf 909805195021025294) (lf 1237015)) (node (lf 12819292311) (lf 9298059819944828796958) (lf 945866979804856394) (lf 12819292311)) (node (lf 52232641372183) (lf 1135019264740130892) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135045110511911098) (lf 141300801110090) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10478164982626875818004) (lf 7379409281792660979736) (lf 765694404588814358) (lf 10478164982626875818004)) (node (lf 4228309039) (lf 8043708250025619996712) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 141296371925000) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 693629113969360904) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 90170288537626) (lf 11074183301)) (node (lf 26940786663461) (lf 6641539521041959993372) (lf 747687702660694052) (lf 26940786663461)) (node (lf 1663051) (lf 8855364992568851546158) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 891794094777704468) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431687) (lf 3473791) (lf 14093762642) (lf 113809185431687)) (node (lf 105015105904807) (lf 6641584558137745408030) (lf 909820591002435626) (lf 105015105904807)) (node (lf 5436416017) (lf 9150512904345811009594) (lf 5436416017) (lf 5436416017)) (node (lf 140753663492304) (lf 141298385190950) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 963857191877664902) (lf 6420223621556246741008) (lf 9224281842053018107918) (lf 963857191877664902)) (node (lf 12416622745) (lf 9150359772062875484200) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 9150666041026793046100) (lf 1777753) (lf 1777753)) (node (lf 1153060608667254972) (lf 1157562558757945448) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 52228882915351) (lf 7527028270378879615000) (lf 8707754997987748134934) (lf 52228882915351)) (node (lf 499761) (lf 1116985075021316136) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 17248321572) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 8560054936911655288840) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338245) (lf 3359063) (lf 115459727441956) (lf 40133315338245)) (node (lf 1044936279962468516) (lf 7379454319987958022172) (lf 90167336009764) (lf 1044936279962468516)) (node (lf 8634058124478159274122) (lf 9150666020136072118318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855486620552901755048) (lf 1157536164975558678) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175854089) (lf 878296495940796446) (lf 8707538820807587446798) (lf 26939175854089)) (node (lf 1491124) (lf 7379481342685233922078) (lf 909835981346619460) (lf 1491124)) (node (lf 6107619411) (lf 1116994970625966138) (lf 6107619411) (lf 6107619411)) (node (lf 16711868599) (lf 141300800766020) (lf 16711868599) (lf 16711868599))) (node (node (lf 7969822190145161576596) (lf 837748703984304144) (lf 747678906567671828) (lf 7969822190145161576596)) (node (lf 16845889723) (lf 7896017203845363302440) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 9298276025712291807322) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 91268592222216) (lf 3219847) (lf 3219847))) (node (node (lf 270361) (lf 7822203197156533583896) (lf 7748371185964799000602) (lf 270361)) (node (lf 2105505) (lf 7896107278036934131756) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 14094180434) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 7748542312855034740744) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92919001325701) (lf 3309933) (lf 11409063978) (lf 92919001325701)) (node (lf 102816082649227) (lf 9297942725255005323292) (lf 1125990074984333348) (lf 102816082649227)) (node (lf 129757137731789) (lf 981883683269722164) (lf 129757137731789) (lf 129757137731789)) (node (lf 132507057873069) (lf 1157540563290570778) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981059645284720644) (lf 7379382255796850196496) (lf 9224110705267177717774) (lf 10182981059645284720644)) (node (lf 846777897163456660) (lf 7379535385880762466334) (lf 7785529412) (lf 846777897163456660)) (node (lf 102762974726248130400632852) (lf 1080973870188331080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 1044943972181000225) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603019) (lf 6862891440528599253016) (lf 693636810550755350) (lf 120407060603019)) (node (lf 8389107741) (lf 8855274917277769089064) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 738678858701897736) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 7305550239107557474312) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 9150404799263056248856) (lf 9224137733462011756570) (lf 125905692598437)) (node (lf 179225630408775) (lf 9298239971626505338924) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 17249026170) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 81373390077966) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 129752305074196) (lf 1597575)) (node (lf 96218610196615) (lf 9298086838244058185752) (lf 9224317877447106904090) (lf 96218610196615)) (node (lf 57729259970569) (lf 7896107279136445759534) (lf 57729259970569) (lf 57729259970569)) (node (lf 128658297356482) (lf 141296774529038) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 1171471) (lf 3187075) (lf 129755660517446) (lf 1171471)) (node (lf 129753983303844) (lf 8043699236229295472668) (lf 93466273546282) (lf 129753983303844)) (node (lf 8191291231262545068174) (lf 1135007170112225334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 1125990077601628196) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 6420178585559972954128) (lf 78073110757390) (lf 47832447049751)) (node (lf 3825655833) (lf 9150512888952648220702) (lf 1126010965705211978) (lf 3825655833)) (node (lf 14564384979) (lf 9298122896727891165262) (lf 14564384979) (lf 14564384979)) (node (lf 68727732084845) (lf 1157552661676752978) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186389) (lf 7895918115857467949080) (lf 8560054944608236683286) (lf 103914386186389)) (node (lf 8523341871) (lf 8855392010868080934952) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 10805690382) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 6125057697579801018376) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 111061009776666) (lf 11208302727)) (node (lf 57727112241161) (lf 7600770212876601507868) (lf 8707610890496253411364) (lf 57727112241161)) (node (lf 181425459003467) (lf 8855392014166615818286) (lf 181425459003467) (lf 181425459003467)) (node (lf 1621357445551554600) (lf 945837291111456788) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96217938911371) (lf 878287698908119056) (lf 15570157672) (lf 96217938911371)) (node (lf 104465350082726) (lf 7527028273677414498334) (lf 945849387618811946) (lf 104465350082726)) (node (lf 16174948559) (lf 8043744288718243676218) (lf 16174948559) (lf 16174948559)) (node (lf 1007699) (lf 1157533967294447658) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 7379481334988652527632) (lf 9224317870850037137422) (lf 1253401)) (node (lf 16711622809) (lf 7379481348182792060968) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 1117009264277127252) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002892771967038) (lf 1126029657402867745) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 34636696838159) (lf 8043537104443686584344) (lf 8560235088593331830806) (lf 34636696838159)) (node (lf 466977) (lf 7600842279266732589100) (lf 466977) (lf 466977)) (node (lf 6376087639) (lf 11409825834) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 891787497708224520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 11006804004) (lf 40134926082057)) (node (lf 1400875) (lf 9150341751067296202780) (lf 891802893555384356) (lf 1400875)) (node (lf 59928551710789) (lf 1116988373556199470) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1125982378402258966) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072136) (lf 927848737299611694) (lf 7748326143371455447054) (lf 82209907429036952849072136)) (node (lf 33538661720085) (lf 7895990176750040891422) (lf 1126008766681628740) (lf 33538661720085)) (node (lf 117661972979906) (lf 8855365006862502707272) (lf 117661972979906) (lf 117661972979906)) (node (lf 16644751542) (lf 141302814277700) (lf 16644751542) (lf 16644751542))) (node (node (lf 32437673631771) (lf 9298077826646756917264) (lf 909808493555908628) (lf 32437673631771)) (node (lf 138001260044443) (lf 7379517376979811090472) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 1117024657439916144) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 111059801817096) (lf 3285391) (lf 3285391))) (node (node (lf 1319065) (lf 9297942723055982067736) (lf 738675009069023258) (lf 1319065)) (node (lf 1728707) (lf 8855355984270085161004) (lf 1728707) (lf 1728707)) (node (lf 778273) (lf 15570575464) (lf 778273) (lf 778273)) (node (lf 3195179) (lf 909801899304763400) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 127554758180906) (lf 110511187435657)) (node (lf 1053937981860438154) (lf 6863008536317934354460) (lf 7748398214159633039398) (lf 1053937981860438154)) (node (lf 61028197556295) (lf 1135006070600597556) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 141297579884570) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525703317) (lf 8043465042451602014224) (lf 8560036925811680657422) (lf 117108525703317)) (node (lf 1396149973103861782) (lf 7896044219945569435678) (lf 909835983762571334) (lf 1396149973103861782)) (node (lf 121510330785941) (lf 9150512914241415659596) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 141300532625478) (lf 8389615707) (lf 8389615707))) (node (node (lf 120409073901723) (lf 7895909108658213191704) (lf 6272631657866327261206) (lf 120409073901723)) (node (lf 16980091067) (lf 7527172394363048755240) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 1157518571849728008) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8707502788712033533960) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 7896044216647034552344) (lf 1044919782925172762) (lf 125906229502117)) (node (lf 127007486189767) (lf 7379508373079091216430) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 1157509776159227918) (lf 1810649) (lf 1810649)) (node (lf 3522871) (lf 9530015758) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 84672461881366) (lf 1409359877)) (node (lf 127004935774343) (lf 9150548914451132366872) (lf 9224416956638909235226) (lf 127004935774343)) (node (lf 128107132035271) (lf 9298059828740921819182) (lf 128107132035271) (lf 128107132035271)) (node (lf 129757943210148) (lf 1157562552718147598) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 43433863667727) (lf 3416479) (lf 115462277578826) (lf 43433863667727)) (node (lf 25841409253391) (lf 9150566931048665137180) (lf 8560181056392919564330) (lf 25841409253391)) (node (lf 999912930287337614) (lf 8855337977568157040698) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 141298384797734) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033116695) (lf 7526983229984559317008) (lf 8560181040999756775438) (lf 1252047979033116695)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 1126015363751723090) (lf 3825541145)) (node (lf 122609976631447) (lf 981897976920883278) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672658288700) (lf 115456506216481) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701413228692) (lf 9297870665461944008728) (lf 891795194289618966) (lf 846764701413228692)) (node (lf 12819325087) (lf 8855419032465845207080) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 10066599958) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 738665113061720072) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 10335666202) (lf 13355835527)) (node (lf 101716168335525) (lf 8855148809891132719132) (lf 7305676355290286866468) (lf 101716168335525)) (node (lf 113813212455051) (lf 8043744282121173909550) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835899561) (lf 141297177182228) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198697607) (lf 878294296514854936) (lf 15838642284) (lf 113811198697607)) (node (lf 3288719401) (lf 6420241643651337650206) (lf 1044928579421143082) (lf 3288719401)) (node (lf 14027432081) (lf 8855419042361449857082) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 1157552658992398378) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252200188107210760) (lf 8855220860888101011472) (lf 78073111101454) (lf 84628054252200188107210760)) (node (lf 11585104751533025091610) (lf 8855220874082240544808) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 981902374967394390) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 137447141654561) (lf 1056889) (lf 1056889))) (node (node (lf 7010483411371519295630) (lf 756688308737998872) (lf 1044917584304865302) (lf 7010483411371519295630)) (node (lf 1564857) (lf 783720901618548780) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 1056836) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 74774575874056) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 108862791794726) (lf 92918464454791)) (node (lf 163831125213227) (lf 7379472334386467536924) (lf 909817292064899108) (lf 163831125213227)) (node (lf 12249124504285802504260) (lf 8855274923874838855732) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15772246187) (lf 1157515274522755098) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155233928) (lf 138551552360572) (lf 6272631653468280750094) (lf 936836693155233928)) (node (lf 11363716799950966136868) (lf 783713205037154334) (lf 111058459639876) (lf 11363716799950966136868)) (node (lf 64327135158341) (lf 8855392028460266979400) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 7785185313) (lf 2039929) (lf 2039929))) (node (node (lf 1270046982769180699) (lf 927820696531877904) (lf 7748542319452104507412) (lf 1270046982769180699)) (node (lf 4094124077) (lf 8855256902879259574312) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 1319041) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 9127706632) (lf 3350935) (lf 3350935))) (node (node (lf 24741763391493) (lf 7600869289869380583448) (lf 747682208323780634) (lf 24741763391493)) (node (lf 11953868503918762827780) (lf 8855364991469339918380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 761889) (lf 901153) (lf 761889) (lf 761889)) (node (lf 3326251) (lf 945830695921139720) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 137450362978346) (lf 7379382255801213173892)) (node (lf 33538124898341) (lf 7379535384781250838556) (lf 1125991174495567910) (lf 33538124898341)) (node (lf 61028197523471) (lf 8043681236124437119030) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 1157518573728776228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670533) (lf 5829873768000938803216) (lf 7453250295785603809294) (lf 117108525670533)) (node (lf 1515703) (lf 9297996769550045495326) (lf 945864781184254022) (lf 1515703)) (node (lf 118761551708308) (lf 954875279644983372) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523833403) (lf 1157562556476244038) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952629915) (lf 9297861658262689251352) (lf 8707601875600417259542) (lf 981886983952629915)) (node (lf 12684992669) (lf 8043681228427855724584) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 1157533965012746248) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440913) (lf 7305577260705321746440) (lf 3440913) (lf 3440913))) (node (node (lf 1026919682631073957) (lf 7896107267041817853976) (lf 1125984577425801242) (lf 1026919682631073957)) (node (lf 127007083520135) (lf 7379517380278345973806) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777873) (lf 1157516373229092878) (lf 1777873) (lf 1777873)) (node (lf 3522875) (lf 129751902421006) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 4630683653) (lf 3424585) (lf 127553416003606) (lf 4630683653)) (node (lf 1035923583082487942) (lf 1134990677437808664) (lf 84670180868122) (lf 1035923583082487942)) (node (lf 1044953874766045382) (lf 918829989951537198) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892551) (lf 1157516373631746068) (lf 1892551) (lf 1892551))) (node (node (lf 1216014783430770703) (lf 3539325) (lf 13556940874) (lf 1216014783430770703)) (node (lf 61026049777679) (lf 1080949680932519964) (lf 9224263843047671382058) (lf 61026049777679)) (node (lf 5436448841) (lf 8043699252721969889338) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 1044926383820439590) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782161559) (lf 9150296708473952649232) (lf 8560199055398266290190) (lf 118209782161559)) (node (lf 12416639145) (lf 1080950780444147742) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 1117005965742243918) (lf 14967038151) (lf 14967038151)) (node (lf 1153060609606910172) (lf 141302814326888) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990895282853224596) (lf 6641584554839210524696) (lf 82470754615318) (lf 990895282853224596)) (node (lf 516157) (lf 9150666016837537234984) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 10805788698) (lf 16980353243) (lf 16980353243)) (node (lf 3293467) (lf 765686708007419912) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 93469494558756) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 6346436651858344083484) (lf 9224137738959569895460) (lf 101716168319113)) (node (lf 8634058124478226456770) (lf 8855419035764380090414) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789159081) (lf 1157515274254319638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842263877932630150) (lf 900827138327379996) (lf 16778215540) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 7600833264370896437278) (lf 1062942978333311018) (lf 3288670225)) (node (lf 1728595) (lf 9150666026733141884986) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1157562554597195818) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715094462601) (lf 819734305474789392) (lf 738671707312914452) (lf 101715094462601)) (node (lf 16845873339) (lf 6715425583125804515368) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 1135024762298269782) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 141304022384756) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843072142) (lf 6862972505321892069400) (lf 6272631660065350516762) (lf 8191210140627843072142)) (node (lf 1548449) (lf 8855274919476792344620) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 17248600134) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 8560181037701221892104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111943) (lf 3211625) (lf 129753513033766) (lf 110512261111943)) (node (lf 129204361732267) (lf 7379481341585722294300) (lf 945846089486581796) (lf 129204361732267)) (node (lf 120960239378634) (lf 8855355988668131672116) (lf 120960239378634) (lf 120960239378634)) (node (lf 62129722466349) (lf 1157533966220705818) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 7748371179367729233934) (lf 46731190542357)) (node (lf 12416622741) (lf 8043591150937750011934) (lf 115456506216516) (lf 12416622741)) (node (lf 64327672045637) (lf 9298122893429356281928) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070709319761976) (lf 909835981346619425) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 87421711769739) (lf 6198808653873847435288) (lf 945837292990906388) (lf 87421711769739)) (node (lf 4094074909) (lf 7600896320263237877800) (lf 4094074909) (lf 4094074909)) (node (lf 104575551798932480008470554) (lf 17248092168) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3514795) (lf 6051171642093026263048) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681179164676) (lf 7600878297068635340824) (lf 8560054946807259938842) (lf 1315079681179164676)) (node (lf 1630279) (lf 8855392013067104190508) (lf 1630279) (lf 1630279)) (node (lf 1056849) (lf 1319028) (lf 1056849) (lf 1056849)) (node (lf 3506477) (lf 9224416946743304585224) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767399556) (lf 3539313) (lf 15570108484) (lf 7379454317793767399556)) (node (lf 11068532865974057410602) (lf 8043618171436002656284) (lf 1044926380800540710) (lf 11068532865974057410602)) (node (lf 114912858300615) (lf 918834387998048310) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007368016167084) (lf 1157533966891794468) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954848893111279748) (lf 7526974222785304559632) (lf 765690009360875534) (lf 954848893111279748)) (node (lf 1564855) (lf 7896107270340352737310) (lf 1062958371093446726) (lf 1564855)) (node (lf 48934106587159) (lf 9298239989218691383372) (lf 48934106587159) (lf 48934106587159)) (node (lf 138004481663163) (lf 1157554860163170378) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 33537051025429) (lf 6420178589958019465240) (lf 6272640665065582018582) (lf 33537051025429)) (node (lf 4228341815) (lf 900812292907139112) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 1157552656710696968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 675614715459846152) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 900803496814116888) (lf 8707755000186771390490) (lf 1368103)) (node (lf 7896134315035445444742) (lf 8043618181331607306286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1712289) (lf 1157533965415399438) (lf 1712289) (lf 1712289)) (node (lf 3440961) (lf 90169885884436) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1138821) (lf 3178821) (lf 111060607123476) (lf 1138821)) (node (lf 161631833489447) (lf 8043708241229526974488) (lf 8707809043382299934746) (lf 161631833489447)) (node (lf 57729259987013) (lf 7527172397661583638574) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 1157552657113350158) (lf 1925351) (lf 1925351))) (node (node (lf 13624369291) (lf 3473785) (lf 111063962566726) (lf 13624369291)) (node (lf 130304812884133) (lf 8043681221830785957916) (lf 945849385739649066) (lf 130304812884133)) (node (lf 122609439694991) (lf 9150666024534118629430) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574799) (lf 1062939679260966945) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238650343447) (lf 702640715162943504) (lf 945833992576860174) (lf 30238650343447)) (node (lf 12282290327) (lf 8043699237328807100446) (lf 9224317903835385970762) (lf 12282290327)) (node (lf 103366625961301253300994070) (lf 8855392031758801862734) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135045110511911098) (lf 1126010965704917025) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 85837127663781805736280084) (lf 7526983234382605828120) (lf 7305676347593705472022) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 8855364989270316662824) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1125988426656464904) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 7305604282303086018568) (lf 3293463) (lf 3293463)))) (node (node (node (lf 90169886703749) (lf 3195211) (lf 91269800181786) (lf 90169886703749)) (node (lf 31338833174565) (lf 6862900449926877265948) (lf 7305658340891777351716) (lf 31338833174565)) (node (lf 50033081294923) (lf 9150512897748741242926) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 891801246838079508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938927759) (lf 3506559) (lf 14093811794) (lf 96217938927759)) (node (lf 96218744414351) (lf 6715371534432717832222) (lf 9224281857446180896810) (lf 96218744414351)) (node (lf 7583965201) (lf 9298086856935755857978) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011597586640) (lf 1125991174495322145) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 963870386419859607) (lf 7379454313390888255504) (lf 8707809036785230168078) (lf 963870386419859607)) (node (lf 16711622837) (lf 9297933724652820332584) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 9298239993616737894484) (lf 5973401685) (lf 5973401685)) (node (lf 69827243663423) (lf 129749754937377) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 34636696870927) (lf 7600815246673852039192) (lf 891795196973989910) (lf 34636696870927)) (node (lf 499745) (lf 1134999473530830888) (lf 499745) (lf 499745)) (node (lf 14832738461) (lf 11141390374) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8707628889501600137224) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 127554355527716) (lf 22541666230281)) (node (lf 1044928033423917192) (lf 7600815248872875294748) (lf 90167738662948) (lf 1044928033423917192)) (node (lf 1679437) (lf 9298239972726016966702) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 1157552657650221078) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361898505) (lf 900827138461597726) (lf 6051225688587089690638) (lf 44531361898505)) (node (lf 1523892) (lf 7527055295275178770462) (lf 945864778902454340) (lf 1523892)) (node (lf 1522266157846528083) (lf 8855355999663247949896) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 15503909047) (lf 115454224400417) (lf 15503909047) (lf 15503909047))) (node (node (lf 7969822190145161576584) (lf 7600959357463881646096) (lf 765693305077186580) (lf 7969822190145161576584)) (node (lf 12550758555) (lf 8043591156435308150824) (lf 12550758555) (lf 12550758555)) (node (lf 16711885001) (lf 1117012562812010586) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 93467615510536) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 7895990173451506008088) (lf 8560027925209495666714) (lf 270353)) (node (lf 1153025970829459616) (lf 9150485875051465343020) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 14966972575) (lf 14093918290) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 8560199052099731406856) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110511187370117) (lf 3211631) (lf 108863060230186) (lf 110511187370117)) (node (lf 129205167055019) (lf 783712105525526556) (lf 765703200681836582) (lf 129205167055019)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 1157552657918656538) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645553156100) (lf 7526956208386795044880) (lf 747675608032788494) (lf 10182981059645553156100)) (node (lf 1499191) (lf 7527109338470707314718) (lf 137447141654596) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 1117002667207360584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523849851) (lf 1044943976006484038) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073885339) (lf 7379400274593406222360) (lf 7305604289999667413014) (lf 120409073885339)) (node (lf 12685107381) (lf 9150422822457658785832) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1157515273314795528) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 7453124191697502322696) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 819738703521300504) (lf 891797393312874522) (lf 99517145063557)) (node (lf 179226167279687) (lf 1080958477025542188) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 725160913396727822) (lf 1827025) (lf 1827025)) (node (lf 3473717) (lf 90169483231246) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 9933013012) (lf 1597579)) (node (lf 127005338443943) (lf 927825094578389016) (lf 8707908122574102265882) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 8043681231726390607918) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 88520216444942) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3219847) (lf 13288456262) (lf 25840603766799)) (node (lf 129754989961386) (lf 918820094346887196) (lf 1125993373518823466) (lf 129754989961386)) (node (lf 936862535504150670) (lf 7822320309438543102010) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1648386740367253582) (lf 1157562554194542628) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1252030385236410391) (lf 6641539514444890226704) (lf 1125977980356034574) (lf 1252030385236410391)) (node (lf 8120639543) (lf 927828393113272350) (lf 1044950569653698642) (lf 8120639543)) (node (lf 14564384967) (lf 963883578411368526) (lf 14564384967) (lf 14564384967)) (node (lf 68727732084829) (lf 1157554860700041298) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572230805) (lf 8043492068447412797464) (lf 8707628897198181531670) (lf 121506572230805)) (node (lf 8523341855) (lf 8043744278822639026216) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 17248141326) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 738665110243147784) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 115459056353306) (lf 13355786375)) (node (lf 57727112224777) (lf 7822131141761518780444) (lf 747687705881919524) (lf 57727112224777)) (node (lf 181425459019851) (lf 9150539919346505515054) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621361843598065704) (lf 1157540562887917588) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113810124955787) (lf 878288798419763216) (lf 15570206824) (lf 113810124955787)) (node (lf 96218677297294) (lf 7822176178857304195102) (lf 945849388021465130) (lf 96218677297294)) (node (lf 14027448465) (lf 8855401027962940342330) (lf 14027448465) (lf 14027448465)) (node (lf 8389599349) (lf 1157536166317735978) (lf 8389599349) (lf 8389599349))) (node (node (lf 13745439023113) (lf 7600842263873569800208) (lf 1044913186258354190) (lf 13745439023113)) (node (lf 1531963) (lf 7600842277067709333544) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1135023662786642004) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 1126029660020228204) (lf 2105473) (lf 2105473))) (node (node (lf 52228882882575) (lf 8855193843688383250456) (lf 945838392502534166) (lf 52228882882575)) (node (lf 401441) (lf 8043564137036567134252) (lf 401441) (lf 401441)) (node (lf 6376087631) (lf 17248370730) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 909801896486141960) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083120300036) (lf 3408225) (lf 137449960325156) (lf 9740205152083120300036)) (node (lf 32438747504683) (lf 9297915703657241051164) (lf 891802893958037540) (lf 32438747504683)) (node (lf 100344827939109294114947140) (lf 1135002772065714222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1157562553255018518) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090458612408328) (lf 107214598553654) (lf 8707556835206096961550) (lf 10035389090458612408328)) (node (lf 64325524299813) (lf 8043564129339985739806) (lf 945866977925742660) (lf 64325524299813)) (node (lf 119860996235458) (lf 9150512912042392404040) (lf 119860996235458) (lf 119860996235458)) (node (lf 136354878636214) (lf 141303082745924) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 50029859676187) (lf 918813497277120528) (lf 945837291111743508) (lf 50029859676187)) (node (lf 9224227824150619963546) (lf 7822239234749645635624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 1135039055949430896) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 115457848393736) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 783709906502271000) (lf 9224110711864247484442) (lf 1319057)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 17248878696) (lf 761945) (lf 761945)) (node (lf 3244331) (lf 9224281838754483224584) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 129753781469226) (lf 110512261177481)) (node (lf 1053944578930204810) (lf 7379517370382741323804) (lf 8707628905994274553894) (lf 1053944578930204810)) (node (lf 43435743043599) (lf 8043618185729653817398) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 1157562553523453978) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516071190661) (lf 9150269686876188377104) (lf 8707610878401625505806) (lf 99516071190661)) (node (lf 1396149973036613654) (lf 8043618172535514284062) (lf 909835984165224518) (lf 1396149973036613654)) (node (lf 120960776315090) (lf 9298086866831360507980) (lf 120960776315090) (lf 120960776315090)) (node (lf 8389615675) (lf 108862456627270) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073868939) (lf 8043483061248158040088) (lf 738672806824542230) (lf 120409073868939)) (node (lf 12685058221) (lf 7600959370658021179432) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 88519813398536) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293455) (lf 6051198663690790535176) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565637) (lf 8043618169236979400728) (lf 1062934181703090202) (lf 125905692565637)) (node (lf 113812943986823) (lf 7600869301964008489006) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810641) (lf 738668406630522894) (lf 1810641) (lf 1810641)) (node (lf 3359035) (lf 108861181181966) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 2483101701) (lf 3260743) (lf 90170020102166) (lf 2483101701)) (node (lf 100617059360903) (lf 963853891597418520) (lf 1062934181837635610) (lf 100617059360903)) (node (lf 128107668906183) (lf 900815591442022446) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 1157507577538592788) (lf 1908967) (lf 1908967))) (node (node (lf 1215997190170869775) (lf 3441021) (lf 127556905664586) (lf 1215997190170869775)) (node (lf 61026049810471) (lf 9298140883638609985564) (lf 8707755008982864412714) (lf 61026049810471)) (node (lf 5436465225) (lf 9150485882748046737466) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 1157533967026012198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985504407) (lf 7822131135164449013776) (lf 8707754993589701623822) (lf 100615985504407)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 127551134351464) (lf 8120639529)) (node (lf 14430134471) (lf 9150666037728258162766) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672121417788) (lf 141301337981010) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 711652312464211992) (lf 909809593067536406) (lf 990879889489084564)) (node (lf 12819292335) (lf 9150566937645734903848) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 10805755926) (lf 8389369885) (lf 8389369885)) (node (lf 3195163) (lf 738665113464373256) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 10335715354) (lf 11208417415)) (node (lf 92919941079177) (lf 9150296715071022415900) (lf 7748398213060121411620) (lf 92919941079177)) (node (lf 120410282221707) (lf 8855401021365870575662) (lf 120410282221707) (lf 120410282221707)) (node (lf 128108474212521) (lf 81371645354004) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198828687) (lf 878297595049787416) (lf 137454792163436) (lf 113811198828687)) (node (lf 3288719377) (lf 6862963501421172195358) (lf 1044928579823796266) (lf 3288719377)) (node (lf 16174948553) (lf 9150566947541339553850) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 1157554858015686698) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107194376) (lf 783705508455759888) (lf 1125977980356378638) (lf 84628054252200188107194376)) (node (lf 94905178124558541550600218) (lf 9150368779262130241576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 9150666042126304673878) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 137449758998638) (lf 1056881) (lf 1056881))) (node (node (lf 8191075032088930599054) (lf 7527046284777389129752) (lf 1062931982814380054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 7379535393577343860780) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 2105412) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 1125974681821151240) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 111061815083046) (lf 110510650499207)) (node (lf 163831125229611) (lf 8043555121041219354652) (lf 909817292467552292) (lf 163831125229611)) (node (lf 130306155323595) (lf 7822320306140008218676) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1157516374034399258) (lf 1941613) (lf 1941613))) (node (node (lf 114359947894920) (lf 5756068777307456864272) (lf 738668408778031118) (lf 114359947894920)) (node (lf 11363716799950966136852) (lf 7379508364282998194206) (lf 1126010965704917060) (lf 11363716799950966136852)) (node (lf 46734814781461) (lf 9150539933640156676168) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 17247928388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1270064574955225115) (lf 1080943083862753296) (lf 909808496374530068) (lf 1270064574955225115)) (node (lf 4094124061) (lf 9150404808059149271080) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 141302814277665) (lf 67626072694811) (lf 67626072694811)) (node (lf 3416479) (lf 9127755784) (lf 3416479) (lf 3416479))) (node (node (lf 29140078338053) (lf 7896017195049270280216) (lf 765696603612069914) (lf 29140078338053)) (node (lf 1459208065542299652) (lf 9150512896649229615148) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 729169) (lf 1319022) (lf 729169) (lf 729169)) (node (lf 3391789) (lf 9224317867551502254088) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7379454313395251101828) (lf 3457393) (lf 13288128580) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 7527109337371195686940) (lf 909818391576526886) (lf 59926403964965)) (node (lf 61029271330831) (lf 8855337975369133785142) (lf 61029271330831) (lf 61029271330831)) (node (lf 130307497500845) (lf 90170758561828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 6420169578360718196752) (lf 7748398200965493506062) (lf 117110136348821)) (node (lf 12416639127) (lf 837756400565698590) (lf 9224317901636362715206) (lf 12416639127)) (node (lf 120960574963860) (lf 8855419052257054507084) (lf 120960574963860) (lf 120960574963860)) (node (lf 69827243499579) (lf 1157540566511796298) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403978) (lf 702645113209454616) (lf 738672809643114518) (lf 981886983818403978)) (node (lf 16980091053) (lf 8855337967672552390696) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 1157536164036034568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457297) (lf 7748299118475156291592) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284316102788) (lf 8043681219631762702360) (lf 7453376403172240179226) (lf 1026915284316102788)) (node (lf 118211393151111) (lf 819750798149206062) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 1157518572252381198) (lf 2105561) (lf 2105561)) (node (lf 3350935) (lf 9530408974) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630814725) (lf 3457353) (lf 129752439291926) (lf 4630814725)) (node (lf 1035927981128999046) (lf 6198817663272125448220) (lf 1125984577426145306) (lf 1035927981128999046)) (node (lf 972891882211819656) (lf 7822347324439237607470) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892519) (lf 765700457271476244) (lf 1892519) (lf 1892519))) (node (node (lf 87420906365067) (lf 3359103) (lf 137452510462026) (lf 87420906365067)) (node (lf 61027123585039) (lf 1134992876461064220) (lf 7748542331546732412970) (lf 61027123585039)) (node (lf 7583965261) (lf 8855355991966666555450) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 1157552658723962918) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782210711) (lf 9297870661063897497616) (lf 8707773007988211138574) (lf 118209782210711)) (node (lf 12416639129) (lf 1134993975972691998) (lf 12416639129) (lf 12416639129)) (node (lf 14967038103) (lf 1135020364251758670) (lf 14967038103) (lf 14967038103)) (node (lf 1153060609606910140) (lf 127554154299496) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1302559) (lf 6715371531134182948888) (lf 1125982378402545686) (lf 1302559)) (node (lf 516153) (lf 9298239969427482083368) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 17248239642) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 7305676339897124077576) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3391829) (lf 11006410788) (lf 1122313)) (node (lf 128105521160357) (lf 6420223628153316507676) (lf 891802890871013412) (lf 128105521160357)) (node (lf 8043708269824413548682) (lf 9150566940944269787182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835670185) (lf 1157516373765963798) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174410) (lf 927848736091652124) (lf 5682272792713718054926) (lf 7600842271574581174410)) (node (lf 7583703081) (lf 7822194193255813709854) (lf 9224434979833511772202) (lf 7583703081)) (node (lf 50033618231379) (lf 9298239979323086733370) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 108862456250436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101715094446217) (lf 7379535378184181071888) (lf 7748371182666264117268) (lf 101715094446217)) (node (lf 103916399583387) (lf 7379508369780556333096) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 9150666044325327929434) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 78074452492296) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 7379481339386699038744) (lf 738675005847797786) (lf 1318945)) (node (lf 2105533) (lf 9297996777246626889772) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 13557309514) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 891787500392595464) (lf 3326247) (lf 3326247)))) (node (node (node (lf 84122371432581) (lf 3309929) (lf 11140972582) (lf 84122371432581)) (node (lf 102815948431499) (lf 7600842270470639566876) (lf 9224317882944665042980) (lf 102815948431499)) (node (lf 129756332400842) (lf 918833288486420532) (lf 129756332400842) (lf 129756332400842)) (node (lf 68726792233005) (lf 1157536165243994138) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 6420151563962208682000) (lf 8560027918612425900046) (lf 46732801155093)) (node (lf 12685058213) (lf 6863008537417445982238) (lf 1126015363751493700) (lf 12685058213)) (node (lf 64327672045589) (lf 963880279876485192) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 1157536168196784198) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 1062930883302752276) (lf 102815008792731)) (node (lf 8389107765) (lf 7822257249148155150376) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 1157503178686709768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 6124958618387998687240) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447600132) (lf 7822239225953552613400) (lf 8707628899397204787226) (lf 1315079681447600132)) (node (lf 47834058006599) (lf 8855419034664868462636) (lf 47834058006599) (lf 47834058006599)) (node (lf 663585) (lf 2105460) (lf 663585) (lf 663585)) (node (lf 3359023) (lf 1062924286232985608) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403045515) (lf 3252619) (lf 15838576708) (lf 10403045515)) (node (lf 11068532865974057410596) (lf 8855274910680699322396) (lf 9224416963235979001894) (lf 11068532865974057410596)) (node (lf 114912858300559) (lf 954863185017077814) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855504637150434525356) (lf 1157536165915082788) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519273109) (lf 7600761199080276983824) (lf 765690009763528718) (lf 954862087519273109)) (node (lf 12282290327) (lf 8043681222930297585694) (lf 108859436679238) (lf 12282290327)) (node (lf 48934106488855) (lf 1080976069211586636) (lf 48934106488855) (lf 48934106488855)) (node (lf 138555311341786) (lf 111058056986657) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 51129237069845) (lf 6641539518842936737816) (lf 747680006079299606) (lf 51129237069845)) (node (lf 4228341807) (lf 8855355982071061905448) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 88519813742600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 7305586267904576503816) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 7600977376260437671960) (lf 891797395997245466) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 8855274920576303972398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445732885817342951584) (lf 1157536164438687758) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473729) (lf 91269397528596) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1597573) (lf 3195205) (lf 115458653700116) (lf 1597573)) (node (lf 161631833538599) (lf 8855364980474223640600) (lf 945840591525789722) (lf 161631833538599)) (node (lf 40136939708425) (lf 7600959373956556062766) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 1062927584633036814) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3506553) (lf 115462009143366) (lf 13624500363)) (node (lf 103365704237220) (lf 9150485866255372320796) (lf 1044928579018194986) (lf 103365704237220)) (node (lf 122609439662223) (lf 1080963974583681078) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574767) (lf 141298250924068) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 6198817656675055681552) (lf 1062927584633323534) (lf 47830836387863)) (node (lf 1515577) (lf 8043708244528061857822) (lf 1062960570116702282) (lf 1515577)) (node (lf 12617996333166656798742) (lf 8043744299713359953998) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 138004414546106) (lf 1157562556744679498) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 10478164998020239958042) (lf 7600770210677578252312) (lf 7453250300183650320406) (lf 10478164998020239958042)) (node (lf 8523341879) (lf 9150512894450206359592) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 1157562552315494408) (lf 8389369947) (lf 8389369947)) (node (lf 3326231) (lf 7748326140072920563720) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 10335322138) (lf 9597689991)) (node (lf 22542605918217) (lf 7379409283991684235292) (lf 7453232293481722200100) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 9298086850338686091310) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129453998121) (lf 1157533965818052628) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 3539327) (lf 137453047332946) (lf 113810124972175)) (node (lf 105015105904783) (lf 6862945487022662680606) (lf 8560235099588448108586) (lf 105015105904783)) (node (lf 14027448525) (lf 927843786276061242) (lf 14027448525) (lf 14027448525)) (node (lf 1007733) (lf 1157562554328760358) (lf 1007733) (lf 1007733))) (node (node (lf 963870386017198214) (lf 7379472327789397770256) (lf 945833994456023054) (lf 963870386017198214)) (node (lf 12416524441) (lf 6641611585233067819048) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 1080980467258097748) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893577404478) (lf 141303082762348) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 52228882915343) (lf 7822176175558769311768) (lf 9224263832052555104278) (lf 52228882915343)) (node (lf 1056829) (lf 6862972516317008347180) (lf 1056829) (lf 1056829)) (node (lf 16980353181) (lf 17248337958) (lf 16980353181) (lf 16980353181)) (node (lf 3408159) (lf 765686710825992200) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 129753378816036) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 7895963154052764991516) (lf 1125990074983940132) (lf 1044936279962468488)) (node (lf 44535388921925) (lf 1080959576537169966) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052578913616040) (lf 141297311399958) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44533509398537) (lf 918841536971112478) (lf 693632412504244238) (lf 44533509398537)) (node (lf 1523894) (lf 7600842271570151194654) (lf 108859033698372) (lf 1523894)) (node (lf 120410953392339) (lf 9298077857433082495048) (lf 120410953392339) (lf 120410953392339)) (node (lf 16644882646) (lf 141301337702468) (lf 16644882646) (lf 16644882646))) (node (node (lf 7969822190145161560200) (lf 7822320286348798918672) (lf 7748398204264028389396) (lf 7969822190145161560200)) (node (lf 16845856939) (lf 9150395800859894513704) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 1135026961321525338) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 9127362568) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 8043564126041450856472) (lf 8707601877799440515098) (lf 1319071)) (node (lf 1630403) (lf 7600977387255553949740) (lf 1630403) (lf 1630403)) (node (lf 778333) (lf 17248698450) (lf 778333) (lf 778333)) (node (lf 3522857) (lf 8707773004689676255240) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111941) (lf 3244399) (lf 111062083518506) (lf 110512261111941)) (node (lf 837765199746654346) (lf 6862999529118679597084) (lf 7305676356389798494246) (lf 837765199746654346)) (node (lf 61028331806795) (lf 9298239976024551850036) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127639725) (lf 1157554856941944858) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657349) (lf 7600743184681767469072) (lf 7305658328797149446158) (lf 86321931657349)) (node (lf 31339772698647) (lf 7600896314765679738910) (lf 137447141703748) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 1135017065716875336) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979483) (lf 1157552660871446598) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008776331) (lf 7526974227183351070744) (lf 693636813369327638) (lf 102815008776331)) (node (lf 12685107373) (lf 9297996775047603634216) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 747686057956655112) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 7748272096877392019464) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 7379535382582227583000) (lf 909811792090791962) (lf 125906229469349)) (node (lf 179226167328839) (lf 1116987274044571692) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 1157506477624295438) (lf 2105567) (lf 2105567)) (node (lf 3506485) (lf 91268994875406) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 106661890015364) (lf 3162439) (lf 9933062164) (lf 106661890015364)) (node (lf 100616656707719) (lf 7896161310237346398232) (lf 1044919783328120858) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 8855337970971087274030) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 141296774578190) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789811215) (lf 3375485) (lf 13288505414) (lf 43432789811215)) (node (lf 129754989961380) (lf 8043744272225569259548) (lf 7453376411968333201450) (lf 129754989961380)) (node (lf 999913480378728590) (lf 7896107285733515526202) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1648379043718479918) (lf 765703206922960934) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1252047977422454807) (lf 6862900443329807499280) (lf 7453376396575170412558) (lf 1252047977422454807)) (node (lf 3825639465) (lf 8043744273325080887326) (lf 1062964968163213394) (lf 3825639465)) (node (lf 119311441649815) (lf 8855419053356566134862) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084797) (lf 115457378861138) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730843) (lf 8855148807692109463576) (lf 765694407407386646) (lf 121508719730843)) (node (lf 12819325111) (lf 8855401018067335692328) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 10805739540) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 7453223270889304653832) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 127553684439066) (lf 10134610055)) (node (lf 89464347826477860678582280) (lf 7895918118056491204636) (lf 9224119724561060380708) (lf 89464347826477860678582280)) (node (lf 120410416455883) (lf 9298113871936450363438) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608430249) (lf 1044923634168954900) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198697611) (lf 878287699444989976) (lf 137454523727976) (lf 113811198697611)) (node (lf 104465350082702) (lf 8043537107742221467678) (lf 9224317886243199926314) (lf 104465350082702)) (node (lf 14027432137) (lf 9298122885732774887482) (lf 14027432137) (lf 14027432137)) (node (lf 8121131093) (lf 1157540564364312618) (lf 8121131093) (lf 8121131093))) (node (node (lf 84626873552489231146975240) (lf 7895990169053459496976) (lf 1044913186661007374) (lf 84626873552489231146975240)) (node (lf 67623924883483) (lf 7895990182247599030312) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385241) (lf 8855419057754612645974) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 1157562559026380908) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550765582) (lf 9150341748868272947224) (lf 945838392905187350) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 8855220876281263800364) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 557089) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 945830694041976840) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170948) (lf 3440993) (lf 93469628776486) (lf 9740205152083657170948)) (node (lf 1342104577880981547) (lf 6420241642551826022428) (lf 9224263839749136498724) (lf 1342104577880981547)) (node (lf 12249052440094493458500) (lf 819754096684089396) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846250187) (lf 738675003700289562) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 981891933633462330) (lf 693632415322816526) (lf 114908697059465)) (node (lf 64324987297813) (lf 8855220868584682405918) (lf 1062960569982206020) (lf 64324987297813)) (node (lf 119861130453186) (lf 9298086864632337252424) (lf 119861130453186) (lf 119861130453186)) (node (lf 136354878636214) (lf 8657944644) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 50031738724379) (lf 8855364976076177129488) (lf 81371645640724) (lf 50031738724379)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 52232909840411) (lf 1135043453995942008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 127552476479496) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 6715425574329711493144) (lf 747682205102555162) (lf 1351717)) (node (lf 42336097181701) (lf 9298077842039919706156) (lf 42336097181701) (lf 42336097181701)) (node (lf 761937) (lf 15839010924) (lf 761937) (lf 761937)) (node (lf 3260715) (lf 8560235080896750436360) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 11409408042) (lf 110512261243017)) (node (lf 1053944579064422538) (lf 8043600157037493141532) (lf 909818389160558630) (lf 1053944579064422538)) (node (lf 61029271330891) (lf 7822320307239519846454) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091565) (lf 747687708901818404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108257235077) (lf 9297843639466133225488) (lf 765690006542303246) (lf 117108257235077)) (node (lf 12416639143) (lf 8855274911780210950174) (lf 9224281872839343685702) (lf 12416639143)) (node (lf 990910679573217428) (lf 927853681880711244) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727731871803) (lf 141300532674630) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759242) (lf 8855139800492854706200) (lf 7453223278585886048278) (lf 837756402579759242)) (node (lf 12685058205) (lf 7822320299542938452008) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 141296371531784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375377) (lf 6272559592575707807752) (lf 3375377) (lf 3375377))) (node (node (lf 125906229436549) (lf 8855274908481676066840) (lf 84669777870874) (lf 125906229436549)) (node (lf 127008023060679) (lf 8043591159733843034158) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 738678859104550926) (lf 2105565) (lf 2105565)) (node (lf 3473723) (lf 115458251046926) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 4630585349) (lf 3293511) (lf 91269531746326) (lf 4630585349)) (node (lf 819750800968704134) (lf 1080947481909264408) (lf 1062934182240288794) (lf 819750800968704134)) (node (lf 119310502125705) (lf 7896125293534955274286) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 738671705165406228) (lf 15638257863) (lf 15638257863))) (node (node (lf 1216014782356914191) (lf 3473789) (lf 129755928952906) (lf 1216014782356914191)) (node (lf 61027123585067) (lf 981870489130188828) (lf 891806192090267690) (lf 61027123585067)) (node (lf 7583965263) (lf 9298059835337991585850) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 1157536166049300518) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171548823) (lf 7895918111459421437968) (lf 891790799330131982) (lf 118208171548823)) (node (lf 8120639513) (lf 981871588641816606) (lf 129750157607020) (lf 8120639513)) (node (lf 118211661586583) (lf 9298239990318203011150) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 1157562557281550418) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939732) (lf 6346436649659320827928) (lf 945838390623371286) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 9298140890235679752232) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 17248206870) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 9224110701968642834440) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 137449289236506) (lf 13355901063)) (node (lf 128104447402149) (lf 9297870667660967264284) (lf 765702103988781092) (lf 128104447402149)) (node (lf 129207314800843) (lf 9150548926545760272430) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803273) (lf 141297177231380) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6420178585566483398790) (lf 878288799225069596) (lf 950382) (lf 6420178585566483398790)) (node (lf 7583703087) (lf 7379472335485979164702) (lf 9224416965435002257450) (lf 7583703087)) (node (lf 14027399313) (lf 9298140900131284402234) (lf 14027399313) (lf 14027399313)) (node (lf 7852433461) (lf 141298653577258) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 7379508356586416799760) (lf 1125977980356427790) (lf 84122774184073)) (node (lf 12685107371) (lf 9297942731852075089960) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 1080981566769725526) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 141304022384750) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843104918) (lf 6641611576436974796824) (lf 1125982378402889750) (lf 8191210140627843104918)) (node (lf 2105535) (lf 7527109346167288709164) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 13288128545) (lf 8523604047) (lf 8523604047)) (node (lf 3227943) (lf 7453376393276635529224) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 115459861659686) (lf 92919001325703)) (node (lf 102816082665643) (lf 9297933718055750565916) (lf 9224281854147646013476) (lf 102816082665643)) (node (lf 130306960629963) (lf 7896107282434980642868) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 1157518573057687578) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 5829855753602429288464) (lf 7305649321597894688782) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 7527082316872943042590) (lf 1062964968028782660) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 8043744296414825070664) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 137449758998596) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1270064576834273307) (lf 1134986279391297552) (lf 8560235087493820203028) (lf 1270064576834273307)) (node (lf 8389107771) (lf 819747499614322728) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 17247928353) (lf 67626072629275) (lf 67626072629275)) (node (lf 3449251) (lf 137448081276936) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447624741) (lf 7379517368183718068248) (lf 7305676349792728727578) (lf 1315079681447624741)) (node (lf 1459212463588810756) (lf 9298086849239174463532) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056857) (lf 2105454) (lf 1056857) (lf 1056857)) (node (lf 3440941) (lf 1044909887723470856) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7379454317793297612932) (lf 3482023) (lf 13556596804) (lf 7379454317793297612932)) (node (lf 11068316686594672508964) (lf 7600896313666168111132) (lf 9224281855247157641254) (lf 11068316686594672508964)) (node (lf 100949364644900102929465358) (lf 9150485880549023481910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 141298250580004) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 6862891436130552741904) (lf 8560054940210190172174) (lf 117110136283269)) (node (lf 12819292327) (lf 7600959365160463040542) (lf 1044943972986585158) (lf 12819292327)) (node (lf 120960776315028) (lf 9298140910026889052236) (lf 120960776315028) (lf 120960776315028)) (node (lf 8255135803) (lf 1157552661139882058) (lf 8255135803) (lf 8255135803))) (node (node (lf 981886983952621706) (lf 6198817661073102192664) (lf 738672810045767702) (lf 981886983952621706)) (node (lf 16980091037) (lf 9150485872852442087464) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 1157540562082611208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490065) (lf 6051207670890045292552) (lf 3490065) (lf 3490065))) (node (node (lf 1026919682362613892) (lf 9150485864056349065240) (lf 7748524308352129875994) (lf 1026919682362613892)) (node (lf 127007486173319) (lf 7379535394676855488558) (lf 127007486173319) (lf 127007486173319)) (node (lf 1777825) (lf 88520216051726) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 137448483930126) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 10000343173) (lf 3490121) (lf 10067230742) (lf 10000343173)) (node (lf 1035927981531652230) (lf 6346391615862070296604) (lf 1125984577426194458) (lf 1035927981531652230)) (node (lf 8560262142083443769480) (lf 7896134300734210031662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 81368424128532) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387275) (lf 3383707) (lf 127557442535506) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 6346436652957855711262) (lf 8560199070791429079082) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 8043708259921224646714) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 1157554857747251238) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782145159) (lf 711647914417700880) (lf 909805197436993550) (lf 118209782145159)) (node (lf 16711622839) (lf 6420241649148895789096) (lf 16711622839) (lf 16711622839)) (node (lf 14430036119) (lf 8855419056655101018196) (lf 14430036119) (lf 14430036119)) (node (lf 1153060609606779068) (lf 141302814376040) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 17044242358287) (lf 6862945483724127797272) (lf 7453376400973216923670) (lf 17044242358287)) (node (lf 516129) (lf 1080956278002286632) (lf 516129) (lf 516129)) (node (lf 14832804045) (lf 11006148641) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 7453250292487068925960) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3424597) (lf 108862657576996) (lf 13745036271621)) (node (lf 128104447385737) (lf 6641584557038233780252) (lf 909817289648930852) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 9298140893534214635566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 1157518572789252118) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842271574581174406) (lf 963877533110681628) (lf 6051207674188580175886) (lf 7600842271574581174406)) (node (lf 7583703057) (lf 8043555122140730982430) (lf 93466273890346) (lf 7583703057)) (node (lf 5839167571) (lf 1080966173606936634) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 141300532297796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6789122479188201341064) (lf 8043618164838932889616) (lf 738671710131486740) (lf 6789122479188201341064)) (node (lf 12819325099) (lf 7600869298665473605672) (lf 12819325099) (lf 12819325099)) (node (lf 14564368585) (lf 9298239996915272777818) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 81372987424776) (lf 3187075) (lf 3187075))) (node (node (lf 270367) (lf 7527055291976643887128) (lf 7305649328194964455450) (lf 270367)) (node (lf 1515681) (lf 837764097147093036) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 17248632906) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 891787500795248648) (lf 3408169) (lf 3408169)))) (node (node (node (lf 92918464454789) (lf 3342697) (lf 11141021734) (lf 92918464454789)) (node (lf 129205167038635) (lf 8043564128240474112028) (lf 90167739007012) (lf 129205167038635)) (node (lf 1062970472298815690) (lf 8855364995867386429492) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441600868428) (lf 945840589646340122) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 46731190509573) (lf 6641512492847125954576) (lf 738668411596603406) (lf 46731190509573)) (node (lf 12685058197) (lf 7379517371482252951582) (lf 1126027458379579460) (lf 12685058197)) (node (lf 64327135043605) (lf 8855419050058031251528) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712016057) (lf 945864784204152902) (lf 16712016057) (lf 16712016057))) (node (node (lf 120407194837147) (lf 6420169582758764707864) (lf 81371645984788) (lf 120407194837147)) (node (lf 4094009373) (lf 7896044225443127574568) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 1157506477221642248) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 6272532570977943535624) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 7896026202248525037592) (lf 765696606430642202) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 9298140892434703007788) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 16778215457) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457327) (lf 74774576218120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 901188) (lf 11476787339)) (node (lf 103915460059301) (lf 9150422815860589019164) (lf 1062940778907402278) (lf 103915460059301)) (node (lf 114912858267791) (lf 963870384271835190) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368015970476) (lf 945846087204503585) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087250813060) (lf 7822122127965194256400) (lf 9224137726864941989902) (lf 954862087250813060)) (node (lf 1499303) (lf 8855337962174994251806) (lf 1126008766681956422) (lf 1499303)) (node (lf 52232641470487) (lf 9298276018015710412876) (lf 52232641470487) (lf 52232641470487)) (node (lf 138555311341754) (lf 141300801060938) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 51131384569877) (lf 6715326495137909162008) (lf 7453232285785140805654) (lf 51131384569877)) (node (lf 4228341791) (lf 9298077839840896450600) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 141296371875848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 675614718278418440) (lf 3211543) (lf 3211543))) (node (node (lf 1324087980348211239) (lf 918817895323631640) (lf 891797396399898650) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 9150422825756193669166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 945844441963970574) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 93468420816916) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p39266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f869c3842a9b6736cc02093df85264f7699e93db8f9609426d9c041007e067c14993d505d20b9c06181c50026005c1af93db03121e7c3aa87f91b660eba9edc19f007e010414993d505ca162410187b50e861e540ac93d9865a0b1a9ebc7e10fc61d543ab87f90f420ebc2e8c5d103114f560ff810d27a71ee49e8c8690f054f3e39d87371a3a1a1c68b53cd852a0a6c6fa53cb8e761cdc6268c470cae306a9e4c5f90bde118a5b2c5f9078603425b1c73b0e722d945ac862316c54cfe99f83e2a78f212440b535fa6be10b29e2d3b904a91d163a28000a7870a4c12a53c1804e02e29dfc203277b076c413c7a90f651f4e39d8739104d1d4e3a987d2a7771d4c40653b98fa21d3e000874d8e9e1d329dbc00f00420a1a9dac42d270e09529d9c7530f794ec63de83e7275f1d4c40c53ad911a1da29d5c517006e04a29d4c73b0e7218fc320840304420f8c101933f902e21243dd4d358046003a642c73b0e72189c3148c84904f189c3148d3483e721f441340df8e6e07cc06f86fc8d6f00740ee40df83e61cdc35b80df0dfe0d1c99f81568f9b1f340ec87470f59055e0ab8f10a74f1d4c3d8533f865a4e9c0fd8eaf26424cfa9d3c32d27460a5499fc7390d924cfc12a53a58d523ca29d1c6a91d71037e35b81f303f61cdc1db86ff065a0d1c15580df1e223abc14a93310f961d0c3da8f150e7217e42fa8ec726b6186c30a8ee108363c2c20282030c4a304206fc1f30e6e1bfc1a380dea743077441bc7a90f91037e06f81578d523cc206fc32d0bfe152c39c86a91d7239ac30a829526621f2c3e687cf0e861d1c3a587b50e8a20dc3cc8207040600040ab82e504424df400886cb03ee13e417084c501be38da9cdc73b0e6e4e6a9a1c001268607729cfc88b0ef503de07b800ea73b00a4007539b850219ea9ccc29504a14e5e27c86c6a72b0a6c10346b783e61cdc2b686ff068e1ada9c9c0dd1c6d4e460118100a71f22343da8204a71b17fc39d87390bf217d430b841d0c8d4e2e2fa85ef004613da9c4c61709111ea644587a8a70710ac9afc001104e4d7643e8744985b015406946b79bae1adc2ff832d0a961cec39b8c2d0cf24cb62fc85ef08b54ca600e81d8985b07ec1db82ab0e761ce439b85f90bce186c30a8489185a3ab475a8eab1d723acc23586951a2a31263568d16985b0a5499887d10e9e20ac62493291dce3ba46168eee98933bec7818ef7185b1a549ad4bb1a70a10b239fc73b0e6e4d7c5d846b7876e07ec155832d0796152c39d87390bf217bc3058dd7265a30b4307845927064d7462493891d6a39cc75c840308960074322842b0442208c39f87a9100a076c35b83d8a6bb0ef4144873b0e6e3ab477d935d1cf94e266248eb51ce6112c00e842b26da0f52624d33118924e1e3e89385909220aa9c1c3bd05121cec39b8ea91d9a39dc9aec29526b930b699681fb076e0aac61653799cfa08a477b4c49885610b42259378985b152c9c1829526621f443a7882b185a3c0c7948ed5185f112c2154c2d8e721cdc6168c490d5e1b1c2638c2e985b1ce435686b30d8e131c616535b8e761ce439b935aa70717bc2fc84590e761ce439b8ead1d6a3acc75c8ea90d2a112c9c0ccfb26ff1ab467c533d8e861ed4101532d83f61ce42fc85f50bce0f04308860d04861b249b382e50912106c99e8ead1d524cb47598eab08d610145b6537d9d1208a478f53618e861ed41004b9b8e761ce45d18b9b0d0e2cd20f9c7370c92193c32881f30e0236fc2f785e70aee152c30293611d6a3c9c14a9379085a20949bdc7430f6a4d8e9b182c6a6f311ac9b38ee8a6c336fc2f785e70aee152c302873926c23adc363936709f23aac9bbc46b26eb10b49b9c3e726e34d54412536f88560f649b6c82326d7222c40253619b7e07ec1db82ab26c2375a9b4c01b07b14d9e39c85150d8d4d9617282c6a6c3152c163829526c21d0c3da936385ca081a9b0c7cb104a0944215935f8e761cdc32d865d18894d7613a8ba917632ec432b8bae83e7194432786490c0a1ce437d81f30d914d6e62186ad18894d66017800ea6af076c9a9c00126871ea4445873ca64f009c0074bef88960f620f9c32d0c0a180417282c103e6395c9a9934c83e71ce40fd83b70d8e13e417282ab03e64c9c28a933f04aa3ae47568eaf0aa62fba99fc2e526714c9e9a1933f0e9e1f4412a41f38e721b1c27c9357052a3c9c99393430e9e1eec3e8820504a60884138827503e63a1a993c2950e723cc436385150d524c9a9abc4f91d724cfc28a86a91d5d4cfe75b873b0e724d0c755874f267e1eec1f38205102208843a186410e824cb4000801103ed4d564468810a6a739a414a8e56a6a321f43e6534f9cd23bfc2a98f10a69b4ce412a4bed8e721cdc5f68c250d76309a9a5cd130d0e343a9a4c3010a414d1e28b84ce987b30f477a53458cb6197469f4bef8e721cdc5f74c3d8d523c0a5f7cc3d187e1aec5f75343a6863aac99e8eeaa687205c39d873907ce0f94201863f267e3c6c9a0c4051da14cfe2358ead267b0a5499dd3312673081c99bc7cb266b22343da533388d60f9a998c29504a94cbe14a8206a65b3acc1148e72a6573acc14a8f1aa65311ac21653278e724c84992c2ff2647187436453219e220a5474c531f89420af4313869aa63b0f041048242a63717e42fa83e90835) (ReplayFast.packedGroup 6 0x67c119803d002e004c0218149281e06cc4be944d12b207241e254538fee514644f889ca89f14fc07f544d8026005439687370e7226544c9899106ba1aec18882d70fc21d543fc83af07020e1c0a9810d28971e54a24c88d0efd511e39687370e7226544c98991071651161ae831128271aeca0541b3807a005c009803f008605240cf8233281e040c04581c7036606d41cc83b10bc217140cc9412a88749742a99256a7af0d4418483af27ae0b42a13c9b90122276aa0fc2470072107aa0ec9b70122274aa09c95f012225a2a07c1030116072c09f93d50a46178c2f585430a8e15240da8af91602289c0748ad50d7a0c44552858d16060ddc0cc540b85ae0ebc9ebc7e111261fe2552c73309ce20f4550c75505cf21fc36c4233833e0524081803f0082030c0e2808b0026005411986e305ce0c1c1d983b928222a844bb8321063625f44bf835b283a502c1a6824b05a21f8c9eb875707061f5c4bd827704ae25e2550c3b907660c1c1918327063a507c5538aa515460d341ad824b05a21f8c9eb875707061f5c550827704ae2a7a173c233033e040c021803f018a07140098017002a00f4008940f05ce400400b8015286a05e473bc01101f11e5e43e87969ceb39dc73a83c485cf1b8c0bc8103039604fc9ea85eb0bea150c2a385492826040457c8b0107620b8438f92450d722c0a119c2e7033e0524081803f0082030c0e2808b0026005c00a8011284e0ecca088179288625dc19080f91ff608cc7fe544387720c8c193831d283e2a9ca2181f12079510ea21904d068e0a1aa21c1f70bfe1844146905104ae0862a20c2a304dd50de30f860aa84f004401e8015002e004c0e280c5008200fc02182e70206503ca1b8179033e509ca18944305c25102a21d04d287e40e2a20d0111ffa50fe1a182f7058d509e1da8179020604fc9ea85230a86151c2a4853d02022aa457d8af91602163c399943d156e0d7ca13543d83be40f2a1bc19f286d50ee31e86e0a873264c35d8990a86f05e4a099431286a36447fd8d8f05ba0f12a1ac2e1207950ce324867ca86303e4800542f86da077ca16cda31b420f12a15c36d03be0a1aa14c3670589504e0bc810327aa504c29185430a8e152429e8ab715f62be4580835f0b1e1ccca13c1890f3e1e843aa8757109a20fc27d84e0a83b0d6ca0e54258c9e1162745ce8b1d1a0f12a11c1cb27aa17d41e2542191061f8aa0cc6510c15504e0e59419027d503e0a4808b038e06cc0a4940f029e504aa0fc355060e0c8c193831d15462a94a0ec37b27ae0b42a0dc60d0c1550660e593d50bea150c080941786da0f12a0ac61108b1504e1da808b036a0e642f185bf0b8a4f544e38091140950460e381b2a81f0ed404581b507260e642f185c527aa50364f480911375502e55383271301386e3d283af0eb61ffa70cce191c360f12a04c9b127ca2de2747ce8f1d220f12a03cac327ca25ea9fcc6a922914f6e3a193da8f9f1e6443487cea7ef150c9ea53f3858226029f8c2e101f14e1e214938704a54f960e5854702894f560e58144a723071c1c981b28ed31da444688249b67181c30e93f68e97026c27fd40310250b9e020803f033e36cc0bc81030026005401e80110e960b9c9c893d527ca0a6c048808709fe42629f6d33510494f96008803d002a004c08181791b66010401f819f27220b9c3a581fb0116005c9ea829b012213fc9f2800f0076005c9f28291007e005430d90990ca6182c137826b065a05643ca87430efe043417282c303d640f29eac01500264f5417286a727c60b0a9f2c3c920ed1ee61b193ec85cf010401f819f1b6605e40a48103018607140458013002a00f400893910f720b9c14d90b9008200fc1a382c705ca4f923dcc1030026005401e801127e240448268de10f714fc6020803f27e54e467ff8dab20761ee617082c3272203e4179854302891d2e020819f1b66040c00b854b0e9615542ab90630f72021c83b47b983f6022c01e80110f724ffc23293f905364fc2a02c09b0f6e500e43e876aa7f34fe485147b9a7f2424a3a5c54b1b6607ec0a481030116005c01e80110e96108c2a987b9210619441a3870685cf040c009801527aa0b9417382c7067e0d1c131825d1bc206cc55953f3868e4fd4163829105ca4f523dcc08927f241a23a5c19f002600543a5906f21720d1c3dc8087058a401417090408f73067c3a590b920de1ee414893f48f73067c3dc804127e11ee601f80410026005c00a846501224f541729403280a021c7ff940120751d2e020803f0026005c00a829b04064f543db87b905ca1d1c3a5876b0f06026c087846508e613e4a0183c9280a002404393f320c950169ff9062a8074014820940185c20b0a9ffc3c90ca6110a27fd3e9085a0cb441287430efe4d9408644fb89fe13ec2ef53fd87c620443a1882508514fe61e5800f27f200ea9fac65127e94fee1e393f98a2a133a9fbc61b0076003a3f6c89f0fd94fd61a3826ea7e7186c20053f181361dac3a387b704050fe61e383f8a7b30b949ec472b8e5e16dc39553ef8e5e1caa9f6c7310b2a0ebc0c487f927d7224c3cf45d1875e21d443b87fc85cf0d7c13b87d50fb21d543ac87f90f46174417353e982b21e643a5882908594f9e2ef8845113e212a9f2c10d05d31e0c3a587b904090b9e17382e9075d4f8e82582e1201d)) (q (ReplayFast.packedGroup 6 0x5ca184b27895e1f542de842f09152ac639c89fa83030e441ca81809383261c04689c095430a4c0ff4a898ff20eba543c39114a70e541634a4d8d2a1a3a522c10b13b526e6149820289f725fc04689b8846700f408193d50a86072c09f80110202060e00b80152869056e0ad8091011e2b0a0adcaf7011a301a0a0c1b30206010c01f8041018603140e2808b0026005c00a803d0022071c0a08233060e0ecca0881bb0b5216fc2e185c5030605740ad84fb136626ac4cf872f07021bd4522831913360d44525c729148f514c1d74a4593661cbc4ce874313360c9436544fb87660714045832106360ca40c0835909f629144d8800e948b17942f183c7083926c610582b089f70714a0e94270e8650320c1c1030116071c1d981bb0b8616fc2f085a907820ee40e28a4512b626cc4d589a90e5e16240c1879d0f3e1d7c3aa8845109a13ec2ae86e30dce1c7c4d84a45864250c2119c233147f0e5c1c982c6947b077c1244a3b9b661b224fdc545287506060c089fa8fab0f1c1f6800e8467071c081808b282206ec2f3823302ba1f541624a1981ea066a3eac36f078908ce08182330faa022ca0881c70376170c2df8013002e05d40069001002600549f182e1099e279e35490428fab022c0e381bb0bce0d941e243598e5e1ccc50c42778eba215a119c011002e004c0a0943083031cbc4eb89d10e86279a0a0c1c70366040c0218041018603140e2808b0026005c00a803d002208cc18383b307720f041918327063a0caca0881bb0b5217842f185bf0b8617140a083590302057407582770faa1d0c5a88b4f0b022d323eacb5f16c216045ae4277968a2d042c08b42830301041ac81b30116004c00a82770faa06040ba47d581060aba1acc72f0e662e8a0c0c1b30082030c06281c50116004c00a827706b21f540c08a47147e292c29383a70d76293438f834b055d1f5600980150f3e1e843aa87570ff21f8c1d782d116920e1c59d43598faa28fc1ac8a3b107b095c15748338eae22023eac35b168a2d1c5a185890a4e060c367c5df0f3e224c4264277838a09dc367835b03021e843ab87e305a11b3e5228091147909de5938091167d08ce0e38103027e4f5429185e30bd617d42a185470a9214f40da81bb06f20e4c1cb839904ee057c07486cf0faa08cc397873319c908ce41985830466315c9eb8c70906731649eb8c728fab335462a8c6f0e664f5a367cc950e6632346478c910b03160c119427786f209dc5ac8b771696290c1aa8733061a09f670d818084ef04041bc827d14b629b45448a8714e61cbc18686cf03be294c1a9824d075e09dc3fc84e191261f5213ec3b10b0206043cf87a10f461d543ab8759109a20fc3ec86cf03be20cc2c784e109ce2a8441e827d04ee1954126872318221ae4609483d978620f45e24aa1991e325441ec73309f520ce5e08c8d1812093413b46cf8482092430c86ce8b030ec41aa836306be325c5da81df048250fc38f44e58b0216742d1898d131208ce2d5883c8367010401f8043033e08cc0d9808b020605241d9941109ca25dc3edc32106360b0a3a1c37b27ad13961df83b9060e05240818013002e00f41918327065628745548aa31562151c0a080eb155a1af4296844f1556162c55243a78e660b5c55087e0836708cc0cf8149008600fc02080c3018a004c00b8015007a503c0d9895912ee260c0e4883307620edc1d384e5032e168c2d285a7131226144c982e303be25e41b0874289cb0e9c41983b70762067c01f803d002a005c00980c50186010402181490466503c0d989590392260c4bb80f5131250f44bc84e5130a1d0c1b089930b4e06623a1c58b28b6263c25a863b0d4a19543ed44e5833e00fc01e80170026010c0a48233281e06cc4ac88330762113e0e4945c874f00f400b8013007e010c0a4819f0466503c0d9897d10660ec40cf803f007a005c00981c5018a030c02181490466503c0d989590392518c4c481990b0216742d285a7131a26144c983a70e621afc3a186ef0e26225444b87570eb220fc41884e50aa6113a41ec525097a177c2708795909a1dfe449883c8e870de44c08153071e1e544bf89950e860c24397877f075e043c3ff85250b66214e3ad88530bbd517e1c8945f13010e9e2c5883306f206cc01e801700260714062803f008605240cf8233281e040c1d383511302054c1c88795132a501c3a180910efe043c29285b30bbe212c426875f0eaa22744178729089e4fa62ab93e8a8c720cc1d8819f007e00f400b801300860524119940f03662564a30c1c90b460662a2fc379072a25fc4ca944d8e5e4f5a419c19f007e00f400a801700260314061804100860524119940f036625640e48977289a0dbca2f81970b4a169ca178985132625e41b08832a8bf067c01f803d002a005c00980c30082010c0a48233281e06cc4ac944d06de07244bb80f5131250bc4bc9457078951762d28198a8b7162c32d87daa8b30fb401d54578e6e1ce439d89931322263c2c683610d7214b432c84e704fa20fc44187d6a89b067c01f803d002a005c00980c50186010402181490466503c0d9897d130625dc4ac8011289a0d3c1b9837712f2264c4198985095e515481e84210c6a07e2a2ac5230a8a14fc4c8898906221af42c68aa49067164432e87db84fa114c3ed8855106551360e280c3007e) (q (ReplayFast.packedGroup 6 0x16044ce89ab136e058c007827d842a51620c0c1031336060439687370e725024a2289ae8303266c4d084a9041a06044d382330a46178c29c8545135226bc2c083110d7a26ac552858b167e268a119c9a709520c2457c89ab0b0226a20c0c9a10a7e0602106c733135e12a439a89ac8303268425481c90b4617f42e089a9021626741ca83c50b460dcc0f884f7031646f209fc1c902060714045813f27aa4f9407480eb0a46178c2f985490a7a2aa459e8b6f16ee2dc404786bd0e660c442c08b6d154a2dcc2c58b3f16d5043e0c18141008600fc06180c5038a004c00b8015007a09f40878983011a06ac0d689bd0302083439687370e7227e44fb8d9101ea14944f8420d86de072454383c4830307244e88181032e0f1439687370e7227e4a2289f6832f0da4162410f802200f400a801700260314061803f008605040c1827d0392040c087836f041a065c2f185eb0bea14e42a2853f04660f141ca86ca8467023408181c5011608cc45a89c51392270c085873309f6160419389c6832f023c0d681ab038a022c1a783590e5a1cdc39c845309ca065c5048a0b14021496296879489cb1d1c39c86ca88a703d46c8435986de07241e28391072a50ec1ac8525032e28344f489db14120c343958a010a5a26fc502859d0b7617f425784b513fa281c2c585df10962134427875f0eaa1d5c44e882f11024fbc27284528a4b0dbc0e483c507220e54a1d8359137612a4184872b0a4a284c50a89eb141e284429689be8a4b042c4ee858113c10d3e0d6808d020607140458233032e271439589c30a4a0d3c39687370e72272c4e487958d7216341bcc5df0f2a139a1a7c4a90612271c2c0873328762722106c1c501160d3c3a3820d0a721514365420d8e8e08344c3819707161b2a106c74712fe083439687370e721cec4ca89931322263c2db8387061a1a149f7889d0ebe1fdc43783af0d360d843108a3d12f108361b781c9078a0de41c88995130216dc106943b13221cac4c4852d132e26fc4c6859d169126fe39785830dea1d0e2ef87430e5108363a3820d0d95265e2db872f095e12d44c2898f0b161a142ef93ef0e875144425420d8c7a091c10686d0869f071404582330e86178c2f585390a8a14fc4c5899113121ccc2c0899713190c9e1a7816308720c9a4cbc4a9137e058c4cb49bf86de26de0e48198932f1f5424847438952065c4c5838b13221ccc39589890b02263418483b728ae50bc4bc472b86de0e9e0e485a314310d3e3ea800f041e00ea184c1c9137d043e01e8015002e004c06280c3007e010c0a0818304fa0714045810f0356023c39589970a4617d429c85450a7e26dc4dd830916020b12184c1c91382277c5098a0f06121ccc35e8743074e27ac1a78b3a9383042c4f189dd0e660c4435e8581154a27842c58b4113b126ee50187471489265e4dd89970716065c3a386ca937f16744e0499783921d1c4ed8309137e0e2c50487330e8627a41b483c50e6e265c50549bf87222834a2689e89377274c0cb89b793aa042c4e78747872a16a2395c08d0206071411989b709521cac29185eb0a72151429f89c51392270c39983110d7a160455289c70b1620f44df472b895202340d681ab038a022c1c589c90e660c440cb89c5021613ec3a3872b0e6e272c4cbc35d28251cae0e4872b0bf91d1e2ce85a3138e16044e1472b8b7a271c4e68351160226ea272c6950db50d46188873306a1065e25485c107d21242087c011007a005400b8013018a030c01f80430282060c13e81c5011625f40cb829128be16a44bf810f15622642087c1830392050401f80c3038a004c00a873306221d0c272898101360da43b583c50e8e1cdc3c08993021e0d7435d8527074d16a610482b089cb0c4439981c90e8626041b483c50e6e1cec4ca8993131e0e1c1ae8685148e1caa1c5c7392875065e4be81c9020607140458233280e13941c585230bd614e42a2853f28aa262c4c8898913261ccc18886bd0b020ddc552898d032e162c0b18b2713091396a27838b839225f4a2389fb13221ccc2548af91316265c1c584e50bf90e2e18887330b5216f44c6899507162c044c0835186a21bd45254b0183920da41c783c495f312a41f4841c932f25f4a2389fb0d9509f60e48103038a04fc9ea93e501d203ac29185eb0be6152429e827d011a265c16283690722508a4cbc1c502b630246058beb18221af41888733154a16042c58c0d180a20f6217845a864f132c2bb427d82064f5429e8549039204fc07580e927ca05e457d8af9281e2b5458086bd03160c44399858128462bf41bc816515c60d44a054183828206cc021803f0082030c0e2801303060c1c13e832713422aa45218323065606ac59e8b4f16ed0c9e1838321064e0ca44e8898312ca2d644fb427d83060ecc1838141036600fc02080c3038a022c0098b4d16ba25dc4ad808d0356023c4cc89a516be09f41aa835f133e20f44cb4b5f89520f043998735135e26b64d686370d452d76191831d05852d360098017169a40025acc1ab169f0d6c399827c969b060c19383211ced2cee1c883c4938316f42fe4233967627020c1c1830026005c8004183830608ca5a4c5bb0bf92d1e6d88db507892d162cf845a968718bc31a860a968316f42548b3f885e123a352c73b0d492cee048808f280d08ce00882330026) (ReplayFast.packedGroup 6 0x355478d8f230e1e26bc01e82310f821d5c3fd8873075e1a7414b8497094a306c677894d01520aba4d7c9ab0e761cdc33f81eb0cf2268c39c8d0119fa077c5c086250bf217d41e183c101aa35ec4a68045135e27fa4d5c7370e72340468189ab18b92776018800e93b70f54449c7b103b121d63cf88930f151a0e3ac88748cff1a0c300867e93b30ef44ec81e9051d27662fc83c3077a003c4ea81df00ea034403f828c93ab0ef414749d38cb237424e7c73b0e721904037863e93971cec39c8f1f1d1208fc323c6470bfe19124e4cd731ade10146bd49c790ee20724e2c3c10486091c4e1c021264d1f1e3ae87c6938308fc0fa49bf9166003a4ddc6891e4d08ce4dd8c7b0e76321c39b8c8b0cae08cc6e849bb84664f224d9c085001d26b6438818892ff0f9449dc3d7113b4dac40748718bea17bc278c0d709ed08ce39c82330bfe1b22119c739191217d42f7823309e214b443844f184661cdc39c8c89191617d42f784f10d7221c62768c7c8eff155c77a44f1935a195439c8c890e76321c39b8c8b0e5a17e41e184f114e216541b1877f0e2e0ea418a831711222d5c4f2875510e21a7425084a518f224ec03780d489e313c406b873b135a195439c8c89190e1cb444e86dd10fe220444387550eae1d6c44888730f2225fc4f281c3026a00f44ce893b134f0afc252869c92ff1cdc645872d01d603a463e8c4f0b1a23361ae8716913b0c5c18889e501d2313a278c2330bde0f0c1de84f1134e26b432a873919121cec643873719161cb42fa83c3078216541b187170efe22441d48315062e1d545ab89e510e2051c34e806f094231e2278c73919121cdc64585f50bde1ae42788c7c8eff0d8c2ca86dd0e2e175643f84e391262242119c73b0e6e26b432a87391912321c645872d0bde0f0c1de823316ae0c5415e84e301ae17543bf86dd10fe22043aa8757112221cc34e85cf0e2e0d8c4d3477f89c6035c39c8c890bea17bc29684f718f9175639b873919121ab464544e38e7232241198b57062a12ec39b89ad19161cb42fa83c30782138c63e889d0efe175436e86bb189e23344bf899d127601144f289af81e2051a4cec5f9078603524bfc73b0e7235ec9c68640919b1cec64382bd0e72322418a89ad0caa1cb401e82310f821f0c3ab875910e61e3c34e85dd0942129409a8c79127601ac4f245d58e5a1cdc6458739191226b425d823316ae0c54271889d0e76321c15e899d0caa23342fc85f50baa149c298869d18fe31e443987570c161f041f78231007a10723bfc73b190e0af439c8c89062a26b432a872d0bf20f0c44088850eae1d6443987c30d3a08c4252803d01aa24ea271c6b90a5a163436e84e30efe21fa44ec2330e761cdc4ce8679088a19ec13889ad0e723224645889d1e3e3b2c35d8827803a209c1ec489d8e721cec30a8640904f20349d381dc9017209c10247b18f5e18be424880a84671ce4644862f18f214c439d8c870942088439b899d0cf2111433d8271135a322c46683c1077a26bc62781df05c6182c16380d713661ae463e80f113ca08cc7418ecb03ae00743d893bb07b108ce39b873919120c5c0e1899d0e7619ec0ef89ad0caa321c39683c10c3208cc01e81350f1a1d5c439869d056e22744bf49b38c2a3c7a4d7c73919121cdc64589ab8d763772317c99d119a26ac317860a935723344ce8737135a1ce46448c8b1e3e1aec62789ab058d26b639d8c870e7232243118c790c4a2d5c310899d119a17e42fa83c1077a0edc16382c3135617fc308842104860b8c01e806d00b6019c037821f01ae24ec00789e5038a0afc2528263062e14d409a878d0eae1dcc065808b055d26ae39d8737078219ec0ef824900b6019c007825d285526a63f1888311291e4e3ae8792934f066c53849a580ce003a4d1c64b0c0a180439d87390e6e17e432081df168a1a0a4cec7391339267e0a786ef1cd9267630286c892ff1cdc39d85f90bde0ef4143897e93371ae46ee49978e761cdc2fc85ef0c2225fe33d86830c96116a45ac345058d22ce2fa83c30782050c0148146913b095c5fa484b8046020c007483d86920b1a41cceb51e4e0a5474f482f9de611ac79b479580fa05da3b0c001107221a43a44747869205ba367c1b102e116063d9854591161d82292c7370dfa15c406f45238f7a4ebc1f244fb876e00e401982a889cb145c0c144539e6e0d663538f3086a301f4007434f8d563c42193c73b0e6e193433c43098b3a058c0cc43078726059c0dc427d8c721b82119c1df04810836106835706a6295a106ca5106c22a020d9c7330a4e16ac2ef4183878e10020c0c6cf03110506831829320a1043e1db85e703710106021803f0082030c06281c50116004c00b803d002205040c1810f060e0f045ae87db12ee268404681ab035a023c4cc89a516be12a40c089a70466148c2f585390a8a26a44d7810b0b0226744d5831913361af4552858b107a268a0c0c4a911660f040e481030b4614fc2fe83090b8226ac4d989a90216267418f8319135e266c1a8899f04fa04fc2d183b9136d04fe0b0800e821f060c0a081b30206010c01f8041018603140e2808b0026005c00a803d0022043c09f8977134202340d581ad011e26644d28181041a1cb439b8739281226bc2298525134d08361b788b30206083439589a7046617ac29c89a90216)))) (q (q (ReplayFast.packedGroup 6 0x1c2c4f2800f1bc60a34130825d0dfd0e0e32a85f90bde0ef40418085051a0dee22f89e5052d0c3628c83010d950b9e35d831105ad046639d80c30eaa06cc08c8d2684b301145cf41b38e761e7c39b8d4d0b2a070450781af8e7617d41e183c101ae036c0a38a1682331cec06187550f3e1cdc6a683630b2a07044d640c38e76070439c8d4b0bea17bc3c580c3142e14d418b813101ae031606d84f71a4d030e2fa83c30782030c0a18af91c91030e43f87390e76352c39685f90786046469b85270186255406a8b5d00d22e7c18a86da81871ce439d8d4b023234dc29380c318d221fc42687a70e6e35342ca81c10e5a0964173839d062a0c345cf82330366045409b8b1b0b6a177c0d780c51ab50b9e43f873b018631a439c8d4b023234dc293872d05ce2be436c42e78ff2070439b873b1a9a0d8c396887f0e72352c2938259075e21342fa83c307820ef40a382e700420b8a173c73b11a226fc39c873b1a96149c39b8d4d0b2a070439682e7163616d42ef849f154a0a5a173c73b0bce0f0c08a823306f60e0c65f8c4701560c1a0d9c3c3078217d40a3803d11661ce439d8d4b0a4e21343b887371a9a16540e088d10e5a01bc0318ce30946177c0d980cb0b6a35040458b1b021e05a400742598e7623442fa83c307820ea415d82b9056a2e7c5f28c4728560964173814700c626fa173c7390e76352c3968af9026e2d6436e41198e76030c634887f0ff21cdc6a6836303821ce46a5872d0bf20f0c08b811b02322c6c119830d070a0ebc1738af9026e03c406a8d2712aa14b415d82b90dba2e7c5f28b598c422832173c73b018631a439c8d4b0bea0f0c1e0814705ce2d644aa806916ba191c6e64b598e76234415d82b9056a2e7c5f28c4700c650ac12c800e85cf1cec035806f12aa0aec5cf40c38f4e1e2c39b873b1a9a070439c8d4b0bf20f0c35d8b59142e0b9c2e485271a6e392408b811b163608cc1c281af011603444aa873b0e72352c173853119c6149c69b85c90f162d6450b83110ff21e9c39b8d4d06c607043968d97022e046c58d8233070a0ebc0d782bb01862e7c0378d5a96bb01a40358a0085cf1cec39c8d4b06221cdc6a686bb0e5a0b9a5acc311038214d406c813096af1ce49924b4f8f1e1f0e43b87c2940b070c5024b4d91061e324f0c7370e76353439c8d4b0bea17bc1e083bd13c11fee3fd83ae93c313dc1718d2713c231a25a4c2c118d12d0602287390e76352c18b853503861cb42fc85f50f1a2204099810316922d0420f4b498012000c39d85e707860edc3ea80331a3235740dd808f16352d0631086da967f070c09a80cd0f1a220c3b94b3d9a4e03d46344b3b8bf217d41e08247083e27a2420c75b10812c9e307863e95f31cdc39d8d4d0e72352c35c86bb1a4e03c46344ab185323a823f4c89f0fd12a9639d85f90bde0f0c1de845b086a020404284331a8203440cc810f1a32255454d8b1b011e05346f54a8d90aa1e42538ca45148e101452bd32b1d39291e74a8eab052a3baa522cea91da20a5474949dd8102277251ec45b0cfd27fe31389fe94331ce43644a159dce3bdc2358f1a9427305461483dd1871284639d87391a96339468d8d3918960f743448eea941f0d8c0c448cd8d7623324f5c3110db927264f589c91d7e10247654a038c7e016c3204a018e7628043118a0294031cec5008ce2941b0f0451e49a38c4a268a051c5f90786028c0684a0b8bbe1e34441884e8eb31d643ba4a098142003a503c087001d1ace3598ed4940b04d443a8188935326a416a49f98e72186c36449eb9392102c4f549e58e761cdc4f289f91a99280e3148b9e940318945bd49ff809235ea4fec7370e72353c39d8d4d0bf217d42108ce70c46011c6bd49fb8bbe1b74419884e93f3196c5f449f78e6e1cec6a683bd051e2fa432d8dd093cb1cec4f249eb880e3b9a4f4c73b0e72191c6a58a17173e338c314804b1af5279632b865d17c9278e39d87390bf217d41e08241083a186431f49e18d764e4a4efc3050d9526be1ec87b18f62076a3aec73b0e72186411c86408e1f01fc993429d8eba1de214bc29d052e0ef4147870e9357089c74e49a3808a35ea387c2970e6e340c39d89a319f90a7614e870f0e7633f414b8f290d2a3cc24a6c5f90bea0f0402d941e8f7f00e4123470f8e72340439d8cfd053a18945c082970e6e340c35d89ab18b90a764d787391a021cdc68186ad05390b4e37f834b01bd0a76387873b0e7234045c083150c8e1b5c1698c5d039e0b8439b8d03077a17bc1e1819b151a0d8c2ca81c10bea0f044ef894d053a00f4022814713fd0a7639d8cfd094a0af439b8d030e5a0edc11887bf0f821d543ab88910ee61fec439871701960ebc34d808b053a0ac49e549df8e7633f415e87391a021cb42fc83c301aa00f4035823113fe1f0c29a8759110a1b724d7c2d318ba0a5c39b8d030e7633f44d5c1df1347274c5e846d78c1e1cec39c8619046e1902169c7371a061ce4680831106ba1aec0e7872d05a61f843aa887f0dad1c3e39b8d030e72340424bc6ad1e3d0a5e39b873b0cfe1ce46808d0319fa17e42fa85ef077a377435c8cf3052e0a1c19385ff0c1a13b46e6862319924d9c20d42978e72340439b8d030d7233cc4d5873b0cfe195467e872d076e073c0ef828103d62e0433c8315057a189432489a31d66) (ReplayFast.packedGroup 6 0x28e2173c2e715ea053465c475b9cd21a547324757878e4d1a3aac1511cd9028e39b80a28e071cdc2f785e70af6192437f45d18ba21a721bdc0570e72330c3128b6885cf053c0a58b1684b3015c34a86891cce3cbc77d85571a2506160c28a6484673a9c72a8e9103670cbc12941858e6e3134620899f1805030e0a78e6c8147192438140579bba0ef42f783c30e76015c54d819b0e6e353439c8d4b0d721aec59e40578e6e1cec6a687391a9617e41e183c1077a0edc061810301460354a118955142e015c14b8d5b008e01146718b9f1bba1aec6348259077a28340ef942b0c6a0316193828e80af1ce439d8d4b0bf2015c39b8d4d1bba1ae45a28d2681471cec01e80a31a4e061450b87371a9a16541b180c50e72352c29a831710e207043aa4185818a015c06181030e6e1cec6a683630b2a070439c8d4b0e5a17e42fa85ef07860f041de814315f203c406b8c69030a1e843d287570eb61f8c44c82e70e2e073c32a828f06f5031606181030e7617d42f383c307820edc0a481b71636052c0a68cbf1a8208cc50b814315f23772051c7390e76352c39b899b1a99015e06181030e6e1cec6a683630b2a1ce46a585f507860f040518149036600f40628d270ebe285c02b81428ebf14b40e0831701b61d5609a88750309015e39c873b1a960314693852d0e6e353435c81b3014602140a483630b2a07040bc88d10e5a035c00f8185001e03ec3cf805700b21d545cf8a0110fe0c5436e41b38e7606cc0628d2683671ce439d8d4b076e0ef41e080c30206508c50b83170a6a17e41e180d512aa1cdc6a681c10e5a17d435c80db03661d543c5887f026a1b7402386210842338a062c73b014603146a0856f0ab717d42f784ec818b028c04280c302061cdc39d8d4d06c605e446887391a961cb42fa85e707860f041de83b70a9603142e485ad0b6216ac68c8b1b1a6e06ec05884830a4205d400784cd16ae156ca118a1716760c5c31086150db61b2443f82c10eaa31a43f086bb01b20b522adc5f50bde031e00f84f6818b152c051808502f205d406181030e7617d42f783c30782031c0a18d91018a285a0d7c2870cf5031e2a580a3010a05e40b883450292108c06187370e7635341b18595038223442fc85ef01ae06143ce87a50ebe1d6c42288990ab612ec06381af0c0a1fe4007802308c61e9a3fcc5e702060edc1e181bb0e7217d401985210d8d06be05180850e76234408cc5f90bde118c22040c78e6e1cec6a683630b2a1ce46a5872d0bea17bc32a87170d7213b469340a38186040c39d85e707860edc0db8b1b014635040a68d9c8147030c081873b0bea0f0c1e080a3018e285c0a18af91cd5031e051873b076e179c0618103078606dc58d87371a9a1ce46a585ef020e34dc08c80c71a4e131c2bc864f0dfd046639d87391a96028c39b8d4d0466349c063c6b91cd5028e39d83b70bce030c08183c3036e2c6c46883bd029632fc08c884d1a4e1fe450b80db035e1b8c1a68087018e028a3fcc73b109a349c1db85e70186040c1e181b71636052c65f85f507820ef49ea8143003e035c3fc81af010e1b8c1a6484d8e760edc2f380c302060f0c0db8b1b029632fc2fa83c10466285c0a1873b076e179c0618103078606dc58d814b197e08cc50b819f15f203bc3fc80811c1d1fe639d83b70bce030c08183c3036e2c6c0a58cbf02322344051c0a3001d08ce39d83b70bce030c08183c3036e2c6c39b8d4d0e72352c39685ef0a6a0c5c08381051a6e08cc26385790dc61fe435d8b488ff30d8c2ca87130baa1b620d7c7370e7635341b1859503821ce46a5872d0d721c4c44c875b0f4a283a063c73b076e179c0618103078606dc58d81a3034217d41e081af1166349c063814313c2285a063c7390e76352c29680c302061cdc6a683630b2a070439685f907860f041de83b701ae007c06a94230366255450b8755062e1e2c3fc884d026a0ebc06385de91671cec1db85e702060f0c0db8b1b0bea17bc45980ef142e041c69b89ad898e13b2459c73b076e179c08183c3036e2c6c2fa85ef0782050c50b8107112234da0d7c0c302061cec2fa85ef07860f0401180210286285c0838d37035e349c448c4c709dd06be0d78d908f4f0ef414387718e761cdc14b82598cfe1dc208cc3bd076e194c327834c81471cec1db85e70186040c1e181b71636067c46883c1077a1e9c08c843f014625546c680270062508c6ad824104b2285a3d3c0c3033e3634081873b11a20f041de83b7004e00cc01894231676149e30782618c2a182a08cc73b076e179c0618103078606dc58d814b197e067c2fc83c1077a046444a87571b1a009c01880d5284609044aa8a17173e2d044f441198e760edc2f380c302060f0c0db8b1b0bf217bc08c865508c5046606187370e7635341b185950e72352c39683c1077a233438b8c6905c60b0457c8233020a285a061c7370e7635342ca81c101861d543cf83c102321cb439c8d4b112209849e48119077a0a5c293828f0ee327946e845278232030c3aa88910f3e1cdc39d8d4d0b2a070439c8d4b0e5a0f04130c3bd0caa233463482e301ae283a08cc73b0e6e353439c8d4b06c6030c3aa88910b2a1cb408c86550e2e1ae469388cd18d217d42f782e109ed04662fc85ef08c6046414b80210e761cdc6a688d1077a37746cb8dd10052)) (q (ReplayFast.packedGroup 6 0x141e3128dcc88031044283817f0e7210041f4879113d30454365479187da141c2dac305025110060bf861f0a0e1cdc1f688d30a3e1002208c73713be17e41e1884b01a6255c50d8045174a104411b89fc88231cdc2fc83c31096034c4ab81c50822035c28381030e72353c29a831702621e3444187730f22215443c89df008a2e9402b84a5057e1cb41e083b7048e188434d88b30562313414d8da68a0f277c39b85f90786212c0698957038a104401180d702fe0f6c1f688d30bea179c1e083b7028a06ec50d8b1d008e01146738ba50a0e0fa468e89e9011e37a40828c8b04120b84154800f04c60b12283c7370e72353c29a83171a76041c2da81310f12227c421850693bf212c0bf87370e72353c1e185f50782277c0a28a1b0a6a0c5c54b49df93be2c6c28b887e963735bc6c187370bea17bc6bb8af989da134c69649df8e6e1ce46a78057078235ec3128ba5048e147c4ef4a9780ae1cdc2fc83c31096034c4ab84a5057e104406b8b3e93c3193454d484b8822035c0e787370e72353c02b803d152e1374425806d00d62e9450d8625062a27840e18535169e04d2425ca971476137401e841101ae1cdc39c8d4f00ae255c4258625174a2a960378a1b062e14d459f4a9b8c224e6a4f0c3150461212e0bf8a9708323814208802307da1cdc46983c30bce0edc4f082350c3e086c03882af026e06ec7228b1d033e212c73249e19e36381439b83b713c12a5e01e8411004605fc1ed83ed0e6e1ce46a780570e5a0edc67384a10c4614c4207881f10aa21e45418e0516ca255c03a82bf046a1a6c4f0ce9d05362782541c73b0e72185c593441182fe377439b85f50bde13dc696841109ae283c76389f78c364d9a208ce371c42134c30d93671c5905fe1db87370bf20f0c0bf80d312ae179c24889e9055e347420883ed11a6003c04181b9163a023c6c644118e6e17e41e1817f01a6255c20880230fc317d42fc841d0e761ce439b85ef0fc2191c4f1860d08c627dc68144118e6e17e41e1817f01a6255c2f783bd0336104454e47798ef2200c41044118e6e0f0c1e085f5028e286c2fc85ef083a13dc6738d2d008e036c6af417f8e6e1ce46a78057007a1044311862519ce2e9426e806f00da286c4ab81c3062e14d425280cd167e1ddc3bc877510aa200c43b87ff10ae1e3c09987370bce0edc1e1810303762c7406b872d0bde0ef46c6819b035606b454e83af02fe177a532c3c1142f2d5c1214a0d8e6e0f0c2f783c1077a035c0cd82e3153a036463544118822137451d873716ca255c0e2803d141a21543bb80cc941b1cdc5b289570822285c26e803d0e72353c3e28a0d03f608e45d28315045d28ee39b8057078617e425280d112ad285e2fc85f5083610424d8ce3105c60b3c63544dd80ae1cdc15e82bf174a01b44ab4411807a1cdc39c8d4f00ae1cb467384a10a6213744d88a1b026e28ec78f8e051dce38c45078411103e215443c8a170d364c7c15f8ba500d2255a50bc7370bf2179c2398a16941f1cdc2fa85ef09be283a51dc7371362286c39c873b0c8e08e40348957141b17e42f383b7141927fe39b87391a9e17d42f783c1077a0b8c27b89cb98d61af469649b18e6e1ce46a7872d062e339c298803d09ba040c0e1813311a31e4442a88870db5137639b8ce7007a0f0c2f383b703762c744688a1b13623c7c70284dd1c8926c639b88d11436339c01e83ed0e761ce4323823f139626c400f8b6500e526c639b85f50bde0f041de82e318d626c471b80dd141d272e39b88d11436179c1db83c303762c74673803d139638ec26e8df093631cdc2f383b7078606ec58e82cf1c2a379c26ec1ad09b9234639b85e7076e0f0c0dd8b1d07da234c39d87390bea0f040a1801f11a2191c11c806912ae003c6c687370bf2179c1db808f011a3474626848b010e0aa2468c7370bce0edc1e181bb163a0fb446985f91c0a3b9c722819f1cca003c04289fe87db1cdc39c8d4f00ae0f0c2fc85e7076e0fb46738623136200f4016802903762c744688f1f1c0a39140d684dd143601444ab808f142f124468e44dd837e1cdc39c8d4f0a62015c31184a10e5a17d42f783170db62204443888310aa213c3c885df026a137406b8a0f89ee34b2468c7370bce0edc4d8802b005a17e44688957141b124415889e893631cdc1f68ce7078617e42fa85e707820edc0698957136200e401b81450376286c58e80471aba02344f0c2b1189926c64d889e093ff3bdc245846d1a3926c639b85f90786034c4ab83ed0e761ce42f383b70c8e12444d889e98e6e347402b8c4d0d1227a24f0c73700ae1ce46a783ed1337339c4aac6231b990fb61f687371336255c1db8d1d12aa278401a82b113d31cdc68e8c4d0122382a4f0c7371a3a25544cd89570786179c1db81bb163a023c70549a390f2267e42a877693370f0c2fc8c2c92ab000c004873700ae1ce41db8689189a0ac410a8035005628ea1f6c5f90bce0fb424848d18e761ce41e185f901a60154029864691670afc25280c890ff1ce430a86c690e339142808f0a909b255c4d18ba48ff303b400747e38bf2179c24747e180ae1cdc2fc85f50782092420f8ba513fe339a3d3c2751d051e9642a87a48f3f1cec39c86170c811e76329860a8ebf1cec39b85ff0c0a187c30b867b1d423a7434a8e9e85cf0b9c54b8a8302a2) (q (ReplayFast.packedGroup 6 0xc74077449d805e02da1c1c1c50b2606220d7c1c106be06220bfc7310b1a1afc38b40ef8a7a050a062c3bd078217bc2fa83c30e6e234c0bf81af00fe03140778a1b093a13dc1c18d2d03362a740708c6b05c600844df449d8e6e05fc0628027035e01fc469841081df05fc0628027035e01fc39b88d301de0e0c208c01f001d0e0e0bf80c5004e06bc03f873711a638dc007802113fd03be39b83c30bea17bc1de8382818b1cdc39c8d4f078617e42fa85ef077a03544ab81c5018a040c0778a1b062e14d420888830f1a04c41c1c0d709ee066c1c140ef8bea05fc062802f0e6e0f0c0d7807f0e72353c46983c1028e1fe4635800f01de34b435e8ddc818b1cdc2fc83c301aa255c0e287391a9e1cb42fa83c1028a286c18b853513fa1884208888311021e3436e80c519ce011c6b7813501ae283a062c73707860f042fa814514361044441878d0bf203544ab89fd0e72353c29a8317038a1cec20e8617018a2e9432080450c1e283409a40c58e6e17e41e180d512ae0f042fa8145143627f420e817f00661ce46a7872d0a6a0c5c31084111106220436e81af00fe234c31a80c5093a003a062c0330bf20f0c06a807f0bde179c1e083bd076e090415280b7017606dc241834508b60314133449d8e6e1ce46a781e52716272a208c7370bf20f0c06a895700ae07140bf808b0ee622ca0d7c1af0822008400f89ff1bb910462f785f90822116c0bf8081035e009c39b88d3001d10461de8411051a1dc2208c0570e6e340c24e81af0e72353c39d83bd076e195433f82870c2219e4302841112ae1374036823f046a339c155862314ae3132282cf1b052a3a7226ec7370e72353c02b873b174a19042834411835e00f40bf808b0e6e1ce46a780570e5a0f0c2f783bd038a0afc06587770eea215443b88790f1e269c311862519ce2e94037942b143631ac18b8535026a035c06c819b153906be39b87391a9e015c2fc85f5077a06bc3b8828d082210844cd44118c421cdc2fc83c301aa255c0e2817f0116015c3968410835f17e41e180d502fe1cdc469873b0bea17bc1de83b708b6118c040864b09ba00cc24180bb0556187c1fe84210c1a1b5c0d744dd8caa015c39b85f9078603544ab84a5057e07140bf808b0e72353c39685f5076e10743f08ce70c4627244d386d710f20aac42a8c4d0eee291452384070195104632a89a710f221543bb88b2880317e42f783bd051a117c3b843ed8a460812051c70301450e0e69680db153906ae17e82c282ff05fc4fb81aa8623224c1eb41ab835637e470787370bea17bc57c8e00835b0a1c51e41ab82fe1ce41e185f5078206ac0d68419062205141c1811713d10e0e0bf81ab035a10641e187370bf2034c4ab83b7163a023462682b10e6e2c740d5817f0bf20f0c0d6841901a6255c0478d1d07d20f042fa8311028a0fb42da43118e6e17e41e1817f035606b420c80d312ae10041e08a1b06222c6c0228ba516ae0902188c7370e72353c50d8535062e10040bf81ab035a106418880d70bf20f0c0698957038a185c1ed83ed0bce0edc25d83830206145c27281311a76048c3c481b9113e210c28285ab1a8e15bc24743838e6e17e41e1817f035606b420c80d312ae179c1db81bb163a023c68e83e910fd0c4639b83c30bea17bc1e083bd05c6051c4ff84f718d6286c1888e36835b100439b87391a9e015c1e081ad1096189450b8ba48623037469641ad83561cdc39c8d4f00ae06b43128ba508020f04124873700da255c06b84dd147600f439c8aa51a9d06b606b84010e6e0f0474181ad14360c446bd824916ae26ac5d241ad8e6e1ce46a7853503590c460d5840102fe1cdc39d83c30bf217bc2f383bd076e007c035813712ae06ec7228b1d033e023c7328d1d0faa020c0428383050e116c33f8f18835b0c4401e81ac8623100439b87391a9e015c1e185f90782034c124884c835b1cdc39c8d4f062e355439688d1026906ae200817f07b61cdc39c8d4f00ae339c25086230a621044207881d10ee1e3c3c88d551096035c0d58a1b062e04d20d5c737035631ac20080570e72353c673862308221e444258d551af61284298817f07b6103c40d8883109e1cb41e185e7076e04dc07880e9037639146968a9d163a06b42c785de8357104402b87370e72353c67386230f2235ec200884b01ae355478f8e83094214c40bf83db081e207443b878f103e21543ff872d078617e42f383b706220b3409a8a1b026e06ec7228b1d035603441d782bf12ad212e78f8e830e6e0f041de89b08f23015c39b8ce709421ce46a7853102fe0f6c311840f103e215444384010e5a0f041de879105c627fc4f58c6a8f231ce439d817f0c2e18fc30683ed0e6e234c1fe83ff00ae339c2508d4f0a620f6c311840f103e215443c88870a2a10041f687370e72353c46980570e5a17e42f38b1b003e1b6c1d4869d001e27544f28d030866123a208c73719ce10040bf83ed11a60f0c2fc85f50bde0f0401e80d312ae011c0248a1b174a0514124861707fe145c2768d2d1b6a37742698dc6880305fc39b87391a9e015c2008ce715062552200c73b0802183c39c817f0c2e190420184110256277c0e782210e6e1ce46a783c1076e36d46ee8017009e1d9c3fa880d07aa0f5c22286bd0ee250bc635440188021cdc42587391a9e015c1e08247174a) (ReplayFast.packedGroup 6 0x66442580df0c0a1cdc37f832d11a6022c1db8881055e028c6d6873b0e721f8c77f8e970532186430f82551dee3b743e58473111a308c61288110c460f8a0ccc0a30eaa0662498c0c518821bbc6014755810a3c1c219c6a71e050666469808b076e22041578dad0c0a17fc39d87370bf2179c1de834d0eaa19ec51d8199092210cc21c861f0ee2375c498829913fa234c4408dad0bce17e404587550bfe181439d87370cf628ec0cc84910c3e0edc157843308720ef41a687711262369c6eb829908ca0b1c17289df272906662f783bd0786066404583b7069a0abc39d873713a610d46eb829914ba06144f28bf9142e378a4e9c3c3011617e406883b7021e0abc39d87370ee2375c499c29913ca24cc61189d3184d24ce3428933011e2b3a4f2cbaf0d0a2eaa3aac8d30116220430285ff0e761cdc1de87550fc610cc506475594360ef444083b7069a0f0c469808b021e0abc6d687370bde06644f2818514c229744498c2718421d545fc4a618e6e3cdc49689e894bb061439d80c314af1a1461d49e59102234c4f28dac94772204469808b0111286e44086050bfe1cec39b85ef0bce0ef42bd8435141b19e414649fd97fa274c60049df8f7621243b6809b13be054437a8e6c93bf1cec39b8c3b13a630fa498c3c30116043c498829317522eb45598ba70e7e054473349318e6e3a9c4988e548147234c04588811b5a1cdc1db80a3055e277c42589fd141a375c14c8de31852309c3738c20941f283c5ec49fd91a6022c4ef884b076e220421182af014636b430285ff0e761cdc0b689fd0cf610045068a0f1bae378c50b829917f1285e12686e9184d283e39d8bd317561a1c6eb4a0d91a627fe2388dd693fb152c44088d31b5a18142ff873b0e6e0ef4138828d0cf21114215882b10921f4412889e585320a4c4f549df91a622040518dad0c0a1cdc4ef80df0dfe1bf4196854b13ca10b441588490fa2095414c89eb8c3a3a824f2c47108da3a8430f8eea93bf022c1db82af084617bc2f383bd069a15ec4ef89e517f2327c14c895493cb108c2f785e70af60f0c045810f08e22554576809317f5277e21185ef0bce15ec1e1808b021e1cdc496829908e2224c6148c2718421d563748754937f17e42f3861f0911234e6c680810bf2234c4d8c5e70c361222498c32f137e1b9c5de40a388ca22046d686050bfe1cec39b85f90bce108c3f1807d0912187c051867b1362037c6d340a3910236b421186050bfe1cec39b83bd04e20a3433c8445085220ac42487d104a6094419680a3126126c621185ef077a10042f383b7069a15ec4f289b113be36742ab8de293bf1cec39b89de93cb108c2f785e70af61cdc6ce8de30aae26fa469c8d31b1a020403e89e501be187474b49e581023bfc03e85ef077a0f0c0cc88811b5a0edc1a689cb1cba3c1c19785ef0bce15ec39b89e50c3a3a5c14a89e997f61b9c60049e580ae06143448ca6937710141ea48d3910236b430285ff0e761cdc2fc85ef0846234c33d8d8d08be27a437f86fd065a152c4dd8297085620ac42487d104aa375c345868719d126ee4408dad076e375c4dd829105564ed430f846b1b7526ee2ff86050e761cdc33d8dd7084622046d689bb13ca27ac39f8dd093d71a2c9e7865d1ba127962ff86050e761cdc33d8881080126ee39d82530fa22124415842d13761a143458bae9377015c4f289bb176527a61de807d110236b41db834d084617bc2f3857b0e76378c6ce832f0aae327c6598cb90d0a375a4efccb313a632da4dfcbb90dd22f7a469c271110236b430285ff0e761cdc1de828d0cf2111446989bf0dfe1bf4196854b27c2094a4dfc881076e26fc4e5c61d055526fe2f7807d077a22041db834d0786066439d85ff0e6e18141468679088a09c46d689ab105621243e88253136336741978de29357108c2f785e70af610ac21489550187030c4cdc68b0d12015a061c73b030a1a145fe8a610dea030a4aace690aae3cda498c233052a24b6734832f1e6d234e705892d11a610a2496c8811b5a20ac42487d104a24f3430e8df29103181439b888111a30d1c37f4881810e17bc04185e70af60f0c03f810f077a06642fc80d1076e123c4408e5d1bfa3bfc468861d0561234639d88d10c3a3a5c14d8933125a1a1449a48d18e7623440478091159e1a145694881810e17bc04185e70af60f0c03f810f0bf203441db888112aa11c42368e691e6e3bac2ab861f0562266c48c80931261266e04780911599255670588d388d6186c6fd4881810e179c03f85f9091e375c04385ef0106179c2bd88811bc52346449808d14ba053461048938e762c345848687158d22060418881109d098e39b86f50dce4f3c6528263184d22062ab8d9c909f1cec39b8d0f1a22344c34386e91842098c64f484d8d563aba425c6050e6e1bfc0b686fc908733dc67a86591791207614b873b0e6e33a43428bc70cb233b23fccc0719a21a1c66547e18c3e0aaa3eac61b09211e460ad89448ed7067c03dc09b00024d743b5407980f6000c03c478f8382036c18981348f1b011c15c8b3e81e703cc1b984dc857b1cd415e86270d39066e2fb85eb06de066a3c4c68f08521dde9c2886a8eeb0be4163839302411a6e1bb87208b6b007c0ca45ab895e16642fe458f8e6a1a6a291c4b701a113760e4819a82370d8c38a40ef8236))))) (q (q (q (ReplayFast.packedGroup 6 0x28065c787d319b127f639c80571402286c3138ce49097007c17140b18c360edc155884b0466028c3038615154a27143c480b105ca0c043628a6113fa378c1a78dcd142629c63558ee0942726fc39d8a45142211941ee8a130d0a303a522ce3d0a023a62508c2070f761ef442487f5102e21b41f1868f0c46189c5cd49bf8e761ce44df49fd93fa20163559320816318543c48607014627141db82ab0c0a1cec39c85f50bce1b2c16180ed09f214842b78443088213346f180b1028a37343bd8acd18851dee3128627182105e67508a111e35051639b8b39166e1b9c59840b189a2119416480a30c0e0f041de83b70a0a291c0a2829507ce203c445877b100a291400780b1004e05c46b4817901ea386400980e4948b11140088a711489051652384650f12181c05189c5078617d41e08ea11c8e28441f3880f1116201457c800f0162009c0b881451afe03d42048e33025a268257cc44500223b44538ca7107a92b3e6218b33159b18a46074aa58146181c30285f90bce384c24884430ade1aac7004a618c0e15bc26740ed814606c401780ed0939285e0d8812893df10bc33c484b8c3a212a4dfcc37165e189461a484b909618841de83b7069a028c303873b0e720f0415589bf060e27bc5ff8bfd0c4a188c5948bf71103090c123805b110127be425861b137e0ef41db834d058e0c1c2f383c3060206dc36286070e7617d41e08a4714c20a5450b8e3d0d0e32b45778501020e3a644f784cb028603c41624a619c163a8431080a30c0e27143c482c514222d8a50bc6210e7217e42fa80571986188c20d8c98941b266c39d8ca10d0e329a4dfc3b705560ef41a686050bfe1cec39b8f371d4e27f416382e5040e1ed444687cb04a209c433d8f2f0d2a4d6c79d484b8c3a0ef41db834d0e761ce415586150c363c8c78d8e650a0a3a74773832f04aa26fc6018bfd0f960b94342888d0d96204442549eb89f2274e1f389cb80022044446874091a71cec39c88d3190a31d43128c76937f3c8c732832f2699234e39d873916a62d543118b4a8ebf00849ce4233846637d430e8eb71d5a028c303873b0e7217e42f383b70556185430d8eb31d56122423589c50f12272c4f440ed8c0e028c00783c30bea0f04161812101da01740a34233846637f430e8eff0146181c39d8739076e0aac74b82950c2a186c77b89c50f12234c5958b330c462cd2119c2330146181c1e185f90bea179c1e083b70c2a187430d82ab09121d7c4df8a61138a1e244f58a9d142a285c2358e9513a60cb412a87cb111a1ed4103820305ca08a411582c31cf628346b949d38c361cec39b82c70d8a274c3428bfd0dd2311250bc6150c361e2430380a30c3a27147758ea1142e0cb412a87cb111a1ed4103820305ca28441614a9d8e6e30a46138a978dd21b9c9da4a618c2a187430d875f0146181c39d87390a0a27f44e2878906b2266c4e5c9cb14bb1a1c5c28d150c52332a51dcb85170e188c5b64a1b8e7228045d14a178c3a3a8430a861b0f12181c05189c50e6e0b1416386c513a628445b186e91712277c1ee8b7894230f0c2fa83c1045208ac7438d7f141b0b840138021028601da4fecf37052a3a9a3afc3b705561cec39b8e131c1638146f98dfb279a11ac6148c2718461ba434a875f1c1127ae791882f13d31cec39c8c251846188c60349df8e6e2e443e98cda93a7280450849cb8e72280468d49c39a1a1a1c68449bf805e06c40604865911a21924d8c465085926ae9d88206926734c43748d3291a73bdc051860726f208ac4e18d7491030084007484b89f20f9a3f0cd49173a18a467047898bf217d420d475f8c0a17fc39d87370cf219ec2228271270d1bb637a86ef01890c1e37986ed018908ce2f785e7077a0edc1a6857b04660c1c75d8ead1cae155c30d8eb71d5a1cdc2fc85e71d56122423587558ee2344c21cc6e91a210c1e2f785e70af60ef41db834d0e6e0c1c7838e5d065e10e44f4893088730edc4e54307877a0edc1a686050bfe1cec39b8439060e19e433d8445089e09c412887d1109220ac214842b135625542ab82ab08d6187c72d43078c3610e42f785e70af60ef41db834d0bf2122418387548eb73c9c2358ee88eab0edc30e82ab17f61bc46014307925a0cbc7338e5b08d60c1c30a875a88730ef41db834d0c0a17fc39d873708723cbc33c867b088a113c13882510fa22124415842913561f8441744398c363cdc2fc85e7091220bc18386950c2a3c8a183c73b0e6e1a3c3c48d1710ca19749ed42338bde179c2bd83bd076e0d341198ebb1d5a395c2ab8eb7133610e41838c9e887317e44d8430793364f3c3748d1284670a441de83b7069a18142ff873b0e6e10e418386790cf611142278271135620ac42487d104a624b414a861d046510e62f785e70af63c1c72e8eff065e0a544cd8e97137e1dc2183c5ef0bce15ec1de83b7069a1cec2fc830708721d54425829513361dc424489bf0ebe39542ab8cb290971cec39b8f2712aa2ee46598659196d1dc639b8c9f194e1b9c65247558e7624b4126832f052a399c72a86190c3e26fc3ad8e5b08d62f4a21ccf37052a18747534307877a0a320ccc6e5196d028e30285ff0e761cdc1e185f90bce0ef41db88811b5a234c04582af03321bfc37e8307014610e421a80d10cf20a343b889330332212c06f89ea8147) (ReplayFast.packedGroup 6 0x179c4fe8a13159a1ba43428a1b091202d40bc817694372e243138cce82330464508c9df1de527be3c486070146271477389fd1d2a18142ff873b0e6e284c56686e90d0a1a547748679153610bc73d82291711277e3538eee823304646f1499d87ce1a3c0a2cb4b102504660588b27023218541e185ef0bce0edc0a2857b06b2277c3628519058e06dc4ce89330f12181c05189c510cf219c4fe499d814618142ff873b0e6e19e433d842f04ae26724efc7390786179c1db86cb060206dc0bc8615126505e630a87890c0e028c4e289fd13be05e45088acd0d0a27ba508c6050bfe1cec39b82571d4619ec74f86950e161f824f7c7890c0e028c4e289fd0c0a17fc39d873714262b3437486951d3e19e42178e93080a333a0bcc6150f12181c05189c513fa18142ff873b0e6e3a8c0bc8acf0d0a1a544f489ef1d3d05e63c48607014627144fe86050bfe1cec39b86870fc21c2c74f81790cf1277e30a87890c0e028c4e289fd0c0a17fc39d873713be297412b867b10cf219c34a8a018d4e3ca24efc9fd0e721b2c17289df159e1a1450849df93fa1a1c433c6e50fc105e62178b5e828b185408c87890c0e028c4e286050bfe1cec39b84cf09f21b1428c82c702f211040a282570cf64f220a2c0a30c0e181422093ff08ca0edc2f383c3036e185439c83bd089e375c0a28e9d07ce204c43e8867154a234e4fe868715322c720a2c3bd0146181c3028441089e4ffc23287390e6e0f9c409887d10ce234c0a286910d1e1dec73289df0dca30fa4efc6e714c6053456848d391a624ce3538f1e91a727f450d88d282f3046430384cf0d8a0b0c163851909f218543c480a3138a18142ff873b0e6e17e42f3848913be0a4412b867b02f224cc50a89fd0d0a2c7437387e092671cdc1f3881310fa219c499869082f31cec39b8eff02f23c9c4aa8b93172e196459049df8bf2179c24483b70786046430384cf0a3206dc5af411982321f4e5388ef28233179c2f785790c2a028c3038739138a04647538f170fa613e428086cb060239323e9cf370c2a3c8c3c480a30c0e17d42f381e90a4200bc0078011166e277c78341e993fa1ce43658a0105ca1a1c34289aa823318543c486070146271430285ff0e761cdc2fa85e70fa613e43628521058e0b0c017800f002207a412b867b0232274c50a89fd069e11ac3428ef51cba155458e41198c0e028c302811892671bc43728d1083d30044051860504d607a449989dfa7fe11944e949338c0a17fc39d87370bf217bc1de828f10e3116c33c47d38c2a1e2430380a3138a181439c86cb05ca0c044ef93ff088211943e9826f12660a44522887116b2284c56686ed0c462d223e9c7390d960c0417286150c0a17fc39d873705821f4c5228b4f10e22c641488257040e19ec3de87f510da1a3c34a86ab1e192c661db85e7078606dc1de8a11089e1ce458c8b310d0e03144fe8d451636318a598c73b0e721cdc69f8b1d18c234f458dc6bb1e3d2c6654c89fd1cca15547854a998e761cdc34386e70fc22c6454c814d1cc91f4e39c86cb05ca185430285ff0e761cdc5ae87d316360a4412b867b13563a7474f869514012c6e39d8b1b1cca3c2c2aa8c331a661a1c69747d39e2239a478d85550fa62e324efc3b70bce0f0c0db85f90912277c5228b4f16d20a445a982070f7a1fd443687bb109220ac39c8b5916621a3c3118627170d2da62fc85e709122d7a3fcc73b0ff1277e2fc85e709122d745b48a1513be27f43e986e717192da639b8d0b1a1a1b9c6834b5f8146267606080bd004e26725aec73719ba335c3738cda96b34cfc10349338e6e24cc3768cb10dce32ba5aacf170d523cea5a9c46b1dea140472144398e6e1a443b886ed08712d3e78885011c8d2d2e43e88669693189c5ca4b41a66a201a59ec3450af52cee32b8296966f20bc4e94b319cca3bdc597c55708592c9e5938e12965318a468a4b278d4e383a499c737126632aa58ec73b0e72337c69e862917252b3e39d8739159d29761838a12942f081c3a6c0010e9a1eea509c0a30c0e1ce44e2878916c62b3431389c38c4a32523f5c02f142d0e1e68d8c250d0e3452176c73b1386307a058c0b105da187430287370dfe0f041de83b701da3a3a176c6050e6e02c437f83b70c3a0aac1a480df1be6185430e861b14ba181439b86ff0692037c7508e951d3a0bb417283010d8a291450942ed8c2a186c3c4861d1d3a181c05189c513fa3a5437187390e5a17d42f386cb11a613e42908387020600bc176800f0fd6004440188a70e5216dc4e94a5d8c0a1cdc37f834901be3a8474a8e9d0dfa152c19680a30c0e1cec39c85f90bce15b42448e97138a1e2423589fd14ba4ed258dc9fd137e1a1c500c73b14012be628089d284673a84076c34901bd02c611980b11bea186c75d8eb70e720f041de83b71d56185430e8eb305563a3c07686cb05ca0c0471f8af91d5e1404509c0a30c0e1cec3c489c5142627f43438a0095f3028c30383bd076e29843c489c5069a27f456686850d0e2842566c9fd0e761ce43f086e916c632ec3148c928fc31cec39c87370fc103b630e86150146181c30287390bea179c1de83b709f21b14163834d01da14843c489c50ade27f4469844308ca0f9c409887d10ce286c552c1450ef61a3a50dc73b0e6e07f43438b9d0dce2e4a058c61d0161)) (q (ReplayFast.packedGroup 6 0x28c30383c100b6185c50d405b83fa02c404580a30c0e18142fc85e70922016c08787bd0fa62b3c58c877f058e0b941f9410f8162016c53885e70bf2022c24883b7056207f406380a30c0e18141e0810f1632270c310888113d1043e058805b14e2179c2fc808b09221cdc1db82b1184e30a430285ff0e760ef4087834d17f20c34374867b17562a64797430d877a016c1db80b114e2043c1a682c5018e077c52e410f83fa181439b86ff0dfa149456783ee80b7185405180b10116181430385e70bf2124402d87bd087e031c1e08ad10485016e08780b10116028c30283b7056209ac2f385f909221854058808b076e0ac406380a30c0e0f04121824703be07845f6800f1e3e016c4f4410f878602c404580a30c0a0edc158826f068a043c13580c70e721cdc1e0830d0122024c4cd8b65123a246c30a824303be3cc435d890c861b0f0c058808b014618141db82b104de0d14087826b0bce17e424880c70c0e1cec39c83c10c2a090c12381e101a2003c186805b128a3a7414d8f1a928b254404689450c46253a4a8cb090c462bda415cb0d011a254a186cb0b011a2542063c61d0c36031c41581fd0162022c05186070c0a17e42f38491061a2c644e1c5e70bf202c40458491076e0aa453887bd18521cdc6138615163a3a721f9c0b114e21f4c10387b5111a1f2c1f98ef308e63cda1f9c9c3077a0edc1a683f3125a0cbc2398e5a93873aac2398eb687e729c41db808b05521cec5fe8c030d0a095475b43ef865a152c74893b51d2d0c36058882b14e2022c1db82a91385031e31083b7105602c404582a903fa028c30385f90bea17bc1868a71018d0c360fe83b7105602c404582a90146181c30285f90bce0c342488a7116362a92186c621076e20ac058808b055229c418640c7925e0fcc1f7800f018e132a594ceeb0d2a3ba2415c61d0162022c1db82b1105503de07b82e28ebf1cec3af8b290c5218946654b298e761ce468a8627199920ae30d882a963b02c43de81fd0c0a149439c8ee71e363c8c77b86e7085a209444688110f6a0f9c9ca84f905ca1b2a415c6051056028c137834513871854186c5e70bf202c404584910786043c0fe87390f1224bc78d89c31cca224c0cf830d1c8920ae05885f90bea2c7430a841b10552c861158204963b02c414d81fd0c0a14942294b1b8f7a2c662b7844295a317e42f78a9b08c52b3e0fe860515971cdc2b686fc956300741ec41fd8c3607f2552c73b0e722cb46128625184529164998f22947715cc06f4a1b8486091c010802d001d07f630e81fc942700ac00749c39dce11cc78d443988723c8a497c739154920ae04583b70562179c2fc84910e761ce47508e9d0fa61fe44fe875f0d0e2ca23afc73b0e7228ea283c5730df90c9e39c89c316c50bb65ad8625194507f605885f50bce18540fe82ed0d8a1484163875f064e1f4c3bf83490a0d1f4e74a84731d41141e3e980b108e63c443558f36864f02c4538808b076e0ac42f385f909221cec39c8c23184a141c59642ed816207f4538808b076e0ac42f385f90922185430287390e6e0f0c36582e5060206ec1768327040e1ed444687cb10561bfc509892f0fa5284e39d87390e6e308c6148c25184e2fe43748ef31e46188c5ac482b816218542f385f9011612441e183b70e721b2c18081bb05da0cb4160882b17da24bc9e18eaa925f11cc5a7482ba7863ae23bfc3bd076e037c1a64327948a3a52176c08b0e761ce41e185f9183e30d461c8c3715961a140478f1b125e26fc31180d300da302a0fec0b101160edc15885e70bf2124430a80a30c0a17d42f78a1304de0d142bc93ff0f7a0bb436285210ebe07f419342ed8162179c2fc808b0922028c2f78a130c0a0edc158826f068a15e49ff87bd0e721b2c1768301058220ac6108bed0efe3cea415c82b1dd60a6c74a482b948a0a6c5a747bd943620ac77543278bce17bc2bc873b0e72308c6128c21165a1dfc3128f2283fb179c2f785790bf2022c248873b03fa3a547508e991d4e11cc3de934a83fb179c2fc808b09220a6c7758f1b269e3bfc193846d03fa2e0a176c5e70bf2022c24887390d960c045588a1b05d92ac61e1808b021e39a49a78e47033e2c3a552cacf0ef62cd43118b2a95331cec39b8c230cb2309a538ca7105260a6c75b4a7195623a423afc0a30c0e0f04121875f048d298e1f38a61a6aa1f2a52ec3bd050d286e23884731db9284e30288d18e6e23424f7c70b1ddd20ae2368efe8163187430d80b0818f031c210477f8f7a1dfc73147bd8aaa154472e43278e761ce46418c810c4a2d420f4c73900ae35143128b9882f31cec39b80571a7e1ba465941198e761cdc02b86e71a2d02c605886050e6e234405880a30c0e181439b85f90bce2c9c30a8119068a09bc4e2878902f23bac7798ee713fa284c56686e90d0a286c24480b513de05da0bcc0b1164e04641a282c70d8a0c0417280a30c0a09bc14886150f12181c4e281791d4e3c8c79b8e4d03d2140478b8a611e0e20bc5ac84051db105e60588b2702320d1416386c505ca028c302826f052218541ac81791d3a081c3dd87bd10921fd4415886d064e298421cc6ab1e150c9e051860504de0a442ff85f90bce122450a8ef70872152c2138445064e3c642258eca82f30d1416386c50c2a1e2430380a3138a181413787370bf2) (q (ReplayFast.packedGroup 6 0x1ccc36d41878382061a0c4c1c103111ca639787288e4f1cbc39346d98e661b62066c1c5019903260e280c88d3b1cd434e4135838604d2098c1c3026104be0e1812e8267070c09947138e621c4a38bc7310e2d1c5639887148d331cd434c47f390061fca40fc855108d1fd642a881e8ea31fd43a847878fea1e1a3b3c7f50ecd1e6e424879a8f0b21243c2476590921d9241ac877106920c643b88308fbf21dc3ef47d990ee1f6241fc883107d206e441881a908b227c422479990d21e623bec8690ef9215e43e886090a3223442d4763911a1d8a3ffc88b10b1177e42b85de8ffb21442ef43af8ffe0eba39ec7fd075d000639e80008ea31d4400047418e820002065c1c501951dc632887708943193c1f742bd89420af22dac1c90b691a6e39b869a8a470734291417f86ba05fa459c1c51165269e39a89a692ab016c4e744e5806e1392184c1c9061125462578b449127266c9e740d5839a0352069c1cd01a503460e680d0832b07240ca41938392064a21fc3c9087d06ee0e381ba836f071c0db46a38e761a8a350c73b0d41132e1e584ca89930f2c264484f8e6a4c7a1ffc3c707fd0fee1e383fa87fb0f1c1fe44cd87961332267c3cb099d10ee1e4843a88870f2422141478396051a0a1c1cb028510f61e4843c88830f2422047238e6e1c8a370c7390dc106d60e381b48373071c0dc47218e6e1c8238fc7370e3d1c7639b871c8e371cdc38d40ef839603ba415c05b1431205e1b9844e9003021c9ff47f782323aaa3e0c8830f8109de1d785df04ee20023dac3af06661fb43fb44938fee0eba246c3af100620021e1c29b0532499a131c4930bca123208cc94514222d5c08c881104c6016c1e586530c16183430780870bf217bc1de828f08c609ac21f829108ca0c344a8426396ae1ce402d86c905ca046443f84f90e76098c300863f0c82100c11083ed12a1098e408805b0bf2179c24487390d920b9408c887f0a3213e41e583c3076e182c307810f1436007c38782b10376098c004826f068a20ac3da83e71126205c42487bb164e4e5471e819f1ca920ae2f785e70af6204408c887f0a320f0c1db81bb0bf2122477f8e0b1c8e39a44aa87bd033e2c1a131c811023221fc28c85e707860edc0dd85f909120f2c2f7800f010615ec6c68dd701a2378c239884f04c620ac6144a1b879617d42f785e707820ef427b82e3099a2cf416249e38dae016c39d87390c821d744f149ef8c1a27bc7744953833e2b1a4a8c9511d4d1f7644f87dc91a34d543d542d38e6e1bf2132c44b1d7d0966169826e8233046412c8b571d29046612c85f90bce2344328864d0ca6122439d85ef0bce2d5c7508e9d1d4e3a7c74b869508d6099408c83450af6343a468c8d104b22d5c4a98ea693d3020c4e1c34504dd254e12c89518d4e3a8a4a7c05b0e721b1a4a2c65111a1219e39c80571a36188c66847b58f7a11ac6fe478980b60f0c2f383c1076e0a94018835904d6003c17e81e3036e092402f80b68f074dc421647498e9200021acc2a50062087a169c3450af1096639b82590c020d643c182d31de51e0e1ac82590c02016c39c83c1077a0edc36486c705ca13e43b88f371e461ed444687ab10ce021c3c182c504da0b240f582711d1608a40eb478390ce021c1ac82590c021dc439c805b0d923cdc0fd8f230c061cec1608783061a11cc7098789138a27f479d86850fc2246e35686b518c91e0e433808706b2096430087710e72016c36386c905ca13e479b88110a3239340fd8f230c0617e42fa83c1077a0edc148899b053609ac1f38e13102a205c4e2886910921e0c3dd8111040a04ac114822b1d16361c0f68027083601da433c1fb04b20d6430087711e6e3c8c30185f90bea179c2448f07105e0c3414d8e1300fe271420d875e90231ce402d86c70d9217d42f3934886b3277c1ac89328f6b20443da83e71336081a1acc73904b2016c36486c709f20b9430083590f12219c1f2840511031a9c76a4867902e21243dd82050d4e08849be8a9b10cd212e49d83e28fa700741eb479d87921e723b8c0df0edb0d2c39b86fe8eab1dc437687548c8b1aac77a425980b61cec39c87370bf217d42f386c90d8e0c0429083cb0c1619443268653091209647838f371e463cbc41786951a2a345c3568f3a84b309644ef426580ae1cec39b864484b31ce402d86c906021b1c2fa85e70a420f2c3058dd70bf2194c244864d04b2285478c830d0fa64f3a12cc73900b61b2418086c70bea179c29083cb0c1609641a28dd70ca617e4244876d0e72016c36384f90d920b9413242ed88120fb2132c73b0e720f9c40b88490f760814183822105da328212cc5f90bce016c2fa87390d8e1b2418085210796182c32984890c9a194439d85ef0af60d6412c8ee71cb63b7459485571a1e05e44cd8265187509662f385f909121db41868259279e3c643e9c70b1e3d1db6235843284b317bc2f3857b0e760c349e782590d0e1b9c68747558e6e1d52322cca10dd2345a283c6a71e290fce02d860a87df1cdc28343d1880a0f42186c05b0e721b24363821385ca13e44d54211a80a081a0fec8490ed9043e02d873b0e7217e42fa83c10482107432240c7803e4e72051c405101e4dac1e8405b818e028c30383c1077a016c30c82130422003c16181e510960922058ceab1d661014754405b818e) (ReplayFast.packedGroup 6 0xe424781850e2e1b8c39b85ef0bce309c4fb86e70aea30820b6c84d087205b45ab818482db0f7c40285e70dc61cec39b85ef02da1c5e3428c450dce24d461d416d87be016c2fc85e7109a10e424783fd0dc60f1c38b816c926b27dc2ba484d900a1b8c39d8737077a0edc1a68703109a1bb43738cbd0d0e3002426c73702f21a1c60e8bfa88731b8c1ef83c700b61cec39c87370bf217bc03e800f109a02ec4fb89f90d8e0bfc1f4845b035a19fc54181e1087231d44978c4b1d4521362fc81ad00420352402c3df13ee1b8c1db83bd100a0d341ef805b0e7217e42fa85e7078220ac160884d006600dc0168039091e06ec9ea80d3030a1b1c6148ad3139a24d41f8808f0ff2011c6ae484d8bde179c2ba83df078e016c426807d001e2fc41ff87178e761cdc2fc85f50bde116c0d687170cfd2fc61ef83c700fa003c5f883e907be1cec39b85f90bde116c0d6867f150607844fe843897e30f7c1e3807d001e016c2fc83fd176624c603080d4909b03142fc85ef0bce123c1c382ff030a31045f88c2908b61aec14b84251e052016163884d0dc60f7c2f785e713ee0bfc2ba8805126121361ef89f7109930763438c1c98ef2ec43e84c4b852a3ae21c3cc4b0e761ce41c34c2598961ce42fc85e7091e061461246458c8a3c1a63ac6a70d523c5a61fc685188930c69c29351085a1bb41294c2b81060d2c1374c1d8dd230fa601c73b0e7227f43438d23171618a46694bf997f23c5426a8e3697f3134c26f8e2c94af295c5fc4bfd8e7630c461586851839295e39d8bfd180506161e083bd076e4f346318e8e81871cec4cd80c314ae061238bc1e100421c5c2104bfd8d0a2ff2630c03904812ece2f383b7017602fc03e811d036d0f7e1ef8c61176531ce3a6820498d304643de8c6898df11ac9fe4c6b88e211ac6fd4c6994e22122631c299052a37ca630c7390e76016c30686410c7e04642fc85f5083a08fc0d64b75841e1b224f2c73b13c90c9e78d8eb700b61cec10d8ea11872037c3bf8b75125a0c9a62ec235148905b639b8c2718520ef41db86e90dce2fe4610834d02da003a60ac73b0e6e192433c867b088a09c460a82509897266c39d873918861a146254c599dee3b742028ec2982b1cdc3e893850856152c37e4bb39bae17e42f383df09122eca607c6110cf11e7e7798ed9080a3c8a375c6eb0de203120d6c73b0e6e17e42f783bd03590f7e3cf83df1bae2ece2fa85f90836303c3fc49e597b227945d94c0f87820ef41db8dcd1b7610145a34bd993361cec5e9868717b12916015821a942324bc4cd875e8ff31cec3fc899b181e1a1460a479f8c96046402d873b0e721cdc2fc85f5077a183431f867b0c82107411f828687bf119432581190e761cdc1de879f18b21844143867f085e1bf45088a4507820ef41db8c5d168e00741ef4c5d87820ef41db942c87bf101402d873907aa201c9aa939707bd31661e4864b07e5315e01889c4989f10141ea8c4d913a0f8a623c6110c1530e66bf8f1b04563a823cfc64b02321cec39b83bd088a19fc33c8611050d1c963928d7b045235a2392c227045a3a7238bc60d0f3d1b5615f84a506c616540e0889910f21c5438b86990d3a1b5439283ae986f06544db836f01fd30d62d18369136d30ce2cb857a985b02040074c1f86e60a3260dc039043d304e1cc81b8982314fc29b83f8981b37dc6fc85fc981715c42664c0993960f8a603c4030c85301616282c3065a0b9499d4bff88d610a25fbc12b00ed2fd629e814697db112c1ec8beb885613442a584cc97d34ee41294be585c20b1240fc4f90fe31344265455d8666157440f87f0964f09c45934bc787960d425c3c7070dfe166c5c34bc59b8e370c1e24bc3a77209425e0c44b20a12ef616e8af6976b00049b58bee975f431c2038f5897574f9c2ae4ba785ca08125d2c4071f11297600d8b3714b92e8e00d84df17dd2e7e14a8299173e435c0189224973f00e401990d096bb2d744164b998852196c3474b95802e3e2a2b4c51709ca0ffc254856897270a4412a456987fe133c20a856897231d145b581f311152e3e5c78017002644ea5c7cf8d00363db25c6d35303b12e2638386fd06d61c8a5c3c3710e452e0e3d6935104a52e060a8809a96f70cb43834b79966e0f62275c4eb0999222e201888a96ef152c27c84ce8ad315842b485fc96db00648a14b6b966e0f525b4c0130e912d9625586a096c71a543154b5f83fa1f425aec75304a1291e1138a4696b70a641284b53802a1d3a5a8c54b08592d3e149820696934ce41284b45906e094259ec01f00ed2cde9b58000966b0a4c1284b3188120f92593c22103e92c762058f84963711b49b98428963304b40098b0d82222c2e9e887489613004c3a84af786760b12567c39703752a6e7bb801722d9222e44583fc94bb112c26a9368948f00540ec4a1989f2273e2328182919b1d1400093510f52227e12981dd065a21823e6c21f043a0a4411087cd04a1223612882210522086a445c4650851220e1a482c490fb01f49ac48778e824d541f24869805a01ca430c2c90589216e23683e690b31a6442ac6830ff9030e2a580c2830307040c0478d89461e323dcc1c10f71212602d93a881630464058478f810a2c62297c52f0f1d046e398811a908f1ccc46648038232291a13ec73904f91b7639986dc8db7)))) (q (q (ReplayFast.packedGroup 6 0x7842b880df0186101474a488191022a0e4fb8c3c93fb4e8c75748818c520784201888108721ce402d86c905ca0f1c1e083bd076e506475b89fd08ca2d5c2168e8f271e20924fec62100b61d541fe84fb142127863568cfa9103188c44080af0e761cdc2fc85ef0ab611645ab89ad0d5a277e3578d24935b092c1db82ab0e763b547518f3108960a5460c455b93ee156a440c0af0eda21c64fb93a51e191db6057876d1dd11d5602d83c10ea9219e2358ed08f7f3c1c2258ed88eab0ff401687be83c3078402b86e503c21b8c39d87370bde179c43385750ea9219e0f0862108061f8439b873b10ce0c1c65e48678e72016c36489f7023202bc1e083bd16ae0b04121824700420a340fc47558dd634fa12fc6e500ad0786057862303c2097c3aa8a008edb02bc2028ecc8eab188c32c80af0e720ef4372828d17cd097e02d873902320f1c3aa8659060e1b943058cc304be2f9a3aac119086702bc355837b93ee3c320f0c4330c4607840578a0083c31ce439b80af0bf217bc0f0845919fd0786225888082f3077c14440af815e26b40f08f0710e23bdc0bc87390e6e17d42f78ec31e060dec77a84ed09a61d543b686231a521b9c695476d8e761cdc02b86e71a491d5605789ad1d863c0c1bd8ef509a617bc2fa84ed03c2179c2ba88711dee05e439d87391a42188c68f437b96ba0b4e4fb811883c32d7432689ad0eda0b4a061ce9301be3b62058c7370ea902be05880af13c217e41bd89ad0bce123c06182a510e207840bc83c10486219c20189fd0dca251421c49978452080a0f0c0b110e22e5a0d6c2fd024102be06180b104b20dec2fc89ad0bce123c05783c7001e07840d647558dfa1bfc2a5832d276907864388021132e07843aa8dcd01620dec23281790806030c14889fd10ce2a5c754840b1ad5219e20187390e6e1f84313862317411d565698649087202c21bdc1790806030c02d825907f902c608c80b10c022b4a058c0c3052202c43fb837b182a3bca1bdc9df016321c40bc89ad0162285423593408163030c148873b0e6e02c41bd867b150619e21bdc0b106f6030c1db811917f60abc018887102f20a441de86090c92219c13882510fa227243cf9385085a152c3aa834d00fa4eda433c64901622fec06182910e761cdc33f8445085220b43a9825510e205e42018dcd1bc61bcc43340b190e202c40bc4bfb935a17e42f3848886f704641bd4bf9859e076a5f8c6ab1e452a0e222827103d105e60bc887115062e5e51e8f1e950726b42fc85e7091205e44388a831e3e17d42fc841b0e721cdc66686ad199d2a0e4d68a1493c7278c75f88491d25276e00e89da90e31ce439d805b0c1a1904061887106f608243644871935a1cec39b85f90bde1934541860d10e12a0e0bc8f1f02f2046451ec9f7150505e64d680c300b61ce43108b5d023219344f0876d05a628f45cb86c9263a05e438b4b9796ba28f432689ad0eda0b4c4f086210186016c39c8f3b0d924c740bc4a3d96ba26b4061873b0e6e17e42f7825714791db608c89f70bde179c2ba876d0aed2d9e5ab82aa96bb2d5c1bd485fa766217a59cc2e516670b241614b2d8dfe1bf41a4857683d32d74214417982f207a21bdc9cd018507a61bd86ed03d105e639d87390e6e05e437686e7197a33043128b6682f31cdc0bc8b2d0c4a2e5c3748b60965b1ce439b8d430dd232d2569c9ad0e761cdc2fc85ef08b6303c0d64aa58c9a182a50dc64d188d27e678d84051dd526b606189ad02322d5c4e6c3b7055526b632589ad1bb912860cf809a87bf1aac4fb8f1484b30edc01980390561030e1ef80c30c9609644e6873713ee3c543558b571e763a8c37f84a10efd2736061864b135a0f7a4e1cb571d1d26b639b86a90d4e1c5c37e856d147626965ab8e9891a71aa4763484d845208123c4c5f50bde26b2381c29b040509661ef89f70186021c32583df078e016c305826b0cea11042f785e727ea09620b6c02d0821030e6eb873b0e6e0f7c1e3816d0c9a016c30585f90bde116c33f860d13c2179c1de884d0f12020c12e807f136e1bfc381848f01861d5421c47898782016c01c821b0492270c02d803904360f1c30585f90bce234c3c4848e91a70f1c02d89a507f92136426816d13c20f7c1e3864d00b6182c30685f90bce234c24783871126273414d8d8c939b1ab475148d3929e01fc01985f90bce0edc46980d5016e273428f81b6939b01fc4e148d380fe27344e1803300b60ff403f83c104860f1c2f785e7077a26dc007801f05c627e406f82c3143615ec55280ef11a6029c03c4aa59e3e2a0e3548f0a91a717d42f784f71806234c5fc8ed893f317d42f784f707820ef41db8e931d3a3a8c70c84df1805273603f8033078e17e42fa842107d227e405d484d87be0f1c0b6864d00b6182c30689e10bf22134019807f139a119405d83fd01aa27e6030800e939b0f041218dcd00b61ce44978aa5126b0fa4363484d8782090c2fc85e7091e213473e8df11d0611c4552484d909a0e1c39b8935154a125c6134935926a08a474b84711be524d677b84711c09213639d8b3916661a14596416d82da06b2402c9f70aed1c5e35489f71e2d05b60b683df078e016c308860b0c9210e64fb8b54869f4ca43d78c310f5905b60b683df13ee0d3a0b6c6e307be1cec39b85f90bde179c402816d0066) (q (ReplayFast.packedGroup 6 0x2a723d3c0af1d6a016c148829910723824018821a8ebf007420183d686f7134c1eb4265815e21c20f5c0af021e183c0f58f2906f602bc78c8efb0bf217d42f3848908361d6c3af41eb8bf2043c2f794150c1e1e7c39d873904ca3c0c77b86950f4e1efc32e86ad0d6a2f840f58c648f7f3bdc7818ec30e761cdc2fc85f50bde1f8420d89f71dea13b42698d248f4f1cec39c937f0f4d0996307879f04ca16de78f8ecb089628f42fc810f0bde50543078f1f0e721cdc2f38489142a33b43568cea84cb043c39d87370bde179c34a85b708963b5413287bf13ee24b47638ed90aea154469f47bf88963b54087870b0f7e24b6300810f13ee27122dbc69500ae17e408785ef282a183c02d873b0e721cb42fa87a719f22df418a8629198a106c4408d570ab633c4296858d0db21b1c443931b19d216dc233885291031cec39c937e8ff31cec39c8cf90d7233c23d3c73b0e721cdc67d8b7f0c4a33fa3cfc6011e621aa43538f111e6e2d5c2928ea08f1f0f040168c6087df02bc3d38f1883df031439d8737187e309a087c10f03de141c35581ef8e6e18040f786fd07dd07be0f783ef821e2d520f7c73900b61b2417286c709f2152c08786010e6e17d42f383b70dfe28ec0f7832d07de14840db894516ae273472a8e3d0f1e37cc2418081006603023c7c19f02b2512c08943ef80b61ce4169c3010d9107be30083ee821f02bc08786011596280479741e1804e2f1a087c601015e17e42f7878f1bae043c34a82d30c022b2c0f081ef0ff21a1c34a88810d4e3ae474482550f3e3b52440c60f12651fe63008acb05a6043c0f083b7077a0d3405780c50cb20a345df41ef876e0ef41a680af1e461fe430786870512219c5df41e18c022b2c1698dd703de043c34a83070ff20a540f0410f85a6043c3008acb077a0edc440834d125a10bc4e48307021e180456582d31bae07bc4fb846500b61ce477986c716ae13e4753829513392726057873b0e721cdc2fc85f5077a32f465d8c9d0cba2eec14481e30c1e07ac62986bb1e763c7c56689f7083524b64fb8601021e02bc2fc85ef0bce124404084630881220630080af0bf217bc3c7c4630f1d1fe675d8f230c1e3b644338e8d04a21e7e00e93b884bf1a5412f478f810a15bc220432796be026a10ac6e715e9043e3008acb0c060ef41db878f021e0b4c1a6420f810e09b2087c6011596220408781ef010e10fc5688a5683df0c1c75d410f91020b1416389f70c022b2c301878f049624b419383b703de27e43cf810f13921fe410a82aa821f1cec39c860f021e083c323479f93f224b412580af077a0edc013802b055e318c3fc879f051227644f2479f8c1e079c3cf892f065e39924ecc24b015e27624fcc92d049602bc2fc85f5077a0edc20d841d0c1e009c14482af13ca2766433832f1cce09d472941ef8c0602bc2fc85f507820ef41db81ef0836107430782e30512007c0078081055e1db44f241ef8c0602bc0f789d90c0202bc2fc85ef076e118c21f800501020abc06889e500ea079c3b641ef876e180405785f90bea17bc1e083bd27aa118c146843f01020abc4f281ef0ed922064fc8881076e180405785f90bde27dc08c82af0102118c21f4a578c0202bc1de8087051e09b24fcc601159612ec79b8ad313f12836043826e93f33b440578f2702323adc4fc8e8704ea00745f449f99da202bc79387370bf217d43078f31083627e43858c969103283452b43278a32253a0f7c5f90bea183c0f381ef083601dc4e487f9064d099634a85f90bde108c0ab888108d62d74a0a826514e12d763fb8119015e1cec39c8737077a0a2473d827517c61ab45f04881884617e42f384890d2a22021bdc0af0d520dea596c7390e6e2f543568bd6965302bc1de828d141e2a646eb82991b592b4e4fb8f10952f11b49fe49fd8d4e378a1c3c6ad1799055e6ee838702ae17e42f384891b7627f46eb4a71815e1cec39c873716524e02440c73b0e7222024fec73b0e721a54235888195a634521c3c0c3046604640578ee900b61ce436482e507ca20649d98b571d3e20e4103423380b61ce49cb41579dba030c0ab805b0e721b1c27c83e482af0464756805b0e7220649d986c905ca2d5c74b820701db0a5477f40c39102055c08c80ed0e6e17e42f383b713fa12245ab80c305561c041c3823293fb055c40849c58e6e17bc2f38b2c9103055c54b41e196ae3a9a0abc1e102ae10e20bcc03907fd055e4fb815701da05e44fb83c713c22d5c34a873b0e720edc1558c4311020a544fe48819d321aa475147558c421d543af477b94e2382a0bccb57078e03b4201805b283202bc74f80df078e188439c83b705563c9c41c81790ef62e6c612807d138905e6057873b0e720edc1558839188503b65ab81791102078421c854b0e6e1c0407689f70692037c72a85531d3103b60768e9693c3016ca0c4867815e0f041de83b71e5e3a2c13a8eba8edb37446d182751b5905e63b681791dde101476a41798bf2179c44084890c4605e476e932d15a61cec39b842513c105e62fc85e71102122408c86290c4618842028c59015e1cec39b83bd265a219c2128d17170a1aec32e8c5f02f22f4a433c73b10ce33a2569c73b0e6e312254bc62103c21e7a440c8810c4207843cf88810c461cec39b881116ae030c3808d3f06921ab406f8ea28187) (ReplayFast.packedGroup 6 0x34c3208725153e248458f808d1be635745238307802a4d4a0f5c24b0bf2179c24583b703d60abc70587bd141d03b602b8a8301da055c77b875d1aea1b5c73e80150e76016c39c8641044202bc77d81191d5a09d45c6424f8c5e0f5a076ce97049e2a0c08c80ed1d5909963288c2a849f3a5c02b805b0e761ce45418edd02ae3bdc320863f0442100c10187bb278e0f9427c887e83df32dc0a58a9483cf09d446641858aae0cbc9da410f8e761cdc42140f793fa3772058c3c1077a0edc5a3844b0a59015e30080b101ee078c0c2805701060d141364057821e36fc08781ef00ae109c05880f70bea18d42fc84211bae17bc2f3857b046a106c0f386010e76378c127840d08661bac76a8695089633d2127c0af0e6e3c6478f8ecb1cca1c2c225855719ed07be4a2818580ae02c402d87390bea17e431a841b126a03dc05885f500ae18d42fc8421046a0edc155806d0836079c4a6805b030606145d982c2830b17d42fc8057016218d420d810f0c0227dc4e28453015e015c05885f50c6a17e407b8421021e08d420d83b7080218044fb89c50556061463a858d03dd03de02b80b10c6a299202bc0b1021e02bc1de805701ee078c1448a83023103de07b811900ae156a07bc10f015e015c77d8eff016203dc30781e71e063bdc34a831481ef043c02b80f71d5907ae2fc85e7076e123c15789e481ef02bc08780571df639f413a80b104423b0c78193290f5a4d44132810f1dfe180439b85f90bce12245ec824f065a0c1c37f8f0680af02c4110810f015e17e42f780570c1e116429680f703d60ef405782890e721cdc7988e871da23adc2258275179e16dc5e641eb80ae03dc29681eb1bba112c30783bd015e0a242fc810f0bde11641c380af0c1e1db20f5c0570c1e0ef405780f7051214b42fc810f0bce0f041db8e751daa3aa413a81eb09123afc2358b2c81ef14b402b860f021e02c4110860100b617e42f383c102321e3c1fe848f011601fc237826b054a02a4120803d0f3e07ac08c80f7128a0f7c79d40f78bf2043c2f780af08b2112c08c83db0c1e188439b80f70d2e14942988e710d4e1dc421c45318b6e331c4a5853111661de4207446f80ae183c05789d481ef17e408785ef015e116430786030e761cdc1e083bd08de33ec07b87f88b6f007435d86b9135d0e1e39c8737070e2f3a296c0af1ba1097e5d486871795015e057825f00ae16dc78c45258e721cdc67f8659179911be39d87390e6e33ec67c86bb18b5015e058825f03ce17e408785ef282a1804057873b0e6e1e7c5ab840d1e523b5434a89ad0896015c75c8cfb0dca251479d440d815e1a9c35483150d2a3cbc78685251d3d0c5639d87390e6e11bc63386b11a91097e53280b0818b00645fc40b18162031412f86b5089607ae76a86a70a5903160f580c504be016c39c8737062a109c49a8cec862b1cec39c86470f3e02c418a8695172e097a18ac1eb018a097c1ed80b1021e016c39d87390e6e352468b8b9d062a1b1c1f4864719c21f842988ef70db622144e3840d084e33ea206c49b08961032213c10f265907ae062825f016207ac3cf810f015e1cec39c85f90bde116435a86130c8e109c02d873b0e7217d42f786c713ee0fa42768d1519d2341422586b91da9109e20184268b1b1b9479d44278cb2195c2fc810f0bde02bc22c82970d0e07a437284390c021cdc37e854b084e208c9b589451d52119c739455b821e27dc49686448a5b24b438b446f8e761ce448d40c5815e07ac062861288cf00741ea40c58bf2043c2f780af08b21ad412f80b103d61e7c39d87390c42191c20c80c50f4e17e408785ef015e1164238846708de266c23283c1077a0edc2968e751d12112c440452d8bf2043c2f780af08b21cec2ad852d16fa2e2c22586b28a5b02bc39d85f90bea17bc2f383bd0a5a33c45fe844b0cba30346b78bdb044e0a241528e928a5b1cec39c872d0b1a1acc2258cf90ff20c542968d5713f503164cd846500b61cec39c8737018a07bc34282591a9233ec0c1844b084a3b5469f878913bd1efe02d83fd04b228423d3c68516751ad60878a8304bd099635489f71de9097e05881eb015e043c3cf86010e6e0ef408c828904be1bf437f854b065a1e9c4cd87bf103a09d4132824f0fa21f249c287a9105e3b0c00e81dd0d6a3c0a417c3bd015e0464144810f0f7e207413a826508d610ac32b8b5d1ddd207608c8ead08d61fda3dfce7d08d639ea3d3c1eb077a02bc08c8289021e17e42f3848901621cec39b85ef0f4e2f5c68b865b08b233b23d3c1eb077a02bc08c8289021e17e42f3848901621e7c2f787bf03d60ef405781190512043c2fc85e7091202c43cf873b0bde2f4c32b87a684bf07ac1de80af02320a2408785f90bce1224058879f076e097c73e8ead04ea2d9c4f242658e761cdc40e425f83d60ef40578119051202c43cf873b0e6e0994235882f0fee39ec13a825f103b03143428be284bf043c058879f13de097c50a426583d60ef405781190512043c2fc85e7091202c43cf85ef04ca2f6444987bf8cba1e9e22c881c84cb07ac1de80af02320a2408785f90bce1224058873b0e6e09944338ebb17ae2f4c32b81e884cb04641e083bd076e1bac18393b50fee0c344e140b1815e043c3cf86010bf2179c1db8efb04ca0464244875b1d6a1e9c0588f2f16ce))) (q (ReplayFast.packedGroup 6 0x13ec1354507872e04742e181ba8a0b10b43b4809a841f194c10744fb86ce03da270c4df07ad0a9601882a4892f07340e5802b092d12666d284991b29125e01084968933071c0e581ac892f08d4038448b804607240e593f0854b0a9405b446f8392072c07d445f89561a8a229c61f07f910e608983e70f0e2062219c537084f17040ab440d8ada1102200c44b08510fd61c985bf02d606da188c01d06210fce18f86e10d820ada1f8c36d28510fbe28c84ca87170ca41c5427b8b2a138c9f584e10e2a061c197827a87bf04540a143c58ca609bc1358367051d0f0629c8547024d0ef600f84dc876f21d409843878a921b821a7c56d09990c562cc859f09990c369d694490136286408942b78c92506a02bc057282d0a5e02b856884b3015c2d5423380ae2c020abc0570bf903de02b83c480b72cdc1eb405780b603dc32783c900ae0fca08fc44508ca10fa08cc1ef162903b60a68a8081870074058c7b107ad02be241844280cf16e41c6874280b703b405880af0022019c4fb805b01da030c5c888d31da9043e2dc838d04ed02be057815681bf2a2c582814b193502be08c80af00fa08cc2fc85e7076e123c1578d8d023e03b44ff8b28815f17bc03387370bce02bc4028700815f08cc06f8067078e015c02d860b0df60ef4057828d023e17e42f7845f021e019c0768d9d0aa627dc4d2423380ce0f1c02b89e08417287c55f814f156907ae328834b04d9046608c843900cd055e03383c70186003a08fc0af10e2019a087c73b0e6e043c5e48bdf0cae2f72087c2710e761cdc9a2810e8233019c4fb86ab0a0d019e02b815700ce3732069c32f04a9019e08f825900cd01b62ab878280cf04641de80af0512034c0fd805702ae03b402d873b0e7217e42f783c10116019c105864100da090401e845901621db45d48929052e2f2c15b8687094a163c4d180ca80cf07ac069805702ae03b4148806704660c34773423380ae02bc02d873b0e72190442482211dd21fdc73d8ef304ea0d3c4f140679022015c0ab8dcd03d6034c0fd81190186015c02d873b0e7217bc2f383c10c8218fc1208067178e1dfc2bd8119077a02bc14480d303f603b402b805b0e761ce439b872d0bf217bc1e0864100da09044aa845901621db449489b517920a5c5db8bcd179e2f2c0e28499057e14d418b85ad0b0e0e041ab827683d7047c18a80d301be01f40fd805702ae046406185f90bce0edc24482ab017601b475983ef03d501b602b805b0e761ce41e086410c7e01b4120411f81a607ec08c80ed00ae17e42f3848b04660e1c08f87f718d237d208fc11903f60edc1548057015e1cec39b84011092308c6138ee90cb2047a1c3c0ed18d61ef470542338232034c0fd83b7055217e42f3848b00ae055c07680af1d663c6450a8505153208ca18ac20b04b3015c02d873b0e7217e42fa86410c7e08fc20e42339e3602bc78c8eb3076e38141578299070d082e02b81571b99034e5ab8da6818703b402b80af00b61cec39c83c1077a0edc0698233018604640ab87f71d6a3a3c75980310c821f8c6fa820b08da2ca2061c23300ae016c39d87390072253c1fa83f10c7e030c74e423380ae016c39d8739046618fc12c80570e76016c39c82330c7e100c320822101a60c543fb423381a6015c119811902ae3aca119c23304b30fc44a7423381a627dc1198eb31e161dc45f8423383f6253c1fa80570187030c3aa83c1005a091c01985e7076e00dc0dd82590f7e24bc61c8e0b01262aa2069c24b077a02bc14680d283d708cc076805702ae07ac02d873b0e721cdc2fc85e709120e1c28288030c8218fc1108403062a0f8c409935103e6094c216832d0a961bb43808ea6870f1cec39b811f184d08ce02b815701da016c39d8739142a190431f8221080608cc74a880327b908ce235838683d702bc78c8ee90eb6015c0578e9f049620e4424411f83d2195c61140d38006015c05785f90bce034c1ef811f0072055c24581eb03ea1b5c1058e051e321ef478d8299153107ae02b811f0072055c069805b0e761ce41f78b750c81047e119811f07be034c02b805b0e761ce4206815703d6280c1f7440d84960edc154802d0f1e07ac200892f07e226fa200c24b18c61dea08fc24b07be0edc154800301da015c057805b0e761ce42fc85ef078207d408f802d048e18fc1f884590162375c6d38295182d047e02b800303ea092c1ef83b7055203b40578157023e08fc7028f191dce141439f8b1a823f016c39c86c707be00ec08f882a87bf034c00580030012015c02d873b0e7200c4019802f004e055c0f581f503f2088462b82330c7e100c36482e105ca0f7a0f5c05700b61cec39c83c107de090432040d383d6009c01980570e76016c39c800b0012000c06981f518ae18fc201802f006208840fc86c90d8e0b8417284f907bf0f7c1f68e411ae62c6471343df87820ef41db8e3d1ad22c6470c43879d420c5611983ed05ca20aa0f5c24b03d613ec3f189e51bad034e125805700b61cec39c80d3062a07ac6f8803909f600b43c78e711aca19041498e8304562c7a18ac05700b61cec39c83c1006200cc01381570482190474140d380ae016c39d87390e6e0f0406980310066009c0ab82410c821c9459284971645034e125805700b61cec39c85f90bce0edc0f58039006e13ec016878f0376) (q (ReplayFast.packedGroup 6 0xeec37187211236238c0cc491b838e072437a86e90231238e0e381c90dce03b60768af291a70bfc163489386720b12303cf910d523e521a8c607004e0d42448c1c1038a06fc479806b144d051e19180f10a86051a440c2990d1d21fe2d0837701d6137243ac15f10e316744db4867823a170c0db46358ca618d2424c3250dc11416238829b0a09210e1ff84a9030520e69d08252905f067c086482b8c921c1a40ec93b07c10c9e1938254902311042538442900b0b74162480390a21eaa3fcc47126bd1fde416842c8fc70d145f246cf800a1b3a3f0c345041d1efe15380f68f7b0b143d8c319058d01b6235806d266510ce2538315099e10cc26647a786861e7e17d82c68f1f1aa46ed46b58d563782358c3bf039a072c2018405081636e46ac8453005a17f603c80730042090a2c0c02d003e01ca24cc1cd038e0ed405e80b900620aaa0d6c1c7039600d40d643b78bf617c4305860d08c50e6e0e681c727810c863538de0849f26840838aa8843717dc0e685fb0396106c03c4201839a071c0f2c033090602e2070c22713b503762fb85e90bf617c460684d51bfd03661cd839d076e0622058d4510e51016e00883bf039a071c0e483bb076a36c4070805b1222289c3c78aa901ba03640588ad503ca50b206ec1cd038e016c48880e10f1e36c400883bf07760ed46c78023285a07240e58751000220343de405b81c236c400883bf039a07241dd83b50436016c35a88f9049e1e3c6ac802101ba000202dc21b01c207340e4820111f224f402d80d90d6224e2100c21b01c236c400883bf07760ed42c0878f0642369410085fd049e0b946ac81ff00421ecc06ec0dd28590c86070878f043636c400883bf039a0eec1da81cb0642356424b8079285a02c424c82090bf90c860fd821b0642038210dc0e11b62363c00f8d59049e1ad410d878f076a0efc1dd8023285a007c6ac80110392072c5a987510f5e20343cf421b9b1e007c6ac824f00b6073449c893d04361ac616089368437007c6ac824f040236c40118003002207240e582c901fa134410d86b107ad086e1da83bf077650b40e68221045a372c30c821b03a2249c12b828681bb4dac3d483d701ba076a3c7c1cd0396088402280791ab103860e581c901c2259235ac005038e0724196814b02de366a070c20100b6072c17f89d680b7080400182e500b6088430e821c80b7000c0e581c705ca04846ca878f040236c4008805b046a008c0f28d591b1e04b402789d10ec6038435a405b8006072c0e382e5024236546d88011077e0eec1da942d00b6356400f8d8f0162260c3d3810b13e61ec44f880e126ad02c606d80d90161016e6d883b5077e0eeca168011007a009402d830703b5016e00881cb03920b2407e84d100b51e3e0e381cb155204144d042019b62000c00883bf039a071c1dd83b50396369410080791ab21e3c6c78023285a089c4928aa9134216043df81ff05ca04140908d948f7f07240e587bb0f6618bc3dec7a90f3f0f5c0ed84d1059203f22c0c003000a07340e385808f1f072c6d885f70be2035c3cf878e8f6317dc2f888908f4f072c0e38983000a07240b889f5029a366a3cfc201039a072c03c8d591b4a035c3cf80030bee071c2f880db025a365409184f90f4e01145b783ed09de145c6dc47a78bee07342f884f7128d1e7e06b8db1000617dc0e385f103960b940908d95025a1e3e27b8ddb09be27c2100cda5077e0eec3c78d8f04020b9416181e505c508061108003000a07340e381cb0f3e238c4c182010b030a4404680b71b1508066d88011077e0eec1da85811ab20084a1682010f761ecc31787a907ae03840ed4581809e16040ff479f844236c400180110bee0efc0e383bb0be20ed40e580db01b202c4a16802103ca356462a812d09da365409184f90a2e0fb46dc478f877e008c00f8240849f00f46d88011077e07340e481cb11f225940228a4309320a442fe82e5041209046d2802303ca07fc6c78a690f76037412745fd839607244b281c7144e000c0908a6d020a365224cc1c9038e289c0e688f90006001405b8a5b011a362a190c003025a126213fc40b080a35c2054c4ad015108ee1908319043902fe30285ff047603dc13f85fd04d902f605e8009017d1e260b787878b3a13723bfc419005a0ff23bdc0710a4601da3bcc2c30ee30d94163476d88da274a3b4c3b9063207dc0f8861105191d9e03b80710a7212dc0ab475d8636082412346d9862e1b623adc0290251144e3ae82c727220e4c0dc85130eb51d761cb850703721d6e2df84ce8eab14fc29b83fe850b0a1407b473f8102120c21f473b8c3e00e422981830a72108239cc61d0c151cde2de84908e5b183c30a9418815302a406847258502118a38bc5e108c51c2e3298395071e2832376c6530c6a20041fe81830ab716ec2ad46eb852209aa36bc653041e09ac1c880f68d83169426e46b5900e0f5a359c021047607da229c03908a512d625a86a28d6317d4026469783ea0db40fb46458a3e049a320c2370c3207d4001821c8c7f00e40c14635810e10fa2fec36503f11186253848e88bb11842f6845c8bf31b24368853b0dc117d63b3880c8bdf187c60d45e7825a013a2dbc56d099d16ae137836704d5163611c8a448ad312e4068455b8a7209622a3c471085914c618f86e08a5b166422d452584de) (ReplayFast.packedGroup 6 0x73449f81cb13da071c576819900ce19542fb83bf037a07240d484a50c621b8431089a710f21a0c4cf86a516c20e2c64882e70a6616e43fe436380ce0eec2f8866706bf1c1c38f435b8846123c64f417b8332019c1d083a306be0d6c0bd83631772314465b866f19661d0c0e6893f094a072c4f680670caa17dc0668b3f133e14d443c86310d3a188442447439772019c3338c51039a24fc0e589ed119e0efc01e8045008e2d8464881df168609222e8c2bf094a1742388c1c9039a240c53d819900ce0ae415f8a550cde1ab236ac4a510aa269a356c1c703922a440a58b108d4b01140664631833218c465a41198332071c0e481188caf0a041344631838e072449445298332071c0e48c6d15ba05345354493883601ca22cc2bf0d3110c615f84a510b10a2614486ef0dce250a144c9410dea255a10ac2150dde1ba458b4215842a2bb2033c0670333071c0e481731b35019e21886050392019c1448151038e053c2498a3303320eec2f887230e0a3cb479a86950c2a3c82218c5290392019c1448151039a071c0a788f3092628cc2528735116e072c4ac8199077617ec2f88723146e161c173870107023cb479a86570d0a1a545148a2b1e4218f42998535144e28d431884590862182a31ec1bd0e8514a603381c9038e1a92144c1cd038e17ec144890f0a5212943508aee8a5317ec3508067125a14a44978535037a071c0e48289144a162431e82e70b5e214c44383170db6071c0e68289121e019c49681c9144a14a449785350c7a16240de82e70b5e2bbc4298199077617c439181c703920b9c07687010daa1a5479a45298c7a071c144806703921fec29487110d4b16bc173463d838e0a241dd85f10e621ab2294c1c705120724033892d0bee0efc294853315d62b8c17386e10d4a24cc0e38aef0ff6073448785e9077617ec1da86210c7a2a9c0228313019a1dcc4cf87c110f208bc118858f03f6073c343868515822b9c15583e909120a3c10746a58bf61a923fdc1c7039a243c2fd84a509462bbc57186a58c6e1a92388c067038e07241448a250b120734487892d037a17ec42985df11320a743fd8aef0d4a248431b8aa715c60aec38847fb80ce071c0e48289144a16240cc83bb0bf617c439180ed0236195c2318ae48d5b1c8c5794289877617c439181c900ce05342498a7d033203b43808f2d0cae24d453a41ef910e1b72033c2890bf6019c3508cb280cf072c14489ed00ce32d43fd81c914f6073449f81c715da06f41dd85f1126e06a615f831706c607bc0d481a7075e267c45941ef86c6165425282bf0a6a0c5c13b85df034a0a7445940678ff60a240e589ed039229ec0e6893f038e2bb40cc85f7037a0eec2f886ad06262d844908cb305ce1294391838b03de32442ca853300cd1fee14481c715da07241dd85f10e6224da356c289071a24f435681cb13da072453d81cd127e071c57681990bee0efc0de83bb0be20ebc54487fb0e4e138c3e08c91114a2d8402287230dc207bc31086370b2a046c1188cb3039e19641478bb8914b0a241c6893d0d5a22921c6c1c715da07241c682e6927b07241448a7b038e2bb41dd85f106c624de39181ee914b072c4f681cd127e17dc0de83af0e4e0e2c6484727933e1c42356c1cd127e0aec15f8b61124232ca144c199039a071c0de81c9124a1ab40a5835512320a242e485d70a6614d457e8b1306620b9c3f48889091a0aec15f8aaf0e4e2c42444c5f7038e0c4c1c58aae8fd3229c3944331838e07243f44289838e1ab40a581c905122abc19882e68e130c4c15d8045075e0e764cf80cc8663249418981cd038e052c48c82bb008a0d540de85fb0e5e0e041d7899f019a12941984289838e1ab40a581cd123224940cc81bd03920eec2f8870905120e74185831715c22c4c4908b11094a0b9c3618b0f0b661ca445288530e46249a144c1c703920a243f4c38105cd124e2fd86a085131ab40a581cd038e24642fd8289057e0cc63508b1085131ab40a58709039a071c48c8355124a17dc0de83af133e1c4457e828907162c4a144c6ad0296071c49281cd123206f43848355075e267c3888afd0e4e2c4424987ed091a226c1dd85f10e461ab41aa814b0332071c0e483bb124e2c5408d87130d76196456d820b03be0a2412583308e4f17ec31d86a48e23011c25180cc8e13071c39a87331622248458946d98c9e182a356c1c9077617c4356872315291ab60e381c914620dfc0e68903124a17ec1ab87e915261b6431089370a6a0c5c39881bd091a222435686dc8db30c5c29a87270e6207240e68903037a17ec3528a91057e123444d81c90bf61c240cc81c70be21b6438a859101be509438246d9913622240cc86d90d5a1c4a36cc5350e221b62393c7310392073448181bd0bf61c9c31086db1112123449bc2bf0d422a42393c1991e5a1cc40e481cd1206071c0de85fb0d4a3c845488695057e1234453872705cd1fa638489250bee0efc38086e103323cb40e481c70fd22a4432b80df126b17ec2f884628fd307240e689030396248431b8a4900f201146c242eb8fd20baa499c1cd038e243c15f8aee925f071c0e48af1029a29fa076c1c7039203b2496c1c70392072c4b1814d130124a6549814b1625249e0a58595162924960e381c9039626340a5896c924317ec31c86a48333071c0e482e70be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c0a6814f121e260457880d907161b8413e8ae30c422bbc499813081b300fc0cc808f029a071c0a78aa7033200fc047814f0396071c0a68981039a243c02282bb15e2019c32a85f7077e1b8406c80cd038e073448783bf0bee1b8406c86210396260402282bb062617c43b9899f169a21e4297869d15d22bbc31b8ae30a6613c409a40d9894a128c577863715c5023e01f819900ce19542fb83bf039a072406f86e101b2046449688f7011e04bc25284a314fa18dc539412f839a072447b8a41008a0aec0bd80ca811f07340e488f71482011415d8313038e28941df85f70dc2188432a81bd0776022c0cf808d011e069452c8a77030229f439a89a70ba221e443d8a8d0f8e04bc11880d7039e0b2c1718a66830318542f481cd0bf60ed40e5863700f20ac42488d610a3e05e20bdc1cd039223dc520804505760c4c0e38a250b620efc2fb86e10c4206f42f881cb0ee6267c14e8b4d10f21a7453e863700f229cc6a885330bbe04d42c180d709ee29e208cc3bf0bee00fc3708621033207340e381c90776072c0a888f312b2287418982bb008a0464519863700f2289c6be8d810a66128c0bd87c5046208bc0e7818101961dcc5a6813501ae0b3c1718a22830307ec0e381c9076a022c14d82b1144105ee0e481cd038e23cc25181cb12b214cc2f485fb133e1fd4065840f01160f6c2398491145504660e381cb0392066401f815112b2073447980450576019c32a84a50232269a06cc199007e037c1df85f70dc21884033865501b20e2c0c081cd039224b447b8a7d02f629ca0c0c3bf0bee00fc37086210332019c32a81cd038e07240e5815111e625645198a2702f70afc098c4a5134e011c08cc39d10f1037e0e381c9125e054451a40d98bee0efc0e480d904fa29fa06cc03f033217dc1df81c70392054413e8a34807f06642fb83bf039a072406c8a7b120600fc15d82bf14921ab406f827d0c61037e03380d9007e06640e48a7b039a240c15f86ad01be0ae452a866b0cc60ea40e38a31039625b44608535023204cc082810714de05ec547411981b200fc38881190392073448182b914aa019c0cc8a7b057e1ab43388a8b0b220e8c32a878b09c604c438a414b833e069c505813281bf07240e68903057629240e5896d0bf6011c0d18a848163107c12382490c3e311a01fc18101be072406c8a7b0332071c518837f039a240c08c814b0b8e164409882e70e02062401f80cb01621dba01fc1cb039225b40e68903008e00fc5b58ed68313072406c81c714620734481808d14be022c0cc82e7029604c42e38a7b02320d5c398837f039625b40de83b50e52229c2468313061629242d48a6e829704640a58131838e07240cc811901b204c453d414b8392036453d8357038e28c41bf819900ce195438a888f28a20b9c2dc872881bf072406c8a7b038e28c41bf81cb12da0734481819900ce19542fb81bd0bb6173c24f84a501be1ab4338866d023208340a5871511361234189830b062e292453786310c7214c20a5c199038e0724098c6e905cd03660cc80d90296354c1988130829707340e3819901b2052c48c82bf0d5a019c0e482b9041619bc08c8701042a3782098c1c7033203640a58355124a06f40e483bb0be204c42e485350a6618c457e888905ce12343f486e30e3e246a098c1c7033203640a5892500ce19540e4813106160c5c570863105ce060408c89271236046c44794510e5216cc3618b0e8303019c1dd85f102fb20ac38f4131839a071c0cc80d9029624641aa892500ce19542fb81bd039217ec39e8a89075e1a0c546872715fa06043848131031209dc493859302fa037c09a866d007a1ab421086210ba106260cc80d90296071c5578afd00ce19542fd81890d321ab40d1c63b0d45062604581c7033203640a585e9039217ec23a8b0709220fa458785b305cd04c60de80d906aa2a240c081cd038e06640a58131123106060e681c7033203640a5891906aa019c32a81c9093e129406f86ad0cda19c408c827b041504c639e87590191036e30a82b681b3376c0e589ed119e019c2fb83bb0be2036465b871f01b60c2c18b852907e618c206dc5f1039627b42fb80db026105ee362860a8263073449f818117720ae40bd8199037a04c42eb85cd035e1e941c683ae8263019c1dd85f101b232dc38f8649039a24fc0c08bb90572072c4f688cf0bee17ec3c68c910262173c59f803d008a2d845a184208263073449f81cb13da06045dc878d19220ae40bd81c715da06642fb81bd035e28143d087a5008a2d345b08131071606843188733075d03660e6893f03022ee415c81cb13da071c57681990b2a06243188535062e068c06b87b9034203620d1c1890c621ae465485f70be213da0c4c1cd127e06045dc82b9035232cc398817b039627b40cc85f7077e06f4370838d04fa18dc5b08c9106261c9c1d7418182f6073449f81cb13da071c576819900ce17dc1df83bb06c60464398859506b60ea415d82bf16c232cc13e86710c62326c35d8535093e31440ef82e301ae06240c087a103462d34098435b86c604642ca81cd127e071c57680670caa17a42fd81a9196619c464d849f07061d6441880c908a2022c047835a8707073449f806706c604640d48cb30ce2326c0bd81cb13da17dc2f887a30706036e06b80db09ee32a20d4c5950e62) (ReplayFast.packedGroup 6 0xa6c3b54667803a006c89c466588e60a640cf83268cc7005c5b5466184ea20e232bc2750f5e1f44446932882630f8c08f81308c831d3c3e88b348c7f11cc4e9463d84ea2cd231dc6d30c5918e60ec8361132d18de172812b0221114622886608a6b12ec29a46318d523efa311c6a92499177e009840709c115fe20384d50afd176e35491ca8baf1aa492a45d1880e0f8a2e7c34704d9173635491548b93154c9af45c78d5245da2dcc6a9247116ce28088768b634bd435392f28b5f1014626813081bf1a3c06f89968b531a9c96d435985fe0d622cfc12d0816053c2fa804e8b2b005400c8f708b2714041f345918d524b222c4cb37029d161e1cc81b68b0b154c3b084c48b070bfc3e6457f87ae22742ad457d880a1ea49b587ff265204c432d862a8ab714041f24535a1c21aa486d44ef8a6e13ba297c5e10bd61482294c5bd1865143e11482271ed113d6300833f058e0e5413744f3888610fc2dd85990af113c6191853d27a9138e205822d0185128e29b84f6893f10fc2de8578891b0bfc10c44758442076a22cc5ed0921114642b87ac88670b8c1a387b0886313e43664427860220f220fc39500ad10561c780f6881b0e3c20643f38bfe0fca206c3910bdd0f7e37c83de87e714243aa84ca87bf0dac38f43c58886204421343af8bc2178c27b43a98bda17cc27b43a3805608721d0c5bf03690e7626584cf0b2e13da1c6c59b0e350e2e17f82c287130a544cb4387806e105428783fe8707165c2cf844086ff10141f24363868e0b121b0c2710dd50d7e2b6820106bb10cc221435b8b2e055a1abcb51099d0d56016841907fd0d4e2a9938286630d14162432b8a3e00dc1ff431789ea17ac27943138396072407e8de486170b9436642e78ab6110a165c0f927ee040215fc40316d50aee14a8c04817f008405f42b98e6a1b52152c1c50ba10a760e28430852f185c14b427d8d62372a13dc0870dad09de04383c481930afc064421586361da2106c64d0cad079604081e484170c741ef42018c9e10320f5c60f0c8106be03f82a4826b194c09a41a9872e219a0d3c3730d81068e2a088488343020410041998c2e1dfa0bcc61f02f1062619583868303020c0f5417d8ca62832079c5a301e505ee2d3869a829f005c20583d6829712b40684135810e1102099c3c7286d04c62028466825f08ec161411b86ca0b8a08cc473053626aa087c3370f7d032625280c913461162076c57f0bc215f206fcb4b0f6d036618082c28197166c38f40b1872a0824154408f8e460adc38f40678c3618fa01fc1c703920664173808f033200fc058814f038e072c0e4815112b20c5c29a81cd11e61ccc0338655037a1bd42d78381019628dc2c383570e2a226444d8853091a127c25282b9145228cc338820a819702c41c0803f0b5e1bd40478199029e071c0e581c902a2256418b81cd11e61ccc03381bd01961614514866d0cee28cc10582bf06a6292a065c067033200fc058814f02a2032c1c085af0dea023c0e381cb0392256429a87330c79032e0e481cd038e23cc24f84a5145219b451940b1811e066401f892d062e14d43998067039a06f40e480df0b62053447b80d914fa0afc25280cb14a202c408d85870b0a03b433b8a748163072401f819901be05340658a51039a23dc06c8a7d117216c4047892d0a6a1ccc03386550bee0efc0de85fb007a01140238a4114e6043c07686670cee29d42c286d50c4202c2087c03f0332037c0a681c9125a073447b8045148200f40658a5101b229f425282bf0b62023c18b85350e66019c32a83bf037a161c36a85df02321884246824906ba077c53340cb80ce066401f80cb0b0e03b406f814d0392161453a8665077617c41af40cb839a072401f819901be053447b80d914fa129415f88b90b62023c49683170a6a1ccc03386550bee0efc0de83bb0bf617c409786d50bbe29043108623053a29cc08780ed0e3e1924065803d0161032e0a580ca8233023c0cc803f125a14d40e681c901be053447b80d914fa129439985b1037a177c14e80670caa1b543108317025e290415f81a507120e140658a590a5200f43ae410f811e14d40de8733062e06640e381c906c2043c17340d9839200fc0cc80df029a16c4047892d0a6a1ccc03381bd0262046452080d90bbe214c14e8793113204d40998a50826b04c40e681c911ee24b418b85350caa0efc1dd866f01da211c53381df05c6035c09a803d008e092431d8a72826707340e488f70bee17ec15c80cd007a011c539863b0841036601f819901be05340e481191482073447b84a314e618ec06c411980ce066401f814d026207340e488f70b62023c49683170a6a1ccc0e381bd025e127c53a866d01da046437382e6823305340e481cd11ee06f449685b1026204bc24f8a750cda03b4338820d008a0aec32a81190e2a068444a8b4d026504c60e485870b0a03b43368a74825f011415d811b8296177c14e80ca823307340e488f70caa06f42e7849f14ea19c4336820d01da123444d871481bf066401f8067039a071c0e4890f05ce046406f849f094a2b94577866d0e02378208cc199007e071c0e482e701be16bc5128589011e24b429a873300ce19540de83bb0be2214c44c811b02fa03b206fc3bb0be21b8c38f88e281b317ec351408f807e066403386550bee0efc0e681c70396)) (q (ReplayFast.packedGroup 6 0x16fc0418345058a03a40ba410f872e04dc18e802700fe21fc36b810f0176171453c81b6821f1efc08782df058921fe00f86090e1d018e18e81bd01de018c1cb820b022a178c2a481bb036e21fc53cc07f145b0d14162805704d921fe30286c68daf01fc052852480c703bc18e81c1037e28b42a181430052018c4f6887f00d21b5c45b8a2f1122287438785691466189c53c83551b9129e60df81c11b6e0f741318a2a94ef0f747714a6b87ba36da36bc5a3032a13740418369001e182436b487f838207140df88ad11e6003c2d18a6a80c707140df802100c601744b9890701e621fc2d18909123a0ef42da8a5906d226bc486820f08ba0744489865d1d0928b607781c5037e28b402e8a7594e62452536c1c5037e16942ce891312320f3425e8ec4945b07040e281bf14ea245451688c900a2003c041807f14e229b253ac0ef14e7132c5374a7181de06542ce84c894db07040df8a6d0bda06545378a2c94db29b4537ca6f1d8a38ac26f8f1294df29bc70f84d71da529be26984d51c6929b60e281bf01a22452514c1d1145129ae041819494d30dcc07b4a6784660b12532cb0b13890ba617489c494bf0dcc0c94a5b838606fca1c897c82e70b0426784cd01ea05cc0ba807d0a0d29661b784dc94af01440074973838607040e281bf12b2017447946e7838607044b689730dce25d252ac01d14a31014604441586321052526c2950405107e18c85cf083e4fd2525c2f305b60b0a3b2c7650c5e013c1eb812b1493134407f477b8052007c09b877a948b03e4a3080fe94830cb41624a3d8c2e182a51dc015044e4efa51bc0f1028528c65188555946e154c2aa92d4946f4b742ab92cc946347cc8f4855123cd28a651491cd238615448e04a29a886155c2aa9250944f194c043833f2881289601a81208947128c26643c58a22133a10bc2f7042d0e0e1c183c49433021c329826a942b0b6417982c28eb70c04368414787de146418080d90eb6051c0924a0f941e03b2508c2ef006a284416147ef85fe187436846838d061fba36bc0830dae05ba508c2f106460482507c5790b3218d2506c5a70e3d282e2d389b6940f00d417e8216940b0e5407b4a03825a004c071435d8c0a0d7422043c58a6e0f12500c409181116ee2cb85370b76055a40dc4d3103527fe2aa850c93fb1aac89b49fb8d5244ca4fcc27520dd27de35490b686c3089c5238361040527d604290228e6b183c95a457f803615fa15cc1c505710a7639a829c854b1cd41524297806e0a5a36cc3c90db10d7e327835e86b318741ac49f18796506220bc61b082d173e32885ce8ff702143fd49af810626ba1c3c617070d0d5630b83548657186c19549ef879200cc616439987320ac24f6c3c9140d27961488932801b0034a0c49e388c610f24f0c22903b10e8e30c82390745277e9a98a4682db0f1c0b645eba7aa17ac4db49dd847e00840fb49d980fe09b2173c081090600cc17349a3879227724cfc99f13450516526814507c52756324873893474d5499a83e31346080a098c4050c724f1c31781308ff7193c3fd4475859211d24e8c19f05361a624e7c6a9256924ee202893b0ab5273630e94188fdb1fb419a49c9880a08a41f649c78a6e1b324e2c1bf038604324e1c2e5128d1dce2a9846b0ee518e63d787bb0c7126fe30a879c936b155497749af8c9a0a0c19e826c935b11c42e449aba67a1d024d2c5530859268e1108c0693430a4c893499f8d261a3a4cec74d2729266e40393352729255e3a68b4e861b067c1864955802e1d3a4a7c19f02b1076640581d888a311440ec494d8d524a8a31cc2290c71252e14a888887ab203441683d4928f067c4a1c9430e912516172812485cf0ff417381828a1b067c286874892874f44089459f8036167a4a0c6ab239924de14a874f0f761f4449b42e78342120c173873e8beb1aa47fa45e78036102c115814f0bea179a49fc6a922bd24f614a893784a22c9c10149338ca209ba497c6ab24c124b6197892087ab112c1ea488b870613221eac88b07a924a695786a72559249e8d886a7235d2496238886692434ee4998491ba52a183494948e3a49a183c97b48cf89aa053c584880c918308a424348b98bfe147c366409b8536026a459c017114b102c5b5489d89be162244dc40309a20f5a44cc299064d223614882e50bdd195e42a8656911309d4128488788024db45f7481b89be451a3d0c81b0f41219e14c876a90ab112c42a48598532095242bc5150305121e3a6870288ff121c23f815690ab18bc9c2888b08cd214e3a88585105a13e44e7842c90731aa490b47fb8ae611023f4c6a923c11f3635491208f8b09d414c8bc28a1b1e640ac44178a1a105c1ff47b98456080a3d8c6a9229d1eb62a98c2e8f4b176c8e145d78bae49423d1c44b0f27006c26f8b788f1b11b49af478b8da214c4363477f872606da3b9c7830b251da623693748ec313e442d474388da1daa1d0c3a127221c1a2adc4050ab51cf695d861124711cce00e90408e6340f4308907c8e4f1834856471b88e6412238ac01b1ff51c4635490ac8e131aa480746f9802e3d3a375c19306d21b5e1b9826c8dab067c08946bba0fa006c80546b9a106006c808469b89aa1a6a358c4d509a6403a356d0590c1a416a352c7c710f51a6e26991488d331d2c1f14677848e07c2336c4730cd7) (q (ReplayFast.packedGroup 6 0x7040e181c511aa05ec25680a904ee123a0bdc1c1038625944b5817b12d109e60e181c10bc216fc2e2817512d220041a5833d0e421b9c7088f0508e23cca0d3c10f035207040e181c500c6057c46a83971b52069c0dc856912ea17144b7896903df1a146e941a78382070c4b581c511aa22bc01380a70e1e25a40c0c06112ca05ee1fd8a6a82bf043c1cb8da9037a057c0bd81a7003e06040c980a506d20a220d3c17b02be043c0318da9037a069c1b48193082a29120bdc15f021e018c6d481bd02ba05ec0d3c3970512029406885230bca06ec014800f00ee182418d86d682f7043c0af81bd1b520e5c0ae8289014a007c06885ed14b20b120afc0f3021e0e5c0318da90386071445481a703de057c475817b1b52043c03181c3038a22a41cb81a703de057c0d482d5003e16d42d1827885ab018c0e181c51b52043c4548397034e07bc007415f82be167412dc5b5001d06060dc85e10b6905ee0e181c511b606040ae817b11c2083c477845d0dde239432e8f2a83df070c0e2802d0052009ca0881bb030205740af85c511e2238410788eb11ce1bd47788f0508d63cca0d3c37301e6043c1cb8063037a21d40f7825b004e00a40e181c5034e23aa135c4251e09096e038831b14d107be1b98021051d069e1cb83a5073e172c0e181c5282205240ae88f111c21bd419a82d50e5103ce087839700c636a40de864d03de09bc136828301ee0c7c18c831b04b609ac07981a7003e01c4015802705610b563f988a6834f21d40e181c511d623b446f81a709ba239409a85e10b4606ec47480b50d7a239c2128f0081e7018c0e181c5021e0e5c6d481ef0c9a09bc1368283037a03dc18d831f04b609ac454887500520474063807101e609e62648a6f11d109ae05280d10bda179426e877b0375096e1cb81c30382071446a80a501a2148c2f2826b005206ea0f7cda90c9a043c03181c3038206f40e2825b0506105413c81ef11a909e60ae86eb04cb30d400f80fe83df043c1cb8da904b606f414180f706360c7c20a828100c6070c0e088af12c225c44ad82790352099401380a7001e07040e1896912d617742ec83ab007a007c030896507f618a41ee8e23081e39e416787f503dd09e61a28da884d707040e1897112b6259431485070ad2052c4b5864712d20fec53b425b9b52193432a810f072e018c1d683ab074a070c0e081bd007a09ac12d80a505aa22bc4ae8265135e105407b8961063e0c6c4b8895b03a209e43eb87c1046218a44b2806100aa003a132c39704c90b56052839702ba09960dc85e501a1096e32a80630ba60eb41d281c3038206f40e288d511b605741b48233082a0c7c18d88df11da23640e882790fb2225c4238a0b11dd043e087825b0caa070c03181c1037e25641b48da9037a08cc20a831f063625f44c8897705aa25e412b82650c4218a43128983096a263a132c1c3037e26444be86550bb2174c1d582651326296c42385d50db909960e181c1037e25642d389b704ca1c7a16ac1c3038206fc4ac8369038a235c45885d3075a0eac1d2803d03a209e43eb87d90f82225c11888470c52264c4c185a700c2015409f89b684b7070c03181c1037e256408783690cb2018c08781bf038607044ac8369037a08cc20a831f04b50b4609f8c3484b7296c6ec410f80c606fc0e181bd1b5207044ac810f1302265412d864d04da1b5c1b9831f06320c6c4c8897d12ee0b5450681bf03860c7c18c82d085ab070c0e081bf12b20dcc32a89810ba60e941cf86e305aa264c380884710e2223c0a487ec85ab070c0e081bf12b20dcc32a85dd075a0e941cf85a70cde26dc4c781490c4a1a74341833484b7070c0df8063132a06f46d481c112b2043c144898104b609b436b8373063e0c6416a86ff0cb3169c39142d5838607040df895902f60b464c98a5b1081096e0e281bf0386235c0e089590ca2096c0bd897913261ba4795865d0cb226144c784b30d410a2613782670c0219341b9828f01ee0c64359410f838607040df8959072a0e3c4bd826f126626044ca864d02f6264c3748f330d161a1c4c38b65131d018e6d481c1037a07140df8063021e0b441d88395071e0a2413789330c12193416a88f3121e247c07480eb02f6243448a891d0d7e21063748f3885ab007c52b4289838206fc041807f051215a406885ed136e28cc5108a390d0e374a144c1c1038a06fc4798309136e24642d382890e02377a168cda905aa018c0e281bd021e06fc0e082d111e61f9e074831d14cd1f962a9815485a30b440de8063063a0b1416f80f685a301fc2b4806b00d2020c04381bd00c6043c00f80d7075a0eac1d281c1037e00f412e83470fca0b044488a1d1466287c1688a228fcb06fc07480eb06d207c418489b70b4a13343f28d9f108221fc0e88aad15561f9c557487f95b22b6c3f38ad690832af455c8abf0fcf0f3451847e595aa2adc5548a2915f90b560de8da900c6043c18e81c1037e0b5430488b704661b5e534826c85ab36a436b81bd00c6043c00f80d70bb2174c1d583a5038207140df800f00b20144479891101d203ac162890d122a0da4505891d0d7e0b543f3884109ce0f34227891285a3074431382d104621f0c3f246d7837a018c087801f038207140df86d7001e0144479834501d20b1236bc1bd063a1824516410f826e0e5c08794110376) (ReplayFast.packedGroup 6 0x1440de81f106de28144bd824d27e50156037805506de224a032c053028602c202ac06300de01440df81c3049602844bc8065034e071446b88b1037a057c1198415027e0c6c4be805512ee0744075898282bf018c0378051037e070c12580a112f201940d381c511ae22c40de8981049a25ec5028319063625f44bb81d102ab03ac4c180550a46050e0a9879481d706fc0e18977038a235c01e840302aa01dc4c780270ad102861b9828680cb06fc0e181c511ae017c4bb80611306007c0018005037a00f40d38daf00ca063c1b4836f130205dc4be824d03a225ec70b81550152263c4c384b9014226242dd898b07f60f7473c40a1838a06fc0e188d7079a13544c28e7f0ade0282032c1c3037e071446b80611306007c1de86c10b4626141e6898880a301bc032801f031a03a4075815f00a20b140b0814282bf057c03280eb01d207140df890d122a247435f8dd882c719cc391415f80ca03a4037818b031a220c38f4155875a0eac31382bd0d4a08c20a1c17f001e0f24050c4b308b5019618e806506de066c0a181bd05f203da032c06f11260194028806f09ba1b042f685a302fe01f40684065863a07140df806512160554050415382c6003a050c395037a03da032c0a101de01bc03181c5037e05ec0af891100ca054a0bdc37306d22424126890e82bf06fc0e2891709ba1e1c2d18915099229b20a9c1bf038a03bc48b88ad027e243c12681911212058c1b9891909ba168c48a84c9097a3702050c1bf038a03bc18e80290286150c53a406f80c6092c0a98027014201bc0af817b038a06fc0c983731212230c14f417b837e007c074828903220dcc034828d050e18440fb415f80de02840a9802700c6092c0e181bf116225e41b981931a6a0a1a037c0a102a6009c0e181bf00de0dbc0af88b10822064a0afc36f01d2064a037c0a102a6009c0af806f0b6a06540758191019e05fc0bd83c9001d06460e281bf115a003a037c15f0142054c01385a30b4a07540c8817f00dd07562d285a302be02840a98027038a06fc0778a7102fe22b448a8917001e0194536891082ff06fc02e806b1b5e05fc0ea83cd118e003a0eac8c9001d05fe462800e82bf02840a9802700c6070c0e281bf11ae25f40af8981049a25ec1ca80a903aa096c2d185a5131205fc4c2425b8142054c0df81c31162009c12d417f837e070c1bb8993116219740bf888f112e2114418825b088a06fc0e183771326261c2ee85d30b9606442ce843d131a10943778e290ab2135422641d5837e070c4c381bd089e21c44db80f7130a10f44c685a7063e109452d8f0082bf0da407940a182a6018c0e181bd038a06fc050815f11ae027c4bd824d13020da420a80f282bf02840a9808100c606fc18e815f019e027c035823302f607543f381950b4609946d783cd15c60934561426595d2093456441d5958a093457241a784ea367a0afc0a100de05561b4815e80df17642e983ab074a07140df8193136e035c07480eb0b4a169c48689151226247432e86bf02fe2254a10883f05ae139c0e883cd120e01bc48840a180c6070c0e281bf0142235c4848373034d02860a98081000a018c12581c3037e02840aa8373102e297c60f8287061226dc10a86110b4e08cc38081d5130e26144c6899313021bbc13541d580d203a40fb415582a602840678081038606fc4bc831d00d608cc0aa817b8b4a116a0aac1bf038625e40a9808105ca2ae46cc81551b2604dc0c9815f86de0b120aac1bf156e2aec0e08a65079e27143c0879702aa1094760415380c606fc172815f02f6099402e806900d609e409b80e901d607c40a98ab7157a075455c83cd1b5d075625980d082a706fc0a98d9303aa2a8c0e98a6483ab07545324153838207140df8e4f1bda38e40a989c4853f0174007427984f20992144c8c3001d09e60ca85ed01a109960af81c5037e09940778193032a245c1bb836f0b46167448e890d122a29c448c86bf097a3c4a132c1c5037e05ec484815f063a018c12582e5003e04dc07482650162242c1268233121d09960df81c5121a24240e181c1120e07c40e88e4f1bda38e441781538f02500c3cb8095049a054a0bdc15f00c60dcc0bd81a78496174c1d583a5038a06fc0c98871136e035c07480eb1232169c4868915123a1afc132890f071e0d3437181a684cb1afc2e983ab074a1bbc0d3c9a90e25057e0e181c5037e235c0af817b86e603442f689b682bf06fc0e18063049625e40af8981049a25ec1ca82ae82bf0da416080f2821f09344bd40f384ca064a031c1c3038a06fc6d4806301e6021c041807f021e057c46b814b037e070c0e288d70ad2263c4c380d10bda12cc4db898506e60ddc4bc867f0cb6381c77c84711e49057e0878da901e601fc04180870012001403181c3038a0e5c0dc85e10bca16fc2e28c37136e30d41bb80d111de1c0403988eb11ce238437789511e0a1094472410f9b5203cc03f8083010e018c0e181c1038a06fc4ac88d5072e06e42b489750bc217942df85c512de25b44b486851dfa109422d896681e7018c6d483ad073e070c0e081c5021e03cc0af88af11aa05ec04580a5014e033c387895f12d2018402f896512b625d4345829f0fba21bc42786a112dd05ee0d381c103860714031815f11aa22bc079810f072e36a42838279037600a4007802100c2)))) (q (q (ReplayFast.packedGroup 6 0x26fc0b38e9a82d3102c0ad89da82cf005c13889de816f058405b842f0bf617c40a9872507760a3c33a816107922a946b18653010e059c6b18d67003a1d3c31c86151af1059e00e84450bf6059c6bc873b04fe2daa0b3c653079218641db41618bf617c422d40e1868e00fa05bc153100211940e381c9007e09740b882570bf617c43928271088a17dc1df81cd07760a3c33a8671016e06840d7841d048203840b0816881c30efc12085fb0bee107407081618c2a190a070c3bf048217ec2fb841d038e072409f80e102b6276c5548a4316e6053472840e19d02038474d415b845a08ac73740b7816e2004232844502c20fdc0ad816682d3358c6bc85af1ae1059e6d08dcb0b5e36e20b0c3c91549057e2f485fb07ee124205bc801038e17a40e685fb016e1f543ce415b8bd217ec30b849082a711140a9815b0cc6356208ec1cd038e04720adc3bb051a19d40ad81530bf617c422d8669079204fc0aec61b0c15056e2f885fb08b60eec146866907920a1c30a8c4682a711140a9815a81d70f24075415b8bee17c427b815507760a1c0ad82bf004207340e5807300f200b411f8b790ea2137c4068eed13763c720adc49700420efc0e683bb076a072c70e8e1916d61d3c20187bb00e601e4013822103be26e418941558036363a0a9c3bb09160a1a0a5c48b09ee13320a1c6c5073904fe13f8d79080e3b9208ec15b023a24ac0498910823b07340e38790822b101c9fe410f852a11ac0f440f3806e1912077c60f13b903ae0138c2c81d32fd451240c185b20b0a058c40512fd02b617f8771071502ae18a8462814f187424640a58e3a1c8c2b085a10999028604080c0813f1504265409d8a7a150c265406f8a8628da035d3230fde018e29d884880c3183c4e0405d8a6e16840ab40598052048202ac05523ea26d4974405580aa4bd42ab91f680ab154c2a8920080a70f244d9405180a2014c02a8059022a01740e081c500c2007c037406180b20e5c029811500aa071402881c100c601744558027011617741cf85cb001e02ac056807d0102018447a88fd036e0a542f085e50b7e240c48293ef114620d423b842508b623ea02ec0270382017403580a7013a003c1e383cb117622f46db83dd117e170c29e852080df03bc105854314e623fa030c08b075a0e7c2e581c1038a02ac056809d11ea23f4482868b05421f7c45193ee80b301540138051038207140df88f312e622dc02c809f001d01660e08051037e014c0e288f300d22874448806f037e07040288055004e25cc0e288f3116e016403088a100a207040df8a2100a607144798069143a224403185dd0bb20eb41d5839f0b9600f405288850db628d405888210f8e0282058c40f07ba1b0c51740a58f860286117829527de28e2030c1bf0382014402a802712e602845158061147102860e081bf116e071450488f280c320cc02881c1037e288402981c511e601a450e80551122022c2ee85d907560e7c2e5868b27de228c41a847907ba28bc03086c30db628d202cca0914550156029805100c607040e281bf007a0154479889100d215a450e8a330c4e016451580a9144202843e08873109e0a646c440a1875a0eac11782931b1101660df81c11472189c2ee83ad073e172c342858f10de51449f7405580a601442e983a5073e172c0e081c5072e045428381bb282217942f185bf0292082c00f805900a604541cb81bb0bca03440298115072e06ec28385c500aa01440e081c5120229ac47e405981a222ac48088f9120a240c02c800f02ce23dc37a88f7063a0b1451b855d097a23fa037c6210c5228d42a4853080c318a43618a3480ab00b430d818280a7070c02881c1037e2564029839700aa06ec2e281c1038625a44ba81c511aa15a40f7896e80bf18440fa405580c6014402981c1038606fc4ac850712d601541cb81c511aa22bc014800f01a2052c29185e5096625a41fd89650372259c1ee808502d23b6c212896c80ab07040e181c511aa092c2ee85d9075a0eac01e802100be01842b4895b12ca25bc313805512ba069c15e887b1b121f1c11781fb05260ab44af40558ad225bc313828b029619544b482bd07ba21e43fa840e80a707040e18051038a23540df8959115e009c053809d12d2014c08e800f030225aa029c0510382070c0df8959038a23540538969014a257c04e8027072e22bc03181bd00a62574126896307ea015407b836b06720cec00781a900c225ac373896507f60f7477840558382070c028831912c2014c4ae831b12b607440e288d5037e256404e8027115e0b94037800e80a7018c125805307720152029c0510382070c0df8959072e06f41f880f680a301441cb81bd00a60c641b780f680a7014c0288197058a0574079406f802200845328e3880cb17fc302867880ab0a1c010821480a7014402a805302ba0b1202ac0e90336082a029c051072e04540db85e1032a03a40cb89b680a307140df81c300a2235c458806f00c6092c02a81cf00420854032897906e60a3432a823302aa070c0df805100aa0084031824b042a071446b806512f206f41b980f7132a08cc4c0828d116201bc1108053046a054c4c686f506060b944158ea505d2392a032c055004207140df81c300a2235c458806f00c6092c0508053027e2604032810e814309c402a802100c6092c10a81bf0386) (ReplayFast.packedGroup 6 0x52e0628e0c8213058401f40e188ca27aa01fcdb1045e00fa02dc921052a1d04196937a807f042407087fb024a366c01f8135010e18d402d854b08ca052c6c5403f824a0efc1dd83b5007e362c04081a1048e08046dc846515f22f1201fcdab077e0eec1da803f0ada06f201fc03f065a086a04ac0450129052e286876b065a2792070c0e11b36052c1df83bb076a066c0dec78f1789066e08485f70be213dc605414b8212066c08485f7038e07242f881cb09da03ec0028746823b0cb49e240e1824a04241df83bb076a04740708dab1b7a052ca1681bd1b1624946ea41bd8e8a4d446de825304ea373c12a82910ea220342fb85e9039a071c2fd85f1048202f42a585531b860f2c26684d107ae13dc0de8dcb27120ada0dec403039a072c2c484051ab216046dc414b8bee17c40de8d8b029609020dec1250bee17c4286814b8a96154c0a58dc281c3042402d811d024a362c286854b01c10476084832d023a36ac02d81431b1604940cf803f0a9636f46d285051ba9050e19688d2823b0cb401f80010f521d4441681090bd217c40a48577023a152c1df83bb076a36f421582c508960b246e78143037a35640c0942d03b608b46e58619056d060630e818082870cb416382e50bee36941268da10916050c0c0424d8e824cd4466824d040d06f616483bf039a0eec1da81cb0056125ca1681db044201c400f81bc84af155c286424f803e03aa123c0810c6a1262120c1cd038e1d449e2882d052210b423280bc846f13e43f742339dbe056c72c4231880e3022117c01b003a363c2458da084371d3c3e88255053237520f1c2992789075600f80fa837b073c1df83bb05c506e601f85e9038e07242f88579037a15d20d7c01f142506b6268936e834f1834552415b838e07240ad41938372132a0afc46d1811016e03f805a82b715bc0428170811f0d1c469405f8502017a039c3bf039a072c1238243005a0084039405b877e07340e381cb035e016c013839b011e056c0af83eb0bf9056e047805b004e07340e381af0ca20efc2fd85f103260f2c0d3821b02b6090c1008c4708c5069e0c989f1038e023c02d839b039a06bc2fb83bf0396069c010801f048601e41f4839c8327057c1e381a12832069c1a38192834f023c02d8027039a071c0d783bf039601c412181e30b9d057e047805b004e07340e381af0bee0efc2fd81cb0436090c0108492811f0eec047815f0c2a1cb415b81a6811f0f1c0d6405b811e0f1c02d81ad8c2e506415b860f0776069e14785ce83231d442a587f680b73564047803300b5058e3a7863880b7016c6e5840b1b61016e1e385f70bf6108402d800e824b02346ca408f811a3654047812482bf0f24005815a824b069c32881911ab207340e381af077e0eec2f8808f048e057c1a385cf02c606b409282810e461bfa0d6c1c70396093a0b1c1cd039625244f9804516e1057e328808d0bee17a41dd85f10a420f2c0b386c5068e173ca0c81630dfd023e30a8651077617c41a3803f02be023c37f41918bee17ec20e4167868e0b1a0afc3c90796059c08e415b8bd207340e385fb091202e208ec5e90be20f241e58576811b071c0a383bf07760ed45e28301011a0b1c1a386b4821711c44d2408d835a0474046803f065a072c180810b01e600bc6c58db91b4a36f46d5846d05264f0c0c887ca824b04940ad8e9a823b042c004808d007e0ed41dd81c7039205c41a6864f006e17ec08e84430bd21242023cb2b1246011c4cc4125844e08ac740411d839a071c1da8081093a06b4155408d839a071c1da81ad03aa023404082ab093902360e381470119041e9dc80d2811b071c0e5808d09f20c04092408d811a000c085408d835a36940e581c7011a0b94092851f1b7206b40ea81cb038e02341728059024a147c09080d9076a0aa46c5811d07ca100c083411d85ca0b1c196881326a24f0c6d5408d835a07540e381cb0602036408580f300b2362c2fb85fb083a0ed4154808d020f0f2408381a702be10dc08e860a811b07340e3893917e6023456f411d8bee0efc1dd85f10c1e13b423782e2820f041c08e41d58bd217c40ea8577084e15d2105c825105a4cd40f7c75303d32d3c9ec93c283bf006c3a841d5838e051a0cac1952785074600e81da838700541139356837b02140b741b989f221da0c9c0050bd2071c0e485f1007e05bc2bb410b838e072c0c941098642376a083c3bf07760ed46ac8db9080e2d1a082c1c7039604144eb8983021627ca082c10518e2041c56f41058212041457d41a7834e04fc75e41a9846e186410c41a7827e3b242048d6c83370d242b8803e832f2cd40cad337169d064e18081208323071c0e59355266a0f9c10384f912890126025804911b9063e9b087ca831b0f1c324861b188d06063248c4682ff152c2a3417b98ee09420b4d3511482094a0b3c5e9038e07242f8817102de0d2c2ba415388e60f9a05bc16702a6058432983c9016e182a0b3c5fb0be2054c39283bb0cea0a3a05bc167016e17ec2f881530e4a0efc30a861b0486086a0b3c5fb0be2054c39283bb02c20a3c33a83bb07920a3c30e8aa4816f054c0b08653079217ec2f8872504e211141dd828f0cea02dc0b38169154a04cc30c813f13b608b46e54169877e0eec1da942c82cf005c1dd828f0792059c5528615114a3a020b3c27102d2)) (q (ReplayFast.packedGroup 6 0xbf403e81b11422062c163834101ed062e0c5833902dd0c4e18984ca89af007c0f044c9802e12f6203833d8ea221dc406833c897300cc30d88568877193c2b6843a896b11c45c085468903186c04386530a2a1b1c191855f11150c8e240847b02ae1504107406f864601ba0a2c29902891276203846b1811126e3338b6d244512661a2835e892f20349d38807266a124e102848d96720742245c40516c512261ca820905550af699b9398809f005c2a287a926d6013c09582bc88ff004c50044798f962194378869088ef02e42c380ba843f00ac10f446f8d56491a160c49b0b160b02142c22704523e8a13fc28504fe4ab222ec03505fa113222dc64f0875114e202836e886f10dc5f2444f845206ea226c23b0585110e2b385e50bc20be4267864b0b82278a04fc60d0d86027c29842df85be2bda0aac46b02a910f604081cc886f0b840fcc1f9058510d617f883c885f141c0bb42a18c360a8220fc5530f1910763548fa888370e2c035c2ff00d51056202833d06fd103623e843e86e70b0c366837310910fde09b8058838314e426541bf838206fc3f243f58c761b320c7c293031e4f0a0cac2c505860cb4172819487e70b8406c43f1833e4fa21dfc01d077e0aa21f5cf970d4e3e521f4c46d02a90f863538f5687a73f043538fbe877f0ef4170838a828b11cc0a243bb87760ef600d80171e7d0eee80080131e8d0ede1db8faf002645321dbc01b002e3dd21dac3b525ce1aac96d43b58d4e1aa496e43ada5961a9c96443ab8d524c221d2d1210d5244621cfc9fb224d0e6e35491f0872f11cc43342ef8d524a62060c2ef018103b62df83970af203b404080b50b3210fa1cbc5bf182504a60ce84f9025102be04080ae8727000c1c3c61b0707145426784cb0307060c42185bd0b2e1d540ab43798c361b421b2c515073908061b2820086ef0f1c51e41f9871e07e40fb831b035d0dce2a089c686df006c270436b868e0d7e1628203058d083e26684cb0abe142c0ab42038632083c385805681230244101435d86ba10145d2435d963a47e20ddc80b03b505d604381cc80e301dc03884b7083505c60b881bb02e90d6e205822d03a2200c316434b8bfe1464366433d89f21fc41eb41ad8996152c0d6433b88962a5a19ac19d02e10c8611481d0846715bc11984ce8213146408483ee8607145c181413f827e133a18fc5150a32467a189c4f101f508ce300856f010a08ca184c5bd0aca11f40ab409181220132181c4cf006e04fa17cc4cf046708cc266416b82d6144c0a342f5858a1ef402b42e9810620f410d833085af0d0c38342d58b7a123a160c52b079a0de20ddc39303750afe81f906504ea422a11dc21f04760b1c1b2839101ed0af600181db07ae0b2452442af88d60a549da42a9802e3d02133c3b10562099a150c51b03050a7e2098156852f089c00a89aa85131aa491a4287803a2fba142c81b250a135c8a2427f8d364a2a13ed08104f71aa483c42798ae220f40b9888280cf187c03388430b7a055a091c02f0362048a0b5c1470a3204140b584ce84d7185c01b84e50eae145c0cd83870b7a0974421856302ad09962df85c3099d044e10393d3022509762658529099d096e1e582b684b30a4c193424d8c9e0b9a123d3b10405090616382c3081a0d9407b403f807e29e202ec03f00b908ce01f8382845f00fc1ae421b807e107a100c03f0829075601f847e839b00fc1af40bf807e02fa0e5c03f0509072601f8766838f00fc3df41bd807e14920dcc03f04f506be01f84fa834300fc3764057807e015a0cdc03f052d05e601f825882af00fc0ab40f7807e03da0adcb8705890556202878307c5052e0a78017166d04fe01f85ff030616f442184cb07e60d6a092c54103121b8417a8126821317fc01a8305043a1b3431983290a821b82082c301058d03f63a8881907c103763a281f3136102de2368428811b185c15b407388d62cba01fc0b70c3600fc1178db0807f037401f814b00e6042404283c9077e122c12481af048500fe2fd85f701ba106c04685e9021201cc0ad8521007e071c0e480850e8e06e46d88445024a07340e58079027e0414160815501fa134459b83d282ab052c06ec615016f042405b83c9007e0edc2f88109038e0724039808502e2056c2fb81cb02aa13b407d80110006007c06e41559b620554084803f038e0724039808502e210bc222827d16d5052e084807302b605246d8803f088a2dac5bc814b09aa3c242028232829738bc2028e2481bb00fc084842f1b6211142fb85fb08422dac1fe813e816f042401f85fb0be2192c231407382120f2401f80b70336192c0398617076d01ce6e5803f016e36c422288b3037a100c0398d59039a072c43440739b6200fc22288b31ab200440de8403024a366c05b81cd039601e4010801f044201cc229817908ca13e406e876b111a251a06ec03f021210bc05b81a11b6211146f28def02961ebc3178ab109a2133406e41bd807e36c4222822f16d5066e49a803e816f00fc2fd85f108c602dc6dc40618042018205bc1091b3602dc0b0c60d0c960f2413040b79b6208bc084864b007e36c42228751101a26ec5b58db10e8a1e5c01f84450392072c09f8b7909a202dc78484d503aa38ba05bc109007e36c405b8125099a152c21a842f0ada0e6c7908e03129e0cb4197826d1d61) (q (ReplayFast.packedGroup 6 0x59c836805b21610f5e2da860d05ca41ec00e83d707d31a9c85743d782ce41ac1c6c05b215504fe09f823486e30b941b8905320be4144202801d058618842ff86a920ae064c26881a3086225fa1b8c2e504520dc400e838d07ae0dbc3d585d287af423c16383470d4e42421c6c2e5058608a416481d10f564cd41b79065071242321b7c85126aa17fc202836f06fd0dc617290810d4e420c1638167065a418c83f8389266e4cc21b7c4f907e90d8627c87f10fa50a763a88877101a0dec1eb881f2085063e20593c70c5e053c1bd84d1208610542658515207d0626110935681934f640ff404d801217c201bc091214242cc0649097006e07341944037806e3d4431086130042032484b80eb1fe642cc026908b080a06241f2880f26d6114c80588192766021c8368609169d0326859804d211610140c483e5101e4dac229900b102a4f4404890a10c42184c01b8f510042180c0c78ff3004e003c0648519203a0b8405586370585063e859804d2116062435390b5080a0f94407936b08a6402c04890a1053a01340c7908a853b13ac2c041b5833e10e20c4c0912142013484584050c4200dc7a884f90996133c2a585970192002401380291fe6407428184fd031213a40da83e9212d06d680e8ff32166180411981cd0ace40c40da90b5071a055c0cf829d0d320a6c858429d88ca11cc21f84af096212cc5818aff12221c3414e418989a2180435d83a91096118c232846d087e425a064d0b30192184c01084cb0bfe13a40c486c686531a9c85a418983121b84194807086970c041a540c9a0161aec59b836e81231aa4859404d806e3d4401690b30be21aa48504037a166005c20580370f764f1c317814f06f6134485084cb082a145484540378816005c11586210c2642cc3dc8b2105ca500480584df06de167c403901d006e4d543b1885121161744026862b0d12024406440f381e6062445c430d8b1a41b2181c229003a0b46249849704a3206420a421d814a0dc457b41ed8d5642ba0d0c47314c621620c7c54b0ed104fe35485b4825f089c52640ff8b4e40bc16282c9058e0b942f0907b003a16d430085ff0e824d0c13886a913b209b4134909f1fe200241488303061a406a055c009000a180c17080ff058a0b4407c40538206014c84485b50bc200743548235046640bc055800909ca416433690aa815708cc8178601039a0be4857854b065e1432029d01b00a602ac32a85fd0e9e04ba055c5fd010e18042ff82e71fe2406c2e5813f0156427a09fc5fd0c0217fc1738ff10b96169c1b5902f13fe42ba055c601046640bc286854b08822044055412f8f761ebc04386010b6a17843548235025e00b401c8f4f06c24162097c5ff09020682029c18f20b200e430085ff05ce3fc402990ad0d52427c119813f205e13e44a382e5025d014e0c79059007241ac30085ff05ce3fc4008801b003a0efc0299009208a08748178c5d05ca0a4418687cb04aa0cb45f2418fa0d618042ff82e71fe207b4128801100360074804904505c20b1416181f1065a0b94110818e84a341ac30085ff05ce3fc4149874f278a1eec19690ab26ca4e520f6c5fb04e241ac30085ff05ce3fc4149865504a20a2c3e587d103da41ec320895500363d3c804802d00a640bc186860985ca50022fec01113da00b47a7801720f517ee2da86a70d5242bc11a85f78ada4fea2f8c515027d17a62f0907b003a17a22f6c6a70b6917a62da86a9046a177423590aa8bc3180c30085ff047242a462390448473183c3069046846b427c30690a0843b087411a8239208917763a8882d085a2ddc4e945d98e9e4f143d7832d10c2076a2eac01d0e9d174e59981da8b9f00742ddc0010e821ea499a85bb03b5172e196835e8b8b00043a087a9266a0d822e1c2930e9e1eec08ec20705ca04741634493a7664e9c24945bb967208122dac727216516be01a82fd0b1d169e300808309ea0bd22d2c01d0b471d143a881f30b2320345f6458f8bfe11322c6c2931355162e23882992769161e19f8a4b01ed024e4a1875110320f9c0498a168b0318045c442418bfe14ea097c039025e09022bbc2c70e0a0b141b8831901ed0b6e16f80f705b60bc416145759022110422b8156890b12140ab4569845629322b2c6a924bd157689486a7225515262a492cc8ab3164496245498d524b4a183c3070a6115161c49337129514865b4877d14050c4e0cf8ac880931aa497140478d524a2a022c047009224ac02289bc8283050429090e482030c4c08045438abe055a29ec61b0a7700e429cc38b07a30bfc11d41bb802a089c0dd41278012049a033c5970eaa019a0fcc1f905890f0620283d1103e0f9201bc0370bfe0c0419582c30a3e1b341e082d90dc114c6116801503b5019e01c8066882f1cd491c42a9803a0aa21efc33710090df62cd83de861f18642c642cd805a105a159c01d04ea1ebc3e8932903ba094c128830f05660b341be87b48a571aac8864529a3e61a9c8f845259fca09d47f945238032006c81e4521a2120a54877451ba1ce0a5487845179ff609d4805450785260a5a03ac4ad00e9015e1c8805689f7186c28a83f889db20b43a988230f5209d444f44e78602146427044e587160bfc30e823a89c30b0c26586cb0da218540d144dd82ce086e10d836285eb020c1a282f504d90de618083788673) (ReplayFast.packedGroup 6 0x4fea271c6932865019e30f84cb00ce133a269c61d27f6145403384ca83df4ecc0f74497810a15bc117448d8d521aac96044578d5227f220ac6a91ea90fbe354921e87b31aac35490ba87a3006c80343c1803a410a1b9c27520d10dc62b3854282af115c22a815686df16a496e434b8f624532194c6a91f650c6e81e80151e8d0c2e87a82cf8d5243f214ec01d002e3e4213dc22b0c5509be2928fe884cb09d45a2809082d30f644138809059205a2121c00907a102fe18d875d072a122412182b100fe02fa11cc33f01ed044e0cf8293022508d6300834302b5075e132877e83470cdc1b68268831f251c5bb850c827f1f6c07b41258d4e429207fc02b05fe163a048c27503ad01c619b80f6806f09d45a281dc801f014c39885e1001e00dc038905a801f014c04886030bfe180462389e70c0617fc3008c4700a6003c038903880cf00e4033407180a608e420d400f80a6180c2ff8601188e08e4007901502d60fbc28c834b005e0492007c0530c0617fc3008c4701221cc42f080ff207e003c26584f906fe203c9b584531ff6292c353904d0f4e0b7c07b400f8bfe014c11c800f0586068c364400f8c0617fc3008c4700a603fc81f84d1027e1cc42f0840505ca003c00480271fca01c47fd818f16b20a44149903b0b56161c137418f8c0617fc3008c47004e1c6c7f2407180a61cc42f08405031e0242007c0530c0617fc3008c4701fe40fc39885e1080a0244038800f00220a72038c0530e62178430185ff0c02311c07f903f080a02440388ffb031f148c14e40718c0617fc3008c4700a608d47f28005031e088417280ff207e134409f823909d201c4095871b00a61cc42f0840507c62d6440a829327a240ec41785a7204508d6002818f0442180c2ff8601188e014c07f903f09a204fc39885e1080a040c048823900fe40ec14e85231ff613a4038806f057641220c7c2e50c0617fc3008c4700a603fc81f84d1027e1cc42f0840501220fb410284f90f76133c9e3879b0c5e152c1f1841508a60f040088ffb088a063c00782351fca093c820846b209108d6232846d208227d421d8087129e4134197903a831f11940048027087e3f942369040827f024402987310bc23d04154822b029e063c40387bb174e0dba07fc0530bc2024439882390bfe17c428a802d09963d0415484d10456179c0c78ffb0f76292c27482050dc20c2a048c0530c0618042ff90b3188e412a029c04f00a60244840824120be03fc09f90a50be2145401684cb1eaa13440a7413f8482417c114801d0d5642ec63982e5058e0cb41a390b7124241c2048c13f04f604fc02780530c42024412090510bfe4fec2f883930a2a00b42658f47059e08d40dd42cf85920b3c16182c520020bcc1658165186904fe02780530d52007409f83290e9a03ca194c13f045200743d59335109a0b94161830d85924d5a11ac2e506e504fe00e824120ae17c428a802d09963d0c268858881ff201c4069335274e03ce114848d1099024618080f280a703fc0278091046a014c7a88109805a17c2029c0ff00a604240488235003a16d402782270be200240198ff30d4e42d426e830c821303fc027824120b503fe2da80ff0d5208d207fc60d009e03fc7f880330be103fe08486ad0c1a013c029801d0b6a0fa43a787bb0fa203fc0f4906a81ff0d1c07f41098482013e061804f027d014e83e860d20f5013e06180530212013c83c85af2032140417f858f058600ac1648f47032714c44688b30809f04240618053003a10140c990a50b5e0bfc810858f1276156c01586b1101e3d54116804e8327030c02986a905fe163c161802b05923d3427186af06b504260618053210e0bfc84790750b1e0b0c269802b0592138c7a440c380a6030c1c5810920f9030e02980c3018b00ac27240c3818a014c1c584e5015a002402982ff058e0cb416480c305fe17fc27a86c902ab0c9407b4111898e1fba061c0c30213183403540c3a1163d4483684070fa6030c404822126a22e4c05340c580a604240e784d1099a0314859861309be0bfc27280ad0746402c16380030202059443840c580a6183420d405380a60314829905f20a2007420286a920ae1a9c830811109f225fc26881928223414426785b70a9641740aa9054818b014c1b880c5109a1eec2ea9074818b014c1b8884d0f764f1c3178329018a007420a40c58652014c1b8884d0f661ea43dd8785278e08a40e79081018a4004088884d0f661ea411480c5200213e42ff84cb09d2188452586e10d8d124e3539082824f002424941118c42180c59883e707ca3d1c2018a4b02224064063813706021464093411182223fac236907704661b548134111804e0444095849384862cf2194c05306e209f442687b30ffe1ea43dd862f045210144e481d10fa618b435e84bf2149014e194860d2112014c2f49094828f101c7a740538652183483d85b50d4e1aa48578235039a08cc04080871fe2144c8358053028e406a194c5b52116024411a8493099e125c84b856d0651125e83e8091046a133c2a584cb09a200742ee8751092e0f7440687d2892f4ddc8584493a11641f427c8091046a00742da89cb0926133435390b50ada425c99990b08927131c1eb832887eb021c17c43d78c02087437e437185ca0dc435683d707e910c6249881887eb16d483e801d0652))))) (q (q (q (ReplayFast.packedGroup 6 0x102623583ffa6662ddc21640f3a0560bfc27280f309c20b1c276803109f20cb41ff91dd03424332182c51906090fb620483ed238910261e582b7238e0bfc20483a30ea60efc27a4577889611c442a886310d6197c372868c8ac31584275451f8072195a281c0151f0513b690a816923bd0006000902489b710140f9c3e31096204c26881f316a2133226cc4c3176112fe354903489731aac90044958d4e40da212d2130d4e4842200c46d0417082c21643ef82ce0d8c0ddc2e503750e6e5bb885a813f01fc9ac4001813e000410942d1803a13543a88b790986206421242138d560fba087c32d26c5027e04f80010a51027e0008183013e00042c7801d2056168c90c86a7242d03ce8fd816923ad027e00080f3021e060c00083cb154a027c2c7801d0caa0b42087c5af030503ce000858f01e6043c10942d188420e6c11482d0873717b49094213a056084c200842b0435084e90991db241e11e48fc410f8306027e28a809e81e700042c7810f0c1a40ac1cd902b01e61084109821ba43a1a9c90d4213852a086c23587cb104a10b412a854b065a133c10982c68843480435391fe8737482c8ec920708f247da087c0f3021e060e90586a72411043e28a84e10996097417284d1097213ec20187d3100e202499a9351040e07a414a90ce81e7478c35391e0813f133c265825d1866060c27d8c110bca00b42104001813e00041cd400d897e21da000c00d013e176c354801d24221d0400093350f5203ca006c09f0bb640ac006851f10710036306800d021d086e14a846b0ba5043e324860d06ee40ac3f486a923fe0acc90d409f8436027c8f4810f238511461329206821f007408791d90862480a087d2030856481a04fc21b2056408c04f810f0187030c309435784520a542358389048e1eec27c938506ad030e32a80c2886315ec0b3442b852a08a400e85d8880308a48eb91df080a11ac21883e2821f0f2c4f8860b0c92043c8f691e523d647bc2e591d4821f0074200844b021e08a4215827513b61144202869523f910ae8eb91df08d6313a087d1db241e043c8fc4401a41a48548fd826588d6295204fd02b0436408c28a8265013e408c3098264813f138404f86c684cb0f2c4f8860b0c9209948f691d523d615148f742bd857a0e22132c5e92061086e371902b04ca47a48e18e5f1cc2482410d91f70802481414391d902b719441a3815a88031834200800d23b1100690382b38c1a192414a846b0ba61f2c4128255085a0cb42a582d70aed086e7308e5f0dc640ac1e382b7240a0a1c8ec902b02ce0b9410d850300fe1eec8659395240d0a1e22582b30c5e4e141438467080210ac26c84db092a16b45d54265a056408c13284ed018640ac2d2902689db096c4f885d509da17822eac25b13e21752132d02b204614541aa82650be2002401985fb09ba17a48ea8f83218e09d414985e7111117ee12d903084cb14541aa825b204627c481885e923aa47bc13a829516920b9413245e9803a06b2006c00d02cd179e41b8a468bab47b48fd921523ba00742ea45e1a3aa47bc8f2829508d622242e987ca89db05a427645d588d60a543a085d390ca267a2e5c69508d60a5406f45af8796069a23cc29508d611e437986f70d221ddc216447988d60a54157847904a916a63a68a4c8b3b112c05b426984e209a22bdc2e5068e0b14164844e82d309d4225801d02d1147e225801d0ea21302281c00910a90036006821a884b10941f344eda3ba475c8ef83ff88962ffc281882309f24dac28f84ca82d313b45f5816883ab00cc0ea83fe821f09d4087451f89a20a1a132cf83237a473c8f691d5044e0a5416182c904c906ee16481ba86f3147c1bc443788e60a6c12343058c3a0c1436841eb804610da0d4c4070fa5015e0d4805703d5040626681010df616742bd45a780fe13720a7c14f16821ee20eac1d507f9167e1d78c3284f7102c13d433b880a0cea0d6c44b03590b3630d8515059a1e2a1f6c3ed018a3e02284c01b14a10fb63d283ed2372142427c8591899e0444265450987da46e428491bf1662204c9a884090b1f473428dc6a72395102617f82c7065a139401890c502ce472442c91ba87db14248df84090456146c27c8b3107da206417293b323961a9c8e68167237615a48e4451b8a1246fc8e586a7239a16dc8e091c908d6163c28d91bb0536137403f90c48b1f11ac14a851a8a13134c30d851527f646e426581830a96002401990c523961a9c8e685b709ba47048dd820b0a8e4722277c4c709dd0a26144923883ab14240ea4581a762081228dc409267e1ee211dc2ff086a00d47c18f7b1f62139401c8031058e3eac7b0832d068e19947cd403585fe187401a823b03550a0614089d8890b48d48b587572465117e7cc8fcf04523e421fdc68107f619fa107c20f0ace13321fdc60d08bd0f0e1b6828e86eb11f424240cb8cfa19e41ba80ca8383020404383c30a3506de29f81c0817702ec05e802f147e06da1b9c03307f509ee34a827a8647186c19186c6837342841b99042835f0d7c3ed8337067e06bc0dc455b84ea4f7a13dc7b910be09ea06ac0d508ed11ee0ab864b0aea11ec21f40d3865e034c3e7894e88f711ec1b845438c2e096a206c0810819149639f8599015d1306416880d085613045f7450397fe4dc499944f5905a16420d6c515035a) (ReplayFast.packedGroup 6 0x44c007843d20f241a400e874f087a043e851804f8fa21eec14a810f2661003e007824d07b6007415f81270c9e007435483c9119a42b413a804f04c1044e1b582531fd6044c09f825305260a5c7a3413f82263d1426c906e82270f5c12984ad0b86004400c864f20f240042b681cd0b6e0d3c16f84eb05ae002427c813f05b6406408982e5078a0b0c07881c8895b094c83144a9802a089c3a787bb0857081417282c30592070a1ebc25304990e267d08fd312963f42129c36b001e094c1c483d708560074182442b803a1d3c3dd8fef0526265c84f43d78712094c00e800f060a0f5a208c4f909a202c21ebd0f5254e23048514389801e094c1c483c90c2a0adc3278261082215b41eb4411837200744664389803a0c1483441e98fa21eec0f443058ada133426884cf09f2274c5bc8465088a10ea173c99d169e4aca129c5cf04521c4400e874f0fa20b9c182838904de4d0c16482c5065a094a1c4c6150db200743a787d10f761aa4254907084a7094c87d4305801e00742fa86150ea22064239899d07ce0b9427c82c70ef21b341a1830485cf0f2406d400f86d6003a0cbc61b05cd003e007819706570074126c6a92101065e215800f032e1044126874f0fa21eec19586a9095a44cc1c4912e895b1b64254c2931112265c2da442b801e065c208874f065609343548ff50792193c31087d1052622242da860a8657106c19543a79f364a2426c90ee8657003c0cb8411049a0cac3548fa921fa136495f432b801e065c208832b049a1d3c3dd8997045207ec1d3432b939e06642328419049a0cac35490fd257e19ac8c844118c36065a1d3c5cf02810afe354907084cb007483d41c1a5324bf40618fbe832f003c0a6c6a9211d049e11485ba8187065c0e1404584521632007c00f0c36011484340a5804e1042022c00f0c36003c846861b0c2a07ec2b6864f05f207041fa843d055a133c2668537078a1b140b582c30ef21bf403785a100ba029427b8157149610ec25484ad024e09140228fbb1f3a10ac7d5400f8c9e0f2430580c3001e0994843824d084218340a6419785920aea0a6c24b0372053416481951fdd05369cc87c90f521adc83c40c3801e09940fd856d04b610f40e6834f02ea17dc0e09065057e3fb414581fb055a2eb40cb82e50292144c15d877915660e9c0a68a4e801f030c843864f0792182c007842089b30054113848688430dac834400f849a3fbc84f82290ab6003a061c5f70185106e00e90628187030c36c4265a11a17dc8514247848e002c10942478016086c0c1400b8436002c20d92068017086c005902d0d52091c30e91d2848f40ac005840104ca086c816842109b2091a276c46b0987274c261935e89b318141a381050e0e152c9bb85012025091e354846b242208a48f082950712091c26c87ba8843086c3d2426580160994354861b23fd099610d800b0c3647da10dc4ed0a521094288800b09da40ac21082650435108630d84208a2313b42c7442588021094276c00b0862187481244318a2213b48119027003a10c2288c401205d140e30e861b23a113b68118401001640ac276861d0a0647ac8ea91cf06ae40ca281c4ed2046140c81582652065140e811801d205613b420083e5241d13b681184010016187430d91d123ae47e48fe842b23c913062a5832d0b15100630a800a87db07bc200881907d911462658451099912e611080a688a313e42a5937688371aa490d40f38ca204ca005d02b001603cc00083a323ca46f422e916323de1404235853913a600ac281400b8002002c1aec2ff05860b1c3bc81558d920cfc0aa400b8016114400e800103130bfc16182c70ef20b241a683910312029a005c00b011e0002005c451083603cc000902b0016007417f82c3058e0b24196875126ae08840538291278a477422584c080170074815864907b6117429c800b005600c4306835d0b66057c85e445181e611444a0400b8a72002c39c44518002023c20d80f3000246ec17f845d0a720b1c8b091c900620cb428081a12189106e00080f3083614ec25c441b883600740008451011e14e401c91d703ce47ea228c00108360bfc29c82c3001600ac01c82c9056e3e1418391f8883746fc1d1c53b000104062a887f881e7000481580f323d2470c08092030746106c8fb8405003a0d640af90ca883703cc8f483a30002470c0809203205600e41e382ff06b209040b3920721962a9490592050d2a15da1d1c00123860404901902b23b20e8c22891f68747470c28f920503061924099c241026504060c1902b05fe04040b391d882030bfc1d18f87240e0074080849d23ed04061e3851f056e4812079c0f30a52040400082ff0716138403186c88203040400083b385fe02b416386c9067e0c1636f80f6820303cc00084d302020ecc18243ed96ee4cca1f2c46b0bb90ece81582ff0716139405684e1058e0e8c164803109f20d341c880a7044207443d5935510b62ebc1f24101820246fa182d1d7003a0bfc27282c700620cb486481e323f904060008305079640ac17f838b09ca02b427082c70746000c01884f90a220d347c083bf218a1b241d98391080e11b405382e30c66182c40e84d1020103ce00080f305fe13940b384e1058e47bc269803123aa13e419691e50342431a079c001083640ac00083ed011e134c1e582b701e5)) (q (ReplayFast.packedGroup 6 0x872049c00f074a0424310800f007a002c37182e9107a0b94049929d05262d3c3dd87b703fa4d445a5863d260611cc42c8b5b11020264348838104e6269c34183328127003c01e800b107a0b941a482e90126255c0a840938a02024a0a8c105230d042600783a5001e00f4005815105d24bac04693b902110546007803d001620f4097c2e51339042e23589a4811311ac0f9403d811200f4064c01d1fd500f6007810b011200f4064812f07ca049c89640c9819204be097815107ca44220a8c12f07ca168c0639130825f081c3a787bb21e6047488f403d811205d40bd810b001e02240ba81510c2e150c00a803d009a117c5a9818f0b461eec097417b802a049c1f790f700b644b20a8c01502f6443c00a83cb2202168c0a841758112072479e8089021605d41668fec82eb00740ba910083930224085800f03923d8c0ed81271ed1076e7b285431ec2168c7b541c982160bac16682eb011205ea0c7c5430c2e441c02681e721dd05ee093911282a3036c88a40c9824e446a044c0c90112007418d410982f64c1a064c0890216003c0648741266a0424113842a8213141408482071f3d04261528fc88193042c044800f0212089c0648741266a0524289812707de13d417381c305920b0c16282e5065a07fc0c7829323150426007810b011203240ed81c88193084411381510e824cd41f784eb0a8609ac084829301924f12084c3ef0e8a4d440e182c905860b14172832d031e04242d1918c8423054410885430c2e01343a781e9074e168c7d2421189d6059c172899d1f7905463a293510422089c3a0933502a209ac0e182c905860b141b182e5065a07fc0c78293230d08467db85430c2e3f1c31e8f9f009b137402689f083b7076c0938fd683b711c44ce848700f60b940b3828483931d3c3d781c9044e076c1648741266a049c161836305ca2a8494f41c9824e3f120bfc703086e1eec27c938502fe133a0bdc63d2541057628a93fb06ca132c2f982d5182104260e4918281130224084800f02ce05ec0ae801d20ee11b41728321203241fc0cf829b042105ee04483630ca207ec21983b10562068a0aec20701130424085800f02ba14e400e829702f611b40a4851307b607ec0449183033e098c1568141158d0a5e29c801d0216003c0a480892506465414b92d08a73042c282810b001e0524044853882bb0424085800f02ba00648028fff02f705ec0f4854b278e1d84267415d8212042c0ae8505001e14e63a781e9230e19b4950450588da17720aec4e7021504260858505003a057483a8651021105760ae810b0a6f05d4166415d8a0a0074085800f09ce052428981fb2502464c149819f2586098c15692c708e22b1a084c3cb02120572282c505040f0d8c0b383470ca21d0499a82068a0b0bac08582cd0a090b9e3a0933527560b941734529a72a4fb42a3450585d613d63a7812703d24a4a175c10b001e0bac0ba80c720ea168c84544eb8ea21d149a884f50e9e185412d84ea89eb13d431e928089d707a494a40c78c2a096a044c3cb0112031a252c6210796168c94a891b08531924130432180520b6a175c17521090b6e09b877505b505d628a835482a31d3c0ba410b821605447f7415f88d6057c0274269a70a013a0a8c5f5021705440858253803a41e20bdc46d052605ea0e9c4a109fe164a0bdc17b085a074c41293351371089637f859b0e45042e085815084471aa498b41a58d524bf2085c01d034a042c83f41a5801e007483b415fa70a2692085c553002a042c14d84710a0a20940cf81a5275a4cd443280990e064e5434784a5044a088c06682eb0edd05461348fef0642003c134909308da1d243a0812702be01ec9e893350806054495384dd068e059c0028009020a0b948d58205033e04341108bf70851054630a876d09f211b403d815102ce0b944ce90a282a3094c3ad918880f70a4c9af807b02a24f12134c32104d2003c27587cc8a3f079c89844eb8d5213b48994269801e0c843a787bb09d619441a38167058a081e17282c9040e0a4413444eb8e9e07a43a8882d129a11b44d244ad8ea60f5222fd11d03ce43ca1bbc60d06ed04be7b59131025e43e2214c1fb044e117a0bad2eb133a07a41728174864309f4190800f09d612b47f790932142112c3a8882d085211c485144ad801e17d43a8882d095a1eb408590b089d7195428f84eb1fdd147e00785190bea1d4441686a9021642da28cc4ad212509a61349342811b0f1c04644eba142014c32483772146230484f44bf801e12b6354909a881f4444354911686430534843430583860c84207417582ce4a3a007c305087a0c142b6800f099e13e47f284ad02ea0e1482444ad895a003c81f44ad8bee0c120bac305001e05d481d4305801e12fc25685112385003e2888305001e409a182c511001e12fc275801d060913ae816856d27f640a2182c30520590e1608c93d903410a96320847304ea0a54320807b0ea216343a088c1133a09cc1c2886d044a4eb444082a5013106ee44181bb107912fe28884eb097d14462b9864f06921c1a03dc29300f5096638a903c825311cc0d0812904b1047614a811c89d7003c16b44ad801e0f5e82182d78d52412a14bc293009e11cc0fe84a084a743d433692aa849b00742ca41c9a33218f4860400f86d6003a09fc4031679044e3a7810e801f) (q (ReplayFast.packedGroup 6 0x4bc9109223034e06b4915412f824e134c21186170a2a057426783870996152c00484d102de0974097815107f105be265842304d615ac827816d868a0cc445a80f5159e05ba097d2710ff24392093c4d3024e49f4353927a824f134c211826b025e4344917916901be049c212412f884609ac30b84d3024e109428a84cb04ba13441fc812f02a3100c59b87d2825f45f493980df21c9049e09384650a2a064426741278a2a047630b84cb099e0fe429f856b0ac60a7a06fc32f04ad030e11582ec80a704bc0b34051a0860036093803700a205d400e800d00a60144007907706ae41fa029c5a720c50036007800d023a425406390aa80a300dc061800f2126003484f85a720d201442a290a280a3428402990a308d60a5415e81bf00a2037a093c15102da049c0bd800d003a0b3418d417b803a41d20bac12702a105b60a880c304a6049a0a8c00d023a09941c6411d806e169c006906a821f18bc1b0837e81cb4a742739186818700dc2d380c30656049a061c00d04ca0e344e74051888a09c4271401f9f961aa47e1400d801a0ba4006810902ea007c006805103763d32028c051083a024e02d80d680a306ec006401f806e003441e805102a2030c072801f06a2024c13e800d02921b8c0878dc5214a0a1c85082b32145043e02d89f681cb043c0a880c304fa0afc02d900d09aa0b440bd40c3801a00dc03e80c302da0472061c1510186003444182c9210e02340dc93428187030c83a808d031d030e00688830592052406184d503861d443a4934316f21d3c406877d04e6112422387af0fa6038c0728533030e1e8418241c3a0ca023452e906c8187003444182c91ffe400c04685172685003601b85a70186007400c800f006e003412990770836070c0e4c0c720fd070e18d90752002185c20c856103a907061f2906e837f09a45ff414d811a4bc2061c0370b4e030c0a683cb01b6063e83181e720f9030e01b85a70185031e235804f278e4e141ff40c38186031c0a685a307ca0f2c02984292161031e3a7814d001e031c0df818f254106fe0279066829b00dc2d3814c834b1d3c02792d8829b0034087c74f021e41a2061c0370186069401b85a7018606fc0a6800d03824a1404681e725ad070601b800d011a185c01981c10ea2070c1ea82c925520aec98741c19fa212b41c440c3837e053401b81c10b4e07247d5928101864b1a0e4c1c9252e05a406392fa8393016c25241c1837e003401b8fb90382194403f85c4838300347dc929101864bc20dfc0370b4e04741aa8515001a41a4006808d0372233208ec74f0f76423408e9064834b00cc30b8382829b00dc2d3800f20ce003c0a683c70c2e0adc0ed418f83ce4c1a0a6c00f03910036195800c81af1aa47ef400d831e00340e0800f006e002c0c7814d001a0774046855301ae1d3c3a2935f06a61eec3cb811d037e069423481f31d9e466c2d985010d520b042c241f38e9e1eec08e802f05b612a47d8400d801e002c0cc800d03e61d3c0f387bb023a42c2006c553001907ce046874f0f761aa408e92fc83331d3c02783aa829b003c005818f029a07cc0cc815f009106660c781f3001e002c0a681990383016c0f392e08333066404681c08333154c10380dd033107067d581c1258d081e3a787bb023a4b1a0f9c14d001e063c0eec74f009e4b420edc74f03ce1eec08e93068393016c97541c1844e16a20a6c00f0016063c25f8553001a003c00584bf0aa600dc0a681c909aa0704019861710a5070612586a9038107260e48617006602343a8805b07aa45720a6c00f001612fc0ed84d5029a0d5427c858483b7400c0468517119900360bd8353079a00320e4cf73018645420c7c0370b4e0afa0bdc75126be20ec40684c507ba1f4a0bbc54b066900f63c48176806f003c01e800b021200dc0bac01d04f90546007851881270afc8344037806e024c007803d0016220c41e82e505920ba422790f7225a0a5450b4093807a003c005883d05ca220c164844f05d2255c4ce92b2806f024c0ba800f007a002c0a88883059204240bd818f0392449c8928295006d0726007803d0016220c16483490a3e11ac14a8af9006e0414861418f85d20c2a0bdc151001e00f4005810902f607240c79126839305440bd800f007a002c4fd818f91060b2414a80371fe505ee0fd800f007a002c17482ad21e243ec87c81bb1ebe06641aa85c121de123c230826f0516112c255825f17a105d60498151001e00f4005810905d205d40bd90f5224e1854159417b801e00f400582e902a20b3c30a82b313f505d6007803d0016024c0a8808d0212103a0a8c00f007a002c41e82e5021205444ab81c9107a0b9444182c905d2063c1a482e911060b2441e82e508da2be40ba810502f6463a0e4c03d001e002c41e82e502a2255c1ed810905d207ec156826303921834324846d25560a6c465826083931834324846d001e002c41e82e506920ba457c8957020a09848c7829b1195054601e800f00160ba40848151001e002c41e82e511060b2417485c302ea05ec4fc9342831f4aac954817b88e20a6c9ca87bb0f661edc9c287a916962e640ee4175933a4ae20a8c60d011a19240fd82ad04c609840a8929125e20a4c23888ca82a30bbc14988cb08e20692049c00f007a002c04981098ae2220c41e834904f21c0418c82e30e32) (ReplayFast.packedGroup 6 0x10c02d40e78526436a050c3c910fa03a401280e7005e06c405082ab0682294a073c3c910fa004423289d309f2048c073813906121b3a17ac03109c90bb62b2925885d7031412242e7a1a211e487141e988d610b44129335055e4f64997412986020414213832d03d20abc094855121c50b6e008805a81d30ce407442d580b645a20fec38521c507a6868922f03a715442c5404180822be2074c2fd03621fac50880e8813311cc14c81d2808311cc14c80410b2613fc04c404388e60a540f781e9103207f41f1804301310b4e2398af885a30a94137411b8c2a0b4c06c81050dbe046a166c00903990b062668411099d0af627c80b085770df41fd42b78282488a159c4e9041d0876159894f04390ace8e5894f22ed0aa62398c08854b1aa4355926285471aac9274297801e0a2a149c6ab21c50a2e3558f96848b091482040538b4e014a13dd24f0d4e4932137d25d0d4e496a122d039001e082682686a7209507ce336892d21a5055e325808106ea055c21f417988e627420b6c4050679053e353922c8297006c7fc4141803a40e208ecbc120b500ce14a827a80030004019838680cf0ea426640018002186c28a81f327f6132c2af8323041230441b2400180ce0002083c01b2009026e00b8f4a808b0cbc42c400187b60004022809b21be435428a84d302f20e1c0f984cb21a2434c0168b9f21ba13440a78f5a813700040bc809b03f6000415680450c3614541c393fb03e6132c004802d0abe159c26882450a1e0c8c27d8c11080611ec137828b0622050458f409b808a000428a84d3070e07cc26590e5005a43ac268814b1eb90116000816d0002011404d8107052e05e408e91c9052648da08ed3fb0abe016c918861b0a2a047214bc1070002026c007804524c205e402d923a820f000430d8515070e07cc01682090501026e0228001013614f408392228137026c1c34045800207cc02242438c960dda0f9c6170a2a4fec265855f064613ec60882a2823b0c8c08e4045808a0074083800082db15bc9fd415d865e078a083c61b0a2a4fec3a8855f101a0c8c0f9404d8ade021417c40458a7a0134000817902ba0504022816d020e0e1c9fd802d0ade3e0c28391ce82db49949438387132e00b43dd8b531f35057600a8019070e00b47b8861b0a2a0822022d28d24e6011496f404d8bee000201bc243254900060b58001006e04240268053a4ae1a9c92a404d806e04240008297006e186c28a838727f6132c004804d04ca0572026c001009a0e1c0168fc90a7a49d428392a0809b00dc084853d009a0004029861b0a2a0e1c9fd84cb001200b42b5815d02da090c28386a71f95090e35392a280a7000429e9054809b000493b861b07260e1c9fd829b005a3f3451d82c905860b140ae82f300a500de000821b006e494c86c916f247e01349138515070e138401682e51f1e005c4ce404d8c3e0a7c0264037800214f41218037052f448c353912084870a9430d801d04360f6c15491a9063e0a5c8bf84e104860b944cd42a9803a1d4440682a90a2a090a154c01d0ea2203400692750a2a0e1c0f9800908ca13744339268854b4b44937838709b200b47d642938526041a151c41306e105e630d851527f6120426585670c6a0fe46088178853f1ccc83b4297a2de00348bf4037a1d200dc86c40018846019c0008537031d0a1e267859f09950a1692180171f250a061268b8e84f3491c00a8fb481bb037482841b98a4606e480042739f36005491842079fd6006c7f140c981923f920ffc1ff1eb600747b041ff802a005c86a40dd802e0efc7a1409b807200b45ca9222812b155c069407b8f761f4449e40018002108c033c067040d014e0b282ca8003000406e800d00a6437c02d90d309ba00241c340538002037404a809b012a0374084851308460004218800d09760f6c238807b00a645ac24293ab0a960b94294410da7da4e5204dc00d09ce45d204ac423000203740848431001a067c3a787450e821eeca01944901361454270838705ca0024016810d09ba3e4c91b8293012a07fa04dc4710135066e353910c81bb03740cd825e84d71a9c870419b81ba066c133d10d0d4e442a06ec423040e099c06e8269a48a1a9c92340dd8a2a108c30d93fb0a96037412e811d8ea220340f940dd81ba0472133c19b0a2a000427082e5133a4b8c35392e484cb15ac0b6425fa1c21a9c871424384ba07ca10ec6a722f1084e94586a7251908461ef80f68003108c00082078a2a132c30d820702b90826265820789d21e2a0f9c4cb11360fe20cdc51527f6132c2a584d126be1d44232880d0ebe13ea000c0010846019a093c54b0ff1019e307861703d60572000c53d0001013601c8067089a13e44e140018c42049c2a1819b0c2e00048be918122d201340b4917a80031884093854303e6108c31081270c2e150c1038109000208240b490e50f8a49c2104d27f124a43b2103c04d03cd07ce91585a32445079e93685a324c9077630c83b283b70cdc2c341838426060a05fc209017d07561518070838712dc49841bf8c9615d20ddc6150b5d06e600e8714835b193414041a78b2e13ba0c8c61d0485063e154831a830f194c1fa400d839e00320bdc0170ec905d600b849c824f049c269905882df0b8c1b6826682a322d417a839513d104be2ab87f8824f049c26986170796)))) (q (q (ReplayFast.packedGroup 6 0x53e23580150bb904fe015924a824700740914139802a3d22099c1ab08ea281a048c27517060242096c07d2465048e00a8fae821b18742c1410b9f8601cc7e940838d523f82016d31325ba3f5423585d0805700b4000802b207d00b6016808304de00b41528083868e059c162808306320b8a016c02d021a48a491a8123227900b681d802d04b2016a016c10b025a40e401684e4825b16e4096828100b504b6085853d207104a6327813282474904088c01b00b5043629e810b81e2188c92440f180564122041c5a70ca20ec40d1808f0561010e0968b0d103e1482015c07d0052042c0af802b08d61144021816709ba0d8c17280090372063c06480f1011e0adc0bf829b044204fc5ac40438056108c0af810b00fa00a4088810d0106086c021807300da209427c933509c20b940a7939504d5010e23590e3245e491c0219178810704442288083116a0cc409c812282231144211904d0252086c03684f90222133a094c0110796020c509818e805700a4094810b00520914015826882bf042c03e802900220f2c387818e827309940b9410b821604e4122415d8a821b1a0acc2ff116904e6014812b8c3a0d72094c08f0489048e041834506621ef40b7410d89ce01f2085c3e500f9010e14d817900861282015c011077e00ac4f68732820b155c3c640e3826a200440887170921034e507880080fb01f492c802901a6494c07191750a02041486f846d0d5649840b382e905ca06d48e440e380520c0407141058052169c49740e382ce24ba069c07d24b200a41b5892e80fb410c16880290b4e059c174836b00fa0b9412380d30a0201dc21c819f21b1034e1b582e9048e059c17285a7011e0c048b790bf22d2043408540c7851e1f82050c653010e0ec415885aa812b16f422c857880fb11ac23990d880ef154c9bb402980524122037c00909c901060f7820b10320e6a014d03b00520f6c03e842308d602841318041012a042410d8513018e038c14c806f055a254c8b4406f805201f40508041012a038c14c846b0846042410d80c701a6144c22883db04c604144928665033e00441df832d0d322b1c01582c7058a100c244806f00ed041622884d108d6041406283be820b136c443917101ce45ca071c0c721a20f9406281fe81a745b491190d502861992021d3ad079e010a04ac0a1008201f4014809501c60b9c1f6814e812b041404a80c501a5025614c845109a211ac211916d248e025410d80c509ca0e2c17f8f8d00120b241638521065a44ec2c5832701ea05da082d0d5018a0efc04c8f5a81cf186412d40e3a45e038c5bb81e881a70efc1f240a180fa11ac01482f5018e488c0a085dc8133101c044407da07a01f414f809921b203a47c7805b018a489a04cc05b05ea489a03ec041207a00a403e8099014216dc0e689f50192405427c819f08e60a643a583e6814302640c7825f0532039c050904d020a13e4267854b01a6146a082c1a1065e04aa050d17922c20284197804509f21f44267879b0a960872073c011079602142b78a13099e13e41c281408133005c008843d01d60faa03ec029013201f4327856d0b6e13e402c8fe480fb0264014804100fa039c082812308e604a4433812b09f2133c265811100b646e2095c385018a46e2094c10502ba4582091d0bf218a07cc06290d081cf02142b78109099e13e4073825e814342fc1c280c522d101f60208099207a00a4095807d0c9e15b42db84f900b2028203ec07d020a048c094847310ce27d2095c07d039a0414091812908e6219c1188f80825312f47ad41239eee458485f8473008a29842e84105a39a438c1cb917880fb02142b784cd099e134427c807d01cf0684196842f058d01f603e8f5a81430a5c43b409985d600a481e82f500b612f47c5407d880e25fa02ccb7b03410106273802985da010401492352482031491483c100b500a601480410b72016403e842308d6171c3558af90d52006c3b982470132413203ec07d0a021aa406280a10022495435580eb01c6003c91640e383fa48ba050c05b245901f68b780c522d2003c0734059a2da140402c923f0d564ddc99992470aa620648de93b3107a0b9499780c5244501668b68501018a488c1c290d505b603aa021c82517fd00a682185b90142108c02080350052091c0858553104620a406c8301020a4e7c3cc82c9065a057c0ac9223033a0fdc02c9139093604ac26a80e28053010405080350052010c0948137005206c403e818b07ee1dd417880f6808700d402184270d56450400d84ec808301049218f93080e0a1492c8751101a0dec92f4041851240f402081750c0d02669f188828087488c9208427020a491c1968551055d010602180a1008202649288f8f024645ba04cc0991f220a748e184070552436c17a9229001e24b492e4099851604e400b8a9b03fe02647c04139852604e42d98099052f101c7ad429385263e02145c2f50516005c20385b305a90a4e20385b322c1010691f92410082488c007846e8083490417a804085170a5c7c540a1806a0912021c5d70086028209cca9b1eee42fc074c407055101067c690d522da11cc02040a18a2209bc28880a1051603a4091c017080e16ca074c51101cf1aac8bc40a18a2211ba021c5110142010c07380e905163e42074c0170461039e23980e680873e3486a80352446) (q (ReplayFast.packedGroup 6 0x11c405b40e98016018c21180010a26086c59788230f5203a41c580c503ba0b247be8531234103a600e82fd142203cc09940df808a00d400e802d0846002c00081590436037c97f814304ad037e000812f2121011601a801d001600b421181090436023c022812301990116000874f0fa20e2c30e82ff05920b1c9ab832d04420864148876b04aa11c494b40358016011401a40b782d64692031c00102d6469a01ac001006901160058001258e00b4211800b008a018c02a821b020602dc042c38b05fe064416384c100dd0156000805525fe4a5c06280df002a3ef202ac00108e201542388867025e4a6a031c38b0c3a0bfc36481dd00c6138202ac01500aa050c1f84055800203147e040458016000401680350846042410d8001033e011417f82c7065a4b1c2388898808b00040479280805b002c000802d008a01540bc80e9092e15bc042845d00dd03a609580cd003a00040b5838b0c3a0bfc06286c9234e45941648f7d0da60cbc1ad8661234205848d140cd800205ac8c24055808a002c000805525de1a9c080405582060114016801d00160154041c56f010a01be266838b078a1cac0b84055831207ec0c3835f010e152c2b7832d0a1a140c1c582ff01061b22022c02d00160004022808f02464a3a022c06f039900b60058001005a00d60b59192805b002c000802d2586040c005800100aa02dc0668035018a04e201ac0350089033624b856f010a13341c580ad05fe1b241e2832502e203d417140b780024a6c03bc6a72531015600083cb030e0d7c043854b065a01542868011002a284c7a44055830e15bc022c00123c900d6000908d0e9e1f440229090805b00041c582ff018a023c0c882c7039a0cb4975928f1f6e21645a987d0801701540169127005a01540058077223203a406281751ecd00b602a802d006a047a04bc01d020900d60168055001600d40478123231100b603b8055001600740748097016e00b412382ff058e0cb41c582c9116a04a4494402d88da1d443a1861d05fe4d7c40c82910aae087c01640b7a60a4c0c17f847303624a7445a82470ea21dac5288c09105a0a449808407061e042a04bc0e900aa01dc005801d02aa063c236801d0ea2067c3a1874526be2064416886d280615342a7859d016e025c22382b5038a29444e985d109fa033415c87590ffa1cbc3468f0e82ab4c0c17f843508e6091c4338167253903a602a853d210d01560aa80e900aa002c00e817709da1aac89a41778016048c005801d01d2015403b808f0355055602a807702aa01540058077011e048c87941558d56448a074c1a300aa187417f84e505860b1c3bc803902aa43c202ac00b003a01540c580e882df00d4047918e81d3002c091800b003a01dc02a80e9018a1aac9858177055103a6062808f1f3e03a4950405583460152080c53d25d9015606280770016007402a853d251e4a5c17f8101135a0b1c94d8349048d015603b800b003a015429e8179006a0bfc0b7819c82f300d48cf4055801601dc00e853d02f2023c17f82c7116a0cb420080550a1905e629e808f02f21aac17f82c325f20b2418341a38246002a08fc035124d01de03b800b003a047c21081e91251020e192808280ef002c03b8123803a047e17f81a280ef01dc0f4848c81ff08dc31f407780ee002c17f82c7065a03fc17f82c30592007409440ff86d60b3c2728009018a00d41b5864f003a03fc7bc8751023d03fe1b585010d5218fc95f40778016007430e82ff05860b1c164832d00ee048c07f86c882470bfc163832d05860b242728039003a023c09490f080ef0bfc30e80770d920bfc163832d05860b2400e80ff82520bfc16384e500120b0c192808300721aac94d4083944e194c0de407785fe0b1c19682c30592139401c80c50c3a1b64047801d05de19840f186a926ae16d41168fbc8017002c8828083259a4b6417f807703624a1445a91e90ff2059c2aa4077818a048a005c083001603fc8819109006a430428086ab00ee443421a90c681ff020c00580ff03721aac062827883730054062823a81ff0bfc01a81b9086a22d4163832d01fe11b457c919b233a074c8c141b9848e107c07fd2d105a64652064c76d0c7e4b42041c00b01064414129836f006a465c288836b23d24b641cb92848107020c064852b05fe0dac0d190ee810706e400a80ff018a020a07fc61d01fe08ea0dcc00b03720ed20f4c2ff0c3a021c51386530d920b0c1638325037b07540de41b985fe00d41b5874505860b1c9a882c9065a4d5c11080a70522095494482d32305049609290a681071aac04141b5858e0b24196866083630b1c19681e2835743ec879846b0b921aac123843521fd068e16182c705920cb4094419d916a091a005c00b0a7a00540ce80c51f71067600a80c50c6105e63558fc081ff03fc36c400b801614f48804129a78a4d5c14884b8801714f4843853d00160436355909081e70754163400b8252156430f845d00164b648cb92cd01e64a1449284350745002e0ce87510e8220b49d68039078e090421a82ff13aa043400585ef04ea0a44967817925c106761e38241139a011a0c7c435048d04a60948558831711b4261417f901a09420bcc4b503c5047e2038819101a174408f846682ef3f3420392d482e73f6c20392de805700ac89f416f935a46920afc01d2105) (ReplayFast.packedGroup 6 0x1d443c9817f088a425421d80e10b6d03360568061019a032600b80c9003603cc8048405201a013c9e3837f07c613e423585b7020d03ce00d80210796005c307900d00f6041c074c64f0a4d032600b81c920ee10f42db820709f20e1483f40b789f2054a030c0ad016e124c030875102fe0fa2030c06104e2016c3a787d1036642e205bc0170d4e1ae2056c0ad019202b483880ad002e0eec83184bd016e3dba056c0ad002e0eec073c05b00024232072c05b216d02b600b83bb015a037e00b83bb019b016c83f40c980024192061c3bb067a101c1f040bd8926420205bc1df101a177c7a240ad80b613247a940ab800201ba053c1a702ba13da052c4a3099d025e1a0879e8123420400d900e8107400c00d907480e30f4483c4069a0c6006c7ff4037804208fc06440239fe20784817401797ca0b84161838f002e008c3f180b700e1008e0568097000200dc1d68097015a07ac01b801717ca0b84161838f05ca0cb41e5802304260654133824f014a135c055834d026e0d9c0eb81f1044201a410287b726a209541488082806f02b404b800100de005c0568be505c20b0c1c782e5065a025c0118037069a0da41b380f903e204dc110806903ae08143db93510146065412a80910522093c041c0bd08ca020c12e40a3a0e2026e3539072806f02b4170801703d6183c3088097039e135c1198037032a02467fa86a71fed00de01b80910d4e4adc95e833b21fd024639e8417067643f200bcbe505c20b0c01180170fc6028a00bc0ad0002005c83a8017012e02b40f58be505c20b0c1c781fb0046183c10a80cd069a0b941f982cb02ca133c27c90810d4e3ed406192de802f025c05681eb0c222f9417082c3071e07ec011860f042a03341a6823305ca000406c82cb02ca005c04d809107a5026e05386a725f1005e26684d1099e13e406f82c1002a005c04d844b1ea1037e37c897f080e05cc3538fd8819b0d9c33b40c983ea1a5c14640c58796149a051c337148a0c7418080a3148902de01183b9027a2912056c0ad012e0492056c09707b1029e0e788e303d5028e2f582ca81232c8404887ba812f025c0f5861105be08d401182e10586085407b4099880a31ba00bc0a306fd005600b8015164101ee03d93c7270a102204bc34717c90246115840b02f5023e1128706810b0a544d0408389f2160203ec0f104f501be84886a7211d01b61ec812480c71234494405182be4132025c14120a101160608210808303c409f403985ea002201ac03505ae00249148051041100d600080f1207d00569d9817e801711b402040098016002400a90db21aa000486b80c509923d6a00ac00b0012005401a9241000248f201ac01505fe18740058009006a000409f80c514960efc01c923303ba17e201cc2ff0012002c00a8035058e0cb400081e3249500d629e9248802b0024078400b801214d425d807d001612ec03e82ff09ca03141638039077e0cb492581e3025a059c151400b8a7a48f2004c00b05fe0b1c272800307160644062861d015a05ac2c88009002a1b22004c61d05fe0b1c01a86c9071602b4192806d014e0884062800903fe0c3201ac00b071606440628009011e073401a82ff058e0cb41c582c9018a00240ff8128806b000487d90f121e6053c7af402d8bca118a004c00b02d6002c004838b015a139430e82ff018a1644364819100060b1c00ac4f1064a01bc263816501050026004802d001605ac1c582ff018a164416482c709f20cb402281a122ce3dfc00a8193006a46cc8da816101ce46a48db809723350116005859109f20bfc163838b0592031430e80ad02d600240168045048e012c364832500da029c1108063231e3dfc0ee81932365018e0a98063101e1ea40e8406d872207541a64063a32a01b48ce404b818a12ec0b7808f230603947bc801d01310116022801d03d203fc8c740098016040c025838b09ca0bfc0628591059206442788003058e0cb4004806f098e059407d824d02510026005859109f2012c01682ff058e0cb40d080c50012091c0318085002a3ec2042c00b005a012c2c884f905fe0b1c19681a10012091c03180c880130bfc163832d0b2213e41c581910592031430e80ad04960734364834d064a0e440538221049202440b092151fba005400440558aae1da2004c94705ca0b0c163877905920cb41a693570a1a0e44110854b042e0864004822e8097040c016800b071602b4272861d05fe03140c88003058e01542c884f10096018c10d806f0d9205942638325010703ec1714063803a164427c82ff058e0cb41c582c9018a14343a893570c7e152c4068221099a029c268829103521d0c7e4404b8016164427c80550206012c00582ff116a00b49419289071606449bb854b00dd012e005800100aa098c1c582c9018a0bfc081802d0a26091c270819f09f213c4095806325423e9c2368015130e03f4025935680c709cc31f405580160bfc163838b03220b2406280ad020600b40e681e901060d3402287ef072213e4053822103a21eac3d7935502a62d4c7d34045871606440e681e9042500d60da82c2805b002c0008035016e002c06f8035019a0114031802d084611c414c8185043605ac042403581be011401a802d0846002c000805504364234081801d07160644093806e81bf011401a802d0016000406f815901d2))) (q (ReplayFast.packedGroup 6 0x13e408c406780fe149424180af093213cc2bc83730b7e070c0f2400f8006003a02ec067099a133c1d7805c80e70f2c130407186b20022036c003247a00349654069800648cc006929a80c311ac08a405f88821cdc21f405b893e110202ad0af0d4e42b2019c00d01450086000804e80170084005800d07b1002e0058021001a000409240218016000c00083d6802f04342d8400b8016005c006806e802f002c001903e80170084019800b002d013e22b855c80170074001800f001501260f6909e806700840198047801a4274353909a8067005c0108033001a01b2019c01d001a0f940034021800603c200fc0552145006e04081570abe06fa00bc0bd001a000c81e400b80b6001e85c86a7216d000e0fd804f0006001c1a381ad041a0b1c1ca82b0800f013c001800500160afc003803302c2000a005c01b002e0eec02780030016007c13f8fa1228e4ab4584880d0b12177c953808d2521007e00b83bb0006013c00580170ea2016c4068fd32622456c2ef814d003d006e00b83bb0036037c023401b8016008494240078006001c002804e800f000c02780070035008600581a4800f19242938007004202da00dc01b00660afa00dc017001600cc001804f031a006a019c033002e0eec354807b00b6024c03992e28067002c00b83bb00b6007c8ad402185b20854161401ba53a451c9559291254e3e84235847e800b184403480b68007013c001836b000a0afc0059069000b002c00b801b00420184002807a8043002c00b809722b5006e00d805b001602b200dc05f000600cc010801b01d61aa42e191328037006c024405f802e002c18b80030792013c327852700be0186038805a80bf193c28881fb261a4c4496c920709be017c1bc8197074246b404282ad0626449a02fc01b00c24bc2019c00b002e00cc04480750066017c02d407580060f24027864f0a4e00cc06b80490d5201ce467931480bf006c00983288067000c1e4804f0c9e149c005801700be45648ab80331ee9017e00183c9009e193c293800b002e0edc02d801fa61a4c4496c889d1fa5000e02780030ca20d1c1ef808e802b0bcc07b40038006002c00b82bf253a09fc052400380ea00dc0014005802e0242001c083000602fc00180750106183c0058017003e001449b83aa800b0ef4009914a8007005403a804f0106002c00b805f002200140018bbd0f4e02c42e1861500b6030c232807305420ff420980d5073d017e03a805f009e02de5de80b68187172481940bf8022066200ac04f107a0bcc00a80b78f4e03da039c073127d020e0418075006f183c01b40b181b20b6407b40838016005c1db811280eb002c0418075129a4a7203ac075002e002c041827f039e029402393f90d52297439e40a5a28e4aa4942801b1769020e0058017010602942a485cd00360662052c083014a005c03d80918d520242052c0830016029402d80ad803609f2052c04914ba088a04bc017127d020e00580170106454c98181112599020e0058017200e01c402d87510105022603d83bd0695020e406930f26222e8c96c4033a2b600cc8a64075810601d401081f880eb01d400b870900ea022420a408385b20b7402780f706860bec2fc8605170d01d6005906900ea020c0058021126e428a041c00b002e01c203ac01700ea020c38480898d5241c4009874f0f761aa48568569216d020e20a807480f7016c49f40758016424c005801720f2428485287a3200d01ce83f8f53211a15fc80f406985b21aca030cb3708a5017e30782d9047a07da02ac6a90d564c62027c06d0017002c00a8a15012e03da00ac2dd1125002e00583cb009e015400a903480ab125400ac00b0796013c055800b07960054027c4dd068e059c002807500bd005600a8017009e4204048816d2159013e005804f0c1e002c4df80152136002c00a80551eaa05d485b40558c1e26fc00b83bb0ea220b4969908300e641fa00ac00b07960054010804f00aa0d1c0b3805f82b6286c02f80bf0419015600b806900c2002c00a804f07960084387801b00aa021c1af8187273a0cb42a5816d1fe2143480d405580c2137c00d801700160f2c00a80210e1e013c0418423050e13e402a806909be1a9c05890ae80c3002c1e5801500421c3c00b807b08460a1c27c80550eda066a02ac6b900aa081a027c0ef05ba0b6407b833f0f3d005602780170016018400a4083850e0af484a40158776030c0b382e501063cfc00a90088107077c19e817f028d013e00b800b009e01ee83b836b0925018600b800b00ea030c03040698d4e4042030c00b00c201a203ac3cb0e5901a630789bf20ed018600b804f87760f9483f400b80160004832807b002e002c034804f0106018403a90668107002c051407b802e002c03481c080c305b4835404fa0c6002e027800b000240a2005c04f206a013c0568001002e409c030800b205610f4011c56d069e02941d483af062a124422d400b8016005c0a5802100f6008c2028089206501ee010860f00f640ca030c495009f013c00b80010106039a027c04f002e0244072404f815a0184064804f019901d61e580e8809f005c0628075201a4014027843d0b6e4f1c05b8fe280eb008406280010f26038402d833d088a08fc84c8403087610f416685b70b8201d424840c58ea2016c2d1817f216242ac32480c481c3) (q (ReplayFast.packedGroup 6 0x73c01c8063000f02340009056800b169c0444001800a002c0038001001e00cc07840058012004c004808f000a108c004800f20c2006c327856d0b6e01ac82e84f900b10016007800101e20014006800b00310016007800101e200240039055000a499400e8010800b0024828800920aa003c00080f1000a005a008c005000e079a000c0090022000c0009055000a001c01b800f000a04740304013800e413a008c0010c1e000c00486150db2010a007c0090026002c0074001801200040058011001d00060088001000e4192008c009002a004482840158016001c00a80290006001c011401580220024003928b000e413c006809a80230044003906b0016002482c4011803e00540058011004e008401240278016002482a4011803e00540058027002205b2013c015001610140358145004b002482e4015800e41bc00a80238012413a00ac003002a03c2010c44b0131007e002801f0006002482d401f800a001c00f92b10016002493c401f81e200740b64005800a007c0058020802300444d180eb01b900860048042803f001400cc0070145002627280570011004e003800100ee01a2007c00120a500161e5800f0302003c50a87a7039619242738085000a000c00c8423003e00841be82c7058a0b941648f431ffa004c80b40218c22024200fc05d0df9006637190550036008a002c005001f00e40078019001a414200cc00f0072001c00c400f80720004007807f000e002c81d400f801a00e41e580db003a00048298751001d006e82a843d20c10066911800b2461005e005816920b5003e0bf9058800f006400b8045001e00340038001003601b41f292e48037006400b800700021a9c96483e525c500660228007001e006418180170b460f9485881bb21550066022800f001a02aa00bc00f008a00340018016801f011400180350002169c03e4007800e003a00bc01d00a21a9c8404015845210142be848b101e043c42e400f808a000c00780530069003e0238044800f001c0ed835e800f0114001800f0ca6001c01a80210081001e0158007003e05840128019002e021c32983c905f2159c00d85f30a1600c41078aa50a8202bc3658283012a0052012c0450ca6003c010c00100ce27ba00fc045000e021c329800f0056008400f8065008a00640b18054803f00ac00c801f000e005e0438653008a003c00b83b502c204c40244021808a007c0fd80030042009401d89ec8043007c00380870ca602a419f803d14320084338805f0c690086003802f008a008400f84e7001e000c0588455005a009a01ec04503f60ac2017c04503f6007c001802513da00ec050802b003200bc02281fb0bfe028400182c305c60c94364402f808a0b941788a170522020a00fc045000e003c000802b0486007c00c804f11820122010c04503f602840438653068a27a41cc803c800f01140018007005e00d4010800700020114007801e805f126401740218042011400380010ca6003c0a881828043001c0a4802f007e05240178045001e008201fc045005600644ce82e506be0b0c19f80ac805f0004022800f014d001e0038045001e01ba016c5e301b20c0408d851d10921b2a013c045001e12440694007808a000c1ed8007004e00fc025802d005e0a3c50c402f80960f6c022800f0792071c05282f3005e0b0c192804c805b021c3298045001e016c04b84a7005a2042026c52f0d9500be0228003013e00bc090813b0049012e19b835e807f194c022800313d2031c15383b9007d009e022800f000607ec05080c70125001e0c3855f008a003c001802b01e20064329800700ea01ac013802513da012c23183710c6a02cc50c827107860b0c17289e103b200c411380731e9d012e022835f066e194c0268087088600ac00c840d08fa12cc05d8291038e005403882c91476012c7a740278ca601340d780870886009c03d85f3081a033c23e839d095e02e423b811700f101ee0c3855f008a000c23183710c6a027403d407586be0cfc0c3855f07b6021c32980450116020405685f3058601d41ce40ad808a000c0fd83c305622862054c04503f605f454382b080e3185417986df0d9100ae0228003005601c4353900e80e30034808404b84524ef44cb404580e2012c02282f7067e0b1a038c0710097023482b800120a6417c0549055015a4174235804b0bb902b682880a920aa417423580ad20b606ec308905903d614247fe40ad879602a482a844b0132416439680ac802b0d7c19f8015058502c632980cb026902be043865304da08bc057837d08aa1a8c33d40af8c6a021c32982bb04d900c62af85ff0be60acc01840ad8d4e4182054c1e906d6010e04790608027004c02140a78ca6120c01680ae814b194c05a80ed10010276054827680c70034031409788c6016a049c0870ca6024a04ac2010405024e0718095005b18d45078599005900c6053820e801300c400440918d0219ec258852c80c33d0c82e806120a1023e353905e811b1aa482f407f81e24892035c06b1fe9019630683cb0c96182c1af818700fe0df434f845500c9017e255805e80d71a9c7fb808d0012015e06082ff07160b1c02b806a80470004011408d9fce0226001800d0069021630881ea80d301a49334083847205f2040c46300bd01fe04382f901a20dc403dc1af036e027403c407585ca) (ReplayFast.packedGroup 1 0x10012001a000c00b00060004022800507b1000600686a700024292006c001008a00148534003857e0004006923500060024935400d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39266 : (runProg 6 (evenMask 217) (s39266,get4 s39266 0) p39266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h88 h89 h98 h119 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39266 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3619,(R (R (R Z6907 u6 6) u70 70) u98 98),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z958 u17 17) u51 51),Z5029,Z7460,(R (R Z958 u17 17) u51 51)⟩,⟨Z1817,Z5540,Z1817,Z1817⟩,⟨(R u113 Z2507 113),Z6144,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R (R (R (R Z6998 u6 6) u70 70) u98 98) u122 122),(R u65 Z233 65)⟩,⟨Z1128,Z5146,(R Z7643 u98 98),Z1128⟩,⟨Z2014,Z5698,Z2014,Z2014⟩,⟨Z2785,Z6378,Z2785,Z2785⟩⟩,⟨⟨(R Z510 u73 73),Z4762,(R Z7128 u98 98),(R Z510 u73 73)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5274,Z7797,(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2204,(R Z5815 u127 127),Z2204,Z2204⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z6617 u122 122),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4926,Z7327,(R Z692 u6 6)⟩,⟨(R u32 Z1576 32),(R Z5389 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,(R Z6018 u122 122),Z2348,Z2348⟩,⟨Z3425,Z6779,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R (R (R Z6929 u6 6) u70 70) u122 122),(R u65 Z64 65)⟩,⟨Z989,Z5059,Z7489,Z989⟩,⟨(R Z1870 u98 98),Z5561,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2628,(R Z6196 u98 98),Z2628,Z2628⟩⟩,⟨⟨Z330,Z3883,(R (R Z7017 u6 6) u70 70),Z330⟩,⟨Z1173,Z5194,(R Z7663 u119 119),Z1173⟩,⟨(R u48 Z2047 48),Z5728,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2890 u88 88) u119 119),(R Z6436 u119 119),(R (R Z2890 u88 88) u119 119),(R (R Z2890 u88 88) u119 119)⟩⟩,⟨⟨(R Z559 u73 73),Z4784,(R Z7149 u122 122),(R Z559 u73 73)⟩,⟨(R u96 Z1450 96),Z5322,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,Z5844,Z2237,Z2237⟩,⟨Z3208,Z6670,Z3208,Z3208⟩⟩,⟨⟨Z736,Z4942,Z7364,Z736⟩,⟨(R u32 Z1632 32),Z5415,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),(R (R Z6046 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3454,Z6822,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z153,Z3713,(R (R Z6951 u6 6) u70 70),Z153⟩,⟨(R Z1036 u88 88),Z5077,(R Z7524 u98 98),(R Z1036 u88 88)⟩,⟨Z1922,(R Z5580 u127 127),Z1922,Z1922⟩,⟨Z2676,Z6260,Z2676,Z2676⟩⟩,⟨⟨Z352,Z4172,(R Z7058 u98 98),Z352⟩,⟨(R u89 Z1281 89),Z5224,(R Z7686 u122 122),(R u89 Z1281 89)⟩,⟨(R u57 Z2089 57),Z5750,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 Z3034 123),(R Z6537 u98 98),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z613,Z4857,Z7214,Z613⟩,⟨(R u89 Z1504 89),Z5345,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2280 112),(R Z5865 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,(R (R Z6717 u6 6) u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4971,Z7403,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5466,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R (R Z6073 u6 6) u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3510,Z6855,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z180,Z3813,(R (R Z6970 u6 6) u70 70),Z180⟩,⟨Z1078,Z5111,(R Z7563 u119 119),Z1078⟩,⟨(R (R Z1975 u70 70) u98 98),Z5643,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6323,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4740,(R Z7092 u122 122),Z478⟩,⟨(R u89 Z1341 89),Z5253,(R (R Z7759 u98 98) u119 119),(R u89 Z1341 89)⟩,⟨Z2158,Z5784,Z2158,Z2158⟩,⟨(R Z3104 u122 122),Z6576,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z652,Z4908,Z7293,Z652⟩,⟨(R u32 Z1534 32),Z5368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z5966,Z2327,Z2327⟩,⟨Z3351,(R Z6738 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z921,Z4997,(R Z7431 u122 122),Z921⟩,⟨(R (R Z1787 u3 3) u33 33),Z5503,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),(R (R Z6098 u6 6) u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,(R Z6882 u122 122),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z6911 u6 6) u70 70),(R u65 Z24 65)⟩,⟨Z967,Z5033,(R Z7471 u122 122),Z967⟩,⟨Z1828,Z5544,Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z6152,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3864,(R (R Z7003 u6 6) u70 70),(R Z244 u70 70)⟩,⟨(R Z1143 u88 88),(R Z5156 u127 127),(R (R Z7648 u98 98) u119 119),(R Z1143 u88 88)⟩,⟨(R Z2024 u119 119),(R Z5706 u127 127),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2797,(R Z6392 u122 122),Z2797,Z2797⟩⟩,⟨⟨Z522,Z4769,(R (R Z7133 u98 98) u119 119),Z522⟩,⟨(R u32 Z1414 32),Z5288,(R (R Z7812 u119 119) u122 122),(R u32 Z1414 32)⟩,⟨Z2217,Z5824,Z2217,Z2217⟩,⟨Z3158,Z6630,Z3158,Z3158⟩⟩,⟨⟨(R Z697 u6 6),Z4930,Z7336,(R Z697 u6 6)⟩,⟨(R u32 Z1580 32),Z5395,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R (R Z6029 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,Z6787,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R (R Z6937 u6 6) u70 70),(R u65 Z116 65)⟩,⟨Z993,Z5064,Z7494,Z993⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5565 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2648,Z6201,Z2648,Z2648⟩⟩,⟨⟨Z336,Z3976,(R (R Z7022 u6 6) u70 70),Z336⟩,⟨(R Z1195 u88 88),Z5198,Z7668,(R Z1195 u88 88)⟩,⟨(R u112 Z2061 112),Z5733,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z6456 u98 98),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z564 u73 73),Z4804,(R Z7155 u122 122),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z5329,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z5850,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3234 u59 59),(R Z6680 u122 122),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z740,Z4946,(R Z7373 u119 119),Z740⟩,⟨(R u32 Z1636 32),Z5422,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,(R (R Z6053 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3488,(R Z6826 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3756,(R (R (R Z6955 u6 6) u70 70) u119 119),Z160⟩,⟨(R Z1041 u88 88),Z5083,Z7532,(R Z1041 u88 88)⟩,⟨Z1929,Z5584,Z1929,Z1929⟩,⟨(R u113 Z2712 113),(R Z6284 u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z377 u6 6),Z4228,Z7073,(R Z377 u6 6)⟩,⟨Z1307,Z5228,(R (R Z7738 u98 98) u122 122),Z1307⟩,⟨(R Z2130 u121 121),(R Z5760 u127 127),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R u123 (R Z3047 u121 121) 123) u127 127),(R Z6546 u98 98),(R (R u123 (R Z3047 u121 121) 123) u127 127),(R (R u123 (R Z3047 u121 121) 123) u127 127)⟩⟩,⟨⟨Z618,Z4862,(R Z7235 u122 122),Z618⟩,⟨(R u89 Z1511 89),(R Z5351 u127 127),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2287 112),Z5869,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,(R (R Z6722 u6 6) u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4976,(R Z7407 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2457 48),(R (R Z6077 u6 6) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3517,(R Z6859 u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z184,Z3823,(R (R Z6975 u6 6) u70 70),Z184⟩,⟨(R Z1090 u81 81),Z5117,Z7570,(R Z1090 u81 81)⟩,⟨Z1988,(R Z5649 u127 127),Z1988,Z1988⟩,⟨Z2770,(R Z6336 u119 119),Z2770,Z2770⟩⟩,⟨⟨Z497,Z4744,Z7099,Z497⟩,⟨Z1377,Z5261,Z7769,Z1377⟩,⟨Z2166,Z5792,Z2166,Z2166⟩,⟨Z3109,Z6584,Z3109,Z3109⟩⟩,⟨⟨Z659,Z4913,Z7307,Z659⟩,⟨(R u96 Z1548 96),(R Z5372 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,Z5980,Z2333,Z2333⟩,⟨Z3384,Z6742,Z3384,Z3384⟩⟩,⟨⟨Z926,Z5004,(R Z7446 u98 98),Z926⟩,⟨Z1796,(R Z5508 u127 127),Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z6108,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3572,(R (R Z6889 u6 6) u70 70),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,(R (R Z6916 u6 6) u70 70),Z35⟩,⟨Z971,Z5042,(R Z7476 u122 122),Z971⟩,⟨Z1844,Z5548,Z1844,Z1844⟩,⟨(R u113 Z2555 113),Z6165,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z310,Z3874,(R (R Z7008 u6 6) u70 70),Z310⟩,⟨Z1148,Z5183,Z7653,Z1148⟩,⟨(R Z2028 u119 119),Z5712,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6404,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4774,Z7138,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5303,(R (R Z7827 u119 119) u122 122),(R u32 Z1426 32)⟩,⟨(R u123 Z2227 123),Z5830,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3175,(R Z6640 u119 119),Z3175,Z3175⟩⟩,⟨⟨Z716,Z4934,(R Z7340 u122 122),Z716⟩,⟨(R u96 Z1600 96),Z5406,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R (R Z6036 u6 6) u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,Z6799,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R (R Z6941 u6 6) u70 70),(R u65 Z126 65)⟩,⟨Z1015,Z5068,(R Z7502 u98 98),Z1015⟩,⟨Z1900,(R Z5571 u127 127),Z1900,Z1900⟩,⟨Z2668,Z6212,Z2668,Z2668⟩⟩,⟨⟨Z344,Z4056,(R (R (R Z7027 u6 6) u70 70) u119 119),Z344⟩,⟨(R (R Z1199 u88 88) u119 119),Z5205,Z7673,(R (R Z1199 u88 88) u119 119)⟩,⟨(R u112 Z2070 112),(R Z5742 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2950 57),Z6470,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z588,Z4821,(R Z7163 u119 119),Z588⟩,⟨(R Z1488 u25 25),Z5335,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2259 48),Z5855,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6692 u119 119) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z761,Z4950,Z7382,Z761⟩,⟨(R u96 Z1643 96),Z5429,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6062 u6 6) u70 70) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R (R Z6844 u98 98) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z172,Z3761,(R (R (R Z6961 u6 6) u70 70) u98 98),Z172⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5091,Z7539,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1948 u6 6),Z5603,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2725 113),Z6294,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4720 u127 127),Z7082,(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1328 u25 25),Z5233,(R (R Z7744 u98 98) u119 119),(R Z1328 u25 25)⟩,⟨Z2136,(R Z5767 u127 127),Z2136,Z2136⟩,⟨(R (R u123 (R Z3051 u121 121) 123) u127 127),(R (R Z6556 u98 98) u119 119),(R (R u123 (R Z3051 u121 121) 123) u127 127),(R (R u123 (R Z3051 u121 121) 123) u127 127)⟩⟩,⟨⟨Z634,Z4880,(R Z7261 u119 119),Z634⟩,⟨(R u32 Z1520 32),Z5358,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,Z5875,Z2312,Z2312⟩,⟨Z3327,(R (R Z6726 u6 6) u70 70),Z3327,Z3327⟩⟩,⟨⟨Z894,Z4981,Z7414,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5480 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2463 48),(R (R Z6084 u6 6) u70 70),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3524,Z6864,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z188,Z3827,(R (R (R Z6979 u6 6) u70 70) u122 122),Z188⟩,⟨Z1095,(R Z5137 u127 127),(R (R Z7593 u98 98) u119 119),Z1095⟩,⟨Z1993,Z5666,Z1993,Z1993⟩,⟨Z2776,Z6352,Z2776,Z2776⟩⟩,⟨⟨Z501,(R Z4750 u127 127),Z7109,Z501⟩,⟨(R u89 Z1389 89),Z5265,(R Z7778 u119 119),(R u89 Z1389 89)⟩,⟨(R Z2185 u122 122),Z5798,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3117 57),Z6597,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z666 u73 73),Z4918,Z7314,(R Z666 u73 73)⟩,⟨(R u96 Z1558 96),Z5376,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z5994,Z2340,Z2340⟩,⟨Z3393,(R Z6754 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R Z930 u81 81),Z5014,(R (R Z7450 u98 98) u122 122),(R Z930 u81 81)⟩,⟨Z1800,(R Z5520 u127 127),Z1800,Z1800⟩,⟨(R u112 Z2480 112),Z6116,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3595,(R (R Z6895 u6 6) u70 70),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3651,(R (R (R Z6922 u6 6) u70 70) u98 98),(R u1 Z43 1)⟩,⟨(R Z984 u81 81),(R Z5055 u127 127),Z7482,(R Z984 u81 81)⟩,⟨Z1854,Z5555,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3878,(R (R (R Z7012 u6 6) u70 70) u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨Z1164,Z5188,(R Z7657 u122 122),Z1164⟩,⟨(R u48 Z2039 48),(R Z5716 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,Z6424,Z2864,Z2864⟩⟩,⟨⟨Z547,Z4779,Z7145,Z547⟩,⟨(R u96 Z1440 96),Z5308,(R (R Z7850 u119 119) u122 122),(R u96 Z1440 96)⟩,⟨(R u123 Z2231 123),(R Z5834 u127 127),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3193,Z6656,Z3193,Z3193⟩⟩,⟨⟨(R Z721 u70 70),Z4938,(R Z7357 u98 98),(R Z721 u70 70)⟩,⟨(R u96 Z1606 96),(R Z5411 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z6041 u6 6) u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,Z6811,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R (R Z6946 u6 6) u70 70),(R u65 Z130 65)⟩,⟨Z1025,(R Z5072 u127 127),(R Z7509 u122 122),Z1025⟩,⟨Z1912,(R Z5576 u127 127),Z1912,Z1912⟩,⟨Z2672,Z6237,Z2672,Z2672⟩⟩,⟨⟨Z348,Z4148,(R (R (R Z7033 u6 6) u70 70) u119 119),Z348⟩,⟨(R u32 Z1215 32),Z5213,(R Z7678 u119 119),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R Z5746 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R Z6484 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z595,Z4839,Z7202,Z595⟩,⟨(R u89 Z1498 89),(R Z5339 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),(R Z5861 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6705 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z774,Z4967,Z7398,Z774⟩,⟨(R u96 Z1648 96),Z5459,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),(R (R Z6066 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z176,Z3793,(R (R Z6965 u6 6) u70 70),Z176⟩,⟨Z1071,Z5104,(R Z7548 u119 119),Z1071⟩,⟨(R Z1971 u98 98),Z5612,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2749,Z6314,Z2749,Z2749⟩⟩,⟨⟨Z471,Z4735,Z7087,Z471⟩,⟨(R u89 Z1335 89),Z5240,(R (R Z7750 u98 98) u119 119),(R u89 Z1335 89)⟩,⟨Z2150,Z5775,Z2150,Z2150⟩,⟨(R Z3075 u59 59),(R Z6568 u98 98),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4904,Z7273,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5363,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2316,(R (R Z5954 u6 6) u70 70),Z2316,Z2316⟩,⟨Z3335,Z6733,Z3335,Z3335⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4993,Z7427,(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5487 u127 127),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R (R (R Z6089 u6 6) u70 70) u122 122),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3531,(R Z6871 u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z192,Z3831,(R (R (R Z6994 u6 6) u70 70) u98 98),Z192⟩,⟨Z1117,Z5141,Z7618,Z1117⟩,⟨Z2002,(R Z5671 u127 127),Z2002,Z2002⟩,⟨Z2781,Z6365,Z2781,Z2781⟩⟩,⟨⟨(R Z506 u73 73),Z4758,Z7113,(R Z506 u73 73)⟩,⟨(R u89 Z1398 89),Z5270,Z7786,(R u89 Z1398 89)⟩,⟨Z2189,Z5811,Z2189,Z2189⟩,⟨Z3141,Z6609,Z3141,Z3141⟩⟩,⟨⟨Z671,Z4922,Z7319,Z671⟩,⟨Z1572,Z5380,Z1572,Z1572⟩,⟨Z2344,Z6006,Z2344,Z2344⟩,⟨Z3399,Z6767,Z3399,Z3399⟩⟩,⟨⟨(R Z934 u81 81),Z5019,Z7455,(R Z934 u81 81)⟩,⟨Z1812,Z5534,Z1812,Z1812⟩,⟨(R u112 Z2484 112),(R Z6132 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3615,(R (R Z6902 u6 6) u70 70),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z6908 u6 6) u70 70),(R u65 Z19 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5030,Z7468,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z5541 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2509 113),Z6146,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R (R (R Z7000 u6 6) u70 70) u98 98),(R u65 Z237 65)⟩,⟨Z1130,(R Z5147 u127 127),(R Z7644 u98 98),Z1130⟩,⟨Z2016,Z5699,Z2016,Z2016⟩,⟨Z2786,Z6380,Z2786,Z2786⟩⟩,⟨⟨Z512,Z4763,(R Z7129 u98 98),Z512⟩,⟨(R u123 Z1405 123),Z5275,(R Z7799 u119 119),(R u123 Z1405 123)⟩,⟨Z2207,(R Z5816 u127 127),Z2207,Z2207⟩,⟨(R Z3155 u127 127),(R Z6620 u122 122),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4927,(R Z7333 u98 98),(R Z693 u6 6)⟩,⟨(R u32 Z1577 32),Z5392,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R Z6020 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3427,(R Z6783 u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R (R Z6932 u6 6) u70 70),(R u65 Z69 65)⟩,⟨Z990,Z5060,(R Z7491 u98 98),Z990⟩,⟨Z1871,Z5562,Z1871,Z1871⟩,⟨Z2645,Z6197,Z2645,Z2645⟩⟩,⟨⟨Z333,Z3884,(R (R (R Z7018 u6 6) u70 70) u119 119),Z333⟩,⟨Z1185,Z5195,(R Z7664 u122 122),Z1185⟩,⟨(R u48 Z2048 48),Z5729,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2891 u88 88) u119 119),(R Z6440 u122 122),(R (R Z2891 u88 88) u119 119),(R (R Z2891 u88 88) u119 119)⟩⟩,⟨⟨(R Z560 u73 73),Z4785,Z7151,(R Z560 u73 73)⟩,⟨(R u96 Z1451 96),Z5324,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z5847,Z2242,Z2242⟩,⟨(R Z3210 u122 122),Z6672,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z737,Z4943,Z7365,Z737⟩,⟨(R u32 Z1633 32),(R Z5416 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),(R (R Z6048 u6 6) u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3455,Z6823,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z154,Z3716,(R (R Z6952 u6 6) u70 70),Z154⟩,⟨(R Z1037 u88 88),Z5078,(R (R Z7527 u98 98) u119 119),(R Z1037 u88 88)⟩,⟨Z1923,Z5581,Z1923,Z1923⟩,⟨Z2677,Z6264,Z2677,Z2677⟩⟩,⟨⟨Z359,Z4196,Z7063,Z359⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5225,(R Z7733 u98 98),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u57 Z2095 57),(R Z5751 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 Z3035 123),(R Z6540 u98 98),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z614,(R Z4858 u127 127),(R Z7217 u98 98),Z614⟩,⟨(R u89 Z1505 89),Z5346,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2281 112),Z5866,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,(R (R Z6718 u6 6) u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4972,Z7404,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5467,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R (R Z6074 u6 6) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3512,Z6856,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z181,Z3816,(R (R (R Z6972 u6 6) u70 70) u98 98),Z181⟩,⟨Z1082,Z5113,(R Z7565 u122 122),Z1082⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z5646 u127 127),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2764,Z6324,Z2764,Z2764⟩⟩,⟨⟨(R Z483 u9 9),Z4741,Z7094,(R Z483 u9 9)⟩,⟨(R Z1359 u122 122),Z5258,(R (R (R Z7763 u98 98) u119 119) u122 122),(R Z1359 u122 122)⟩,⟨Z2159,(R Z5785 u127 127),Z2159,Z2159⟩,⟨Z3105,Z6577,Z3105,Z3105⟩⟩,⟨⟨Z653,Z4910,(R Z7297 u98 98),Z653⟩,⟨(R u32 Z1535 32),Z5369,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z5974,Z2328,Z2328⟩,⟨Z3352,Z6739,Z3352,Z3352⟩⟩,⟨⟨Z922,Z4999,Z7433,Z922⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5504,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z6100 u6 6) u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,(R (R Z6884 u6 6) u70 70),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z6912 u6 6) u70 70),(R u65 Z27 65)⟩,⟨Z968,Z5034,Z7473,Z968⟩,⟨Z1834,Z5545,Z1834,Z1834⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6156 u119 119),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z300,Z3866,(R (R Z7004 u6 6) u70 70),Z300⟩,⟨(R (R Z1144 u70 70) u88 88),Z5160,(R (R Z7649 u98 98) u122 122),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2025,(R Z5707 u127 127),Z2025,Z2025⟩,⟨Z2807,Z6398,Z2807,Z2807⟩⟩,⟨⟨Z531,Z4770,(R (R Z7134 u98 98) u122 122),Z531⟩,⟨(R u32 Z1419 32),Z5289,(R Z7814 u119 119),(R u32 Z1419 32)⟩,⟨(R u123 Z2218 123),Z5826,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3163,Z6632,Z3163,Z3163⟩⟩,⟨⟨Z703,Z4931,Z7337,Z703⟩,⟨(R u32 Z1581 32),Z5399,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R (R Z6030 u6 6) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,Z6793,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R (R Z6938 u6 6) u70 70),(R u65 Z117 65)⟩,⟨Z999,Z5065,Z7496,Z999⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5568,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6205,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z340,Z3980,(R (R (R Z7023 u6 6) u70 70) u119 119),Z340⟩,⟨(R (R Z1196 u88 88) u119 119),Z5199,(R Z7669 u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R u112 Z2064 112),Z5738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6460,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z565,Z4816,Z7157,Z565⟩,⟨(R u96 Z1458 96),Z5330,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R Z5851 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u59 59),Z6685,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z741,Z4947,Z7377,Z741⟩,⟨(R u32 Z1637 32),Z5423,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2402 48),(R (R Z6054 u6 6) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,(R Z6839 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3758,(R (R (R Z6956 u6 6) u70 70) u122 122),Z161⟩,⟨Z1042,Z5085,(R Z7535 u119 119),Z1042⟩,⟨Z1930,(R Z5585 u127 127),Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6289,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z378,Z4392,Z7075,Z378⟩,⟨Z1324,Z5229,(R Z7740 u98 98),Z1324⟩,⟨(R (R Z2133 u73 73) u121 121),Z5764,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R u123 (R Z3048 u121 121) 123) u127 127),(R Z6548 u98 98),(R (R u123 (R Z3048 u121 121) 123) u127 127),(R (R u123 (R Z3048 u121 121) 123) u127 127)⟩⟩,⟨⟨Z621,Z4874,(R Z7249 u98 98),Z621⟩,⟨Z1512,Z5353,Z1512,Z1512⟩,⟨Z2295,(R Z5870 u127 127),Z2295,Z2295⟩,⟨Z3324,(R (R Z6723 u6 6) u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4977,(R Z7408 u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5477,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2460 48),(R (R Z6078 u6 6) u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3519,(R Z6860 u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z185,Z3824,(R (R Z6976 u6 6) u70 70),Z185⟩,⟨(R Z1091 u81 81),Z5127,Z7571,(R Z1091 u81 81)⟩,⟨Z1989,(R Z5652 u127 127),Z1989,Z1989⟩,⟨Z2773,(R Z6340 u122 122),Z2773,Z2773⟩⟩,⟨⟨Z498,Z4746,Z7101,Z498⟩,⟨(R (R Z1383 u25 25) u59 59),Z5262,(R Z7772 u119 119),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2169,Z5793,Z2169,Z2169⟩,⟨(R u57 Z3111 57),(R Z6588 u119 119),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z660,Z4915,Z7308,Z660⟩,⟨(R u96 Z1549 96),Z5373,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,Z5984,Z2334,Z2334⟩,⟨Z3385,Z6743,Z3385,Z3385⟩⟩,⟨⟨Z927,Z5006,(R Z7447 u98 98),Z927⟩,⟨Z1797,Z5511,Z1797,Z1797⟩,⟨(R u112 Z2477 112),Z6112,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3579,(R (R (R Z6891 u6 6) u70 70) u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z6917 u6 6) u70 70),(R u1 Z37 1)⟩,⟨Z972,Z5044,Z7478,Z972⟩,⟨Z1850,Z5549,Z1850,Z1850⟩,⟨(R (R Z2574 u98 98) u122 122),Z6168,(R (R Z2574 u98 98) u122 122),(R (R Z2574 u98 98) u122 122)⟩⟩,⟨⟨Z320,Z3875,(R (R Z7009 u6 6) u70 70),Z320⟩,⟨Z1160,Z5184,Z7654,Z1160⟩,⟨(R Z2029 u119 119),Z5713,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2840,(R Z6412 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4775,Z7139,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5304,(R Z7829 u119 119),(R u32 Z1430 32)⟩,⟨Z2228,(R Z5831 u127 127),Z2228,Z2228⟩,⟨Z3181,(R Z6641 u122 122),Z3181,Z3181⟩⟩,⟨⟨(R Z718 u70 70),Z4935,(R Z7353 u98 98),(R Z718 u70 70)⟩,⟨(R u96 Z1601 96),Z5408,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R (R Z6037 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3439,(R Z6802 u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R (R (R Z6942 u6 6) u70 70) u119 119),(R u65 Z127 65)⟩,⟨Z1017,Z5069,Z7503,Z1017⟩,⟨Z1901,Z5572,Z1901,Z1901⟩,⟨Z2669,(R Z6220 u119 119),Z2669,Z2669⟩⟩,⟨⟨Z345,Z4060,(R (R (R Z7028 u6 6) u70 70) u122 122),Z345⟩,⟨(R u32 Z1206 32),Z5208,(R Z7674 u119 119),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),Z5743,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2952 57),Z6472,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z590,Z4822,(R (R Z7167 u119 119) u122 122),Z590⟩,⟨(R Z1489 u25 25),Z5336,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),(R Z5856 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6697 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z771,(R Z4951 u127 127),(R Z7384 u119 119),Z771⟩,⟨(R u96 Z1644 96),(R Z5430 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z6063 u6 6) u70 70) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3498,(R (R Z6845 u98 98) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z173,Z3762,(R (R Z6962 u6 6) u70 70),Z173⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5092,(R Z7542 u119 119),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1950 u6 6),Z5604,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2726 113),Z6296,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4732 u127 127),Z7083,(R Z404 u88 88)⟩,⟨(R Z1329 u25 25),(R Z5234 u127 127),(R (R Z7745 u98 98) u122 122),(R Z1329 u25 25)⟩,⟨Z2144,Z5770,Z2144,Z2144⟩,⟨Z3052,(R (R Z6557 u98 98) u122 122),Z3052,Z3052⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z4882 u127 127),Z7265,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5359,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,(R (R Z5879 u6 6) u70 70),Z2313,Z2313⟩,⟨Z3328,(R (R (R Z6727 u6 6) u70 70) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z895,Z4983,(R Z7420 u122 122),Z895⟩,⟨(R Z1734 u33 33),Z5484,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2464 48),(R (R (R Z6085 u6 6) u70 70) u119 119),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3525,(R Z6865 u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z189,Z3828,(R (R Z6981 u6 6) u70 70),Z189⟩,⟨Z1100,Z5138,(R Z7596 u98 98),Z1100⟩,⟨Z1996,Z5667,Z1996,Z1996⟩,⟨Z2778,Z6356,Z2778,Z2778⟩⟩,⟨⟨Z503,Z4751,Z7110,Z503⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5266,(R Z7779 u122 122),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z5801 u127 127),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u57 Z3118 57),Z6600,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4919,Z7315,(R Z667 u73 73)⟩,⟨(R u96 Z1559 96),Z5377,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,Z5996,Z2341,Z2341⟩,⟨Z3394,Z6755,Z3394,Z3394⟩⟩,⟨⟨(R Z931 u81 81),Z5015,(R Z7452 u98 98),(R Z931 u81 81)⟩,⟨Z1801,Z5522,Z1801,Z1801⟩,⟨(R u112 Z2481 112),Z6120,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3596,(R (R Z6896 u6 6) u70 70),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3654,(R (R Z6926 u6 6) u70 70),(R u1 Z44 1)⟩,⟨(R Z985 u81 81),(R Z5056 u127 127),(R (R Z7483 u119 119) u122 122),(R Z985 u81 81)⟩,⟨(R Z1865 u98 98),(R Z5558 u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6184,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3879,(R (R (R Z7013 u6 6) u70 70) u122 122),(R (R Z326 u3 3) u5 5)⟩,⟨Z1167,(R Z5189 u127 127),Z7659,Z1167⟩,⟨(R u48 Z2041 48),Z5720,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,Z6426,Z2865,Z2865⟩⟩,⟨⟨Z548,Z4781,Z7146,Z548⟩,⟨(R u96 Z1444 96),(R Z5309 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2232 123),(R Z5836 u127 127),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3205 u122 122),(R Z6660 u119 119),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z723 u70 70),Z4939,(R (R Z7358 u98 98) u119 119),(R Z723 u70 70)⟩,⟨(R u32 Z1627 32),Z5412,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R (R Z6042 u6 6) u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3447,(R Z6819 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R (R Z6947 u6 6) u70 70),Z139⟩,⟨Z1029,Z5073,Z7511,Z1029⟩,⟨Z1918,Z5577,Z1918,Z1918⟩,⟨Z2673,Z6240,Z2673,Z2673⟩⟩,⟨⟨Z349,Z4152,(R (R (R Z7035 u6 6) u70 70) u122 122),Z349⟩,⟨(R u32 Z1218 32),Z5214,(R Z7679 u122 122),(R u32 Z1218 32)⟩,⟨Z2083,Z5747,Z2083,Z2083⟩,⟨Z2959,Z6492,Z2959,Z2959⟩⟩,⟨⟨Z599,(R Z4848 u127 127),(R Z7205 u98 98),Z599⟩,⟨(R u89 Z1499 89),Z5340,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2274 112),(R Z5862 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6708 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z775,Z4968,Z7399,Z775⟩,⟨(R u96 Z1650 96),Z5460,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R (R Z6068 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3505,Z6850,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z177,Z3794,(R (R Z6966 u6 6) u70 70),Z177⟩,⟨Z1072,Z5105,(R Z7549 u122 122),Z1072⟩,⟨(R (R Z1972 u70 70) u98 98),Z5621,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2750,Z6316,Z2750,Z2750⟩⟩,⟨⟨Z472,Z4736,Z7088,Z472⟩,⟨(R u89 Z1336 89),Z5242,(R (R Z7751 u98 98) u122 122),(R u89 Z1336 89)⟩,⟨Z2153,Z5777,Z2153,Z2153⟩,⟨(R Z3077 u59 59),Z6569,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z646,Z4905,(R Z7274 u119 119),Z646⟩,⟨(R u32 Z1531 32),Z5365,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2317,(R (R Z5956 u6 6) u70 70),Z2317,Z2317⟩,⟨Z3337,Z6734,Z3337,Z3337⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4994,Z7428,(R (R Z907 u17 17) u50 50)⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨(R u48 Z2468 48),(R (R (R Z6090 u6 6) u70 70) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3533,Z6873,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z193,Z3832,(R (R (R Z6995 u6 6) u70 70) u98 98),Z193⟩,⟨(R Z1119 u6 6),Z5143,(R Z7620 u122 122),(R Z1119 u6 6)⟩,⟨Z2004,(R Z5679 u127 127),Z2004,Z2004⟩,⟨Z2782,Z6368,Z2782,Z2782⟩⟩,⟨⟨(R Z507 u73 73),Z4759,(R Z7114 u119 119),(R Z507 u73 73)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5271,(R Z7787 u119 119),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2193,Z5812,Z2193,Z2193⟩,⟨Z3151,Z6612,Z3151,Z3151⟩⟩,⟨⟨Z677,Z4923,Z7320,Z677⟩,⟨(R u32 Z1573 32),(R Z5381 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3412,(R Z6769 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z936,(R Z5020 u127 127),Z7456,Z936⟩,⟨Z1813,Z5537,Z1813,Z1813⟩,⟨(R u112 Z2485 112),Z6136,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3616,(R (R Z6903 u6 6) u70 70),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R (R Z6909 u6 6) u70 70),(R u65 Z20 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5031,Z7469,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5542,Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3862,(R (R Z7001 u6 6) u70 70),(R u65 Z238 65)⟩,⟨Z1139,Z5152,(R Z7645 u98 98),Z1139⟩,⟨Z2018,Z5702,Z2018,Z2018⟩,⟨Z2795,Z6381,Z2795,Z2795⟩⟩,⟨⟨Z518,(R Z4767 u127 127),(R Z7130 u98 98),Z518⟩,⟨(R u123 Z1406 123),Z5280,Z7802,(R u123 Z1406 123)⟩,⟨Z2211,Z5819,Z2211,Z2211⟩,⟨(R Z3156 u121 121),Z6625,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z694,Z4928,Z7334,Z694⟩,⟨(R u32 Z1578 32),Z5393,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6026,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3428,Z6784,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3663,(R (R Z6933 u6 6) u70 70),(R (R Z87 u70 70) u98 98)⟩,⟨Z991,Z5062,Z7492,Z991⟩,⟨Z1873,Z5563,Z1873,Z1873⟩,⟨Z2646,Z6198,Z2646,Z2646⟩⟩,⟨⟨Z334,Z3885,(R (R (R Z7019 u6 6) u70 70) u122 122),Z334⟩,⟨Z1186,Z5196,Z7666,Z1186⟩,⟨(R u48 Z2050 48),Z5730,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u88 88),Z6445,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z561 u73 73),Z4789,Z7153,(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5325,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z5848,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3226,(R Z6673 u119 119),Z3226,Z3226⟩⟩,⟨⟨Z738,Z4944,(R Z7366 u119 119),Z738⟩,⟨(R u32 Z1634 32),(R Z5417 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2389 112),(R (R Z6050 u6 6) u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z6824,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3733,(R (R Z6953 u6 6) u70 70),Z158⟩,⟨(R Z1038 u88 88),Z5080,(R (R Z7528 u98 98) u122 122),(R Z1038 u88 88)⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨Z2679,Z6272,Z2679,Z2679⟩⟩,⟨⟨Z360,Z4216,Z7068,Z360⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5226,(R Z7734 u98 98),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5757,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 Z3045 123),(R Z6541 u98 98),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z616,Z4860,(R Z7228 u98 98),Z616⟩,⟨(R u89 Z1509 89),Z5347,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2285 112),(R Z5867 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,(R (R Z6719 u6 6) u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4973,Z7405,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5470,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u112 Z2436 112),(R (R Z6075 u6 6) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,Z6857,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z182,Z3820,(R (R Z6973 u6 6) u70 70),Z182⟩,⟨Z1083,(R Z5114 u127 127),(R Z7568 u98 98),Z1083⟩,⟨Z1977,Z5647,Z1977,Z1977⟩,⟨Z2768,Z6328,Z2768,Z2768⟩⟩,⟨⟨(R Z484 u9 9),Z4742,(R Z7097 u98 98),(R Z484 u9 9)⟩,⟨Z1360,Z5259,(R (R Z7765 u98 98) u119 119),Z1360⟩,⟨Z2161,(R Z5787 u127 127),Z2161,Z2161⟩,⟨(R u57 Z3106 57),Z6578,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z654,Z4911,Z7298,Z654⟩,⟨(R u96 Z1546 96),Z5370,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,Z5976,Z2330,Z2330⟩,⟨Z3357,Z6740,Z3357,Z3357⟩⟩,⟨⟨Z923,(R Z5001 u127 127),(R Z7444 u98 98),Z923⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5505 u127 127),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6102,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3568,(R (R Z6887 u6 6) u70 70),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R (R (R Z6913 u6 6) u70 70) u119 119),(R u65 Z30 65)⟩,⟨Z969,(R Z5035 u127 127),Z7474,Z969⟩,⟨Z1839,Z5546,Z1839,Z1839⟩,⟨(R u113 Z2549 113),(R Z6158 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3868,(R (R (R Z7005 u6 6) u70 70) u119 119),Z308⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5164 u127 127),(R Z7651 u98 98),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z2026 u119 119),Z5710,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6400,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4771,(R Z7136 u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),(R Z5291 u127 127),(R Z7819 u119 119),(R u32 Z1420 32)⟩,⟨(R u123 Z2223 123),(R Z5827 u127 127),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3164,Z6636,Z3164,Z3164⟩⟩,⟨⟨Z704,Z4932,Z7338,Z704⟩,⟨(R u32 Z1582 32),Z5403,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z6032 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z6796 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R (R Z6939 u6 6) u70 70),(R u65 Z118 65)⟩,⟨Z1005,Z5066,(R Z7498 u122 122),Z1005⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5569,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6208,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z341,Z3984,(R (R (R Z7024 u6 6) u70 70) u122 122),Z341⟩,⟨(R (R Z1197 u88 88) u119 119),Z5201,(R Z7670 u122 122),(R (R Z1197 u88 88) u119 119)⟩,⟨(R u112 Z2065 112),Z5739,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2947 57),Z6464,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z567,Z4818,(R Z7159 u119 119),Z567⟩,⟨Z1466,Z5332,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R Z5852 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,Z6686,Z3264,Z3264⟩⟩,⟨⟨Z742,Z4948,(R Z7379 u119 119),Z742⟩,⟨(R u32 Z1639 32),Z5426,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2403 48),(R (R Z6056 u6 6) u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,(R Z6840 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3759,(R (R Z6958 u6 6) u70 70),(R Z164 u3 3)⟩,⟨Z1044,Z5086,(R Z7536 u122 122),Z1044⟩,⟨Z1945,(R Z5586 u127 127),Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6292,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z379 u6 6),(R Z4512 u127 127),Z7077,(R Z379 u6 6)⟩,⟨Z1325,Z5230,(R Z7741 u98 98),Z1325⟩,⟨(R (R Z2134 u73 73) u121 121),Z5765,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z6552 u98 98),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z622,(R Z4875 u127 127),(R Z7250 u98 98),Z622⟩,⟨Z1516,Z5356,Z1516,Z1516⟩,⟨Z2304,(R Z5871 u127 127),Z2304,Z2304⟩,⟨Z3325,(R (R Z6724 u6 6) u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4978 u127 127),Z7410,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5478,Z1723,Z1723⟩,⟨(R u48 Z2461 48),(R (R Z6080 u6 6) u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3521,Z6862,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z186,Z3825,(R (R Z6977 u6 6) u70 70),Z186⟩,⟨(R Z1093 u81 81),Z5128,Z7573,(R Z1093 u81 81)⟩,⟨Z1990,Z5658,Z1990,Z1990⟩,⟨Z2774,Z6348,Z2774,Z2774⟩⟩,⟨⟨Z499,Z4748,Z7102,Z499⟩,⟨(R (R Z1386 u25 25) u59 59),Z5263,(R Z7773 u122 122),(R (R Z1386 u25 25) u59 59)⟩,⟨(R (R Z2183 u98 98) u122 122),Z5794,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u57 Z3112 57),(R Z6590 u122 122),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z664,Z4916,(R Z7310 u98 98),Z664⟩,⟨(R u96 Z1556 96),Z5374,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,(R Z5990 u98 98),Z2338,Z2338⟩,⟨Z3388,Z6750,Z3388,Z3388⟩⟩,⟨⟨Z928,Z5007,(R Z7448 u98 98),Z928⟩,⟨Z1798,Z5513,Z1798,Z1798⟩,⟨(R u112 Z2478 112),Z6113,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3589,(R (R Z6892 u6 6) u70 70),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3647,(R (R Z6918 u6 6) u70 70),(R u1 Z38 1)⟩,⟨Z979,(R Z5046 u127 127),(R Z7479 u119 119),Z979⟩,⟨Z1852,(R Z5550 u127 127),Z1852,Z1852⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6172,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3876,(R (R Z7010 u6 6) u70 70),(R (R Z321 u3 3) u5 5)⟩,⟨Z1161,Z5185,Z7655,Z1161⟩,⟨(R u48 Z2035 48),Z5714,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,Z6416,Z2841,Z2841⟩⟩,⟨⟨Z544,Z4777,Z7140,Z544⟩,⟨(R u32 Z1431 32),Z5305,(R (R Z7837 u119 119) u122 122),(R u32 Z1431 32)⟩,⟨(R u123 Z2229 123),Z5832,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3182,(R Z6644 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R Z719 u70 70),(R Z4936 u127 127),(R Z7354 u98 98),(R Z719 u70 70)⟩,⟨(R u96 Z1603 96),Z5409,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R (R Z6038 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3443,(R Z6803 u122 122),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R (R (R Z6943 u6 6) u70 70) u122 122),(R u65 Z128 65)⟩,⟨Z1018,Z5070,Z7505,Z1018⟩,⟨Z1906,Z5573,Z1906,Z1906⟩,⟨Z2670,(R Z6221 u122 122),Z2670,Z2670⟩⟩,⟨⟨Z346,Z4068,(R (R Z7030 u6 6) u70 70),Z346⟩,⟨(R u32 Z1209 32),Z5211,(R Z7675 u122 122),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z5744,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2953 57),Z6476,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z591,(R Z4825 u127 127),(R Z7169 u119 119),Z591⟩,⟨Z1490,Z5337,Z1490,Z1490⟩,⟨(R u48 Z2261 48),Z5857,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6698 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z772,Z4957,(R Z7388 u119 119),Z772⟩,⟨(R u96 Z1646 96),Z5454,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6064 u6 6) u70 70) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3500,(R Z6847 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,Z3763,(R (R Z6963 u6 6) u70 70),Z174⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5097,(R Z7543 u122 122),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1953,Z5610,Z1953,Z1953⟩,⟨Z2734,Z6300,Z2734,Z2734⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4733,(R Z7085 u98 98),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1330 u25 25),Z5237,(R Z7747 u98 98),(R Z1330 u25 25)⟩,⟨Z2145,Z5771,Z2145,Z2145⟩,⟨Z3067,(R (R Z6560 u98 98) u122 122),Z3067,Z3067⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z4900 u127 127),(R Z7269 u122 122),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5360,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,Z5930,Z2314,Z2314⟩,⟨Z3331,(R (R (R Z6728 u6 6) u70 70) u122 122),Z3331,Z3331⟩⟩,⟨⟨Z900,Z4985,(R Z7424 u98 98),Z900⟩,⟨(R (R Z1735 u33 33) u50 50),Z5485,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R (R (R Z6086 u6 6) u70 70) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3528,Z6868,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z190,Z3829,(R (R (R Z6992 u6 6) u70 70) u98 98),Z190⟩,⟨Z1102,Z5139,(R Z7608 u119 119),Z1102⟩,⟨Z1997,Z5668,Z1997,Z1997⟩,⟨Z2779,(R Z6362 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z504,Z4754,Z7111,Z504⟩,⟨(R u123 Z1396 123),(R Z5267 u127 127),Z7781,(R u123 Z1396 123)⟩,⟨(R (R Z2187 u98 98) u122 122),Z5807,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3121,Z6604,Z3121,Z3121⟩⟩,⟨⟨(R Z669 u73 73),(R Z4920 u127 127),(R Z7316 u119 119),(R Z669 u73 73)⟩,⟨(R u96 Z1560 96),Z5378,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨Z3395,Z6757,Z3395,Z3395⟩⟩,⟨⟨(R Z932 u81 81),Z5016,Z7453,(R Z932 u81 81)⟩,⟨Z1809,(R Z5531 u127 127),Z1809,Z1809⟩,⟨(R u112 Z2482 112),Z6124,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3613,(R (R (R Z6898 u6 6) u70 70) u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3656,(R (R Z6927 u6 6) u70 70),(R u1 Z45 1)⟩,⟨(R Z986 u81 81),Z5057,(R Z7485 u119 119),(R Z986 u81 81)⟩,⟨(R Z1866 u98 98),Z5559,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6186,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z328,Z3880,(R (R Z7015 u6 6) u70 70),Z328⟩,⟨Z1168,(R Z5192 u127 127),Z7660,Z1168⟩,⟨(R u48 Z2044 48),Z5721,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,Z6428,Z2866,Z2866⟩⟩,⟨⟨Z557,Z4782,Z7147,Z557⟩,⟨(R u96 Z1445 96),(R Z5312 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2234 123),(R Z5837 u127 127),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R Z3206 u122 122),(R Z6662 u122 122),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z724,Z4940,(R Z7361 u98 98),Z724⟩,⟨(R u32 Z1628 32),Z5413,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R (R Z6044 u6 6) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3451,Z6820,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R (R (R Z6949 u6 6) u70 70) u98 98),Z141⟩,⟨Z1030,Z5074,(R Z7522 u98 98),Z1030⟩,⟨Z1919,Z5578,Z1919,Z1919⟩,⟨Z2674,Z6244,Z2674,Z2674⟩⟩,⟨⟨Z350,Z4160,Z7053,Z350⟩,⟨(R u32 Z1219 32),Z5215,Z7681,(R u32 Z1219 32)⟩,⟨Z2084,Z5748,Z2084,Z2084⟩,⟨Z2962,(R Z6534 u98 98),Z2962,Z2962⟩⟩,⟨⟨Z605,Z4849,Z7208,Z605⟩,⟨Z1500,Z5342,Z1500,Z1500⟩,⟨(R u112 Z2275 112),Z5863,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3317,(R (R Z6713 u6 6) u70 70),Z3317,Z3317⟩⟩,⟨⟨Z777,Z4969,(R Z7401 u98 98),Z777⟩,⟨(R u96 Z1651 96),Z5462,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R (R Z6070 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3506,(R Z6852 u119 119),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z178,Z3799,(R (R (R Z6967 u6 6) u70 70) u119 119),Z178⟩,⟨Z1076,Z5107,Z7551,Z1076⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z5624 u127 127),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2754,Z6320,Z2754,Z2754⟩⟩,⟨⟨Z475,Z4737,Z7089,Z475⟩,⟨(R u89 Z1338 89),Z5247,(R Z7753 u98 98),(R u89 Z1338 89)⟩,⟨Z2155,(R Z5778 u127 127),Z2155,Z2155⟩,⟨Z3078,Z6572,Z3078,Z3078⟩⟩,⟨⟨Z647,Z4906,(R Z7283 u119 119),Z647⟩,⟨(R u32 Z1532 32),Z5366,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,Z5960,Z2318,Z2318⟩,⟨Z3339,Z6735,Z3339,Z3339⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4995,Z7429,(R (R Z908 u17 17) u50 50)⟩,⟨Z1770,Z5499,Z1770,Z1770⟩,⟨(R u48 Z2469 48),(R (R (R Z6092 u6 6) u70 70) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3536,(R Z6874 u119 119),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3854,(R (R (R Z6996 u6 6) u70 70) u98 98),(R u65 Z231 65)⟩,⟨(R Z1121 u6 6),Z5144,Z7622,(R Z1121 u6 6)⟩,⟨Z2007,(R Z5692 u127 127),Z2007,Z2007⟩,⟨Z2783,Z6372,Z2783,Z2783⟩⟩,⟨⟨(R Z508 u73 73),Z4760,(R Z7115 u122 122),(R Z508 u73 73)⟩,⟨(R u89 Z1400 89),Z5272,(R (R Z7791 u119 119) u122 122),(R u89 Z1400 89)⟩,⟨Z2198,(R Z5813 u127 127),Z2198,Z2198⟩,⟨(R (R Z3152 u121 121) u127 127),(R Z6613 u119 119),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z678,Z4924,(R Z7322 u98 98),Z678⟩,⟨(R u32 Z1574 32),Z5386,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,(R Z6014 u119 119),Z2346,Z2346⟩,⟨Z3417,Z6770,Z3417,Z3417⟩⟩,⟨⟨Z941,Z5021,(R Z7457 u119 119),Z941⟩,⟨Z1814,Z5538,Z1814,Z1814⟩,⟨(R u112 Z2487 112),Z6140,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3617,(R (R Z6904 u6 6) u70 70),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R Z6910 u6 6) u70 70),(R u65 Z23 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5032,(R Z7470 u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z5543,Z1822,Z1822⟩,⟨(R u113 Z2513 113),Z6149,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R (R Z7002 u6 6) u70 70),(R u65 Z239 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5154,(R Z7646 u98 98),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2021,(R Z5704 u127 127),Z2021,Z2021⟩,⟨Z2796,(R Z6388 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z519,Z4768,(R Z7132 u98 98),Z519⟩,⟨Z1413,Z5287,(R Z7808 u119 119),Z1413⟩,⟨(R Z2214 u59 59),Z5823,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R Z3157 u121 121) u127 127),Z6628,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4929,Z7335,(R Z695 u6 6)⟩,⟨(R u32 Z1579 32),Z5394,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z6028,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3430,Z6786,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R (R (R Z6936 u6 6) u70 70) u98 98),(R u65 Z115 65)⟩,⟨Z992,Z5063,Z7493,Z992⟩,⟨(R (R Z1892 u33 33) u53 53),Z5564,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2647,Z6200,Z2647,Z2647⟩⟩,⟨⟨Z335,Z3886,(R (R Z7021 u6 6) u70 70),Z335⟩,⟨Z1188,Z5197,Z7667,Z1188⟩,⟨(R u112 Z2058 112),(R Z5731 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6448,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R Z562 u73 73),Z4803,(R Z7154 u119 119),(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z5327,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R Z5849 u127 127),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3233 u59 59),(R Z6676 u119 119),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z739,Z4945,Z7369,Z739⟩,⟨(R u32 Z1635 32),Z5420,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2390 112),(R (R Z6052 u6 6) u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3462,(R Z6825 u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3739,(R (R Z6954 u6 6) u70 70),Z159⟩,⟨(R Z1040 u88 88),Z5082,(R Z7530 u98 98),(R Z1040 u88 88)⟩,⟨Z1925,(R Z5583 u127 127),Z1925,Z1925⟩,⟨Z2680,(R Z6280 u119 119),Z2680,Z2680⟩⟩,⟨⟨Z372,Z4220,(R Z7072 u98 98),Z372⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5227,(R (R Z7737 u98 98) u119 119),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z5759,Z2110,Z2110⟩,⟨(R (R u123 (R Z3046 u121 121) 123) u127 127),(R Z6544 u98 98),(R (R u123 (R Z3046 u121 121) 123) u127 127),(R (R u123 (R Z3046 u121 121) 123) u127 127)⟩⟩,⟨⟨Z617,Z4861,Z7231,Z617⟩,⟨(R u89 Z1510 89),Z5349,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2286 112),(R Z5868 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3322,(R (R (R Z6721 u6 6) u70 70) u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4974,Z7406,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5473,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2456 48),(R (R Z6076 u6 6) u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3515,Z6858,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z183,Z3821,(R (R Z6974 u6 6) u70 70),Z183⟩,⟨(R Z1089 u81 81),Z5116,Z7569,(R Z1089 u81 81)⟩,⟨Z1980,Z5648,Z1980,Z1980⟩,⟨Z2769,Z6332,Z2769,Z2769⟩⟩,⟨⟨Z496,Z4743,Z7098,Z496⟩,⟨Z1368,Z5260,(R (R Z7767 u98 98) u122 122),Z1368⟩,⟨Z2162,(R Z5788 u127 127),Z2162,Z2162⟩,⟨Z3108,Z6580,Z3108,Z3108⟩⟩,⟨⟨Z658,Z4912,(R Z7303 u119 119),Z658⟩,⟨(R u96 Z1547 96),Z5371,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z5978,Z2332,Z2332⟩,⟨Z3359,Z6741,Z3359,Z3359⟩⟩,⟨⟨Z924,Z5002,(R Z7445 u98 98),Z924⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5507 u127 127),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6104,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3569,(R (R Z6888 u6 6) u70 70),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3642,(R (R (R Z6914 u6 6) u70 70) u122 122),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z970,Z5036,(R Z7475 u119 119),Z970⟩,⟨Z1843,Z5547,Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R Z6160 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z309,Z3873,(R (R (R Z7006 u6 6) u70 70) u122 122),Z309⟩,⟨(R (R Z1147 u70 70) u88 88),Z5178,Z7652,(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z2027 u119 119),Z5711,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6402,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4773,Z7137,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5298,(R Z7823 u119 119),(R u32 Z1424 32)⟩,⟨Z2224,Z5828,Z2224,Z2224⟩,⟨Z3165,(R Z6639 u119 119),Z3165,Z3165⟩⟩,⟨⟨Z707,Z4933,(R Z7339 u119 119),Z707⟩,⟨(R u96 Z1599 96),Z5404,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R (R Z6034 u6 6) u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,Z6798,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R (R Z6940 u6 6) u70 70),(R u65 Z125 65)⟩,⟨Z1014,Z5067,Z7500,Z1014⟩,⟨Z1899,Z5570,Z1899,Z1899⟩,⟨Z2664,Z6210,Z2664,Z2664⟩⟩,⟨⟨Z342,Z4052,(R (R Z7026 u6 6) u70 70),Z342⟩,⟨(R (R Z1198 u88 88) u119 119),Z5203,Z7672,(R (R Z1198 u88 88) u119 119)⟩,⟨(R u112 Z2067 112),Z5741,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2949 57),Z6468,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z586,Z4820,(R Z7160 u122 122),Z586⟩,⟨Z1486,Z5334,Z1486,Z1486⟩,⟨(R u48 Z2255 48),Z5853,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6688,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z749,Z4949,(R Z7380 u122 122),Z749⟩,⟨(R u32 Z1642 32),Z5427,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6061 u6 6) u70 70) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z6841 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3760,(R (R Z6959 u6 6) u70 70),(R Z165 u3 3)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5088,Z7538,(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1946 u6 6),(R Z5597 u127 127),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2724 113),Z6293,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z386,Z4536,(R Z7078 u119 119),Z386⟩,⟨Z1327,Z5231,(R Z7743 u98 98),Z1327⟩,⟨(R (R Z2135 u73 73) u121 121),Z5766,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R u123 Z3050 123) u127 127),(R (R Z6555 u98 98) u119 119),(R (R u123 Z3050 123) u127 127),(R (R u123 Z3050 123) u127 127)⟩⟩,⟨⟨Z628,Z4879,(R (R Z7254 u98 98) u122 122),Z628⟩,⟨Z1519,Z5357,Z1519,Z1519⟩,⟨Z2310,(R Z5872 u127 127),Z2310,Z2310⟩,⟨Z3326,(R (R Z6725 u6 6) u70 70),Z3326,Z3326⟩⟩,⟨⟨Z883,Z4979,(R Z7413 u98 98),Z883⟩,⟨Z1725,Z5479,Z1725,Z1725⟩,⟨(R u48 Z2462 48),(R (R Z6082 u6 6) u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3522,Z6863,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z187,Z3826,(R (R (R Z6978 u6 6) u70 70) u119 119),Z187⟩,⟨(R Z1094 u81 81),Z5133,(R Z7589 u98 98),(R Z1094 u81 81)⟩,⟨Z1991,Z5665,Z1991,Z1991⟩,⟨Z2775,Z6350,Z2775,Z2775⟩⟩,⟨⟨Z500,Z4749,(R Z7108 u98 98),Z500⟩,⟨(R u89 Z1388 89),Z5264,Z7775,(R u89 Z1388 89)⟩,⟨(R Z2184 u98 98),(R Z5795 u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3115,(R Z6592 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R Z665 u73 73),Z4917,Z7312,(R Z665 u73 73)⟩,⟨(R u96 Z1557 96),Z5375,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,(R Z5992 u98 98),Z2339,Z2339⟩,⟨Z3392,Z6752,Z3392,Z3392⟩⟩,⟨⟨Z929,Z5008,(R (R Z7449 u98 98) u119 119),Z929⟩,⟨Z1799,Z5516,Z1799,Z1799⟩,⟨(R u112 Z2479 112),Z6114,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3594,(R (R Z6894 u6 6) u70 70),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z6919 u6 6) u70 70),(R u1 Z39 1)⟩,⟨(R Z983 u81 81),(R Z5053 u127 127),(R Z7480 u122 122),(R Z983 u81 81)⟩,⟨Z1853,Z5553,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6177,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3877,(R (R Z7011 u6 6) u70 70),(R (R Z322 u3 3) u5 5)⟩,⟨Z1163,(R Z5186 u127 127),(R Z7656 u119 119),Z1163⟩,⟨(R u48 Z2038 48),Z5715,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2843,Z6420,Z2843,Z2843⟩⟩,⟨⟨Z545,Z4778,(R Z7142 u122 122),Z545⟩,⟨(R u32 Z1432 32),(R Z5306 u127 127),(R (R Z7843 u119 119) u122 122),(R u32 Z1432 32)⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨Z3184,Z6652,Z3184,Z3184⟩⟩,⟨⟨Z720,Z4937,(R Z7355 u98 98),Z720⟩,⟨(R u96 Z1604 96),Z5410,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R (R Z6040 u6 6) u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,Z6805,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R (R Z6945 u6 6) u70 70),(R u65 Z129 65)⟩,⟨Z1019,Z5071,(R Z7508 u119 119),Z1019⟩,⟨Z1911,Z5574,Z1911,Z1911⟩,⟨Z2671,(R Z6224 u122 122),Z2671,Z2671⟩⟩,⟨⟨Z347,Z4124,(R (R (R (R Z7031 u6 6) u70 70) u119 119) u122 122),Z347⟩,⟨(R u32 Z1210 32),Z5212,Z7677,(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z5745,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z2956 57),(R Z6480 u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z593,Z4828,(R Z7171 u122 122),Z593⟩,⟨(R u89 Z1497 89),Z5338,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2269 112),(R Z5859 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6700 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z773,Z4966,(R Z7394 u119 119),Z773⟩,⟨(R u96 Z1647 96),Z5455,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R (R Z6065 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3501,Z6848,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3764,(R (R Z6964 u6 6) u70 70),Z175⟩,⟨Z1070,Z5100,Z7545,Z1070⟩,⟨Z1958,Z5611,Z1958,Z1958⟩,⟨Z2748,Z6304,Z2748,Z2748⟩⟩,⟨⟨Z459,Z4734,Z7086,Z459⟩,⟨Z1333,Z5238,(R Z7749 u98 98),Z1333⟩,⟨Z2146,Z5774,Z2146,Z2146⟩,⟨(R Z3074 u59 59),(R Z6566 u98 98),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z4903 u127 127),Z7272,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),(R Z5362 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,(R Z5942 u122 122),Z2315,Z2315⟩,⟨Z3333,(R (R Z6730 u6 6) u70 70),Z3333,Z3333⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4992,Z7425,(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5486,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R (R Z6088 u6 6) u70 70) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3530,(R Z6870 u119 119),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z191,Z3830,(R (R (R Z6993 u6 6) u70 70) u98 98),Z191⟩,⟨(R Z1116 u6 6),Z5140,Z7611,(R Z1116 u6 6)⟩,⟨Z2001,Z5669,Z2001,Z2001⟩,⟨Z2780,(R Z6364 u98 98),Z2780,Z2780⟩⟩,⟨⟨Z505,Z4757,Z7112,Z505⟩,⟨(R u89 Z1397 89),Z5269,(R Z7784 u122 122),(R u89 Z1397 89)⟩,⟨(R (R Z2188 u98 98) u122 122),Z5809,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u57 Z3124 57),Z6608,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z670 u73 73),Z4921,(R Z7317 u122 122),(R Z670 u73 73)⟩,⟨(R u96 Z1561 96),Z5379,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2343,Z6004,Z2343,Z2343⟩,⟨Z3397,Z6765,Z3397,Z3397⟩⟩,⟨⟨(R Z933 u81 81),Z5018,Z7454,(R Z933 u81 81)⟩,⟨Z1810,Z5532,Z1810,Z1810⟩,⟨(R u112 Z2483 112),(R Z6130 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3614,(R (R Z6900 u6 6) u70 70),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3658,(R (R (R Z6928 u6 6) u70 70) u119 119),(R u65 Z63 65)⟩,⟨(R Z988 u81 81),Z5058,(R Z7487 u122 122),(R Z988 u81 81)⟩,⟨Z1869,Z5560,Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z6193 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z329,Z3881,(R (R Z7016 u6 6) u70 70),Z329⟩,⟨Z1172,Z5193,Z7661,Z1172⟩,⟨(R u48 Z2045 48),Z5727,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2878,Z6432,Z2878,Z2878⟩⟩,⟨⟨Z558,(R Z4783 u127 127),(R Z7148 u119 119),Z558⟩,⟨(R u96 Z1446 96),Z5313,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2235 123),Z5843,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3207 u122 122),(R Z6664 u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z735,Z4941,Z7362,Z735⟩,⟨(R u32 Z1630 32),(R Z5414 u127 127),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2385 112),(R (R Z6045 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,Z6821,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3710,(R (R Z6950 u6 6) u70 70),Z152⟩,⟨Z1031,Z5075,(R Z7523 u98 98),Z1031⟩,⟨Z1920,Z5579,Z1920,Z1920⟩,⟨Z2675,Z6248,Z2675,Z2675⟩⟩,⟨⟨Z351,Z4168,Z7054,Z351⟩,⟨(R u32 Z1221 32),Z5217,(R (R Z7682 u119 119) u122 122),(R u32 Z1221 32)⟩,⟨(R u57 Z2086 57),(R Z5749 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2965,(R Z6536 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z612,Z4854,(R Z7211 u119 119),Z612⟩,⟨(R u89 Z1503 89),Z5344,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2279 112),Z5864,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3318,(R (R Z6714 u6 6) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4970,Z7402,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),(R Z5463 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R (R Z6072 u6 6) u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3509,(R Z6853 u122 122),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z179,Z3800,(R (R (R Z6968 u6 6) u70 70) u122 122),Z179⟩,⟨Z1077,Z5110,(R (R Z7561 u119 119) u122 122),Z1077⟩,⟨(R Z1974 u70 70),Z5628,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6321,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z477,Z4738,(R Z7091 u119 119),Z477⟩,⟨(R u89 Z1339 89),Z5248,(R Z7758 u98 98),(R u89 Z1339 89)⟩,⟨Z2156,Z5779,Z2156,Z2156⟩,⟨(R u123 Z3087 123),Z6574,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z648,Z4907,(R (R Z7287 u119 119) u122 122),Z648⟩,⟨(R u32 Z1533 32),Z5367,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z5964,Z2326,Z2326⟩,⟨Z3341,Z6736,Z3341,Z3341⟩⟩,⟨⟨Z920,Z4996,(R Z7430 u119 119),Z920⟩,⟨(R (R Z1786 u33 33) u51 51),Z5501,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6097 u6 6) u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3540,(R (R Z6878 u119 119) u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R (R (R (R Z6997 u6 6) u70 70) u98 98) u119 119),(R u65 Z232 65)⟩,⟨Z1126,Z5145,(R Z7623 u119 119),Z1126⟩,⟨Z2010,(R Z5697 u127 127),Z2010,Z2010⟩,⟨Z2784,Z6373,Z2784,Z2784⟩⟩,⟨⟨(R Z509 u73 73),Z4761,Z7117,(R Z509 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5273,(R Z7793 u119 119),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2202,Z5814,Z2202,Z2202⟩,⟨(R (R Z3153 u121 121) u127 127),(R Z6616 u119 119),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z690,Z4925,Z7324,Z690⟩,⟨(R u32 Z1575 32),Z5388,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,(R Z6016 u119 119),Z2347,Z2347⟩,⟨Z3424,(R Z6775 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z5028 u127 127),(R Z7458 u122 122),(R (R Z957 u3 3) u17 17)⟩,⟨Z1815,Z5539,Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z6142,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R (R Z6905 u6 6) u70 70),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39266 ok39266)
