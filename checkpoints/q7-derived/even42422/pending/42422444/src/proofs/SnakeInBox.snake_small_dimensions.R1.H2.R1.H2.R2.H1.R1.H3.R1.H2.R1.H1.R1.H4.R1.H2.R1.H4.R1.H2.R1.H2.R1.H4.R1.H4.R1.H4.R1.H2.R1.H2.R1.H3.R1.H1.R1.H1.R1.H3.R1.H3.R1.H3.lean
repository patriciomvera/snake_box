import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s15006 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 891790796242845710) (lf 1138821) (lf 1138821)) (lf 1548473) (lf 69827243663455) (lf 9372080992216517935150)) (node (node (lf 5704687637) (lf 108856349179924) (lf 5704687637) (lf 5704687637)) (lf 114912858300615) (lf 3244331) (lf 76969169657868)) (node (node (lf 160532187676709) (lf 1107970178648277018) (lf 160532187676709) (lf 160532187676709)) (lf 6241820701) (lf 3277175) (lf 141298384797734)) (node (node (lf 12617973941) (lf 9224480033421971603530) (lf 12617973941) (lf 12617973941)) (lf 69826572574767) (lf 9371927859933582409756) (lf 909801896485994504))) (node (node (node (lf 756688309946753156) (lf 78073110609934) (lf 756688309946753156) (lf 756688309946753156)) (lf 1468220762757857351) (lf 3252619) (lf 8855355999663247949896)) (node (node (lf 1269787) (lf 1107994367903711252) (lf 1269787) (lf 1269787)) (lf 16174948497) (lf 3293509) (lf 1157516373229092878)) (node (node (lf 89464347826477860678582280) (lf 91264028917798) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14967038159) (lf 3539327) (lf 17247879236)) (node (lf 8120639541) (lf 66528306159669) (lf 8855419026968287068190) (lf 909804095509004300))) (node (node (node (lf 95117487743109) (lf 1125977980356329486) (lf 95117487743109) (lf 95117487743109)) (lf 114912455614601) (lf 3326223) (lf 9150666037728258162766)) (node (node (lf 981886983952629915) (lf 84669777608730) (lf 981886983952629915) (lf 981886983952629915)) (lf 1761479) (lf 3490133) (lf 17247272980)) (node (node (lf 103365905588364) (lf 7785185330) (lf 103365905588364) (lf 103365905588364)) (lf 2105561) (lf 7379409281792660979736) (lf 17247928424)) (node (lf 137451705696443) (lf 140204310192311) (lf 9298059825442386935848) (lf 76972793675788))) (node (node (node (lf 927828394321764490) (lf 3355738132) (lf 927828394321764490) (lf 927828394321764490)) (lf 1679437) (lf 3440927) (lf 141296371269640)) (node (node (lf 86441664369572614550798350) (lf 84670180376602) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1794139) (lf 3211631) (lf 141297579343898)) (node (node (lf 11879702701) (lf 135247849914418) (lf 11879702701) (lf 11879702701)) (lf 7449960523) (lf 6346391615862070296604) (lf 74769206771720)) (node (lf 4228243487) (lf 69827243696187) (lf 9371783754641110941742) (lf 909805195020632078)))) (node (node (node (node (lf 1122313) (lf 78073110495246) (lf 1122313) (lf 1122313)) (lf 1515681) (lf 9445881521099733975230) (lf 9150485879449511854132)) (node (node (lf 46732801187861) (lf 7785037844) (lf 46732801187861) (lf 46732801187861)) (lf 999913480378728646) (lf 3309875) (lf 141296639967244)) (node (node (lf 161631833489447) (lf 4563812388) (lf 161631833489447) (lf 161631833489447)) (lf 14832853197) (lf 3449251) (lf 1157560355305472038)) (node (lf 1499191) (lf 13503521126143666798638) (lf 8043555122140730982430) (lf 1125974681821003784))) (node (node (node (lf 9597722763) (lf 1107963581578117134) (lf 9597722763) (lf 9597722763)) (lf 118211393167559) (lf 3449251) (lf 9298086864632337252424)) (node (node (lf 3959660571) (lf 111058459639828) (lf 3959660571) (lf 3959660571)) (lf 1786068) (lf 3227975) (lf 88520216051726)) (node (node (lf 101166882300070) (lf 91267250143270) (lf 101166882300070) (lf 101166882300070)) (lf 761945) (lf 8043492064049366286352) (lf 108862456528966)) (node (lf 12416639129) (lf 68727329169461) (lf 7379481348182792060968) (lf 1125976880844013580))) (node (node (node (lf 7526974222789667537028) (lf 9224480000436622770190) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 118761216090248) (lf 3408153) (lf 9372081013107238862932)) (node (node (lf 51129237069837) (lf 747682203894595610) (lf 51129237069837) (lf 51129237069837)) (lf 5973385289) (lf 3514795) (lf 17247387668)) (node (node (lf 7449468943) (lf 108858631045170) (lf 7449468943) (lf 7449468943)) (lf 9445732885817342951584) (lf 7379481339386699038744) (lf 141303753916526)) (node (lf 4094124061) (lf 2039929) (lf 9298239969427482083368) (lf 1125976880844259340))) (node (node (node (lf 82209907429036952849072140) (lf 6979616788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 14027432139) (lf 3227941) (lf 891801246032773128)) (node (node (lf 8191210140627843104910) (lf 84670180524058) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16846135515) (lf 3342703) (lf 141298384551972)) (node (node (lf 3691421747) (lf 137447141654578) (lf 3691421747) (lf 3691421747)) (lf 876619) (lf 9371657643955939688476) (lf 909801896485748744)) (node (lf 17114325179) (lf 140204578660539) (lf 9371846805035894243374) (lf 1107963581577723918)))) (node (node (node (node (lf 1188989886728896521) (lf 7453232281387094294542) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 2105505) (lf 1056895) (lf 9372026952319524274228)) (node (node (lf 14362787998) (lf 6979878932) (lf 14362787998) (lf 14362787998)) (lf 999913480378695822) (lf 3408193) (lf 141296640311308)) (node (node (lf 12215189671) (lf 135247849472036) (lf 12215189671) (lf 12215189671)) (lf 14832803997) (lf 3309947) (lf 111061479538738)) (node (lf 16577388711) (lf 140753663295664) (lf 8043618172535514284062) (lf 639588116256112652))) (node (node (node (lf 13624270987) (lf 891790799330131982) (lf 13624270987) (lf 13624270987)) (lf 14362984647) (lf 3178761) (lf 9298239987019668127816)) (node (node (lf 6107160603) (lf 137447141654548) (lf 6107160603) (lf 6107160603)) (lf 12544308438262711230484) (lf 3162443) (lf 141296774479886)) (node (node (lf 163834346553388) (lf 891803993067012134) (lf 163834346553388) (lf 163834346553388)) (lf 1827033) (lf 7379517363785671557136) (lf 1157562556476244038)) (node (lf 1531963) (lf 69827109511255) (lf 8855220874082240544808) (lf 747674506507878412))) (node (node (node (lf 25840603766799) (lf 84666958954516) (lf 25840603766799) (lf 25840603766799)) (lf 1486246157188956235) (lf 3375389) (lf 9372081032898448162936)) (node (node (lf 85837127663781805736280076) (lf 747682207921127450) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8120901657) (lf 3228003) (lf 10805379092)) (node (node (lf 96768768655502) (lf 1126008766681628722) (lf 96768768655502) (lf 96768768655502)) (lf 66528037642281) (lf 7379535382582227583000) (lf 1157562559697469558)) (node (lf 4094009373) (lf 140754200232120) (lf 7600842279266732589100) (lf 9076707888363561631756))) (node (node (node (lf 97316510998665) (lf 91262820859924) (lf 97316510998665) (lf 97316510998665)) (lf 990906280989769868) (lf 3162407) (lf 88519813791752)) (node (node (lf 270361) (lf 891797395997245466) (lf 270361) (lf 270361)) (lf 14698504347) (lf 3482023) (lf 141300532297764)) (node (node (lf 7718002739) (lf 135247850012740) (lf 7718002739) (lf 7718002739)) (lf 16174915757) (lf 7379508363183486566428) (lf 693629111821877256)) (node (lf 516153) (lf 139654822838458) (lf 9150512897748741242926) (lf 7305604285601620901902)))) (node (node (node (node (lf 110511187370117) (lf 891790796242960398) (lf 110511187370117) (lf 110511187370117)) (lf 178126521434181) (lf 2105597) (lf 9371864826031473524794)) (node (node (lf 84628054252200188107194376) (lf 909835981346619412) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5436416017) (lf 3547567) (lf 88520215658510)) (node (node (lf 22542605918217) (lf 137447141310500) (lf 22542605918217) (lf 22542605918217)) (lf 6375989279) (lf 3473789) (lf 141304022384690)) (node (lf 3825655833) (lf 8255365235) (lf 8043681222930297585694) (lf 747674506507747340))) (node (node (node (lf 42333143965709) (lf 909805197436993550) (lf 42333143965709) (lf 42333143965709)) (lf 57729259987013) (lf 3326221) (lf 9371873843126332932172)) (node (node (lf 102814874558603) (lf 84665751076890) (lf 102814874558603) (lf 102814874558603)) (lf 1777879) (lf 3342667) (lf 1125988427059118094)) (node (node (lf 4094009381) (lf 108856349327410) (lf 4094009381) (lf 4094009381)) (lf 1810641) (lf 9371846788543219826704) (lf 1157560357721391178)) (node (lf 8254873651) (lf 13798705064518622036022) (lf 7822230227550390878248) (lf 747674507313201164))) (node (node (node (lf 1216014783430656015) (lf 84670180179988) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 981897982156300426) (lf 3490077) (lf 725156514947497992)) (node (node (lf 990895282853224588) (lf 891797393312727066) (lf 990895282853224588) (lf 990895282853224588)) (lf 14564368585) (lf 3178857) (lf 17247928340)) (node (node (lf 3288702993) (lf 1107996566926999602) (lf 3288702993) (lf 3288702993)) (lf 1621361844068098088) (lf 9298059816646293913624) (lf 639585917232857096)) (node (lf 9298010295745849426076) (lf 69827377979451) (lf 9371873825534146887724) (lf 693632409685622798))) (node (node (node (lf 417813) (lf 91266444738580) (lf 417813) (lf 417813)) (lf 43435743043599) (lf 3326247) (lf 725164211797442572)) (node (node (lf 1319065) (lf 84669778165786) (lf 1319065) (lf 1319065)) (lf 6241869909) (lf 3277173) (lf 17247928356)) (node (node (lf 64324987412517) (lf 1107994367904088134) (lf 64324987412517) (lf 64324987412517)) (lf 16980222125) (lf 9371864809538799108124) (lf 74773770305544)) (node (lf 1564861) (lf 16980599005) (lf 9150548926545760272430) (lf 693632415725469710))))) (node (node (node (node (node (lf 1130628) (lf 909805195020763150) (lf 1130628) (lf 1130628)) (lf 1548465) (lf 69827243663423) (lf 7379517383576880857140)) (node (node (lf 29139004497941) (lf 111055640870932) (lf 29139004497941) (lf 29139004497941)) (lf 114912858300559) (lf 3309867) (lf 88520081686540)) (node (node (lf 1368103) (lf 1125984577426194458) (lf 1368103) (lf 1368103)) (lf 8389369933) (lf 3309943) (lf 1157533967026012198)) (node (node (lf 1507509) (lf 137447141703790) (lf 1507509) (lf 1507509)) (lf 62129856700463) (lf 7379454321087469649950) (lf 74774173073416))) (node (node (node (lf 900803498022609028) (lf 1107963581577969678) (lf 900803498022609028) (lf 900803498022609028)) (lf 179225630408775) (lf 3318163) (lf 9371864833728054919240)) (node (node (lf 2080612379) (lf 1126008766681628692) (lf 2080612379) (lf 2080612379)) (lf 14698602709) (lf 3342661) (lf 78068681285646)) (node (node (lf 97318121824393) (lf 891803990382493734) (lf 97318121824393) (lf 97318121824393)) (lf 17114587351) (lf 7379382255796850196496) (lf 17247928388)) (node (lf 3825541145) (lf 64329148440629) (lf 9150566932148176764958) (lf 76972793430028))) (node (node (node (lf 95118293082253) (lf 78073111101454) (lf 95118293082253) (lf 95118293082253)) (lf 118761216090310) (lf 3408145) (lf 9298239990318203011150)) (node (node (lf 981886983952621706) (lf 84670180261914) (lf 981886983952621706) (lf 981886983952621706)) (lf 2023639) (lf 3539285) (lf 91270269943828)) (node (node (lf 1433647) (lf 135247849619506) (lf 1433647) (lf 1433647)) (lf 1777825) (lf 8043492068447412797464) (lf 141303753916520)) (node (lf 137451571470490) (lf 139654621749462) (lf 9371846801737359360040) (lf 76973196328972))) (node (node (node (lf 927837190414786698) (lf 4563697684) (lf 927837190414786698) (lf 927837190414786698)) (lf 51132458688581) (lf 3522847) (lf 1157516372826439688)) (node (node (lf 10551960982613844549646) (lf 1107970178647736346) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 67626072629275) (lf 3244399) (lf 88521021653018)) (node (node (lf 11879702697) (lf 137447141605426) (lf 11879702697) (lf 11879702697)) (lf 909419) (lf 6862900449926877265948) (lf 747672307484491784)) (node (lf 8523341855) (lf 69827243499579) (lf 7600959373956556062766) (lf 78072305057806)))) (node (node (node (node (lf 22541666230281) (lf 1107963581577854990) (lf 22541666230281) (lf 22541666230281)) (lf 2105529) (lf 1153061709118423230) (lf 9371864822732938641460)) (node (node (lf 12215107736) (lf 135247849472020) (lf 12215107736) (lf 12215107736)) (lf 8191291231262545068174) (lf 3506485) (lf 891801246301208588)) (node (node (lf 161631833538599) (lf 108856349179940) (lf 161631833538599) (lf 161631833538599)) (lf 14832853149) (lf 3187075) (lf 1157562554328760358)) (node (lf 65424633258023) (lf 13503584176538449985582) (lf 7379481342685233922078) (lf 891787499989942280))) (node (node (node (lf 10403029131) (lf 7453376396575170412558) (lf 10403029131) (lf 10403029131)) (lf 117661570236615) (lf 3482023) (lf 9371873840927309676616)) (node (node (lf 6107144219) (lf 1126010965704917012) (lf 6107144219) (lf 6107144219)) (lf 1786070) (lf 3260743) (lf 141296774184974)) (node (node (lf 101166882300040) (lf 1107976775717503014) (lf 101166882300040) (lf 101166882300040)) (lf 729169) (lf 7379454313390888255504) (lf 141300532576326)) (node (lf 16711622839) (lf 13724918087124272185396) (lf 7527055300772736909352) (lf 693631310845132812))) (node (node (node (lf 7527046286980976582794) (lf 84664811470868) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1663051) (lf 3424537) (lf 9298276037806919712880)) (node (node (lf 85835946946058649289785356) (lf 747682205102555162) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8120901717) (lf 3539297) (lf 10805084180)) (node (node (lf 61026049777679) (lf 108859033698354) (lf 61026049777679) (lf 61026049777679)) (lf 942187) (lf 7379508360984463310872) (lf 141304022384750)) (node (lf 4094074925) (lf 66528440393833) (lf 9372026945722454507560) (lf 76973599129612))) (node (node (node (lf 82209907429036952849072136) (lf 7382269972) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 114912724082829) (lf 3260709) (lf 1157533965012746248)) (node (node (lf 1318945) (lf 1107970178647883802) (lf 1318945) (lf 1318945)) (lf 14967070923) (lf 3375473) (lf 10804936740)) (node (node (lf 7717953587) (lf 135247850012722) (lf 7717953587) (lf 7717953587)) (lf 1974445) (lf 6641584557038233780252) (lf 74773770174472)) (node (lf 12819292335) (lf 139654890217690) (lf 8855355985369596788782) (lf 1125977980355641358)))) (node (node (node (node (lf 1188989886728962057) (lf 747675610448707598) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 9445588753034933305504) (lf 1056893) (lf 9372080995515052818484)) (node (node (lf 1253401) (lf 7785185300) (lf 1253401) (lf 1253401)) (lf 999912930287337614) (lf 3473729) (lf 1107974028415385612)) (node (node (lf 12215238823) (lf 137447141163044) (lf 12215238823) (lf 12215238823)) (lf 14832738461) (lf 3375485) (lf 10805477426)) (node (lf 1107989974287311014) (lf 7986913395) (lf 9371783745845017919518) (lf 639588120282644492))) (node (node (node (lf 13624369291) (lf 9076689875064563744782) (lf 13624369291) (lf 13624369291)) (lf 1646665) (lf 3211529) (lf 9372026963314640552008)) (node (node (lf 50031738740763) (lf 135247850012692) (lf 50031738740763) (lf 50031738740763)) (lf 14765719765) (lf 3195211) (lf 88520216395790)) (node (node (lf 163834346553390) (lf 909818391576526886) (lf 163834346553390) (lf 163834346553390)) (lf 1827025) (lf 7600959357463881646096) (lf 141300801011786)) (node (lf 4228341787) (lf 66528440148023) (lf 9150368779262130241576) (lf 76969169682444))) (node (node (node (lf 43432789811215) (lf 891797393312530452) (lf 43432789811215) (lf 43432789811215)) (lf 1486246157188972619) (lf 3391773) (lf 88520082333708)) (node (node (lf 85837127663781805736230924) (lf 747682208323780634) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14564384981) (lf 3260771) (lf 17247830036)) (node (node (lf 104465417232526) (lf 111057654333490) (lf 104465417232526) (lf 104465417232526)) (lf 62129453998121) (lf 7600959361861928157208) (lf 630578717978099720)) (node (lf 8389107741) (lf 2056315) (lf 8855220876281263800364) (lf 9224281840953506480140))) (node (node (node (lf 7674638256168252850312) (lf 91264028819476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1695823) (lf 3211559) (lf 1107974028146950152)) (node (node (lf 270353) (lf 891797396399898650) (lf 270353) (lf 270353)) (lf 16846119067) (lf 3506545) (lf 10805379108)) (node (node (lf 11289920815357227335731) (lf 137447141703748) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 2072781) (lf 8043618171436002656284) (lf 693629112761401352)) (node (lf 516145) (lf 14020102025499227619388) (lf 9298086850338686091310) (lf 7453178238191565750286)))) (node (node (node (node (lf 110512261111941) (lf 909805195020877838) (lf 110512261111941) (lf 110512261111941)) (lf 178126521466949) (lf 2105593) (lf 9150566947541339553850)) (node (node (lf 12416393353) (lf 108858631045140) (lf 12416393353) (lf 12416393353)) (lf 7583965201) (lf 3178821) (lf 88520215789582)) (node (node (lf 57727112241189) (lf 909835981346619428) (lf 57727112241189) (lf 57727112241189)) (lf 8523603999) (lf 3539325) (lf 141300532297796)) (node (lf 8120639543) (lf 7986896947) (lf 8043699237328807100446) (lf 76969169551372))) (node (node (node (lf 1207006484530069517) (lf 909805197839646734) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 40136939708425) (lf 3211535) (lf 9372026965513663807564)) (node (node (lf 120409073901723) (lf 84666959036442) (lf 120409073901723) (lf 120409073901723)) (lf 14564384967) (lf 3391821) (lf 88521021014036)) (node (node (lf 3020201997) (lf 111055641018418) (lf 3020201997) (lf 3020201997)) (lf 2105565) (lf 9371864802941729341456) (lf 1157562556744679498)) (node (lf 8254873627) (lf 140204444672215) (lf 7379517376979811090472) (lf 76970377756684))) (node (node (node (lf 1216014783430770703) (lf 1107970178647539732) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 113263389532298) (lf 3522845) (lf 725157614459142152)) (node (node (lf 1302559) (lf 909811792090644506) (lf 1302559) (lf 1302559)) (lf 16711885013) (lf 3211625) (lf 135250735710228)) (node (node (lf 3288670225) (lf 1126010965704917042) (lf 3288670225) (lf 3288670225)) (lf 1621357445551554600) (lf 9371846792941266337816) (lf 7305550239107557474312)) (node (lf 4228341815) (lf 68727732068411) (lf 7379508373079091216430) (lf 78067741655054))) (node (node (node (lf 417819) (lf 91267250044948) (lf 417819) (lf 417819)) (lf 61028197556239) (lf 3522857) (lf 88520081571852)) (node (node (lf 1319057) (lf 84670180818970) (lf 1319057) (lf 1319057)) (lf 6241869901) (lf 3309941) (lf 141303753916452)) (node (node (lf 64324987412501) (lf 1126008766682005574) (lf 64324987412501) (lf 64324987412501)) (lf 138554572898476) (lf 8855419025868775440412) (lf 1107960283042971656)) (node (lf 1564849) (lf 1153060609606779068) (lf 9371927869829187059758) (lf 747675606019506190))))) (node (node (node (node (node (lf 9463472261) (lf 78072305188878) (lf 9463472261) (lf 9463472261)) (lf 1548449) (lf 115457138711704186634616894) (lf 7379535397975390371892)) (node (node (lf 46731190542357) (lf 6979731476) (lf 46731190542357) (lf 46731190542357)) (lf 113813078204559) (lf 3326251) (lf 76974471397388)) (node (node (lf 1324087980348211239) (lf 91262820859940) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8389369885) (lf 3408249) (lf 141298385092646)) (node (node (lf 1540277) (lf 1126035154961088622) (lf 1540277) (lf 1540277)) (lf 69826438324303) (lf 8043537107742221467678) (lf 74774575726600))) (node (node (node (lf 900812294115631236) (lf 1125977980355887118) (lf 900812294115631236) (lf 900812294115631236)) (lf 179226167279687) (lf 3350935) (lf 8855365006862502707272)) (node (node (lf 32437673631771) (lf 111057654333460) (lf 32437673631771) (lf 32437673631771)) (lf 14631485652) (lf 3162439) (lf 88520215904270)) (node (node (lf 101716168335497) (lf 909818389160411174) (lf 101716168335497) (lf 101716168335497)) (lf 778333) (lf 7379400270195359711248) (lf 141304022384708)) (node (lf 8120639529) (lf 68727597867061) (lf 9298140884738121613342) (lf 76973598736396))) (node (node (node (lf 95118293049477) (lf 1125977980356378638) (lf 95118293049477) (lf 95118293049477)) (lf 114362699792520) (lf 3457297) (lf 9372062995410194464846)) (node (node (lf 15944730714125) (lf 1107970178647621658) (lf 15944730714125) (lf 15944730714125)) (lf 8120901719) (lf 3539291) (lf 141298384551956)) (node (node (lf 3154436111) (lf 137447141310514) (lf 3154436111) (lf 3154436111)) (lf 2105553) (lf 6641584554839210524696) (lf 141304022384744)) (node (lf 137451705688218) (lf 139654621749430) (lf 9371864816135868874792) (lf 76973598982156))) (node (node (node (lf 927837191354310794) (lf 108856349065236) (lf 927837191354310794) (lf 927837191354310794)) (lf 42336231399437) (lf 3178789) (lf 88519813251080)) (node (node (lf 10671579279) (lf 1125984577425653786) (lf 10671579279) (lf 10671579279)) (lf 12765696389844770185242) (lf 3285391) (lf 88521021751322)) (node (node (lf 16174686353) (lf 7785529394) (lf 16174686353) (lf 16174686353)) (lf 8255266891) (lf 7379409283991684235292) (lf 74770146295816)) (node (lf 12819325111) (lf 67627683373115) (lf 8855337970971087274030) (lf 78072707710990)))) (node (node (node (node (lf 40133852274697) (lf 1125977980355772430) (lf 40133852274697) (lf 40133852274697)) (lf 1450145) (lf 1153061708849987774) (lf 7822347327737772490804)) (node (node (lf 14362591384) (lf 137447141163028) (lf 14362591384) (lf 14362591384)) (lf 936862535504150670) (lf 3391803) (lf 1157533965281181708)) (node (node (lf 100617059377319) (lf 111055640870948) (lf 100617059377319) (lf 100617059377319)) (lf 14832804045) (lf 3219847) (lf 10805084210)) (node (lf 12416639143) (lf 13577380161132323012656) (lf 7379508364282998194206) (lf 9076689871766028861448))) (node (node (node (lf 13624254603) (lf 891790798524825614) (lf 13624254603) (lf 13624254603)) (lf 13826064583) (lf 3514795) (lf 9371900862525073948744)) (node (node (lf 50031738724379) (lf 135247849914388) (lf 50031738724379) (lf 50031738724379)) (lf 1744981) (lf 3293511) (lf 1157533965415399438)) (node (node (lf 7181033517) (lf 1125991174495420454) (lf 7181033517) (lf 7181033517)) (lf 106390194915959185433296928) (lf 7527046280379342618640) (lf 141300532625478)) (node (lf 16711622825) (lf 2023543) (lf 7600842277067709333544) (lf 6125012663782550487052))) (node (node (node (lf 7527046286980976582788) (lf 747682203089190932) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12175328519692063703115) (lf 3473689) (lf 9372063014101892137072)) (node (node (lf 85837127537679366701088780) (lf 7305658335394219212826) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 5973385241) (lf 3162467) (lf 108862456250388)) (node (node (lf 855780697969049742) (lf 108859436351538) (lf 855780697969049742) (lf 855780697969049742)) (lf 23757471850) (lf 7822230218754297856024) (lf 141303753916532)) (node (lf 4094074909) (lf 113643749955257345633878072) (lf 9372062974519473537064) (lf 891789699818504204))) (node (node (node (lf 82209907429036952849055752) (lf 135247849357332) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 14832738507) (lf 3309861) (lf 88519813693448)) (node (node (lf 270367) (lf 1125984577425801242) (lf 270367) (lf 270367)) (lf 16846151899) (lf 3441009) (lf 10805084196)) (node (node (lf 3959873587) (lf 137447141703730) (lf 3959873587) (lf 3959873587)) (lf 16980517069) (lf 7379454319987958022172) (lf 74774575480840)) (node (lf 12819226783) (lf 139654890217658) (lf 7822347324439237607470) (lf 693632410356760590)))) (node (node (node (node (lf 84122371432581) (lf 747675610851360782) (lf 84122371432581) (lf 84122371432581)) (lf 46734412161093) (lf 1056881) (lf 9150485882748046737466)) (node (node (lf 48932092846089) (lf 135247849619476) (lf 48932092846089) (lf 48932092846089)) (lf 7583965261) (lf 3506497) (lf 1157560353560641548)) (node (node (lf 1384489) (lf 7382532132) (lf 1384489) (lf 1384489)) (lf 6376087583) (lf 3391869) (lf 17247928370)) (node (lf 3825655861) (lf 8255348851) (lf 7600959365160463040542) (lf 9076437672385918910476))) (node (node (node (lf 1155085) (lf 9224263827654508593166) (lf 1155085) (lf 1155085)) (lf 44535120453701) (lf 3293449) (lf 9372062992111659581512)) (node (node (lf 6107389979) (lf 137447141703700) (lf 6107389979) (lf 6107389979)) (lf 1761367) (lf 3244363) (lf 88520216444942)) (node (node (lf 1417261) (lf 91266847932454) (lf 1417261) (lf 1417261)) (lf 2105567) (lf 7822320286348798918672) (lf 141300801060938)) (node (lf 8254906427) (lf 69826975031351) (lf 9371729708147047514152) (lf 76972793561100))) (node (node (node (lf 43433863553039) (lf 909811792090447892) (lf 43433863553039) (lf 43433863553039)) (lf 120410416455883) (lf 3440925) (lf 10805583892)) (node (node (lf 121506572230797) (lf 9076545766473557393434) (lf 121506572230797) (lf 121506572230797)) (lf 14564384969) (lf 3309923) (lf 17247879188)) (node (node (lf 104465350049934) (lf 111058056986674) (lf 104465350049934) (lf 104465350049934)) (lf 66527500509225) (lf 7822320290746845429784) (lf 639585915219591176)) (node (lf 12685107357) (lf 69827377979507) (lf 9371729710346070769708) (lf 76973599424524))) (node (node (node (lf 7674638256168252833928) (lf 891803990382395412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 44535523139655) (lf 3227943) (lf 725157614727577612)) (node (node (lf 1319071) (lf 9076689881661633511450) (lf 1319071) (lf 1319071)) (lf 138003407790235) (lf 3539313) (lf 17247830052)) (node (node (lf 33538661834789) (lf 1126035154961088580) (lf 33538661834789) (lf 33538661834789)) (lf 2072749) (lf 9371783744745506291740) (lf 747672307484622856)) (node (lf 499769) (lf 14020102025499227422780) (lf 9371873826633658515502) (lf 693632414920163342)))) (node (node (node (node (lf 110512261177481) (lf 78072305303566) (lf 110512261177481) (lf 110512261177481)) (lf 1630279) (lf 2105585) (lf 9298140900131284402234)) (node (node (lf 14563877001) (lf 108859033698324) (lf 14563877001) (lf 14563877001)) (lf 14027448525) (lf 3195205) (lf 141296773922830)) (node (node (lf 57727112241161) (lf 108859436351524) (lf 57727112241161) (lf 57727112241161)) (lf 17114587355) (lf 3359103) (lf 141300800766020)) (node (lf 3825639465) (lf 8255332403) (lf 8043708244528061857822) (lf 76970377510924))) (node (node (node (lf 1207006484530167821) (lf 78072708399118) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 57729259986953) (lf 3244303) (lf 9372062994310682837068)) (node (node (lf 837756402579759242) (lf 891797393312612378) (lf 837756402579759242) (lf 837756402579759242)) (lf 1827031) (lf 3457357) (lf 141297579147284)) (node (node (lf 11879686285) (lf 6979878962) (lf 11879686285) (lf 11879686285)) (lf 1810593) (lf 7379400274593406222360) (lf 17247879272)) (node (lf 94905178124558541550665754) (lf 140204444672183) (lf 8855337967672552390696) (lf 891789696731332620))) (node (node (node (lf 113810124955787) (lf 1125984577425457172) (lf 113810124955787) (lf 113810124955787)) (lf 119860459298954) (lf 3359007) (lf 88519813005320)) (node (node (lf 34636696870927) (lf 84669375070234) (lf 34636696870927) (lf 34636696870927)) (lf 14564368537) (lf 3309929) (lf 88521021095962)) (node (node (lf 7583703081) (lf 7382827058) (lf 7583703081) (lf 7583703081)) (lf 1621361843598065704) (lf 9371864807339775852568) (lf 639585920856735752)) (node (lf 4228341791) (lf 68727731871803) (lf 7600869301964008489006) (lf 78068681179150))) (node (node (node (lf 1946361877) (lf 1125991174495322132) (lf 1946361877) (lf 1946361877)) (lf 61028197523471) (lf 3162411) (lf 141296639705100)) (node (node (lf 160531650773029) (lf 1107970178648178714) (lf 160531650773029) (lf 160531650773029)) (lf 6241869853) (lf 3211639) (lf 137449758998564)) (node (node (lf 64324987297813) (lf 1126010965705211978) (lf 64324987297813) (lf 64324987297813)) (lf 62129856929871) (lf 9150566931048665137180) (lf 1125974681820889096)) (node (lf 1564833) (lf 2089087) (lf 9150666020136072118318) (lf 78068681310222))))) (node (node (node (node (node (lf 9396355205) (lf 78072707842062) (lf 9396355205) (lf 9396355205)) (lf 2105533) (lf 1153061709118619870) (lf 7822320306140008218676)) (node (node (lf 46732801155093) (lf 7382384660) (lf 46732801155093) (lf 46732801155093)) (lf 122609439694991) (lf 3277107) (lf 88520081833996)) (node (node (lf 161631296618535) (lf 1125991174495322148) (lf 161631296618535) (lf 161631296618535)) (lf 14832853205) (lf 3424633) (lf 141298385141798)) (node (node (lf 12617973941) (lf 1126035154961088628) (lf 12617973941) (lf 12617973941)) (lf 69826438094895) (lf 6862963501421172195358) (lf 1107960283043086344))) (node (node (node (lf 900812294652559497) (lf 78072708104206) (lf 900812294652559497) (lf 900812294652559497)) (lf 179226167328839) (lf 3416479) (lf 9150512912042392404040)) (node (node (lf 50029859676187) (lf 111058056986644) (lf 50029859676187) (lf 50029859676187)) (lf 1753300) (lf 3211591) (lf 78073983025166)) (node (node (lf 828759099802173576) (lf 91266444836902) (lf 828759099802173576) (lf 828759099802173576)) (lf 778329) (lf 7379409277394614468624) (lf 1157536168196784198)) (node (lf 8120639513) (lf 66528305913909) (lf 9371927861033094037534) (lf 1107962482066096140))) (node (node (node (lf 112710479093893) (lf 1125977980356427790) (lf 112710479093893) (lf 112710479093893)) (lf 118760746303624) (lf 3490065) (lf 9372081009808703979598)) (node (node (lf 51129237069845) (lf 1125984577425539098) (lf 51129237069845) (lf 51129237069845)) (lf 5973401625) (lf 3318163) (lf 10804936724)) (node (node (lf 7449468967) (lf 909835981346619442) (lf 7449468967) (lf 7449468967)) (lf 1712289) (lf 7379454317788934766616) (lf 17247928430)) (node (lf 4094124085) (lf 136356019486902) (lf 9150666016837537234984) (lf 1107962482066341900))) (node (node (node (lf 9346855575561) (lf 111055640756244) (lf 9346855575561) (lf 9346855575561)) (lf 12249052440094493458444) (lf 3195173) (lf 141296371531784)) (node (node (lf 14966579343) (lf 84669375217690) (lf 14966579343) (lf 14966579343)) (lf 14832853195) (lf 3309935) (lf 1157562553523453978)) (node (node (lf 32439284441139) (lf 135247849963570) (lf 32439284441139) (lf 32439284441139)) (lf 1007723) (lf 8043492070646436053020) (lf 891787497707831304)) (node (lf 12819325103) (lf 114248139087094465260372026) (lf 9150485876150976970798) (lf 78073110364174)))) (node (node (node (node (lf 40134926082057) (lf 7305658328797149446158) (lf 40134926082057) (lf 40134926082057)) (lf 2105521) (lf 2105473) (lf 9150539922645040398388)) (node (node (lf 14362787992) (lf 111055641018388) (lf 14362787992) (lf 14362787992)) (lf 999913480378728590) (lf 3350935) (lf 141296640262156)) (node (node (lf 11678318759) (lf 7382384676) (lf 11678318759) (lf 11678318759)) (lf 16980353237) (lf 3244411) (lf 108862456250418)) (node (lf 12819292327) (lf 13577380161131920359472) (lf 8043600158137004769310) (lf 74774576168968))) (node (node (node (lf 10403045515) (lf 891790798927478798) (lf 10403045515) (lf 10403045515)) (lf 14362935495) (lf 3547567) (lf 8855419050058031251528)) (node (node (lf 3959676955) (lf 7785529364) (lf 3959676955) (lf 3959676955)) (lf 64327135043605) (lf 3342663) (lf 88520216346638)) (node (node (lf 163834346455084) (lf 91266847637542) (lf 163834346455084) (lf 163834346455084)) (lf 1827037) (lf 7379481334988652527632) (lf 141300532674630)) (node (lf 16711622809) (lf 66528440377431) (lf 7895990182247599030312) (lf 693631311784656908))) (node (node (node (lf 1171471) (lf 84665750994964) (lf 1171471) (lf 1171471)) (lf 1486246156383649867) (lf 3490073) (lf 9372081028500401651824)) (node (node (lf 85837127663781805736280084) (lf 747682207518474266) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5973286937) (lf 3195235) (lf 111061479538708)) (node (node (lf 104465417232550) (lf 1107994367903711282) (lf 104465417232550) (lf 104465417232550)) (lf 66528037642313) (lf 7379517368183718068248) (lf 141304022384756)) (node (lf 8389107765) (lf 1153058410315055288) (lf 9372080988917983051816) (lf 909804097925365772))) (node (node (node (lf 79724190736521) (lf 137447141048340) (lf 79724190736521) (lf 79724190736521)) (lf 13758980237) (lf 3326245) (lf 141296371826696)) (node (node (lf 270365) (lf 891797395594592282) (lf 270365) (lf 270365)) (lf 16846119115) (lf 3457393) (lf 17247535140)) (node (node (lf 7717969971) (lf 1126035154961088562) (lf 7717969971) (lf 7717969971)) (lf 16980517037) (lf 7379481341585722294300) (lf 1107960283042840584)) (node (lf 516157) (lf 138555311210682) (lf 8855364992568851546158) (lf 693632411296284686)))) (node (node (node (node (lf 92919001325701) (lf 78069889384462) (lf 92919001325701) (lf 92919001325701)) (lf 178125984563269) (lf 2105599) (lf 8043699252721969889338)) (node (node (lf 10330573028833030774804) (lf 137447141310484) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 5436448785) (lf 3522881) (lf 1157562552583929868)) (node (node (lf 26940786663461) (lf 135247849619492) (lf 26940786663461) (lf 26940786663461)) (lf 8523604055) (lf 3416479) (lf 141303753916466)) (node (lf 3825655849) (lf 7852679219) (lf 7822320294045380313118) (lf 76968230027276))) (node (node (node (lf 24740957921293) (lf 909805197034340366) (lf 24740957921293) (lf 24740957921293)) (lf 48933166964805) (lf 3293453) (lf 9372081006510169096264)) (node (node (lf 120407194837147) (lf 747682203089272858) (lf 120407194837147) (lf 120407194837147)) (lf 14564384967) (lf 3293515) (lf 141296774578190)) (node (node (lf 3288703013) (lf 1125991174495911974) (lf 3288703013) (lf 3288703013)) (lf 1826977) (lf 8043681215233716191248) (lf 111061479882826)) (node (lf 3959840795) (lf 13798732086666477846582) (lf 7379508369780556333096) (lf 76973598867468))) (node (node (node (lf 43433863667727) (lf 84669374873620) (lf 43433863667727) (lf 43433863667727)) (lf 119860593524939) (lf 3473693) (lf 17247928353)) (node (node (lf 990895282853224602) (lf 84666959151130) (lf 990895282853224602) (lf 990895282853224602)) (lf 16711885015) (lf 3342691) (lf 10805477396)) (node (node (lf 3288719377) (lf 111058459639858) (lf 3288719377) (lf 3288719377)) (lf 1621361844068098120) (lf 8043681219631762702360) (lf 639585916293333000)) (node (lf 16980091067) (lf 69827377979483) (lf 8855364991469339918380) (lf 1107962482066833420))) (node (node (node (lf 221205) (lf 909818389160312852) (lf 221205) (lf 221205)) (lf 61028197556295) (lf 3309863) (lf 88520081440780)) (node (node (lf 1319069) (lf 9224263834251578359834) (lf 1319069) (lf 1319069)) (lf 9224371956933029609626) (lf 3178869) (lf 17247879204)) (node (node (lf 29140480991253) (lf 1107994367903989830) (lf 29140480991253) (lf 29140480991253)) (lf 1679533) (lf 8043699236229295472668) (lf 74770146426888)) (node (lf 96718788214909369626001440) (lf 14020102025498824769596) (lf 8855401021365870575662) (lf 693632415322816526)))) (node (node (node (node (lf 110512261243017) (lf 78072707956750) (lf 110512261243017) (lf 110512261243017)) (lf 1468220762757857351) (lf 3187075) (lf 9371927876426256826426)) (node (node (lf 972878685320454280) (lf 108859436351508) (lf 972878685320454280) (lf 972878685320454280)) (lf 14027448521) (lf 3227973) (lf 747686058359308302)) (node (node (lf 57727112224777) (lf 1126035154961088548) (lf 57727112224777) (lf 57727112224777)) (lf 14967070879) (lf 3383707) (lf 17247830084)) (node (lf 3825639449) (lf 68727597867123) (lf 8043744273325080887326) (lf 891789696731086860))) (node (node (node (lf 86321394720901) (lf 78073111052302) (lf 86321394720901) (lf 86321394720901)) (lf 57729259970569) (lf 3293455) (lf 9372081008709192351820)) (node (node (lf 981871590655615114) (lf 84669374955546) (lf 981871590655615114) (lf 981871590655615114)) (lf 16577650887) (lf 3424597) (lf 10804822036)) (node (node (lf 12684992653) (lf 7382532146) (lf 12684992653) (lf 12684992653)) (lf 1777873) (lf 8043483061248158040088) (lf 10805477480)) (node (lf 104466222637210) (lf 136905775308983) (lf 9150485872852442087464) (lf 909804095509250060))) (node (node (node (lf 783713206245908618) (lf 91262015537172) (lf 783713206245908618) (lf 783713206245908618)) (lf 119860593516682) (lf 3408159) (lf 88519813136392)) (node (node (lf 10551960982613844549658) (lf 84669777723418) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 16711884953) (lf 3342697) (lf 88521021210650)) (node (node (lf 7583703057) (lf 7785480242) (lf 7583703057) (lf 7583703057)) (lf 8255299691) (lf 9372080980121890029592) (lf 639585921259388936)) (node (lf 8523341883) (lf 69827243696219) (lf 8855274920576303972398) (lf 891790796242714638))) (node (node (node (lf 3557007381) (lf 4563812372) (lf 3557007381) (lf 3557007381)) (lf 61029271330831) (lf 3195179) (lf 747686058225090572)) (node (node (lf 160532187643941) (lf 84670180868122) (lf 160532187643941) (lf 160532187643941)) (lf 6241820749) (lf 3252619) (lf 141304022384676)) (node (node (lf 93091568025198314593337364) (lf 1126010965705261130) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 69826572574799) (lf 9298140883638609985564) (lf 891787497708077064)) (node (lf 2105535) (lf 69827243729007) (lf 9372062977818008420398) (lf 78069889269774))))))
set_option maxRecDepth 524288 in
private def p15006 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xffc2e7c4ff09c60e2a2e6c6450be20e04320457586c6268a28ac41d0836106428a438f8902089a1a9c41b082e13041c7857506a618d22d7c41d083616ba2e5c35106a6179a2e4c5fd0b620d542f245c585e20aaa2e1c0e5012116be2fc85af06a217da267c4cf1351134e269834c8b032724084457986d2106420b85f50be60f641eb89ba8aeb106c20b838f0b9915a61ff838a8abf107420d85f10bde0d3c2f1455d81ca019229dc4b30716138628684e08a67274408544d789ae0d3228fc4cf0699146615a82268a2b192c2e483550c61141e1cc839d0e2d007e1f183dd003d0f6e1f083db003d1416130825089fb174c1bf85d089cf08e410b4387870e0e0c2604463869a269411144278bc618ac1c086248543015429942479372139a0b2c2a102ca01ca122c245067e091a06cc0f701b1074e0e983f4853f0b54190829f06910b9606f82e5084e118a0e8c0ef03a200dc06944f382f205f44404259805a096223cc479021101160228218810f0504138837a803f141420c84170836194426083410676083c1058207030e13cc30983510b9e04ac00f84fd0566157c04386488a0b106420b841b0ca2130431b834f09e71d0437a8419082e082c10384f289fb106420b820b040e1b640c386c10c2605e436444f38da6061c0be8612899313cc223c4c9088d13be0af829b00d113ae160808c88b3132422c40b389d616042ba80b30ad113ae2758593014e187a276c4ed037606dc38c44ed8dce06e437044eb815a02942d344c5837604c2225c5090895130620e84170832193c20d864d0416081c0c086f90c2110b621684c0889f1324227445d888a112411c845393121c12224c703028e1cb2222c721028e1c02217c03100050e96395873304ee1cf2108c2110cce1c6c11e871e871f107420b838f069e0e921c7c41d082e0e3c319442b88561112213c42f0989103e27583f78a3e11721f9c50d09f90846333823f04210f360168002874b0d542e5438f86a2170a108c23b0e55073e4f980fe836b082c09581a1800a000a0aec9a5069901d64d58152803b0d14108820f003a01d206bc34d1382093a021c04308321074504837a8173085c022c9f301f9010e0228419083a105c20d863d0c7e18ec207833b0422081c01a804300120574335860b039e06843a08657069e0d4431185c5003a14ec0af829b00da110c22284270856145424983f707e607dc18281b50af2035c05c861882bb106c20b863d0832057431f41a588a6145c22440438836105c31e84190c7e010c0aec3a50cd6182a021c417041e082c09585c5083210741bd841b082e18f431f863b081e06940ae8351079a010c2bc830503a614141fb832b0a320e3c214c42b09dd0f3620d84170c7a107431d835102ba069420783410422082c29d829b071e13b42148507079a0b4404f855c808b106420e837b082e082c1038a091416001402281870c15282e20d84170c7a107431d834f13d6188a022c41b082e18f40d084190c7e0e9420783410422082c50480450af2027c28282d10ab928261078207028119ae1058207030d199e3358667047219ba23dc42f08f5281e0198002940b0894501c219140326bc25249ff82be0a6c1c7450583a60c141e683f70a0a27f628b851493f7266409849f9890a04224f9c46d0943131c250401b8036000a37cc3a50df227cc36c49f7842e126e1a6849b13eb142c26649f382ee1c524f8c02f018527be07280be93db00ac00149eb868a0d0400282488a5b099409d80670a5910c6285843093d3106420b89cf87d60bcc35e447988f2273c11249e7858208c24f2c02f0005278e0be8100817302e400149978d0e1a2410946bf8d821afc1094491892207da2cac34d132e04ba02ac59500aa014c2c545958b2a01442f144cb885e132a376c6c50195147628f851c8cfb1bbc37682128cf719f433d82128dfb1bf437f82128d8b11640fb842d09291b0e36186c5042507960f281be887710ec28684b28a23131c2884473869a11cc08349e180b610f425449df932212ca4eec05b08ea10f627f843c8c8f145c229464389fe143a256c41d0832105c32383810c85120626384ac8843108424049db828a04ca4ecc0ff090b270c2384425884a12124ebc3691377094c4dd813293ab042c4e9c42508f1274623c8227139f109425749cd8a1a10ea4dec9bd069912d627f84b488df109423749cb938611f24c6c363131927261a6847388e6143426749c7823603fa4e2c14b021526b620d841713591af635e86e100ee1b224e1c50b08c927064ca84b4890f139424349bf80de00a403149bd89aa26e412944d189a226a220fc4b1096a107c21084650936134407f821b07460d324d8c9b1042d26ee24189b9898e12da211c4b7069a108c26a45c7883a106c20b85cd0b8e0e042d949b784ee094c11389b5894e12ca4d9c251043626c625889af8a16126a02ec41b082e0afc1e14019868a0d0419a821104160b041178231011e0244147805d0006006404f49ad85860f0a4d5c029000526a61c9834c934f0d3411389a5899e129e28684a68903120409849a3869a265c09949a189fe12024cfc421133b13441a6499b85820aaa4c6c98d13330d344cbc481132b13fc268499388fe26462868472931f051c1b18132931b051c099498b828e042a4c4c1470e791af603c807b0d79) (q (ReplayFast.packedGroup 6 0x1cf437b87210e5a08e4020873506d2107420c8747017209841bd8135084e086415682a7056a19ac236834d07460402213c419082e127c25089a1069a04c41ca81b107da1d2a05cc3690832105c10b849f094212d41a68497072a0b841f5874a810f107420c83450676083c10380868083107420c820f040e010410f814106f609841d7873d0dee02e41e2c11b022a043c38343af840e083c0a08341068a090c20e8417036a0a541a9813b04ab095427e85d486a7083c105820703fe1bd433e82390de10a56107820b040e07fc347868d0472265a12ac387083a105c2eb83810bb102e6390872d0e7a1bdc348813b047202e210fc02d04de096a0dac41d082e109c1c385e506fe17a2020c335068a0a44139841d0832105c107820700820a5408a8353036a05041bd825507d6087c34686f10e5e0ebc398421f843e1d1434786f5075e1d02181c13b0999087e107820b040e07fc18183c5043e265a1e2c21f0e461c941d7c36302760e542664303841e082c10381ff043e19f20dac0310369087e11c841b082e085c24e84a709b2087c1ae82b507860f141d78302878b085c251846f0df61d3418183a101fd0d4e20d84170e421cb439e87470472085c24e84a709b2087c1ae82b507960f0c3a44295808209cc08782950892110c1a9872b08a60f142d5435386820d14121841d0b520d4c22e83810b790a560208273052a1126390872d0e7a111611c84ba852b0cd41a282910682090c14a8041021e09cc22184450e56114c1e24295883a1064107820706f60a540a043c586c609cc20c841704aa0fac1e287450e860ffc27786010bf613a41ee8425026511161a08345048616a422e8445089212ee31982228887043c1a083450486010420e8419082e1c0438287030b520d4c11c85f907020954317851507ae1882181c36313ed010619a8345052200c420e84190682083c103826106f605041218041036a0a56221810f09760c0c14a44bb8dd21bd437b81470b51110e037810f052a1984374811d0de90a5614a866f0236198a14ac119023e1c12020c41d083209841bd820f040e092c0188141036a0a540208002852b00d41a083450486013c14a82110607001401241b5841e06d214ac41d083216f42e0852b052a0c0c27182670976110a36cc6d900f21c524f9c30705ed1aae0f680e88d531aa4355834886b30f2c1ac49f184ee093a4eec233045d272e15a89c1855a0a9a4ddc2b5136b0bcc15549b1924201ec46549a9924601e443a49a7826a04c24d2c279049d193e32784b8933f1094274499584ee094c4c4c2e105560ad4324404d855a0aa2025c04d0002012a0d5c1ab079d243e16082a690d708cc08a80b88843108423446f983120eda376c90f00f221aa373c90b0dc301e443246c9933a0d3425a84a104a20b8436446d3856a0892364c2a9055a086a076c31501d91b0617982a88d7b09cc4f342ed858208ba174c2e905da0d22335c4810449199e05f80f701aa0d2232bc43f090512664ce84990981194621c84a28c9f1094097464d823203f2325c149025d192613b82268c8b0b84129410b828a042a0aec15d044919060bc81008c7f26740a289a1025d17be08c84728abb08e41124517847a0892286c189022a0442285c3cb0755142607c80f5011913e608f80fc893326844e1849889ef044c0888143022a04bc278c9cb01f913964d8824e898f109424cc0fd091f04bc208c1150286043a202c3cb0a3e0fcc1dc42e584f2089a076c0ed05c903be07786ec83a700cc2f740f38826074a068c0ef01a1033e07780ce819703bc06540cd81de0332069c0ef01a503c6208840480db03cc036406981e601a204cc0f10131025e078809687eb104c1fa438d882a0e3222dc49908b510e62478438886f131c21b4435898e10d225ec4f1097912fe28484be8977145c25d448d8a2e123226dc4e509f1136628684da8867143421944d58a1613da24ac50b09b10d3626a834c83ef12540fb4493892607da277c3ff06be0e2a06fc0ed01bd038607680e080d703cc03540e381da038a271c0f309dd132e20a89fe895b0e1c256407381f601ca1c8c41d0721125e1b48250813f03e404f43d188360f42206c41708190f3e20d83ce81d303d4074440b882e102a204c4170811101e20b840687f710641fd416581f60592196c1f7065a132c24b433383ee126424b429382360422146c02f0ab907ee1a6899509c505561498333051905460a881fb02a918ae2538466899b119407e44c1899a0d321c2c38506fa1302211c42304a60b8431f82aa8a230d844de434f8836105c2608645069e18aa25bc3e70a2212da31fc2b5134d18f64da82528c7708e431bca03044518ce50082168c630d7c1b287348c4b03944f84623800a27b2310c3eb0e150f1620d8417078a0f0c0c482b50a65110624784408c3f2774085443f898e10fa30cc3cb0771184e08e81088bdf0bc412f45cb8832172620b85b385de0faa280c4e50a010d4620e841b0b5a17c41a885ee85eb0bd435e45a9883617242e585b3069e16a2308c2270c17129c23f45f9883a010c1c086208bef0404232c34d13ea1192213c41d082e109a2e7c5cf095113fe27f84e28a1f0d7c1cc83ff0a1d17d64c8849c8bcf126c10d45e385c626f22e9c36505c6094a287c3e7133e143a2e4c41d083617222e8c4a906be) (ReplayFast.packedGroup 6 0x1cac1a083450486106c20c86270c521cf41cf801c850b01041d2401f935a007a103c369040d082e08d80fd090a041a0a7c9d309bd018e00c8143083a10641b484d701ae1094031401f803e27a43a7801f13d21d4410580190286107420c839307960da44ce851f134213641f9812f06ba0d5c09a811506f6098406b874b029e0dfc37c420b8082007c4f4873a840f193c127401f803e021e00c82070082083c0ff800302a600a40434207808227ac043414f841e07fc088814e803f007c36c405d8082021a00fc3950082106c20b801f0e720f2c31a83ff0e69007e1b3834d09ae26e421283670032050c20e8419025e04cc09a801f0a0a0dea020c5cb00820d9c02e83850e95017610580410b960d9c1a7820b00820d2c2e58731003a1d2a020c2950b960174105828506a60d041a28243069e1c641cb84c1135e01041e58751069a1204398841b082e1b4c1e14041840e07fc0e0841b0c2a13b401982f1008209721a9c5cb0e890a5602e8395050a082c00c8143083a10641ac837b04c209bc26089af042e0a541a9813b0b290d6602e8395003204d40a18594867708e4231428580ba00640a1841d08320cec1bd813505090cee377805d0032050c137868902760a1614285cb0e490a161ca83670b2909561af834c8417006410781ff02a60a144f340b986c604ba02ec0b90032082c19d82550e8e0d7c1398143133a13fc277805c8677082c13980b90e461cbc3a0823906ce095423142f58902088a105c019041e07fc0a980b90e8e0d7c391803104b60984105822d0466085c250834d0732017602e874c84ab0e7438a420b81721d1c1af87230032050c39787410472085c24f84a113420d341ed81328173172c3a7404184c2085a00ec36308c5006620c84170082006400e874706c601743a6820b133a268427f80b9050a095422184490e9d09561398285088613ba105c419082e0e642d9874e803b010400e820b00ba1d22105c25506c6082a12ac041003a12b2105c0410032082c20c8417072a16cc22e420b8416010400e84c11386095407e811502360174087870884ab082c0208019003a107420c813502760dec137805d0d2900761c9820b0032107420c801d078a095426b846f01fa04d409d837b04de1a4212ac419082e0d9c3a582f507d5010e23680fc803b0d8c1c980190082130426984950a02010c00e83cb09460a1419d8113021e062408a83b707020d6200ec0190082052422986b1021e0a1410f801c80870e4c105899d09fe135c2128019041e081c02183ed043e0504347813b04a90fb620c841704e613bc224874480870e4c105899d09fe135c2128019083a10641e5804309de0fb4097813502760dec137869687db10642e480188417010400c8419082e083c105820703fe1bdc1b184bb0df60e4c26b899d084a13fc37a83cb0086128c142869d029204cc27781b107da1bf21d8c3930c310e1e0a5810686a30ab44874019882e10644e780190dfe0e1c020841d0836105c107820b0e8a109c3858129028e046c2d485b10b8e16d41bf835104520f0c2d783b10ea1109e1c380190e4a1bfc39d83630082107420c810f022a1d3c22e834d0982126425089c3026a03fc213837a88bb0e4c22e442784c2035c10d83a70085107e0a38106870f006420c84170e6a1d2c39083ed07d606c417086f706d20f141c3813509e204c21c3c41d08320dec1308747083e094200cc63100321cd439080b904e61bdc1e28427026a0e1c36a442781fa11b42138468878b0f1439e4387883a10641bd8261049e12c44d7821b055e1d1a05cc9e70081018e09781350171006e24d821880330f4c10381ff0382006425d86310e2e1ce428381b9070e018a00cc041075a021c00c834506820cd410581ff0326043c4f382c1051e08bc014801b0491117602e875080c7018c22e44bb80ba0102256c05d0e850e1e1c3845c8947010c20e841b082e173222ec34d1372135c212841d0832035c1298261003e269c1bd442793722684129801f0261018e20e8417084e178200ec031050a018c00e822c8887052435b442786fe177a1eac36901ad0ebe4fc80fc867705240a386a084ab107420b8254836b051c2ca40b984c20dea021c387083a106c20b85fd06fe17fa020c345066a01041448341048602e40da80430e661c9c11c871c808702e41a0834504860cd40208289036a0d8c108841d08361064021826106f604d41d7827707aa1c7c1328295137e0cec09785f30be21d044d0839f13390f561a0834504860cd40208289017206d4108855f07aa0cea1d7c341068a090c19a8041051202e40da82110e561c6c221855f04ca09ec14a89bf0d59010e1a0834504860cd40208289017206d41b182110832105c021834f075e26fc19d8427089304cc0d883ec884f106420b84831372125c17083ea86770d041a28243066a010414480b9036a0cec0a484430d5208e435843af81720d1419a804105120eba1a7c7310e4a08e43a2404386820d14121833500820a2405c81b50422107419d834f084e110c2bc827b0d5a26fc138804306fe17aa221c341068a090c19a8041051202e40da821102920f54356442786820d14121833500820a2405c81b5042209dc11c857902921ac41eac9bf010d0d3e1a0834504860d8c38d871f04ee157c1a7824f095a12d41ea899c8173))) (q (ReplayFast.packedGroup 6 0xa52066c13b01f9032e11c815c817b05241b18388814f0d2c1bf409594060882044c25d053a097a042c00113dd020e1b1834c80fb0a7417482ab07720aa2029c0051355014624280fc804f03d407c84ea80170d0c07d80f7067a03e400585250a46009c04282b30a69009e07d80f50016149c07c852301ee149400081fd0a12009c151853506020b34045805100fa020c06f86bb063602f40298538810703ec07a852701ee028c292407d88be1184323844b01a607d404b405387820c72028c1ef03e20692013c0fb01ea149c07b8525017e14dc05386ba8017009c00280010412081410681fd00fa197432a86cb0d7e014c005805101120ca417e8301039e01140cf81cd02b2020c05180cb01dd020e07a80f90b32020c2cb40898002009c002807d00a6014404480cd01ea0d0c19e82cd0566165a044c001004e001403e805300a2197400586cb040a082410681fd0d7e195407a80eb01ee03e4044832706560b3404a8219039e011424e81cd02b20744046808b1322114422b845903120fdc21581f701c601a40f180dd020a1aec36180bf017a0644151831d0c5902260008027000a01f402980510cba002c04440518cba002c10480f501ee083407c856d024e084407b80f50aca03ec02f80510add0336013800500fa1974029800b040a0824106865501ea03ac0448583024e1124086858b02ae1b1c0c0807b0b1a0334065819f039a1b12044c205041208340fe86bf01ea03e405180cd0196114422a808d07ee112c15a80df012e0c640cf80ff08ce129c11082c10d99014e07a80f701f214f42a080a300a50146028869880a703e407b853d00fa000407a86bb017e02241808052811303e407a855501070a8c046405381ea03dc000807d0d7602fc1798209040a0cf407c8053030e0fec2a583a90ab1014e156807d01f203dc29e80cd08ae10ac22a84bf08a20fdc35d80f50a820004158832706560a9c02980e103e601a2029c0f501ee02fc17880f90a820cdc1a3804f00a6154c160828a80fb01f400080f901ea150407b853d010602fc2ab80a700f21b7a041c0f901ee14f410480f5040a02341518555011206042a5407d80fa01e4386407d80fa000401380050886002c041820901ee08140ad86648887020c10480f501ee083407c849f0ada049c10880f701ea1594041820901f6081402f856f00a21a940adc18102ee15c2041c20901f603d407b820d01f2197c005808b010615942b68127021a017c221856e810703e407a865f0116002c10480fb041a020c0ad85b70b1a049c086805f0bb6110e028869a82b708241028180804f19dc0ad80fb01ee009c03e8524804f11740ad84630cee1a1c10480fb040a08340fe80f908a61964013867b093e110c086844888a719dc229815a834b0694069445380fa114a231c0fb01f2045400580270cb1056e07c845d08f2153c0c880f901ee14f407a85410946154407d852308ba11e42a784630a9204342a3815b0d06126432981fd0d260e6c04682b5063a156c16081e30d160894255848702e601ec03c81cd033a03ba251c00101ea03dc0d880a5017a19e224fc0850106073a231c00101f603d4231449981f203d42a0800101ee02fc2ab80a70cf1117622e80fb01f2009c32c8479093203d4046820903fa0b0c0c9449981f603e42dd854f001614c223cc0f501f211e222ec67f01ea03e422e84798312022a231c14300a2017c33a445d822a03d407c808d056a0b0423c868a88a7002410480fb01ee083407c85250a7a002c2b6844308920434093444981f203d4045444381ee03d42b280fb0a4a000402f856f00a219d221dc23f047219a2213c23f07960864213835c861700bc0728625017a0c2c06c41e186c227c2071c05103c2038a16cc2d905a608ba213c4a109b910860c7811287d30fa4204c40904f609f44a3440992aa09e44a543e9903e206413b881a863b0c741f4840886270c4c06c406780ce004220ec949047624f220dc1ad025510661fe83f087870f0c1ae441785de0aaa1f6c27b04a50f6e13d82530876016a1ebc2af04310f160e080bc8787120426e43b985a60c8619082008127129c2198991044a004c08482b50126062404743b785de09721d9c991094e08941d9810883570efc0d543b585860a9a16fc1ad07a106560ed81950921034618289fd0c8e0fd40dd80d0835f0b7c0d7809e829f04741ae814f0211032e0f881ef019606960d28096869315142dc80850ad50c2617782a885d30c2418682a880330064333429f80320ba2109c019053d080600c8348838b006410941c3837206ec4274185838607e40e24183830a08040c143a5876a0e2a1cfc60b04450e16130838184e6096a14ac2950b4907ee0fd838a86ff10840804359894213ea0e7c1cf04310d5e2bb859b014a185a1a9c2f3017d02b62b08589015a161a1a7c42b08ad0d1626c83f306ba14341dc4341823a041a19ac1bb02650bb60dc89a2852b1874052857e850b0b8c0dd89d68423043404540d784ca035a107c4ef073207ea0ffc03305e20972043c3d70b2501d626a84c080bb062c299401f8236041a00cc019003e08cc1764019803e006410781ff04220174002807480c705f407f40418276278a00fc285003e09cc043822c803f010400f8733050a1d04031839309590a160208345066a0a2400f82850e82) (q (ReplayFast.packedGroup 6 0xb74148808d011e087c0c7818d01d226d431180b70176012c130812d0bcd012e0258071027e0712025c37507f6012c1018072806f043416182b901e600dc0ec82b305d20c44187807107220dec09a810103e211b44e184a10982086411c883706c220f201bc1550c1a0fa401b81f50c4601ec0fb40f3858600b40cf81a1054609140fa81f101e6181a096c0ef00f204b2038c13d00960dec0388164840f0cbc19882b283b30ce419f82b2827f04fc0ec41f78fe61fdc13b87f083eb09143038239047e1d6a0f8c833105e20b41b184d31062136c05641cf907620fc1b480ca83931f7c09680cb0fc505861538161055506ce03c87e083570b040ccc99b054e0b640b0418183220442086c10d0fce05dc4104161860e0aca078c0f10ff9041616183c681e708ec3ae40f180f21f6a077c369103503ae4e189af09aa03fc10c83550755032606482ad01d603bc421883b06c20d3424089b901e2243c41840f186c20ab413b864904460ad410a8161054903be1a882af025a0abc15680ef069a120415382b50fbe19243f040ef855a20e441782a7069a0aa415a848113720b84112821504a103ae1a880c701d603bc157884306be211a077c7e506be1faa075c2ad054e0ad41568157069a120401682a905ce0bac17882b9040209ac12d827301d6089c3f840eb80f60ad41398227103103760798808819303741b181050191037606480eb10720da408240c981d603bc0648181039e03ac07780c9030203c41a68481133a12d44ca80dc830320440d5880e8193032440a40ef900e1a6c4018361069a12844dc80ef1002201404c8757000a27b43f68181101a266c17089bd04e608b411882d504820a7a0c0c6bd0ba503be1b0834d090209dc1118239100903ae0d981f703020664016834d0bce1284130821903e2096c11982e705d60a0407586b5039103ae0c08199005a03ac2f3826104b60a040f882eb05ce0edc0ff84d708de26744d0820703ea046c0778063056e1a6410042078d72080415b80ee81d700b435980ea839307241004199833207de063836306ce21120ccc02d033226741a685e713421284130821903fe0edc0fb87f103e620d20fbc239108207d63fa81f38376263a0ccc02d105e0d342508219047606843af4181805a1a7c0c08199101e03ae1a685e7094203aa0d9c02d0d3606cc1a684a103e6086c075c26103e2096c17382eb0502080415b80ea83e70d34250802d100206843ab81ef84760862064c843105e20f40648179103d073e1b080dd1055072615d822e83670d8c40341ab86c206661a684a1043208e44094195860e0c3412e418186c620520b0c2e1049905661b4825282af1ad41578698829b20c415787de825b0da43f0412784762812086c17902fa1f72082c34d09420b0407540f3855e1f6a03ec2ef076e01f412f40f1905620c441683690236135c23780630fbd03be1a684a101d7277410c40e381fe0e9c1ae40e1823605e407f40dd906e046c11c80dd008a0864096849a81bb08e400f85f50431034e11c801a81a306e409840c9823608e40e740c785de067a060c39303dd006601580188167071c0ca40ad8726142a034c15f00d102ae14d8180814b0da412740a385ae06aa04cc23f0431021e13e814b0a6501a614d806909920602036c191022500e60b0814c806f20b441e8277106d0036060800d016a003406080ab0182003407a80f70162158a006c0f7001a15cc06080f501dd003606080a3006e00e40d9800c807303ec07a80c10146029429480f7082a104c0fa85a506da0dbc2cd804b0072194a01bc0fb01ea030405180a50a52057c0fa80f702b20dac056400d81ea030405180a50392037407580f7040a0cf40068327058e0b442cf80e3021a055c0598333024e0f4c1fd80d2801b03d406080a3014a037407b800d0332069c2c780e300da02cc01b81f301c2034c07985130a3a021c18b859f077e0412043c0f1075a041201bc205067a0fc41fd400d81f603d406080a3014a14a40e480dd068603ac1a38493092207dc25e8429089e00342cc80d1006e021c19680c70132002412440878182028c05280f50b320d1c1068087071a0e440fa4087864a013c07a80c10146029407d8529066e03dc1a381fd04fe16741478291049608a42cf83170166102c1f783730b3600e4133403781d6028c0e4849101a20ccc28d8493085603ec07a80c1014a14a419b80f703fa03240348325006e00e4056835706f207cc1fa83d30816021a068c0fb01ea030405180a50a52072407b829705360d5c0fa836d06e207cc056803701a10326249832d0856032403440a3818203d4051859083eb03d407b857b014a1682071c0c101c6186a0f9c0c101ea03dc14a40e381ea03dc07141f1805a09720f7c3cb0689078e09d85f6836b0d8c0da41d186be083a0d2c2c30555068e4cf838a8303057c1c640c181ea03dc06081810dbd067e016826f04b9060607a80f70182057603c86ba82b709ec0a48206810f021c1ee83d90b4d021e0438590801b113c22382cf0019055e1a180f503460b7c2c241278686082429080f1075a0f3a086c33703fa0eec2064105868608241e7406d866e07f41de840c801b003414c8099018a01b2077c0af0acd038e2be80a50b45038605283050b49037607a80f701f2150c052853e81a703d407b83e307b2) (ReplayFast.packedGroup 6 0x8ec3da86230ef108261028369069907f60fe8203800201e410181791151081624084a104020892101c00110cd080615a89c1043103e64da80f90d8107f60b581d103f309940fac3690d91069e09d89fa8027047c009416584ee0bd40fa4157890212841118385042d02ae28f8165094e055a04bc1491345004e07f8465023e08f407f8467094e10cc26c82250446004c008835b06ba0b140d3809706fa02ac214844c83a300040e8819480030bc400082aa83a30da403c889100f2074428f83f3098213544e1889310c605e407f8115023621cc0608111112a07c60c480ad13960ec20e8c39b072e07140bf897081830b0c06083b4838b0e741cb8972837f01e443141ad872e11920d4c39d073625d20cac079111d0006178803300020aa2090c1210995061e0fc820302a5057603d807710e1053e04289e4828309dc0a389d6826b01ec03b8860823b217c08e8868825f046c3b1412b883a08f411f8938824b01e442e412382fa1e6a046c1b5110d00e6046809105ba00e207dc0e5011903e615682b5039503a6091812501d103de07b878502fa1d9207bc17902ee1db2025c9d1020d0006000804a80fb000403e40f580020802074c001038903060c88111078e027e0d682db07a100e60d4809e806b0afc4da402184ee174a00cc2e1001b099424b400b89720292001c11901fd000600180210002006434140018042003410281fd000206fc07a80f7025d000619e8347007200d4138800b0042003400180fb01ea03dc10281fd037e1c4438686eb0d4a02fc296826502760004074866480af12ac28083b08073008400680f501ee08140fe81bf029e02fa013c03913b50086170800301ea03e413582f10e220da401086a5011a0ad4001802703e21c3a011c99904b9008601780208007000c01380568007009c01180030a120ad409a800104ce0b84060400380460b8419b80f5040a0cf40fe80f90256023415a8003032a07040a081350181050619b8205067a0c2c21782f682570504011c26b01ea03dc05f80f90412022c0fe808d0586064c017820d0046054c087402381ea03dc05f800101f603e4013820902ba008c106812a82bb0d0c1a38242829f08140fe8033037d04d6178815c818304d403c80c10d9d0506179826a826b01e434c412f805e02fa096c14903a104a613d81490ad103061b481f080af01e4366405586d204ba024c3cb029d00e64c9810a804303d407b820503fa0d4c1e2400f86c6192a005c28106ee08341028141006a0d0c10480fb01ee0d1c19e80f907a200840248005025609241598187001600e4379873f0cda1b440be82af0a9a003c1a44039841208140c380f701f208fc32f86710cba015c0be860f06aa0d22010c20d040a050401580210dc601dc3684021826a083410281410502000401580550686082407d834701f200e41568285046609241218021022a04a407e846708d2268409682af054e0ad415f80c10db504b639b86e506d204b43894285841208140c3834307a203ec10680f9004604ac02b86e500ee1b5a02bc2af0cba047c11f85b7074e16fa022c145041500e609a820d040a05041408001005600a402a8343066e03ec07a834701f2023415a80270586090c145802300ae011410c811f0072127433880c10ce5015602a86dc85031c3403c86ca80ab01ec375403983fa00e402a869f0d5e047432d405581f603d402a427f828a041a135c26b02bb01ec0ae426b8d8e01dc36f4057887619b411d872880ab0154135852f00ae149a135c0fb01ea0a82133c33701f603d41a3828900c100661a1833701ea08141a381fd001a00640df40e981f603e4074426181320d6405641cb847228120b1c2651365044e08881630225066e0dd81b911710656015802d05ed05fe16189b48103046c11c8445044618dc25284af05fe270c24a89d301fe0d7408481cb03360b2c1d38169010205fc245842d0561012e0ca804a84bf1384277404b85a6012a128c26504a108a60a389d5016d084e114821284bb0d9c262406f86ce0cd2012c00500de009206dc05b05c206c406d80c280cf08fc08f806684b7046c1d742538316042a126c17d045d078e1b181e284830d841b2896884630c8c203413d827a0fc2117c2af015908b60a481328457051c142422987360e744c24221904a0e5441041e983d2103210fc2330455085641183991049084e4b3839912d108460bd891c841f116c2614207828a007a0fbc36104f626f20fac3610699014608d814700a107c613c863d05c90196139806483cb194401e41d784e614620e7c11b01990146028801e839304ec27b416582ca13020c6c1770f490486090847b09e906164f0822282cb26bc273415784c20e04111414d887a016a09fc8ed036e251209ec3fd071504b60db813081c7047c07140f38476088a074c02310d6008206ec23b07ad03261978339051101a6034835a81770b4c1594073886a11b201bc183006e06ac03940b786c6135a039c2ad01ba053415382a9056a01cc0e780dd055a0a9c1548073056a0abc0e44073829a055c10f82f105ce0bbc1098073030a043405d82af107e02dc42340bb8fc61fac05bc23903761812044c3c107e20fac0eb81e480e71f6415787f8806f06ac01b407183b20062025c25f01120c8201bc0c901e200dc15582a702c20c1c0ec82070686)))) (q (q (ReplayFast.packedGroup 6 0x23640d68056834709dc222410986ca051c13b810903460f841f2838b048e05620d1c277028e0d940a0813307be068a084c14706ca268c4de83e303f5027603c88528093099427340198032232c02488bb11ce046c4758189053a0da411788e8803301240c48019118a235447e811b021211dc24084a1013a06ac47a40198092006414e40d384ca1b2200cc019031208a446988cf07260da41a6824f13720ad415582a705c20ab40ac80d3003609cc10f88cc845306240d5836904520e4c47d88f304720a4c10284768453147c4c88293045223e2117c3930b0100660c488b7117e230c1418369051a093c268851f0fda0ad425a89910c261dc402982ab00321eaa024c1ab009223d446288d511d623f4471823912020386102817908da271a024c1ab009222dc46688cb119e23244698179045e2132024c2a5053a012415183690a3e135c26084a708de26bc02b809d011f004c46e405791de23cc07088d8809322fc45e88c31172062c02480570ee20ad404742b38fde1dcc02987ae855f004c47042a58026235a151c39b07262382150c1190b01037624d80dc853b0a7446d4099813217d41a0429f87420d7214ec07910a90a5e32482770b9d0a1e45c807910950a0e4628393118509b613b80d684d301dc44141c38376070c0be88e084c3239403b888c84070a0c14340e7857a039c01c41e183c206dc0dd895083c323640dc88f683bb0ed41618202814b09840f0402786d2051408580270c3e11dc0ee89b902b20a5c05240f584da09a407a413f827e06ec0dc88d683cb079410b425d902e0514490423f827611bc26341fb86c207ea083c013020e1eca02bc0570ab9041e0d5810681c712544e1823f023e038c213424d8c56145a083c0130f8a041c12680130f8d093614e801304ba1ef411c820509f609343cd41078182041c00987b8820f0974083811b053e1f34084811b08e2270c031879e853f0974083829308ee1204250809d04ba041c14984711386046c3e580630f39041e083825d80261f02083c013020e1ee2117c25d06b208ba083c013053a062408d87c50f7a08e40838467093a03fc10c83a707860272083c991020e136425382390aba088c1ae835b056a0f241d98383078e1f5a14ec0130f750a6e1568a04853309f4308820c852f0bec0764295806601f2047c08f02c103362368483019a104402a4005800a0f32147c399016d0a364e4810a851709ec0a489d6850f0a1c07a42898cae0162142c9a104190a060d8841881230644048426b823e03fa127c393080908b61b089b6842309ec127411186ce0442106c363045904161cd810483d302dc212800e831b1e6403b87ac82f707a44a684f31215048e0bd818d02461eca05cc13b0171047603c811c8167076c05941e983d205dc10641e984222192097c32303d10476097826b023909c613e812c84af0bbc12b417b831a05ec0bc879684bf0d7c116814904be11fa055c239015502e620f8993017109ae08c811f10f1099e471807910b504be3b5812f0ec106363db818d0f89098625984a70c91097611c83d684030bbc4cd40ad806201f203ac39300ea02b204ec23904021572047c2b9013a023a06cc14f0c4a075406c41af811e06bc1e34255836e275a0ebc28d03ae170a127c3610a7609261b083ec838f0d841ed41bd863e1aaa0ccc2bf0331059e1cc82548167071c0b380b3091a06f2122c239018709e411140bf818602fc0ea83128487003c13e839e80ab04ec02a40b9828e02e2112c27b06c2099412741fd83a2007c0b589d883e305bc0b5824283a3046c0b4c51f098226444e181690211063e13284e482230e7417640eb8586105a009c0eb002601e403d8859109606ac0bc885310ae08e4102846d09f6140c07f811502362134060811103e2216a0b9c421031e07b4045416982d203fa075c07b002601e44284049847e0122009c00103a201e40d58013115222641cb80eb056a26d415382ad115622941b380d281d701e4000801311520e5c0d5889903fa074443388a504720814112846d0912140c25280ff01d603e408a811b055a21dc1da8172841308141a640d1827603420b9c11103120ec40b981b9130107d61ce839712fd028e13c84228027091400982c3136a028c0e8807903ea22d41cb820883eb028c0e88079073a0d940fa42458146074403c839b04130da40fac34d0d920814132823904761dac31187a2802707440fa8265014607f403c88b30f4e0e5c311886d115a004c3b741f583a201e4459839703e904161ce8397130d028e05181ab020a074403c81ab03f21e7a024c18b009104161ce839b072e25ec0bf8978814706ac03c889f072e01e40d5889f014609240c4862303fa06ac0e88079020a21d406081110226106c0c187671142091444d823f07961822082c1890c4607f40d581d100f2062c10480ff08da11ac25084db020a0ab41da88a0820b0eac1e481050f1a02644bb424983561b82051c1ab00f2219403c81ab113e188c0fe81ab03a201e412488750182060c3b388a1048a226c11f82610796180c156860901460a9a124c6230412090e4fc80fe8413046c08c878a83fb06ac03c81fd041208360bc889e841306ac4324203855a0aac17089b283fb080c0fe816b03a208340bc820904721f5411d82390c461e3a106c20303fa05ac0e882090472) (q (ReplayFast.packedGroup 6 0x1fec084880c835f0b840d2419383220b0c0d740438376010a0adc77b01970e740dc83ff008502f613e80bc803708e406589cb0035036e124827b0292036c1064131827609940ad409b827604c200ac0e5005e279407d85c3013600540c981eb00bd06c64f9803981ca00e2032c9a3137a050c03241a186d20d9c4ad40bb936a0bcc360801f81760fe400f419587320e6c4ad417f924a01e443b417586ce0d8c4be416f8376083201ac035110505b603c886682d701e4454416980f2229a092c07b0249025e1af809682bf01ec46340978372025a020c3670081052e10a839b073a212209ec07910dd04ce4b2839512d104be1ce8397108d04b608280b8825305240e341218732251208ec1b9034d046e0698790817302e41ca839312dd02e64b5839912d902d60dc828a814f0d9c094408782be0482030c91504be245a028c3690bc5011613d812c808308fc26b400d810e0104022807b0032003408182f3136a1b0415a804b00c2188c08e4045808a0104043807b00320bcc4cd807911350116022811b0082003404380a6808b01440228041010e02d444c40a780f6029a05ac99b05e602ce03d8018808b010408d83690089014603c80418082003404380510236029c020805101660034043824d04d2099c02980770472046c3b280110126119c24e89c704320e8c44440b3801a021c0e7813b08ce096c10584a70312050c0eb801900ee046c05c8886814f006417989b50d820ad40304051801a021c442807100a1027e179804b0d81014603b8018808301040288087058226d400c809980ee221a028c94b00830034043804100320bcc4da86c1028e095c028813b13360ab40468099127101060068281028e014409d8077008102363de80530efd0106440804105821d94153887f055a0262038c9b50d820b4c17980e5057a01c40254061805e03944f2814f009600fc02f828d00c101d617986c100a6012e0a7831101b101160f881688083014c3cd40358f7e01044ab402784e603ca00fc3eb025e0fba006c01f010e023400c8027036600d400689b5056a01141cd82c3105101161b4834d09021924413400d806a021c0468019003e009c0d9800d136a1b0415a82ad140a08ec03c86230ea90036006839b008a05fc3ca4045827605c40b580a6801b0da403c834d001a12044da82b50c921e4a01ac087011a006400f80270366080401a836900f207443f1400d86d2135c1a6843908de12844dc800c806b0e6c03c80350fd1009e0228087011a006400f807506d2051400f8087011a00641e9804b00f2087c01389b511360afc4564075832a051401580790d820ab4452809903421da2022c01f00f20112025c11b03f9009e13c802706d205140b7816d1345011600f8087011a006402287a106d226d4161821f0f4d011600f8087011a00640a28045114a015423f848308fa264421b84a11372270c129800d02fe2252006c13b04ca0034080803d0436085c17c817902ea033c164820f0561007e043808d0032007c40e86c1055a26d407782b50236207c0288147026e01d415f881907d2012a03ac81f056a1a9c35183d3104620841c9824f00ea02cc4c6401f816a021c04680190296046c081815106d2051400f847308e211d44e189a109fe03fc1418133036204f41d183a1006a0fa40aa85ad0bda027c2f84283828a007c23a84ff134211c44e18369023611cc09981b1027a0e4c031888a827b2594179827b0279052e4da82c312ba25844af814b04af0b044a440b5810e023400c881b12a602d423b8481136a0ad416089470aba24ea103c0f70201038613b836101c100de1c98036840301e43ef408d80ee0234141414b86c2052c267408d80f6021c046826903b309e404e408d810e062c4cd82e100ee2214443888302360234124418b80ee220204ec145013a273402d80af0162275a04ec36908fe12cc04e89da8297052c13c84a71322138417283a5138902d61038952813b02d40ac408d93be0e1a043c0ad013a023403e80330fda01f4019808d040222f417782ab056a22e416188c50316021c460409d826a0236056808d043a0bbc15582a9057a03d40ec8290811b0a54100808d013a023410088d881eb105c12b82b9057a03d2023c9e5008e053a0abc23b02ad0236063808c851b09cc0a1804a850701ec3ee428180ee2212133c0770f35093603b887e848b01dc3b24127882e0c2415a82ad024d0236075808c847b01ec03b87dc811b01ec03b888911161e6c1c9813b011905961b181470bdd011609d8044823f09dc2884069847a0592008c369069a120426084950862047c11e801102ca0c0c0618068845f0e2c170828083f70d840fd42298316009a10fc39b03160a320dac13b0369081611d80e0811f093427c4019811e030400c41ad896a1912047c08f04cd038e08f846d09ba0a7c135408f854a0a740d583690546147c25384c1050e034c04782af01c6004c46c82450565066613c80f280870d9425b81588033010c00c820511960664466829d11a209dc0d6829c840b010c46741fb84ee0d344de8481131106b611c836901c3088c31b84a9055a12d432282a8810301e442c40578102015c4814081872a0e5c4724057873a2382021c2a5050e06ac14e808f008623fc47888df04720382021c11b06c2015c11c8277040a0204021405791e6) (ReplayFast.packedGroup 6 0x56425984a70f0a005e0958222802300c400880530042001c1b4834d0942017c00b811e802300840188007002a007c04580108043001c018824b00e202ca003c007017200c41258007034206ac0108949005e02340d580d3127100be0d5890b09ae11bc0bd826a80430054018824b000e068402c8019005e014c1a684a11372017c0108963128a01243e4402f849606841a6802f137200840084059800e00c402c8053049606841a684a10102017e4ae87c3009224fa02cc031000e0054040801192ba00443c1402f92d21e240348962805308e40c74007820a00c41b480290496135c212802f000e02ca017c1ab0149001e04881ab013e06e40688079005e014c003402f83561e7a014c031049602cc0188369005e00a40dc805900bd029603c889c800f2284003850e813f06ac0254029805200c2040c11f05c2017a014c9e5014e09dc08f807907aa0b8444b826500521ea2003c2e1000d012e03c88a2806300c4040804b01a9020601880b3009701c4018804b121a25544ad835f12b2032c1478425010206ac4a380530f02014449d40818f7e04ec2478302809700c405a80cb0096014c0d58079111e1da40288898809700c40d580d90166032c05a899d0c86135c212804b05c202040dc80d107ce1f3c1ff87d0810325f43e980a5115500c6056803080df0d8c04f4031810204b404880310356011c070806f129e259c4b7894311c60d7c04181570376135c3c38425000a026c3e3406f806206ac0588367035600c4058806f1296078402080df0a1d01be26b84250982270c1a6806f02fa213c0dd809b01c600143cd406f8062013c08080ff02760454087814300de235c0ab82b281c705f401880f702ae21fa058c96912a225141b18083016e08fc0ab80b081c302440408047025a04940bc83670982270c07f8115021e050c08840df85c2067c3de4081812200c40d58047010204b44a088e101be25b44a6899d069a055c0dd89a10f0a026c00287c48103011c04040df86c60d9c4c1408180f6020206cc015123503561348018807f08ec4da803f0d81032e0ca8959032a0e744c040c983520482062c48101c502fe1b4836312a9002e11f82650015023e09d808e816b0da40ba404384ee010a058c789000a1f22053c96900f222c2052c17703c5027e1b38968813b1e1c079894281230054032c1ab0dcd0186062826503c900e602982c300720ed202ec2f10349005600a86ec80b30394170806480a308ec1044047885e011c0a94033816202bc145401785c2007a00ac051002a00cc13b824b0122027c02c87fd0ff6005c0a382c3034a26d417082550031016613b824b00c2006402c809d1209005e3fe880b0ff601ec00b805c813f0304019801500a202441b180a5013d016602c81b702e60aaa052c03300a2005404880610109028611c80e080c305241e9827706c602844da82b5053208b40528649052e077c1318060813f09dc3fe880b07360cec402409187a609dc1b189090ffe052402c82ab056a0a6411680a50c920a5c0ef81b705f6018625480ed0299016612582e105e60a2c0db801880a300cc00a805104ee018413b8091034a0b840ac84b30972109427089cd076a0ab431d813d038e0524108812900b202f40b784030802037c20784ca8123029c13b8091034a0b840ac84b3094e03cc3ab877d016a1dda048c277012203c409a8149013d02464068913123e241c04e822880a300cc13b801500c20144053806d858601b40c0809103da03a2053c0f1010a04f431181350f6624441128247014d018648489190ffe06e403081af0515014613b805101e2064c0a4813d026a027e3bb89110ba203ca028c90912321ffc0dc819300c1005e4dd8018802b05040298015013e021200ac03304ee092c00a801900a2005c489822b1209005e125801904ee005c0af40518496006413b80c100f6244c0218910802f0e740284015828203540198017002a244c0848904802b00540ad82c3076a03ec16e8160802b00bc0728053009e09dc125821d075a005415a823100ba241c08983ff0196099417080d9017e032431c405d828e017200bc9e50282014c0198277002e012c17081591372053c48981671221053e0a7815b80f221b20a7c39b023d050606a803306c60504038824b003201ec13b82050eed007e155801f0551050613b824b027a053c00c819b0086008417181410966129c079877501821dea0a7c277029e001c1708159045a12cc15a84a71322170c079818913161dd2003c9e50052001a0a7c13d04ee064c02f82e102b212cc25380f302b61dda02fc05f13c9010e1ff839905c6010a02fc029009500ce019890d02da00ce02f8033010901f6161806d034a06f4048403385e20694019807d027a03c4138886d00f2244202fc05f000a054c042405f832205b4486403f856a0a6a014c0e5005218940a781d5007e07040f3805e837f0bc40cf41918322067c1788084826b06e403c886d026a1f6a0c8c085030f001c503413584fa097a00ec23b04fa0072042c135050d011e1788047010904f609e891282e70ad414c415385e2012e02582a881ab06fc4844047808e03542e282590572080a089c7fb00a61ec2045c2e1023d005e0c8806d0302022c089801702e603940a9408b8322060400b808a81d3061c0744185830a12a40578284838f))) (q (ReplayFast.packedGroup 6 0xf5c06e817d022a08cc3c0802507d225540aa8151028e1772001c027000e0054002851f000600640ec800b00a6008408c823b0125000e01380150982270c1a68481003e000c3118020800706640868002803f0054029801f004300540068030800b13044e180350042147c4c8899d13420d344dc843f0902051431f8279000a030c4d289db021609fc02a8139026e016c17d8315046e08d40ed81970d0a1a0419640218982270c1a68437004200cc01d4021801a00a2003c015001a008401c805700460764003812d00a60102011c015001a008c0134039802a003401380230072012c0034039807204b201dc4c1138626744d0834d137210dc09d830301ae099401d803d04a2026c3268101022e09d403580a905fa07341a780ce806704ec132803d00fe0402013c1030066024440b825d0086009c006863f134604ec09f81bf0f75009e048800d004d012e0a28091001a040c0c18021026609e4084815102aa22344b6817d0bb9007e08c851f054211cc253801e8093135c23780490276193410340498ea6048c001401f8312007a019c0330087010c022c00d0121010e49d8939128a042449f4041876a0b0c0d280e7036100ce0238032806f01dc02e805680631e243bf81090f0500a601487c8805f0d9c1b188b0805304243e14027838a25141ca8940804704b4011802104ca0772010c1f50089007e0a181d6802f252c0f988d8800f04bc1104001800e0002008c1b90385001613c89bc8003004400a80c10002004c00288250022005c40b801f10360d94411814b00420064311811a8043010c40f401f80da20941b3814b133a268400f87ef0c4600a200fc3670376026c013400b847a1fba002c0130002004400b88170016001440d881f01422072002c29505de105c002881f01121e441b181c88017004c008800f043a0fa40098001102e208c00780ef1036002c3c880371041003e177801e800300c4008801700260084000802f043a0fa40d08623008206840048103004604ec005800f12a9010619d89530f8209b44ae40318026004400b8021000200bc49d894506ca01b4024402f8c4626d436082b5055a00bc0e5895d12a604c43e0402f8f7624ec1728481019900860098033005e006403b80bf002208741f48031004201f44af839312c100c611c863704460ab425482a9035a220a017c0330026005c0048011000a01040378103009600bc018404b80de237c4b487c3037601f409d821313f500be13e802f067501061848417055a0ad40e588dd0082257201fc28111b900c601887c08067004c01940318276003e0078031048611fc23e823909c2270c05e810101fa06740434033849a235a013c0050f21008e3e283950f9100860518882803b043408040178042092c008801d002e1d6410e881f07d20d8410288168043007400b80331035005e008802104f200740118027002e00fc1208204802f09e449f821d128207ec49e812b018a005a013c1930f061e1c05d82710f1100860118011003a0874025804d0476009c2048955004218dc2548481055a13fc36081a112b60d3415382b502920a641f0838a809b000449d404b804600043c0404992860324051404592ae0e544ad401d803a00cc00881b3008a01e41cb81fb0fc9011603c87e6803b0044024801d06d20e5c051401d8022008c022801d032604b200ec01100f21db4449801d115d01164da82b5008a01e40b88299115d01164da82b5008a01e445740498022008c019807902d60e5c0248169012e22aa024c397136a0ad4453804584fa0e3c041403380460bc40cf8186804f00cc24e84a7004e074a019c2f1009a07ba011c01100460064009877311ae049c472805706ce0142011c23d0046004c0088077110e01dc02082b505560b8444180330251008e11e8013002201dc01180c7005a21fc017888d06ce02ac44240238022004c12280450092012c3e1813b005e01644b1836700450166033807309f1012e09f89450f7600bc1b381a68093087420b8309056a0ab40958049012a09cc07a4049927a023c3dd4045829209f410e812b030a005a020c14904fa0a6411380af13c100c613e81490512003a017c07d0171008613e80f28023019400881ab005e254440c888100ee236401886230326253c1cc802b004206fc4a34031805e06ac40c801112a21ef40188193129e0e6409d81e9129500c601781ab0022254409d8819129601b44a7839903d100be0d58201006206ac03c802f00f6006431180111132228c1b2879f01a204ec23e89c30c82227a018c1ab005e004403c81931132228c4508045113900be0d5802f00f601e40df8852805f06ac008804b00f21e7c1b3839d023900a602087908043252c05b8083088210944dc80da802306ac00988190022251c1b4894b081205244a680c1129e0e4c26881f70aea13fc1174011802606ac14a818b11b1001e0608031035600840038369129e004404689390052034a008c007035600844a7801100530e4c4a64011806206ac010800706d200bc4a440078092014c0088021000e00c4125801500ea006401487c3127e04ec4ae823900c2221a014c05300b209dc1a5805f0726250c014896080bf093413281a312bd01663e383930f89012601880110042001c12580710032007c170809904ee056402484b30726129c04e40498356) (q (ReplayFast.packedGroup 4 0xc00080130012002c00340098002004c49380091241001600980048017024400a800d0032000400583b5034a03ac15682e1002205fa005c00100320054006800b03f2003c0bf400b801a005c00540158002003400a89b08033006400a80848007004c0014019801a000400a801b018e057400c401b801a00540c64017872e0e4c49540078006001c1ca800a800b06ac00240158356000402289a90026248407c8926800b248c001c005000500460028162801724a403c887a8013001400d4007925a01e443e4005800a0114003400580020012003c06f00f200ba002c36306d224cc1b3893703560bbc498892f05560aa415a82ad039624d2001c1ab00060024002800d12a2001c26b842500161ef40df80168017001c0028003036a252a004c003128e000c002800d004e001c1a684d7087e26e421280d30f7a002440c89db03c200ac06d894a8013000c0028007011a05944a54007800600140068951072a2532002c90b0007005401380050006001c016826f015607fc01f4007800e002409d8106801313044e1863f0039001e0248009001a013c02384c1138626744d080070276026c080801104c1001e3cd8077056500160018015001a04b401b888d072a2222001c027002a001c26089c3069a12840818183000a000c441895700c6) (ReplayFast.packedGroup 0 0xc00080048007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15006 : (runProg 6 (evenMask 217) (s15006,get4 s15006 0) p15006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h67 h74 h75 h85 h89 h105 h114 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s15006 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7086 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 Z1648 96),Z3225,Z5586⟩,⟨⟨(R u9 Z469 9),(R (R Z7239 u74 74) u89 89),(R u9 Z469 9),(R u9 Z469 9)⟩,Z2004,Z3521,(R Z6057 u89 89)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7486 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2361 48),Z3855,(R Z6412 u98 98)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z7817,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,Z2796,Z5186,(R Z6831 u89 89)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z7125 u89 89) u122 122),(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R Z1787 u3 3) u33 33),Z3322,Z5757⟩,⟨⟨Z618,(R Z7263 u74 74),Z618,Z618⟩,(R u112 Z2076 112),Z3639,Z6120⟩,⟨⟨Z1014,(R (R Z7578 u89 89) u98 98),Z1014,Z1014⟩,(R u112 Z2432 112),Z3886,(R (R Z6556 u98 98) u119 119)⟩,⟨(R u32 Z1426 32),Z2950,Z5303,(R Z6909 u74 74)⟩⟩,⟨⟨⟨Z285,(R Z7162 u116 116),Z285,Z285⟩,Z1851,Z3390,Z5832⟩,⟨⟨(R Z667 u73 73),(R (R Z7407 u82 82) u119 119),(R Z667 u73 73),(R Z667 u73 73)⟩,(R u105 (R u75 Z2230 75) 105),Z3713,(R (R Z6180 u74 74) u82 82)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z7694 u89 89) u98 98) u122 122),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u112 Z2482 112),Z4927,(R (R Z6664 u116 116) u122 122)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3044,Z5380,(R (R Z6986 u89 89) u116 116)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z7204 u74 74) u82 82) u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1924,Z3463,(R Z5976 u82 82)⟩,⟨⟨Z748,(R (R Z7441 u89 89) u122 122),Z748,Z748⟩,Z2295,Z3820,(R Z6308 u89 89)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7721 u89 89) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u49 Z2693 49),Z5058,(R (R Z6750 u74 74) u82 82)⟩,⟨(R u32 Z1580 32),Z3118,Z5541,(R Z7045 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7092 u82 82) u122 122),Z141,Z141⟩,(R u96 Z1653 96),Z3260,Z5614⟩,⟨⟨Z478,(R (R (R Z7245 u74 74) u89 89) u122 122),Z478,Z478⟩,(R Z2024 u119 119),Z3560,(R Z6064 u98 98)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2376 112),Z3861,Z6444⟩,⟨Z1360,(R Z2810 u51 51),Z5217,(R Z6838 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7135 u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1796,Z3333,Z5766⟩,⟨⟨(R u9 Z624 9),(R (R Z7269 u74 74) u122 122),(R u9 Z624 9),(R u9 Z624 9)⟩,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3645,(R Z6130 u98 98)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z7585 u89 89) u122 122),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u48 Z2461 48),Z4779,(R Z6578 u116 116)⟩,⟨(R u96 Z1445 96),Z2965,Z5330,(R Z6916 u74 74)⟩⟩,⟨⟨⟨Z295,Z7172,Z295,Z295⟩,(R (R Z1870 u98 98) u116 116),Z3433,Z5852⟩,⟨⟨Z680,(R Z7412 u89 89),Z680,Z680⟩,(R u48 Z2253 48),Z3763,(R (R Z6192 u74 74) u89 89)⟩,⟨⟨(R u21 Z1164 21),(R (R Z7699 u89 89) u116 116),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2487 112),Z4969,(R Z6696 u119 119)⟩,⟨(R u32 Z1522 32),Z3052,Z5413,(R Z6991 u89 89)⟩⟩,⟨⟨⟨Z377,(R (R (R Z7209 u74 74) u82 82) u116 116),Z377,Z377⟩,(R u118 Z1953 118),Z3491,Z5994⟩,⟨⟨Z774,(R (R Z7450 u98 98) u122 122),Z774,Z774⟩,(R u105 Z2327 105),Z3825,(R Z6352 u82 82)⟩,⟨⟨(R u9 Z1257 9),(R (R Z7729 u89 89) u119 119),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u49 (R u21 Z2700 21) 49),Z5072,(R Z6756 u74 74)⟩,⟨(R u96 Z1602 96),Z3147,Z5550,(R Z7051 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z7099,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1657 96),(R u48 (R u32 Z3274 32) 48),Z5649⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R (R Z7251 u74 74) u98 98) u116 116),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R Z2028 u119 119),Z3615,(R Z6088 u119 119)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7520 u82 82) u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2387 112),Z3871,(R Z6502 u89 89)⟩,⟨(R u75 Z1406 75),(R (R Z2891 u116 116) u119 119),Z5263,(R Z6890 u89 89)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7142 u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3351,Z5784⟩,⟨⟨(R u9 Z631 9),(R (R Z7289 u74 74) u119 119),(R u9 Z631 9),(R u9 Z631 9)⟩,(R Z2159 u41 41),Z3661,(R Z6148 u116 116)⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z7601 u119 119),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,(R u112 Z2473 112),Z4839,Z6600⟩,⟨Z1466,Z3005,Z5336,(R Z6946 u82 82)⟩⟩,⟨⟨⟨Z308,(R (R Z7192 u74 74) u98 98),Z308,Z308⟩,(R (R Z1896 u5 5) u33 33),Z3451,Z5872⟩,⟨⟨Z695,(R Z7419 u119 119),Z695,Z695⟩,(R u48 Z2261 48),Z3769,(R (R Z6210 u74 74) u116 116)⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z7704 u89 89),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,Z2646,Z5002,Z6712⟩,⟨(R u32 Z1533 32),(R (R Z3104 u116 116) u122 122),Z5423,Z7014⟩⟩,⟨⟨⟨Z391,(R (R Z7216 u74 74) u89 89),Z391,Z391⟩,(R Z1972 u98 98),Z3498,(R Z6018 u122 122)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7457 u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u105 Z2339 105),Z3830,(R Z6368 u82 82)⟩,⟨⟨(R u9 Z1273 9),(R (R Z7766 u98 98) u122 122),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u118 Z2776 118),Z5117,(R Z6779 u82 82)⟩,⟨(R u32 Z1628 32),(R (R Z3157 u117 117) u121 121),Z5563,Z7073⟩⟩⟩,⟨⟨⟨⟨Z182,(R Z7119 u89 89),Z182,Z182⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u112 (R u96 Z3306 96) 112),Z5724⟩,⟨⟨Z591,(R Z7257 u74 74),Z591,Z591⟩,(R u48 Z2048 48),Z3620,(R Z6102 u74 74)⟩,⟨⟨Z992,(R (R Z7530 u82 82) u98 98),Z992,Z992⟩,(R u48 Z2410 48),Z3877,(R Z6532 u89 89)⟩,⟨(R u32 Z1419 32),(R u49 Z2904 49),Z5272,(R Z6904 u74 74)⟩⟩,⟨⟨⟨Z262,(R Z7148 u119 119),Z262,Z262⟩,Z1821,Z3380,Z5795⟩,⟨⟨Z652,(R (R Z7400 u82 82) u89 89),Z652,Z652⟩,(R u105 (R u75 Z2219 75) 105),Z3670,Z6166⟩,⟨⟨(R u21 Z1100 21),(R (R Z7688 u89 89) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u112 Z2478 112),Z4867,Z6624⟩,⟨(R u21 Z1484 21),(R Z3023 u51 51),Z5345,(R Z6960 u89 89)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7199 u74 74) u122 122),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R Z1919 u97 97),Z3456,Z5954⟩,⟨⟨(R Z723 u74 74),(R Z7435 u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u112 Z2279 112),Z3793,(R (R Z6224 u74 74) u122 122)⟩,⟨⟨(R u32 Z1215 32),(R Z7710 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2650 u50 50) u51 51),Z5019,(R Z6737 u89 89)⟩,⟨Z1570,Z3109,Z5487,(R Z7038 u74 74)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7221 u74 74) u116 116),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1990,Z3506,Z6042⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7475 u116 116) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2349 48),Z3847,(R (R Z6392 u82 82) u122 122)⟩,⟨⟨Z1316,(R Z7794 u122 122),Z1316,Z1316⟩,(R u118 Z2780 118),Z5164,(R (R Z6800 u82 82) u116 116)⟩,⟨(R u96 Z1643 96),(R u118 Z3192 118),Z5574,(R Z7079 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R Z7087 u82 82),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,(R u96 Z1649 96),Z3226,Z5588⟩,⟨⟨Z471,(R (R Z7240 u74 74) u89 89),Z471,Z471⟩,Z2007,Z3524,(R Z6058 u89 89)⟩,⟨⟨Z936,(R Z7487 u122 122),Z936,Z936⟩,(R u48 Z2362 48),Z3856,Z6416⟩,⟨⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R Z7850 u119 119) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,Z2797,Z5198,(R (R Z6835 u89 89) u119 119)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7126 u89 89),(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3326,Z5760⟩,⟨⟨(R u9 Z619 9),(R Z7264 u74 74),(R u9 Z619 9),(R u9 Z619 9)⟩,(R u105 Z2110 105),Z3641,(R Z6125 u89 89)⟩,⟨⟨Z1021,(R Z7579 u89 89),Z1021,Z1021⟩,(R u112 Z2433 112),Z4741,(R (R Z6560 u98 98) u122 122)⟩,⟨(R u32 Z1430 32),Z2956,Z5304,(R (R Z6911 u74 74) u116 116)⟩⟩,⟨⟨⟨Z287,(R (R Z7167 u119 119) u122 122),Z287,Z287⟩,(R (R Z1865 u98 98) u116 116),Z3393,Z5833⟩,⟨⟨(R Z670 u73 73),(R (R Z7408 u82 82) u122 122),(R Z670 u73 73),(R Z670 u73 73)⟩,(R u105 (R u75 Z2231 75) 105),Z3715,(R Z6182 u74 74)⟩,⟨⟨Z1148,(R (R Z7695 u89 89) u98 98),Z1148,Z1148⟩,(R u112 Z2483 112),Z4932,(R Z6668 u116 116)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z3046 u115 115) u121 121),Z5381,(R (R Z6988 u89 89) u119 119)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R (R Z7205 u74 74) u82 82) u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1929,Z3467,Z5980⟩,⟨⟨(R Z749 u11 11),(R Z7442 u89 89),(R Z749 u11 11),(R Z749 u11 11)⟩,Z2315,Z3821,(R Z6326 u116 116)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7722 u89 89) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u49 (R u21 Z2694 21) 49),Z5062,(R Z6751 u74 74)⟩,⟨(R u32 Z1582 32),Z3121,Z5543,(R (R Z7047 u74 74) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7093 u82 82),Z158,Z158⟩,(R u96 Z1654 96),(R Z3261 u119 119),Z5624⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z7246 u74 74) u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,Z2025,Z3569,Z6066⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7513 u82 82) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2378 112),Z3866,Z6448⟩,⟨Z1375,(R Z2813 u51 51),Z5225,(R Z6850 u116 116)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7137,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1813 u67 67) u97 97),Z3335,Z5767⟩,⟨⟨(R u9 Z625 9),(R Z7271 u74 74),(R u9 Z625 9),(R u9 Z625 9)⟩,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3647,(R Z6132 u98 98)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z7586 u89 89),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u48 Z2465 48),Z4789,(R Z6580 u116 116)⟩,⟨(R u96 Z1446 96),(R Z2970 u50 50),Z5331,(R Z6932 u82 82)⟩⟩,⟨⟨⟨Z297,(R (R Z7188 u74 74) u82 82),Z297,Z297⟩,Z1871,Z3434,Z5869⟩,⟨⟨Z692,(R Z7413 u98 98),Z692,Z692⟩,(R u48 Z2254 48),Z3764,(R (R Z6194 u74 74) u98 98)⟩,⟨⟨Z1167,(R (R Z7701 u89 89) u119 119),Z1167,Z1167⟩,(R u49 Z2499 49),Z4981,(R Z6700 u119 119)⟩,⟨(R u32 Z1530 32),Z3054,Z5414,(R (R Z6998 u98 98) u122 122)⟩⟩,⟨⟨⟨Z378,(R (R (R Z7211 u74 74) u82 82) u119 119),Z378,Z378⟩,Z1954,Z3493,Z5996⟩,⟨⟨Z777,(R Z7451 u98 98),Z777,Z777⟩,(R u105 Z2332 105),Z3826,(R (R Z6358 u82 82) u89 89)⟩,⟨⟨(R u9 Z1264 9),(R (R Z7730 u89 89) u122 122),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u118 (R u114 Z2773 114) 118),Z5075,(R (R Z6758 u74 74) u116 116)⟩,⟨(R u96 Z1603 96),(R (R Z3152 u117 117) u121 121),Z5555,(R Z7052 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7101 u116 116),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1658 96),(R u48 (R u32 Z3280 32) 48),Z5652⟩,⟨⟨Z565,(R (R (R Z7254 u74 74) u98 98) u122 122),Z565,Z565⟩,(R Z2029 u119 119),Z3617,Z6094⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7521 u82 82) u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2389 112),Z3873,(R (R Z6522 u89 89) u122 122)⟩,⟨(R Z1408 u89 89),(R u49 Z2895 49),Z5267,(R Z6897 u119 119)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7143,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1818,Z3352,Z5785⟩,⟨⟨Z634,(R (R Z7290 u74 74) u122 122),Z634,Z634⟩,(R (R (R Z2188 u74 74) u98 98) u122 122),Z3663,(R Z6154 u119 119)⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z7608 u119 119),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,(R u112 Z2474 112),Z4860,(R Z6608 u116 116)⟩,⟨(R u21 Z1480 21),Z3009,Z5337,(R (R Z6948 u82 82) u89 89)⟩⟩,⟨⟨⟨Z309,(R Z7193 u74 74),Z309,Z309⟩,(R (R Z1897 u5 5) u33 33),Z3452,Z5879⟩,⟨⟨Z697,(R Z7420 u122 122),Z697,Z697⟩,(R u112 Z2269 112),Z3771,(R (R Z6212 u74 74) u116 116)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z7706 u89 89) u116 116),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2647,Z5013,(R Z6720 u89 89)⟩,⟨(R u32 Z1535 32),Z3105,Z5427,Z7015⟩⟩,⟨⟨⟨Z404,(R (R Z7217 u74 74) u98 98),Z404,Z404⟩,Z1977,Z3500,Z6022⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7458 u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u105 Z2340 105),Z3831,(R (R Z6378 u82 82) u116 116)⟩,⟨⟨(R Z1276 u17 17),(R (R Z7767 u98 98) u122 122),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u118 (R u114 Z2777 114) 118),Z5143,(R Z6782 u89 89)⟩,⟨(R u32 Z1629 32),(R Z3180 u54 54),Z5564,Z7074⟩⟩⟩,⟨⟨⟨⟨Z183,(R Z7120 u89 89),Z183,Z183⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u112 (R u96 Z3309 96) 112),Z5744⟩,⟨⟨(R u75 Z599 75),(R (R Z7259 u74 74) u116 116),(R u75 Z599 75),(R u75 Z599 75)⟩,(R u48 Z2050 48),Z3632,(R Z6114 u82 82)⟩,⟨⟨Z993,(R Z7531 u82 82),Z993,Z993⟩,(R u48 Z2411 48),Z3879,(R Z6536 u98 98)⟩,⟨(R u32 Z1420 32),(R u49 Z2908 49),Z5280,(R (R Z6906 u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7149 u122 122),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1822,Z3384,Z5813⟩,⟨⟨Z660,(R (R Z7401 u82 82) u98 98),Z660,Z660⟩,(R u75 Z2224 75),Z3672,(R Z6174 u74 74)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7689 u89 89) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u112 Z2479 112),Z4875,Z6628⟩,⟨(R u21 Z1486 21),Z3031,Z5353,(R (R Z6982 u89 89) u98 98)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7200 u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R Z1920 u97 97) u117 117),Z3458,Z5958⟩,⟨⟨Z724,(R Z7436 u89 89),Z724,Z724⟩,(R u112 Z2280 112),Z3794,(R Z6226 u74 74)⟩,⟨⟨(R u32 Z1218 32),(R Z7711 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2651 u50 50) u51 51),Z5020,Z6739⟩,⟨(R u32 Z1573 32),Z3112,Z5511,(R (R Z7039 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7224 u74 74) u122 122),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z1993,Z3515,(R Z6046 u82 82)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7476 u116 116) u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2350 48),Z3848,(R Z6396 u82 82)⟩,⟨⟨Z1317,(R Z7795 u122 122),Z1317,Z1317⟩,(R u118 (R Z2784 u117 117) 118),Z5183,(R Z6804 u82 82)⟩,⟨(R u96 Z1645 96),(R Z3207 u122 122),Z5580,(R Z7082 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7089 u82 82) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1650 96),Z3234,Z5598⟩,⟨⟨Z472,(R (R (R Z7242 u74 74) u89 89) u116 116),Z472,Z472⟩,Z2016,Z3525,(R Z6059 u89 89)⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7490 u82 82) u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u48 Z2364 48),Z3859,(R Z6428 u116 116)⟩,⟨⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R Z7851 u119 119),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,Z2801,Z5203,(R (R Z6836 u89 89) u122 122)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z7127 u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3328,Z5764⟩,⟨⟨Z621,(R (R Z7266 u74 74) u116 116),Z621,Z621⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3642,(R Z6126 u89 89)⟩,⟨⟨Z1023,(R Z7580 u89 89),Z1023,Z1023⟩,(R u48 Z2456 48),Z4758,(R Z6568 u98 98)⟩,⟨(R u32 Z1431 32),Z2959,Z5305,(R (R Z6914 u74 74) u122 122)⟩⟩,⟨⟨⟨Z290,(R Z7169 u119 119),Z290,Z290⟩,(R (R Z1867 u98 98) u116 116),Z3395,Z5836⟩,⟨⟨Z676,(R Z7409 u82 82),Z676,Z676⟩,(R u48 Z2248 48),Z3741,(R Z6184 u74 74)⟩,⟨⟨(R u21 Z1160 21),(R (R Z7696 u89 89) u98 98),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u112 Z2484 112),Z4939,(R Z6672 u116 116)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z3047 u115 115) u121 121),Z5389,(R (R Z6989 u89 89) u122 122)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7206 u74 74) u82 82),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1931,Z3488,(R Z5986 u89 89)⟩,⟨⟨(R u75 Z761 75),(R Z7443 u89 89),(R u75 Z761 75),(R u75 Z761 75)⟩,(R Z2318 u41 41),Z3823,(R Z6338 u122 122)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7727 u89 89) u119 119) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u49 Z2698 49),Z5063,(R (R Z6753 u74 74) u89 89)⟩,⟨(R u96 Z1599 96),Z3124,Z5547,(R (R Z7049 u74 74) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7094 u82 82),Z159,Z159⟩,(R u96 Z1655 96),(R Z3262 u119 119),Z5625⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z7247 u74 74) u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R Z2026 u119 119),Z3591,Z6068⟩,⟨⟨Z967,(R (R Z7514 u82 82) u89 89),Z967,Z967⟩,(R u112 Z2385 112),Z3868,(R (R Z6494 u89 89) u98 98)⟩,⟨(R u75 Z1394 75),(R Z2864 u54 54),Z5237,Z6854⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7139 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3337,Z5773⟩,⟨⟨Z628,(R (R Z7281 u74 74) u116 116),Z628,Z628⟩,Z2136,Z3649,Z6136⟩,⟨⟨(R u21 Z1046 21),(R Z7587 u89 89),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u48 Z2471 48),Z4804,(R Z6588 u119 119)⟩,⟨(R u96 Z1457 96),Z2999,Z5332,Z6933⟩⟩,⟨⟨⟨Z299,(R Z7189 u74 74),Z299,Z299⟩,(R Z1892 u33 33),Z3436,Z5870⟩,⟨⟨Z693,Z7414,Z693,Z693⟩,(R u48 Z2255 48),Z3765,(R Z6198 u74 74)⟩,⟨⟨(R Z1195 u85 85),(R (R Z7702 u89 89) u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4984,(R Z6704 u122 122)⟩,⟨(R u32 Z1531 32),Z3078,Z5416,(R Z7006 u122 122)⟩⟩,⟨⟨⟨Z379,(R (R Z7213 u74 74) u82 82),Z379,Z379⟩,(R u118 Z1958 118),Z3495,(R Z6006 u116 116)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7452 u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u105 Z2333 105),Z3828,(R (R Z6362 u82 82) u98 98)⟩,⟨⟨(R u9 Z1266 9),(R (R Z7731 u89 89) u122 122),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u118 Z2774 118),Z5078,(R (R Z6761 u74 74) u122 122)⟩,⟨(R u96 Z1606 96),(R (R Z3153 u117 117) u121 121),Z5559,(R Z7068 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z178,(R Z7103 u119 119),Z178,Z178⟩,Z1723,(R u48 (R u32 Z3284 32) 48),Z5714⟩,⟨⟨Z585,(R (R Z7255 u74 74) u98 98),Z585,Z585⟩,(R u48 Z2044 48),Z3618,Z6096⟩,⟨⟨Z989,(R (R (R Z7527 u82 82) u98 98) u119 119),Z989,Z989⟩,(R u48 Z2405 48),Z3874,(R (R Z6524 u89 89) u122 122)⟩,⟨(R u32 Z1414 32),(R u49 Z2898 49),Z5269,Z6899⟩⟩,⟨⟨⟨Z247,Z7144,Z247,Z247⟩,Z1819,Z3357,Z5787⟩,⟨⟨(R u9 Z637 9),(R (R Z7291 u74 74) u122 122),(R u9 Z637 9),(R u9 Z637 9)⟩,Z2189,Z3665,(R Z6158 u122 122)⟩,⟨⟨Z1095,(R (R Z7619 u116 116) u119 119),Z1095,Z1095⟩,(R u112 Z2475 112),Z4861,(R Z6616 u119 119)⟩,⟨(R u21 Z1481 21),Z3018,Z5339,(R (R Z6953 u82 82) u116 116)⟩⟩,⟨⟨⟨Z310,(R Z7194 u74 74),Z310,Z310⟩,Z1899,Z3454,(R Z5887 u74 74)⟩,⟨⟨Z706,Z7421,Z706,Z706⟩,(R u112 Z2273 112),Z3773,(R (R Z6220 u74 74) u119 119)⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z7708 u89 89) u119 119),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2648,Z5014,(R Z6731 u74 74)⟩,⟨(R u96 Z1548 96),Z3106,Z5430,(R (R Z7024 u116 116) u122 122)⟩⟩,⟨⟨⟨Z405,(R Z7218 u74 74),Z405,Z405⟩,Z1978,Z3501,Z6030⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7459,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2341,Z3832,(R (R Z6380 u82 82) u116 116)⟩,⟨⟨Z1312,(R Z7768 u98 98),Z1312,Z1312⟩,(R u118 (R u114 Z2778 114) 118),Z5147,(R Z6793 u82 82)⟩,⟨(R u32 Z1632 32),(R Z3182 u54 54),Z5565,(R Z7076 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z7122 u89 89) u116 116),Z186,Z186⟩,Z1765,(R u112 (R u96 Z3310 96) 112),Z5745⟩,⟨⟨(R u75 Z600 75),(R (R Z7261 u74 74) u119 119),(R u75 Z600 75),(R u75 Z600 75)⟩,(R u112 Z2058 112),Z3633,(R Z6116 u82 82)⟩,⟨⟨Z999,(R (R Z7536 u82 82) u122 122),Z999,Z999⟩,(R u112 Z2430 112),Z3880,(R Z6540 u98 98)⟩,⟨(R u32 Z1424 32),(R u49 Z2911 49),Z5287,(R (R Z6907 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z7159 u116 116) u119 119),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1828,Z3385,Z5815⟩,⟨⟨(R Z665 u73 73),(R Z7402 u82 82),(R Z665 u73 73),(R Z665 u73 73)⟩,(R u105 (R u75 Z2228 75) 105),Z3675,(R Z6176 u74 74)⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z7691 u89 89) u98 98) u116 116),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2480 112),Z4911,(R (R Z6660 u116 116) u119 119)⟩,⟨Z1489,Z3032,Z5378,(R Z6983 u89 89)⟩⟩,⟨⟨⟨Z341,(R Z7201 u74 74),Z341,Z341⟩,(R (R Z1922 u97 97) u117 117),Z3460,(R Z5962 u74 74)⟩,⟨⟨Z738,(R (R Z7438 u89 89) u116 116),Z738,Z738⟩,(R u112 Z2281 112),Z3799,(R Z6294 u82 82)⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7719 u89 89) u116 116) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2652 u50 50) u51 51),Z5028,(R Z6742 u116 116)⟩,⟨(R u32 Z1575 32),Z3115,Z5513,(R (R Z7042 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u9 Z460 9),(R Z7226 u74 74),(R u9 Z460 9),(R u9 Z460 9)⟩,Z1996,Z3517,(R Z6048 u82 82)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7477 u116 116),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u48 Z2352 48),Z3852,(R Z6398 u82 82)⟩,⟨⟨Z1327,(R Z7814 u119 119),Z1327,Z1327⟩,Z2790,Z5184,(R Z6805 u82 82)⟩,⟨(R u96 Z1646 96),Z3211,Z5581,(R (R Z7084 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R Z7091 u82 82) u119 119),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,(R u96 Z1651 96),(R Z3258 u119 119),Z5610⟩,⟨⟨Z475,(R (R (R Z7244 u74 74) u89 89) u119 119),Z475,Z475⟩,Z2018,Z3559,(R Z6062 u98 98)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7500 u82 82),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2375 112),Z3860,(R Z6436 u119 119)⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z7852 u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,Z2807,Z5211,(R Z6837 u89 89)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7133 u98 98) u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3331,Z5765⟩,⟨⟨Z622,(R (R Z7268 u74 74) u119 119),Z622,Z622⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3644,(R Z6127 u89 89)⟩,⟨⟨(R Z1036 u82 82),(R (R Z7582 u89 89) u116 116),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u48 Z2457 48),Z4774,Z6572⟩,⟨(R u32 Z1432 32),Z2962,Z5306,(R Z6915 u74 74)⟩⟩,⟨⟨⟨Z291,(R Z7171 u122 122),Z291,Z291⟩,(R (R Z1868 u98 98) u116 116),Z3397,Z5837⟩,⟨⟨Z678,(R Z7410 u82 82),Z678,Z678⟩,(R u48 Z2249 48),Z3756,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R u21 Z1161 21),(R Z7697 u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2485 112),Z4942,(R (R Z6692 u119 119) u122 122)⟩,⟨(R u32 Z1520 32),(R (R Z3049 u115 115) u121 121),Z5412,(R Z6990 u89 89)⟩⟩,⟨⟨⟨Z354,(R (R Z7207 u74 74) u82 82),Z354,Z354⟩,(R Z1948 u54 54),Z3489,(R Z5992 u98 98)⟩,⟨⟨(R u75 Z768 75),(R (R Z7447 u98 98) u116 116),(R u75 Z768 75),(R u75 Z768 75)⟩,(R u105 Z2326 105),Z3824,Z6348⟩,⟨⟨Z1255,(R (R Z7728 u89 89) u119 119),Z1255,Z1255⟩,(R u49 (R u21 Z2699 21) 49),Z5068,(R Z6755 u74 74)⟩,⟨(R u96 Z1600 96),Z3131,Z5548,(R (R Z7050 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z161,Z7098,Z161,Z161⟩,(R u96 Z1656 96),Z3264,Z5635⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z7249 u74 74) u98 98),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R Z2027 u119 119),Z3613,(R Z6080 u116 116)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z7518 u82 82) u89 89) u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2386 112),Z3869,(R Z6498 u89 89)⟩,⟨(R u75 Z1403 75),(R Z2866 u54 54),Z5253,(R (R Z6871 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7141 u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3339,Z5779⟩,⟨⟨(R u9 Z630 9),(R (R (R Z7287 u74 74) u119 119) u122 122),(R u9 Z630 9),(R u9 Z630 9)⟩,Z2156,Z3651,(R Z6146 u116 116)⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z7593 u98 98) u119 119),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,(R u112 Z2472 112),Z4816,(R Z6592 u122 122)⟩,⟨(R u96 Z1458 96),Z3002,Z5334,(R Z6935 u89 89)⟩⟩,⟨⟨⟨Z300,(R (R Z7191 u74 74) u89 89),Z300,Z300⟩,(R (R Z1894 u5 5) u33 33),Z3437,Z5871⟩,⟨⟨Z694,(R Z7417 u116 116),Z694,Z694⟩,(R u48 Z2260 48),Z3767,(R Z6202 u74 74)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7703 u89 89),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,Z2645,Z4992,(R Z6708 u122 122)⟩,⟨(R u32 Z1532 32),(R Z3101 u122 122),Z5417,(R Z7012 u119 119)⟩⟩,⟨⟨⟨Z380,(R (R Z7214 u74 74) u82 82),Z380,Z380⟩,(R u118 Z1960 118),Z3496,(R Z6008 u116 116)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7455 u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u105 Z2338 105),Z3829,(R (R Z6364 u82 82) u98 98)⟩,⟨⟨(R u9 Z1270 9),(R Z7732 u89 89),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u118 Z2775 118),Z5105,(R Z6762 u74 74)⟩,⟨(R u32 Z1627 32),(R (R Z3156 u117 117) u121 121),Z5562,(R Z7071 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z181,(R (R Z7118 u89 89) u98 98),Z181,Z181⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u112 (R u96 Z3300 96) 112),Z5720⟩,⟨⟨(R Z588 u11 11),(R (R Z7256 u74 74) u98 98),(R Z588 u11 11),(R Z588 u11 11)⟩,(R u48 Z2045 48),Z3619,Z6100⟩,⟨⟨Z990,(R (R Z7529 u82 82) u98 98),Z990,Z990⟩,(R u48 Z2407 48),Z3875,(R Z6528 u89 89)⟩,⟨(R u32 Z1418 32),(R u49 Z2902 49),Z5270,(R (R Z6903 u74 74) u82 82)⟩⟩,⟨⟨⟨Z261,(R Z7146 u116 116),Z261,Z261⟩,Z1820,Z3378,Z5788⟩,⟨⟨Z648,(R Z7398 u82 82),Z648,Z648⟩,(R u105 Z2217 105),Z3668,(R Z6160 u122 122)⟩,⟨⟨(R u21 Z1096 21),(R Z7629 u119 119),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u112 Z2476 112),Z4863,(R Z6618 u122 122)⟩,⟨(R u21 Z1483 21),(R Z3021 u51 51),Z5342,(R (R Z6956 u82 82) u122 122)⟩⟩,⟨⟨⟨Z320,(R (R Z7196 u74 74) u116 116),Z320,Z320⟩,(R (R Z1918 u97 97) u117 117),Z3455,(R Z5942 u122 122)⟩,⟨⟨(R Z720 u74 74),(R (R Z7434 u89 89) u98 98),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u112 Z2274 112),Z3774,(R (R Z6222 u74 74) u122 122)⟩,⟨⟨(R u32 Z1209 32),(R (R Z7709 u89 89) u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2649 u50 50) u51 51),Z5016,(R Z6734 u82 82)⟩,⟨(R u96 Z1549 96),Z3108,Z5484,(R Z7032 u119 119)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R Z7219 u74 74),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1989,Z3505,(R Z6034 u74 74)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7460,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2345,Z3842,(R (R Z6388 u82 82) u119 119)⟩,⟨⟨Z1315,(R Z7785 u116 116),Z1315,Z1315⟩,(R u118 (R u114 Z2779 114) 118),Z5160,(R (R Z6795 u82 82) u89 89)⟩,⟨(R u32 Z1642 32),(R Z3184 u54 54),Z5573,(R Z7078 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z7124 u89 89) u119 119),Z187,Z187⟩,(R (R Z1786 u33 33) u51 51),Z3318,Z5746⟩,⟨⟨(R Z617 u74 74),(R (R Z7262 u74 74) u122 122),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u112 Z2061 112),Z3635,Z6118⟩,⟨⟨Z1005,(R Z7566 u82 82),Z1005,Z1005⟩,(R u112 Z2431 112),Z3881,(R (R Z6548 u98 98) u116 116)⟩,⟨(R u32 Z1425 32),Z2947,Z5298,(R Z6908 u74 74)⟩⟩,⟨⟨⟨Z284,(R (R Z7160 u116 116) u122 122),Z284,Z284⟩,Z1834,Z3388,Z5816⟩,⟨⟨(R Z666 u73 73),(R (R Z7405 u82 82) u116 116),(R Z666 u73 73),(R Z666 u73 73)⟩,(R u105 Z2229 105),Z3710,(R (R Z6178 u74 74) u82 82)⟩,⟨⟨(R u118 Z1141 118),(R (R (R Z7693 u89 89) u98 98) u119 119),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2481 112),Z4916,(R (R Z6662 u116 116) u122 122)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3035,Z5379,(R Z6984 u89 89)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7202 u74 74) u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R Z1923 u97 97) u117 117),Z3462,(R Z5974 u82 82)⟩,⟨⟨(R Z747 u11 11),(R (R Z7440 u89 89) u119 119),(R Z747 u11 11),(R Z747 u11 11)⟩,(R u112 Z2287 112),Z3800,(R Z6306 u89 89)⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7720 u89 89) u116 116) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u49 Z2692 49),Z5056,(R Z6744 u119 119)⟩,⟨(R u32 Z1576 32),Z3117,Z5538,(R Z7044 u74 74)⟩⟩,⟨⟨⟨(R u9 Z465 9),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u9 Z465 9),(R u9 Z465 9)⟩,Z1997,Z3519,Z6050⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7483 u119 119) u122 122),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2359 48),Z3854,(R Z6400 u82 82)⟩,⟨⟨Z1330,(R Z7816 u122 122),Z1330,Z1330⟩,Z2795,Z5185,(R Z6830 u89 89)⟩,⟨(R u96 Z1647 96),Z3222,Z5585,(R (R Z7085 u82 82) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15006 ok15006)
