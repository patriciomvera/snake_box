import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s28461 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 8855355988668131672116) (lf 16174686381) (lf 16174686381)) (node (lf 133605092909203) (lf 1157560357318737988) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 91269800181786) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927828394321764490) (lf 9298275989428408090648) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107765) (lf 9298086866831360507980) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 127550328324104) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 127556905664586) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 972878685320454292) (lf 9150566931048665137180) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 125907840344261) (lf 141303216979976) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 1107963581577740302) (lf 14967070879) (lf 14967070879)) (lf 3178773)) (node (node (lf 1319071) (lf 9371864816135868874792) (lf 1319071) (lf 1319071)) (node (lf 100344237589254090412032012) (lf 141300532297750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255299691) (lf 747682203089190934) (lf 8255299691) (lf 8255299691)) (lf 3424597))) (node (node (node (lf 581641) (lf 9371630615761105649680) (lf 581641) (lf 581641)) (node (lf 16443220149) (lf 9150548930943806783542) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771155) (lf 1157560357721391178) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 9076689881661633511450) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14161191059) (lf 9150296715071022415900) (lf 14161191059) (lf 14161191059)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 104576584816600607743361050) (lf 13153894408) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105067245789) (lf 1071964470836232242) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120407194820755) (lf 8043591150937750011934) (lf 120407194820755) (lf 120407194820755)) (node (lf 963883583378350274) (lf 1157540562351046668) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105567) (lf 135249460641806) (lf 2105567) (lf 2105567)) (lf 3490079)) (node (node (lf 1324087980348211239) (lf 7527109346167288709164) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197523471) (lf 1157532866709061658) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 1071947978161569814) (lf 1957999) (lf 1957999)) (lf 3228003))) (node (node (node (lf 13624270987) (lf 9371909838938003128336) (lf 13624270987) (lf 13624270987)) (node (lf 3825639449) (lf 8043708259921224646714) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1157560360539963508) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822262) (lf 7453376409769309945894) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 86321931657349) (lf 8043591149838238384156) (lf 86321931657349) (lf 86321931657349)) (node (lf 516153) (lf 9372026971011221946454) (lf 516153) (lf 516153)) (node (lf 9224371956933029609626) (lf 1107993268392067080) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204578889967)) (node (node (lf 85837127663781805736230924) (lf 8043699237328807100446) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128107132035269) (lf 1098966829294845966) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990891) (lf 945837291111366676) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 15637881001) (lf 9371900847131911159852) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 1157562554328760358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485231) (lf 115454224252950) (lf 140203773485231) (lf 140203773485231)) (lf 3457393))) (node (node (node (lf 112710479093893) (lf 9371720692151699734552) (lf 112710479093893) (lf 112710479093893)) (node (lf 67624193450035) (lf 9372080998813587701818) (lf 67624193450035) (lf 67624193450035)) (node (lf 1108007568621101266) (lf 1125977980355592200) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812360920) (lf 16778215474) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30238650343447) (lf 9371783744745506291740) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105529) (lf 141300800765985) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 81373255860236) (lf 14832803997) (lf 14832803997)) (lf 2105585)) (node (node (lf 52228882882575) (lf 9150666011339979096094) (lf 52228882882575) (lf 52228882882575)) (node (lf 120410282221707) (lf 1157540562887917588) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361843598065704) (lf 111060607123476) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162443)) (node (node (lf 1071961176731410574) (lf 9150512897748741242926) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432081) (lf 17249026170) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011328954544) (lf 945866977925742614) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 1378133375436881971) (lf 8855392017465150701620) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8929188018558074372242) (lf 1157552660871446598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028021) (lf 10335174682) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 6346391615862070296604) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 9298113888429124780108) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 10334978056) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501002938) (lf 137452510462026) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50031738724379) (lf 9372026939125384740892) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 141304022384648) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587343) (lf 7453232281387094294542) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 12148121769) (lf 9298239969427482083368) (lf 12148121769) (lf 12148121769)) (node (lf 112713566560397) (lf 141302814277654) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 891797393312530454) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 319511) (lf 9371648630159615164432) (lf 319511) (lf 319511)) (node (lf 30239992635415) (lf 9298276005921082507318) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 1157555960211685458) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923154006) (lf 9224443978236673507354) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 8043537106642709839900) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341871) (lf 9150666037728258162766) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 15570108424) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606779068) (lf 8781695121958818873412) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618172539944263818) (lf 7379535385880762466334) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1646665) (lf 1157506477624295438) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 7453376396575170412558) (lf 2105565) (lf 2105565)) (lf 3506473)) (node (node (lf 12215189671) (lf 9371783753541599313964) (lf 12215189671) (lf 12215189671)) (node (lf 131405666967751) (lf 1157555956453589018) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 409622) (lf 62129856700463) (lf 62129856700463)) (lf 3178857))) (node (node (node (lf 42333143965709) (lf 9298275985030361579536) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 8043744288718243676218) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 1157562559697469558) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 9002920926362240368678) (lf 2039929) (lf 2039929))) (node (node (lf 117110136316053) (lf 7896026204447548293148) (lf 117110136316053) (lf 117110136316053)) (node (lf 96718788214909369626001440) (lf 9298239996915272777818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1098987168514752520) (lf 8389369947) (lf 8389369947)) (lf 140204310388927)) (node (node (lf 8117288054694580748428) (lf 9371864810638310735902) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1044953874766045382) (lf 1125988427059118094) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908965) (lf 1107966880112623636) (lf 1908965) (lf 1908965)) (lf 3547567)) (node (node (lf 12684992653) (lf 9371927868729675431980) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 13288874054) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374702) (lf 135247849472022) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3178869))) (node (node (node (lf 7526974222789667537028) (lf 9371765728147973521432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 138001528610971) (lf 8855392028460266979400) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401685) (lf 909808493555515400) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 130855037943876) (lf 2056315) (lf 2056315))) (node (node (lf 3691241495) (lf 7822338307344378200092) (lf 3691241495) (lf 3691241495)) (node (lf 9445588753034933305504) (lf 137449759055994) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 137448349712396) (lf 6376087639) (lf 6376087639)) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 9372080983420424912926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8043708269824413548682) (lf 1157559254585868308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803241) (lf 134150351650836) (lf 136905372803241) (lf 136905372803241)) (lf 3293515)) (node (node (lf 3288703017) (lf 9372026949020989390894) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 141301337702450) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846348531) (lf 1107996566926999574) (lf 16846348531) (lf 16846348531)) (lf 3244411)))) (node (node (node (node (lf 1155205) (lf 878304192522305566) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1126008769299300422) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 127553684439066) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072140) (lf 6862900449926877265948) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 9298122895628379537484) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 11140382728) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 135254024044626) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 6862963501421172195358) (lf 102815008792731) (lf 102815008792731)) (node (lf 8412634141899923931268) (lf 1157509776025010188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778321) (lf 9529868302) (lf 778321) (lf 778321)) (lf 3244315)) (node (node (lf 12148121733) (lf 7600842279266732589100) (lf 12148121733) (lf 12148121733)) (node (lf 8117504253868195217548) (lf 141303619682326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533773) (lf 1071941381091704854) (lf 8389533773) (lf 8389533773)) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 9371720687753653223440) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407855638) (lf 8043681238323460374586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 1157555961688080488) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775538391) (lf 111061815083046) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243039680132481045) (lf 9297933718055750565916) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325087) (lf 9372081009808703979598) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 16778215432) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243728991) (lf 9002920943954426413126) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 15944730714125) (lf 7896044219945569435678) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745221) (lf 1157516373229092878) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 9224470993237368012814) (lf 1777825) (lf 1777825)) (lf 3309875)) (node (node (lf 89464347826477860678582280) (lf 7896125292435443646508) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 113813078204559) (lf 1157562553523453978) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503521126143666798638) (lf 14093533206) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3178861))) (node (node (node (lf 95118293049483) (lf 8043483061248158040088) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622839) (lf 8855419042361449857082) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 882783596853706760) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 9003083055948826001446) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 117110136283269) (lf 7527109337371195686940) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564833) (lf 9372081016405773746266) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 1071967769371164680) (lf 8389369933) (lf 8389369933)) (lf 2105473)) (node (node (lf 1302559) (lf 9371873817837565493278) (lf 1302559) (lf 1302559)) (node (lf 12175328519692063703115) (lf 1157516373631746068) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1908841) (lf 7305658332095684329492) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 97318524477583) (lf 9372062976718496792620) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 17248698450) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1071964470836232214) (lf 1974385) (lf 1974385)) (lf 3252619))) (node (node (node (lf 1171471) (lf 8855355973274968883224) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261210) (lf 9371927884122838220872) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 1125981278890524680) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 111063962566726) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 13745439023113) (lf 9298077833243826683932) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 2105352) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 747675606019391502) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 999903581619609754) (lf 8043618178033072422952) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1679437) (lf 88521021014038) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449384) (lf 7453376399873705295892) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539279)) (node (node (lf 7583703081) (lf 7527091336166825705524) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 141303753916466) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867093) (lf 1098993765584617494) (lf 68727597867093) (lf 68727597867093)) (lf 3391869)))) (node (node (node (node (lf 1613957) (lf 1144026468625399884) (lf 1613957) (lf 1613957)) (node (lf 11363716799950966136852) (lf 8855355989767643299894) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 1044946175029739594) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150688575524852891828) (lf 891797393312727066) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252850316) (lf 7822131141761518780444) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 9371927886321861476428) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 945847186716147720) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615677) (lf 137454926381166) (lf 8389615677) (lf 8389615677))) (node (node (lf 102814874558603) (lf 6862972508620426952734) (lf 102814874558603) (lf 102814874558603)) (node (lf 5839069255) (lf 882794047046451212) (lf 5839069255) (lf 5839069255)) (node (lf 106390194915959185433296928) (lf 115458251046926) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440925)) (node (node (lf 125356406538372) (lf 7822230229749414133804) (lf 125356406538372) (lf 125356406538372)) (node (lf 61028331806795) (lf 141304022384662) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441600843852) (lf 91262820859926) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3514795))) (node (node (node (lf 9597722763) (lf 9298077826646756917264) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974287311014) (lf 8855355991966666555450) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834406084) (lf 1157562558757945448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310421719) (lf 135251071254566) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117108257235091) (lf 8043564128240474112028) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325175) (lf 9298276022413756923988) (lf 17114325175) (lf 17114325175)) (node (lf 138003407790235) (lf 130849266089992) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634747966) (lf 9076897073632771997770) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129237069837) (lf 9297996769550045495326) (lf 51129237069837) (lf 51129237069837)) (node (lf 119310502125765) (lf 1157536164438687758) (lf 119310502125765) (lf 119310502125765)) (node (lf 2900074) (lf 81367216078868) (lf 2900074) (lf 2900074)) (lf 3359031)) (node (node (lf 15637749927) (lf 9371864818334892130348) (lf 15637749927) (lf 15637749927)) (node (lf 131406606491847) (lf 945847192018108454) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735759) (lf 16509747222) (lf 140203907735759) (lf 140203907735759)) (lf 3244399))) (node (node (node (lf 95118293082253) (lf 8043492068447412797464) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 9150666026733141884986) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 1044913185854963720) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 13556596786) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7822230218758660702340) (lf 8043618171436002656284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548449) (lf 9372081032898448162936) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 1071972167417741320) (lf 16980353243) (lf 16980353243)) (lf 1056881)) (node (node (lf 34636696870927) (lf 8855419026968287068190) (lf 34636696870927) (lf 34636696870927)) (node (lf 120410416455883) (lf 1157532866306408468) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 9076545763175022510100) (lf 66527500509225) (lf 66527500509225)) (lf 3293511)) (node (node (lf 131403384938639) (lf 9371783754641110941742) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 17248927854) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 909835981346619414) (lf 132507191877809) (lf 132507191877809)) (lf 3408249))) (node (node (node (lf 113810124972175) (lf 9150548914451132366872) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124077) (lf 9372062992111659581512) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 107756703105032) (lf 14564384969) (lf 14564384969)) (node (lf 13946306040904549089338) (lf 134153707094086) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 84628054252200188107210760) (lf 9371900838335818137628) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 178125984563269) (lf 141300800765960) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523603999) (lf 945833992576483342) (lf 8523603999) (lf 8523603999)) (lf 3440913)) (node (node (lf 270367) (lf 8043681228427855724584) (lf 270367) (lf 270367)) (node (lf 6241755211) (lf 2105366) (lf 6241755211) (lf 6241755211)) (node (lf 1925227) (lf 9076689878363098628116) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 11879702673) (lf 9371765743541136310324) (lf 11879702673) (lf 11879702673)) (node (lf 120410819158163) (lf 1157540566109143108) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675407239156768852) (lf 1126030756914511894) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506557))))) (node (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 11879653521) (lf 9298077846437966217268) (lf 11879653521) (lf 11879653521)) (node (lf 133605361344659) (lf 1157562556342026308) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576181) (lf 7305658335394219212826) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927837190414786698) (lf 9372062965723380514840) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094009373) (lf 7896161338824648720460) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 130849265860616) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 130855440597066) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 141303619682312) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038159) (lf 1125977980355657742) (lf 14967038159) (lf 14967038159)) (lf 3326229)) (node (node (lf 1319069) (lf 8855364989270316662824) (lf 1319069) (lf 1319069)) (node (lf 114912724082885) (lf 141300800765974) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960523) (lf 10334978070) (lf 7449960523) (lf 7449960523)) (lf 3359063))) (node (node (node (lf 188431) (lf 5829873768000938803216) (lf 188431) (lf 188431)) (node (lf 16443154581) (lf 8855419040162426601526) (lf 16443154581) (lf 16443154581)) (node (lf 121510330785989) (lf 1126010968322555978) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 9224281848650087874586) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161240211) (lf 9297870667660967264284) (lf 14161240211) (lf 14161240211)) (node (lf 4228309023) (lf 9372062994310682837068) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 13288128520) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 1071965570347876402) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6862900449933387776138) (lf 6863008537417445982238) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113263121064130) (lf 1157552656979132428) (lf 113263121064130) (lf 113263121064130)) (node (lf 1826977) (lf 137448483930126) (lf 1826977) (lf 1826977)) (lf 3326247)) (node (node (lf 100617059377319) (lf 8043618180232095678508) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 1157536165243994138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574827) (lf 1098969576328445974) (lf 69826572574827) (lf 69826572574827)) (lf 3260771))) (node (node (node (lf 13624369291) (lf 9150666003643397701648) (lf 13624369291) (lf 13624369291)) (node (lf 8120639541) (lf 9298086856935755857978) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 1126034058066739316) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117028513516011702) (lf 9002902911963730853926) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 99516339658901) (lf 9297969746852769595420) (lf 99516339658901) (lf 99516339658901)) (node (lf 516145) (lf 9298276023513268551766) (lf 516145) (lf 516145)) (node (lf 9224362949183415074970) (lf 909835981346619400) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140204578889919)) (node (node (lf 86322065875085) (lf 8855355976573503766558) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107668906181) (lf 1157559254183215118) (lf 128107668906181) (lf 128107668906181)) (node (lf 133056612303042) (lf 1044916484389912596) (lf 133056612303042) (lf 133056612303042)) (lf 3473729)) (node (node (lf 1044936280432255142) (lf 9371909854331165917228) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8781650092566125297806) (lf 1318962) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407411798191) (lf 127550328553494) (lf 131407411798191) (lf 131407411798191)) (lf 3482023))) (node (node (node (lf 112711552835717) (lf 7527082313574408159256) (lf 112711552835717) (lf 112711552835717)) (node (lf 67624193450011) (lf 8855355999663247949896) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108004270019068102) (lf 81365337014280) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302812229816) (lf 111063828348996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47830836387863) (lf 7527172387765978988572) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450145) (lf 141303619682337) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 84671790792716) (lf 16980353229) (lf 16980353229)) (lf 3252619)) (node (node (lf 52231030431767) (lf 9298239963929923944478) (lf 52231030431767) (lf 52231030431767)) (node (lf 129206375243915) (lf 1157552657516003348) (lf 129206375243915) (lf 129206375243915)) (node (lf 136904835899593) (lf 115458653700116) (lf 136904835899593) (lf 136904835899593)) (lf 3195211)) (node (node (lf 8781505959783715618958) (lf 9298086850338686091310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 141300398063666) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 1044946171204288534) (lf 16577896691) (lf 16577896691)) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 878288799225069596) (lf 1597587) (lf 1597587)) (node (lf 168228903354419) (lf 8855419039062914973748) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929206032956583854226) (lf 1157555959406379078) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641074869) (lf 107762474844186) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 6420178592157042720796) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 9371900864724097204300) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 84665750994952) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034554964132026) (lf 127557442535506) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50031738740763) (lf 9372080982320913285148) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 1157503178955145228) (lf 125907840311429) (lf 125907840311429)) (node (lf 14966972575) (lf 7748380186566983991310) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 15369347241) (lf 9372026945722454507560) (lf 15369347241) (lf 15369347241)) (node (lf 121509793849485) (lf 130852689133590) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 909811792090447894) (lf 16846250187) (lf 16846250187)) (lf 3490139))) (node (node (node (lf 581655) (lf 6862900443329807499280) (lf 581655) (lf 581655)) (node (lf 65424633258023) (lf 9372062982216054931510) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 1157559258746617938) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684415537923153974) (lf 11140481062) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 6862963500321660567580) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341855) (lf 9298239990318203011150) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 15972810760) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609204125884) (lf 9003083072441500418116) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043618171440365453450) (lf 7527109338470707314718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 88520215674894) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 9002902898769591320590) (lf 1810593) (lf 1810593)) (lf 3522857)) (node (node (lf 12215238823) (lf 7527172396562072010796) (lf 12215238823) (lf 12215238823)) (node (lf 114912858267791) (lf 1157559254988521498) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 13153894422) (lf 69826438094895) (lf 69826438094895)) (lf 3211625))) (node (node (node (lf 42334217707533) (lf 9372080975723843518480) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 8855401027962940342330) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 78066802081800) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 9224281855247157641254) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99516339626117) (lf 8043600157037493141532) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 9372026973210245202010) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1107994367903711240) (lf 6241869853) (lf 6241869853)) (lf 9445881521099733975230)) (node (node (lf 8117414157133615939732) (lf 8043708244528061857822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1044953874766045380) (lf 1157562552718147598) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16443547845) (lf 1125981278890541076) (lf 16443547845) (lf 16443547845)) (lf 3178821)) (node (node (lf 103365905588364) (lf 9150666019036560490540) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 17248600134) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913600174) (lf 137447141163030) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3277173))) (node (node (node (lf 7527046280383705464964) (lf 8043618169236979400728) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104466222637210) (lf 9150539933640156676168) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401625) (lf 1044916484389896200) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 134153572876356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447049751) (lf 7896125283639350624284) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 141296639508488) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 81373390077966) (lf 6376087631) (lf 6376087631)) (lf 3449251)) (node (node (lf 105014032031887) (lf 8855256902879259574312) (lf 105014032031887) (lf 105014032031887)) (node (lf 8634004080183119200394) (lf 1157560354097512468) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 135249863294996) (lf 132506789159081) (lf 132506789159081)) (lf 3342667)) (node (node (lf 3288702993) (lf 9298276001523035996206) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 141302814277682) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880275) (lf 1126010965704917014) (lf 16577880275) (lf 16577880275)) (lf 3277179)))) (node (node (node (node (lf 13221601413) (lf 981891931754414110) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 9371846809433940754486) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 1157562556476244038) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 130852219371546) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849072136) (lf 7379409283991684235292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 8855419052257054507084) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 882796790993436680) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615733) (lf 130857453863016) (lf 8389615733) (lf 8389615733))) (node (node (lf 120407194837147) (lf 7527046288075924013086) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412670170696942895236) (lf 1157516373094875148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761945) (lf 107761669537806) (lf 761945) (lf 761945)) (lf 3326235)) (node (node (lf 15369412781) (lf 8855220876281263800364) (lf 15369412781) (lf 15369412781)) (node (lf 990906280989769868) (lf 135250735710230) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533741) (lf 1098962979258581014) (lf 8389533741) (lf 8389533741)) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 9371765723749927010320) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669479) (lf 8855337977568157040698) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 1157559260223012968) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672215) (lf 115459861659686) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039680132513813) (lf 9371720694350722990108) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325179) (lf 9371927890719907987540) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 108856349179912) (lf 138003407855819) (lf 138003407855819)) (node (lf 69826975227999) (lf 9224281872839343685702) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 33537051025429) (lf 8043618172535514284062) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259970569) (lf 17248141326) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 693635708220522516) (lf 2105553) (lf 2105553)) (lf 3326259)) (node (node (lf 10920940896786848227336) (lf 8043699245025388494892) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 131406606491851) (lf 11141390374) (lf 131406606491851) (lf 131406606491851)) (node (lf 13503584176538449985582) (lf 15570108438) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244397))) (node (node (node (lf 112710479093899) (lf 9297861658262689251352) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622761) (lf 9150566947541339553850) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 891790796242665480) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 9224471006431507546150) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6641530511650192507012) (lf 7600896313666168111132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2105535) (lf 9298276037806919712880) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1098989367538040840) (lf 8389369885) (lf 8389369885)) (lf 1056895)) (node (node (lf 17044242358287) (lf 8043735266125826129950) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486246156383649867) (lf 17248190484) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528037642313) (lf 7453232284685629177876) (lf 66528037642313) (lf 66528037642313)) (lf 3293509)) (node (node (lf 131403519221927) (lf 9372080991117006307372) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 15570575464) (lf 5436416017) (lf 5436416017)) (node (lf 7584211049) (lf 1098986069003108374) (lf 7584211049) (lf 7584211049)) (lf 3277175))) (node (node (node (lf 25840603766799) (lf 9150503878454858579992) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451571470490) (lf 9298239987019668127816) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973286937) (lf 84664140349448) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041455445884986) (lf 115462009143366) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 48929945346069) (lf 9371864809538799108124) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 17247387656) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 9529638926) (lf 6376054815) (lf 6376054815)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 8855274917277769089064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436448843) (lf 141297579147286) (lf 5436448843) (lf 5436448843)) (node (lf 1080992018976014504) (lf 8560181044298291658772) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162451)) (node (node (lf 7583703057) (lf 7896026217641687826484) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 141304022384690) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 1071984262045827094) (lf 68727597867061) (lf 68727597867061)) (lf 3416479)))) (node (node (node (node (lf 122889) (lf 1135039060579942512) (lf 122889) (lf 122889)) (node (lf 12416622741) (lf 9298077847537477845046) (lf 12416622741) (lf 12416622741)) (node (lf 102762974726248130400632852) (lf 1157552661139882058) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298262528114529304756) (lf 8560181047596826542106) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 936845490254913678) (lf 7895918118056491204636) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341815) (lf 9150666036628746534988) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961290) (lf 1071947978161569800) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389566557) (lf 135256305746036) (lf 8389566557) (lf 8389566557))) (node (node (lf 120407060603019) (lf 7600842271570151194654) (lf 120407060603019) (lf 120407060603019)) (node (lf 5839118407) (lf 1157532865769537548) (lf 5839118407) (lf 5839118407)) (node (lf 1827037) (lf 127552879132686) (lf 1827037) (lf 1827037)) (lf 3473693)) (node (node (lf 125356406571140) (lf 9371756731943835041836) (lf 125356406571140) (lf 125356406571140)) (node (lf 61028197556295) (lf 10805788698) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600843820) (lf 891803990382395414) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3539297))) (node (node (node (lf 10403029131) (lf 9371864802941729341456) (lf 10403029131) (lf 10403029131)) (node (lf 135252682408119) (lf 9150503897146556252218) (lf 135252682408119) (lf 135252682408119)) (node (lf 8117540287063797563540) (lf 1157559260625666158) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805995245751) (lf 137450094542886) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626131) (lf 6862999529118679597084) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226783) (lf 9372081013107238862932) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 135247849472008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 9224471026222716846154) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85835946946058649289785356) (lf 9371783745845017919518) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595147973) (lf 945844441963970574) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 882786895388655636) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 128104984289447) (lf 8855364991469339918380) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439662223) (lf 1157559255793827878) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735727) (lf 16778215446) (lf 140203907735727) (lf 140203907735727)) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 9371657641756916432920) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622825) (lf 9298239979323086733370) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 1071934784021839880) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554777) (lf 15570108466) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7822230220957683957892) (lf 8855274910680699322396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2105533) (lf 88520216551438) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1071984262045827080) (lf 14832853149) (lf 14832853149)) (lf 2105599)) (node (node (lf 52228882915343) (lf 9150566932148176764958) (lf 52228882915343) (lf 52228882915343)) (node (lf 129206509478091) (lf 1157533965818052628) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098120) (lf 9224119715764967358484) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424585)) (node (node (lf 131404458745999) (lf 8855355985369596788782) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948559) (lf 17248977012) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 1044943972181000214) (lf 132506789224625) (lf 132506789224625)) (lf 3424633))) (node (node (node (lf 113811198713999) (lf 9371927857734559154200) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 9372081006510169096264) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 108856348950536) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 135253218738246) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 84628054252200188107194376) (lf 8043744272225569259548) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178126521434181) (lf 115459526115336) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070935) (lf 1044913185855029262) (lf 14967070935) (lf 14967070935)) (lf 3457297)) (node (node (lf 270365) (lf 9371846801737359360040) (lf 270365) (lf 270365)) (node (lf 5167996941) (lf 10804936726) (lf 5167996941) (lf 5167996941)) (node (lf 909419) (lf 8781559987581718446100) (lf 909419) (lf 909419)) (lf 3293523)) (node (node (lf 16174686383) (lf 8043618184630142189620) (lf 16174686383) (lf 16174686383)) (node (lf 133604958691475) (lf 1157552660737228868) (lf 133604958691475) (lf 133604958691475)) (node (lf 1675407239156768820) (lf 1108019656671526934) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539325))))) (node (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 16174686377) (lf 9371864822732938641460) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056162730178) (lf 1157536168196784198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 7748380193164053757978) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 927837191354318991) (lf 9372080980121890029592) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 8043735291414593568844) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 135247849242632) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 134153975529546) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111478853765) (lf 141303753916424) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587351) (lf 84671925010446) (lf 17114587351) (lf 17114587351)) (lf 3375385)) (node (node (lf 1319065) (lf 8855419032465845207080) (lf 1319065) (lf 1319065)) (node (lf 114912724082829) (lf 141301337702422) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255266891) (lf 84665750994966) (lf 8255266891) (lf 8255266891)) (lf 3424599))) (node (node (node (lf 319503) (lf 6862891436130552741904) (lf 319503) (lf 319503)) (node (lf 1098981675520925844) (lf 9150666024534118629430) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134705007206611) (lf 1157562556744679498) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 9003083049351756234778) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 115459056894099) (lf 9371657643955939688476) (lf 115459056894099) (lf 115459056894099)) (node (lf 8523341879) (lf 9372081008709192351820) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139091) (lf 13556596744) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 1107994367903711282) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8043492070650799079562) (lf 8043600158137004769310) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117661167575234) (lf 1157559254048997388) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810649) (lf 1071934784022134798) (lf 1810649) (lf 1810649)) (lf 3424553)) (node (node (lf 100067236446375) (lf 8855274919476792344620) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858300615) (lf 1157540563290570778) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 1107976775717404694) (lf 69826572574799) (lf 69826572574799)) (lf 3309923))) (node (node (node (lf 1155085) (lf 9298239956233342550032) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 8043735281518988918842) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 1157562559563251828) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371592886) (lf 9224263840848648126502) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 117108525703317) (lf 6863008536317934354460) (lf 117108525703317) (lf 117108525703317)) (node (lf 1056831) (lf 9372081014206750490710) (lf 1056831) (lf 1056831)) (node (lf 6241869909) (lf 945864778902454280) (lf 6241869909) (lf 6241869909)) (lf 140204578824415)) (node (node (lf 121506572230805) (lf 9150503881753393463326) (lf 121506572230805) (lf 121506572230805)) (node (lf 8560262142083443769540) (lf 1107974028549603342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 1071938082556788756) (lf 16443580645) (lf 16443580645)) (lf 3506497)) (node (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 2105394) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 130849266090006) (lf 140203773255855) (lf 140203773255855)) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 7822230218754297856024) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949019) (lf 9150503904843137646664) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568621101254) (lf 747678904554258440) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302006923448) (lf 115461874925636) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3691192343) (lf 8043681221830785957916) (lf 3691192343) (lf 3691192343)) (node (lf 2105521) (lf 141303753916449) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 127552744914956) (lf 14832738461) (lf 14832738461)) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 9372026940224896368670) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 129207314800843) (lf 1071945231933227028) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108474212521) (lf 127553281785876) (lf 128108474212521) (lf 128108474212521)) (lf 3244363)) (node (node (lf 3288719405) (lf 9150666020136072118318) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 141300800766002) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 1071967769371164694) (lf 16846332147) (lf 16846332147)) (lf 3187075)))) (node (node (node (node (lf 106662426919044) (lf 878304192388087836) (lf 106662426919044) (lf 106662426919044)) (node (lf 168229171789875) (lf 9372026952319524274228) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206034056095482002) (lf 1157559257941311558) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 108861986488346) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398537) (lf 6641539521041959993372) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980091067) (lf 8855401037858544992332) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 909811792090447880) (lf 52232909905947) (lf 52232909905947)) (node (lf 9298289549712696230074) (lf 130855977467986) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1270064576834289691) (lf 6862945487022662680606) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8412670172896167502018) (lf 1157506477490077708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 9002758783581515202574) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 12148088965) (lf 9372062974519473537064) (lf 12148088965) (lf 12148088965)) (node (lf 121509793800333) (lf 141303216979990) (lf 121509793800333) (lf 121509793800333)) (node (lf 137454927306954) (lf 945840589646282774) (lf 137454927306954) (lf 137454927306954)) (lf 3318163))) (node (node (node (lf 581671) (lf 8043492064049366286352) (lf 581671) (lf 581671)) (node (lf 65424633258007) (lf 9372080996614564446262) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319253) (lf 1157560358258262098) (lf 134704470319253) (lf 134704470319253)) (node (lf 1684412239320891446) (lf 107763280150566) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801155093) (lf 7527046286976412385308) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325111) (lf 9372026966613175435342) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 16375513096) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 9076870048736472842308) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 7600896314765679738910) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 40136939708425) (lf 141296773808142) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 9076842997451894620174) (lf 1777873) (lf 1777873)) (lf 3359023)) (node (node (lf 1384489) (lf 9371846803936382615596) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 1107974029354909722) (lf 122609439695047) (lf 122609439695047)) (node (lf 13503584177088541573198) (lf 13288128534) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3228009))) (node (node (node (lf 95117487743115) (lf 5829873772398985314328) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416639145) (lf 9298122885732774887482) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 747675606019325960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 8781596026274342125606) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117108525670533) (lf 9371765730346996776988) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564857) (lf 9298276025712291807322) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1126008766681628680) (lf 8389369941) (lf 8389369941)) (lf 9445881521099197104318)) (node (node (lf 8117414157133615939724) (lf 8855364983772758523934) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 141297176461332) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 6125012668180596998164) (lf 2007269) (lf 2007269)) (lf 3195205)) (node (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 17248632906) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 891820483057057814) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3309941))) (node (node (node (lf 7527046286980775231620) (lf 9371783742546483036184) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 137451705696443) (lf 8855419050058031251528) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901717) (lf 1071938082556772360) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 135253084520516) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 5838921751) (lf 8043699236229295472668) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 141297176444936) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 7305577264003856629774) (lf 8523604059) (lf 8523604059)) (lf 3482023)) (node (node (lf 122606218076303) (lf 9371765736944066543656) (lf 122606218076303) (lf 122606218076303)) (node (lf 8634058123378647646346) (lf 1125988427461771284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835670185) (lf 137448886583316) (lf 136904835670185) (lf 136904835670185)) (lf 3391821)) (node (node (lf 7583703085) (lf 9372062977818008420398) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 141303619682354) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846315731) (lf 1044950569250865174) (lf 16846315731) (lf 16846315731)) (lf 3342715)))) (node (node (node (node (lf 1220741) (lf 1144021519950659638) (lf 1220741) (lf 1220741)) (node (lf 11363716799950966136882) (lf 7822338321638029361206) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135158293) (lf 945866983227408458) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 134150754304026) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82209907429036952849055752) (lf 7526983236581629083676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 9150566957436944203852) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 891803990382395400) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 134156391448686) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 102814874558611) (lf 8043555122140730982430) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 17248124940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 108861181181966) (lf 1056857) (lf 1056857)) (lf 3375389)) (node (node (lf 125356406571176) (lf 9297942734051098345516) (lf 125356406571176) (lf 125356406571176)) (node (lf 990906280989720716) (lf 141303753916438) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7583932461) (lf 1107970178647539734) (lf 7583932461) (lf 7583932461)) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 8043618164838932889616) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802505322663) (lf 9371846811632964010042) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 1157560359734657128) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672183) (lf 130853024677926) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86321931657363) (lf 6715398554930970476572) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819292335) (lf 9298239993616737894484) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 111055640870920) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826975227967) (lf 9224416983027188301898) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 51129237069845) (lf 8855274911780210950174) (lf 51129237069845) (lf 51129237069845)) (node (lf 99135754527527676485861384) (lf 1157532865903755278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 747678904554274836) (lf 1712289) (lf 1712289)) (lf 3391797)) (node (node (lf 11879653543) (lf 9150503889449974857772) (lf 11879653543) (lf 11879653543)) (node (lf 122609439694991) (lf 17248337958) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735787) (lf 15972810774) (lf 140203907735787) (lf 140203907735787)) (lf 3309933))) (node (node (node (lf 112711552835723) (lf 9371648634557661675544) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622745) (lf 9298140900131284402234) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 909805195020582920) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 13153894450) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7822122132367603810436) (lf 7822257242551085383708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548473) (lf 9372063014101892137072) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1126010965704917000) (lf 14832853205) (lf 14832853205)) (lf 1056893)) (node (node (lf 34636696870935) (lf 8043744273325080887326) (lf 34636696870935) (lf 34636696870935)) (node (lf 1486246157188956235) (lf 88520618557460) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66528037642281) (lf 7748380189865518874644) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 105015105872015) (lf 8043618181331607306286) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 17248878696) (lf 7583965201) (lf 7583965201)) (node (lf 7584161841) (lf 1107993268392067094) (lf 7584161841) (lf 7584161841)) (lf 3309943))) (node (node (node (lf 43432789811215) (lf 9298077831044803428376) (lf 43432789811215) (lf 43432789811215)) (node (lf 137451705688218) (lf 9372026963314640552008) (lf 137451705688218) (lf 137451705688218)) (node (lf 8120901657) (lf 180232) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445753914) (lf 127556637229126) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 48929945346057) (lf 8043708243428550230044) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 141300398063624) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 882783596853772302) (lf 8523604047) (lf 8523604047)) (lf 3375377)) (node (node (lf 999903581619609742) (lf 9150422822457658785832) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5167996997) (lf 141298384551958) (lf 5167996997) (lf 5167996997)) (node (lf 1117020815994978472) (lf 8781541973183208931348) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195219)) (node (node (lf 11879702701) (lf 8855256909476329340980) (lf 11879702701) (lf 11879702701)) (node (lf 118211795902611) (lf 1157533969039278148) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528305913909) (lf 1126027458379579414) (lf 66528305913909) (lf 66528305913909)) (lf 3441021)))) (node (node (node (node (lf 188425) (lf 1144046259834699888) (lf 188425) (lf 188425)) (node (lf 16443187381) (lf 9371864823832450269238) (lf 16443187381) (lf 16443187381)) (node (lf 102762974726248130400518164) (lf 1157555959674814538) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040562678857908) (lf 8781541976481743814682) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 936845490254913676) (lf 8043492070646436053020) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228341807) (lf 9298239989218691383372) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 1098969576328445960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566525) (lf 137455329034356) (lf 8389566525) (lf 8389566525))) (node (node (lf 120409073885339) (lf 8043564129339985739806) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468220762757857351) (lf 1157536164304470028) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 130851414065166) (lf 1827033) (lf 1827033)) (lf 3490077)) (node (node (lf 1368103) (lf 7527091331768779194412) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 17248239642) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639371844128178220) (lf 909818389160312854) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3162467))) (node (node (node (lf 13624254603) (lf 8855364976076177129488) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974287311014) (lf 9298077849736501100602) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834406036) (lf 1157560360137310318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310192311) (lf 891803990382493734) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670547) (lf 7527082315773431414812) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325167) (lf 8855419057754612645974) (lf 17114325167) (lf 17114325167)) (node (lf 8191345281055680184474) (lf 945863679390810120) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186097745982) (lf 9224480033421971603530) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663781805736280084) (lf 8043681222930297585694) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128107132035271) (lf 1157552657113350158) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990885) (lf 891794094777614356) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 128105521160359) (lf 9371873825534146887724) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532684431) (lf 1157560355305472038) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 108856349179926) (lf 132507191861423) (lf 132507191861423)) (lf 3309935))) (node (node (node (lf 112711552868493) (lf 7527028270378879615000) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 1098956382188716040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 15972810802) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7822230220957885309060) (lf 9150422815860589019164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515697) (lf 88520619204628) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1108016358136594440) (lf 14832804045) (lf 14832804045)) (lf 2105597)) (node (node (lf 52231030431771) (lf 9298140884738121613342) (lf 52231030431771) (lf 52231030431771)) (node (lf 113813212455051) (lf 909815645347594260) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621361844068098088) (lf 107762072190996) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457353)) (node (node (lf 855780697969049742) (lf 9298077843139431333934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 17248993398) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731804368) (lf 1071965570347876374) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3449251))) (node (node (node (lf 113811198828687) (lf 9150666008041444212760) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 8855365009061525962828) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 111055640641544) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163867) (lf 137452242026566) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 972878685320454292) (lf 8855401011470265925660) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 178126521466949) (lf 141301337702408) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070927) (lf 1071934784021905422) (lf 14967070927) (lf 14967070927)) (lf 3490065)) (node (node (lf 270361) (lf 8855355982071061905448) (lf 270361) (lf 270361)) (node (lf 44535388872717) (lf 17247387670) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007723) (lf 9224443974938138624020) (lf 1007723) (lf 1007723)) (lf 3342675)) (node (node (lf 11879686313) (lf 8855274923874838855732) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 1157555959272161348) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675405039931916340) (lf 1126034055449444374) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3359103))))) (node (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 8855364995867386429492) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 1157540566243360838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 9076545766473557393434) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354310794) (lf 6198817663272125448220) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107741) (lf 8855392030659290234956) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 137447140933640) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134010) (lf 135253487173706) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 50029859676187) (lf 9298239962830412316700) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377247941) (lf 137449758998536) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 91268994875406) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 1319057) (lf 9150566937645734903848) (lf 1319057) (lf 1319057)) (node (lf 121509793849541) (lf 127554154201110) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846282987) (lf 882790193923571734) (lf 16846282987) (lf 16846282987)) (lf 3539287))) (node (node (node (lf 581647) (lf 8043483056850111528976) (lf 581647) (lf 581647)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 1157552661676752978) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826975031351) (lf 9076870025646728658970) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 6862945485923151052828) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 8855401038958056620110) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439131) (lf 14093533192) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 1126010965704917042) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618172539944263826) (lf 9371765731446508404766) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117661570228418) (lf 1157562552583929868) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810641) (lf 7748515294555805351950) (lf 1810641) (lf 1810641)) (lf 3457321)) (node (node (lf 11678318759) (lf 9297996777246626889772) (lf 11678318759) (lf 11678318759)) (node (lf 114912858300559) (lf 1157552657918656538) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 1125991174495322134) (lf 69826572574767) (lf 69826572574767)) (lf 3342691))) (node (node (node (lf 24740957921293) (lf 9372026932528314974224) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 8855392020763685584954) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 1126035157578367094) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050111280234678) (lf 8781559997477323096102) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 117108257235077) (lf 7527091322972686172188) (lf 117108257235077) (lf 117108257235077)) (node (lf 466993) (lf 9150666044325327929434) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1071965570347876360) (lf 6241869901) (lf 6241869901)) (lf 140204578824383)) (node (node (lf 121506572230797) (lf 9298077834343338311710) (lf 121506572230797) (lf 121506572230797)) (node (lf 972891882211819716) (lf 1157560353694859278) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638241477) (lf 1098959680723664916) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 11879686285) (lf 9298140892434703007788) (lf 11879686285) (lf 11879686285)) (node (lf 5436465229) (lf 17248583748) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788374734) (lf 134148203626518) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3539313))) (node (node (node (lf 6346382602072256233604) (lf 7896026202248525037592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 138001394393243) (lf 9298077857433082495048) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108007568553951430) (lf 9932275720) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854496202495295672) (lf 127556503011396) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47832447000599) (lf 9371846795140289593372) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105505) (lf 141304022384673) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 135249326424076) (lf 16980353181) (lf 16980353181)) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 9298275992726942973982) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8634058124478226456770) (lf 1157555956050935828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803273) (lf 130851816718356) (lf 136905372803273) (lf 136905372803273)) (lf 3260747)) (node (node (lf 3288719377) (lf 9298239972726016966702) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 115459526115378) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1098989367538040854) (lf 16443662547) (lf 16443662547)) (lf 3219847)))) (node (node (node (node (lf 10000375941) (lf 981891931620196380) (lf 10000375941) (lf 10000375941)) (node (lf 168229171806259) (lf 9372080995515052818484) (lf 168229171806259) (lf 168229171806259)) (node (lf 1744981) (lf 1157560357452955718) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 111061009776666) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907356971112272592904) (lf 6715326497336932417564) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058221) (lf 9150548943038434689100) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1098962979258581000) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372076526007534436538) (lf 134154512400466) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 87421711769747) (lf 8043537107742221467678) (lf 87421711769747) (lf 87421711769747)) (node (lf 7822338331541218279556) (lf 141296639590412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778329) (lf 9224119712466432475150) (lf 778329) (lf 778329)) (lf 3522841)) (node (node (lf 15369412777) (lf 9372080988917983051816) (lf 15369412777) (lf 15369412777)) (node (lf 990906280989769924) (lf 134151224066070) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389533803) (lf 1044919782924828694) (lf 8389533803) (lf 8389533803)) (lf 3375457))) (node (node (node (lf 1677860873) (lf 9371657637358869921808) (lf 1677860873) (lf 1677860873)) (node (lf 65424633159703) (lf 7600959380553625829434) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 1157562557281550418) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537855774774) (lf 108862791794726) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801187861) (lf 8043555121041219354652) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325103) (lf 9372062995410194464846) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 16509747208) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243729007) (lf 8781560015069509140550) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 7822257243650597011486) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 1157509776159227918) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 9224443971639603740686) (lf 2105561) (lf 2105561)) (lf 3277107)) (node (node (lf 57727112241161) (lf 7600977387255553949740) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 1125988427864424474) (lf 131405532717255) (lf 131405532717255)) (node (lf 13503584177088541573166) (lf 13556596758) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3309929))) (node (node (node (lf 112709673787531) (lf 6862891440528599253016) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639129) (lf 9371909862027747311674) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 9529573384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 9002956955159259398182) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117110136348821) (lf 7379535384781250838556) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564849) (lf 9372063002007264231514) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 945866977925742600) (lf 6241820701) (lf 6241820701)) (lf 9445881518900173848766)) (node (node (lf 8117414157133615890572) (lf 9298086841542593069086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081294923) (lf 747686058761961492) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 747678905359712276) (lf 1876165) (lf 1876165)) (lf 3227973)) (node (node (lf 91277957943850287122137102) (lf 9298276000423524368428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 14094180434) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696787118) (lf 945863679390810134) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3211639))) (node (node (node (lf 7527046286980976582788) (lf 7822338305145354944536) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1126004373065261210) (lf 9298140907827865796680) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 1098959680723648520) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 137452107808836) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1253401) (lf 8855355975473992138780) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 1318920) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 7453151216593801478158) (lf 6376087583) (lf 6376087583)) (lf 3514795)) (node (node (lf 999887088878043278) (lf 7379535391378320605224) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8634058124478159274122) (lf 1157562553120800788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621449416) (lf 891794094777843732) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359055)) (node (node (lf 3288670225) (lf 9372080992216517935150) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 135250735710258) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 1071972167417741334) (lf 2007157) (lf 2007157)) (lf 3375485)))) (node (node (node (node (lf 13221666949) (lf 981891933633462330) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 7896125297933001785398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1157540566511796298) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618382004) (lf 135250265948186) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 97316511015053) (lf 7600770212876601507868) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 9298140910026889052236) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 909818389160312840) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615709) (lf 135255903092846) (lf 8389615709) (lf 8389615709))) (node (node (lf 120407060603027) (lf 9371720695450234617886) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 141296639819788) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 111060204470286) (lf 729121) (lf 729121)) (lf 3391773)) (node (node (lf 125355869667460) (lf 9371729710346070769708) (lf 125355869667460) (lf 125355869667460)) (node (lf 1695823) (lf 137449758998550) (lf 1695823) (lf 1695823)) (node (lf 8389238829) (lf 11140382742) (lf 8389238829) (lf 8389238829)) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 9371783738148436525072) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465954168998) (lf 8043699252721969889338) (lf 104465954168998) (lf 104465954168998)) (node (lf 134704470204565) (lf 1126027460996972648) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775308983) (lf 134151559610406) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99516071190675) (lf 6862972507520915324956) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292319) (lf 9372026969911710318676) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 127550328553480) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634747998) (lf 9003083075740035301450) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 33537051025421) (lf 9150422816960100646942) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912455614661) (lf 1157533965415399438) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 9932292116) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424565)) (node (node (lf 12416524455) (lf 9298077842039919706156) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717199) (lf 141298384650278) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090799) (lf 16375513110) (lf 132507192090799) (lf 132507192090799)) (lf 3211631))) (node (node (node (lf 112709673787525) (lf 6862900447727854010392) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622837) (lf 9371927876426256826426) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 945833992576417800) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 13288128562) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7822230220957885309074) (lf 7896044218846057807900) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548465) (lf 9372081028500401651824) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1044950569250865160) (lf 14832853197) (lf 14832853197)) (lf 1056889)) (node (node (lf 52228882915351) (lf 9150548917749667250206) (lf 52228882915351) (lf 52228882915351)) (node (lf 1486246157188972619) (lf 141297176690708) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129453998121) (lf 8781397857995132813332) (lf 62129453998121) (lf 62129453998121)) (lf 3211591)) (node (node (lf 131404458746023) (lf 9297996778346138517550) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448525) (lf 15973228654) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991730552880) (lf 1126007667169984534) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3375481))) (node (node (node (lf 43433863553039) (lf 9371864807339775852568) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 9298276015816687157320) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 3355623432) (lf 14564384981) (lf 14564384981)) (node (lf 13946297033705294348346) (lf 130855172161606) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 84628054252200188107210772) (lf 8043735265026314502172) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459212463857270853) (lf 141300532297736) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 909805195020648462) (lf 6375989279) (lf 6375989279)) (lf 3408145)) (node (node (lf 1318945) (lf 7822320299542938452008) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 1318934) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621220008) (lf 9002902902068126203924) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3227987)) (node (node (lf 11879702697) (lf 9297978767246163886132) (lf 11879702697) (lf 11879702697)) (node (lf 133605361361107) (lf 1157536168062566468) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 1099009158747635734) (lf 68727329169461) (lf 68727329169461)) (lf 3473789)))) (node (node (node (node (lf 319497) (lf 1144052856904466556) (lf 319497) (lf 319497)) (node (lf 12685058197) (lf 9371900852629469298742) (lf 12685058197) (lf 12685058197)) (node (lf 119311307530437) (lf 1157559258209747018) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 9002902905366661087258) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 8855148809891132719132) (lf 10403094675) (lf 10403094675)) (node (lf 4228341791) (lf 9372026965513663807564) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 409608) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 137455463252086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102815008776339) (lf 6862999530218191224862) (lf 102815008776339) (lf 102815008776339)) (node (lf 118211393167559) (lf 945844441829752844) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 134149948997646) (lf 1827025) (lf 1827025)) (lf 3359007)) (node (node (lf 30239724216359) (lf 9371765739143089799212) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556239) (lf 141297579343898) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441197944876) (lf 945847186716147734) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3195235))) (node (node (node (lf 10403045515) (lf 9371900831738748370960) (lf 10403045515) (lf 10403045515)) (node (lf 3825655833) (lf 9371864826031473524794) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 1126030759531855982) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050661371822294) (lf 1107976775717503014) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 9150666042126304673878) (lf 516157) (lf 516157)) (node (lf 9224371956933029675162) (lf 1098986069003108360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711701987074490430)) (node (node (lf 85837127663781805736280076) (lf 7822338308443889827870) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107668906183) (lf 1157555955648282638) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 909808493555531796) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 15637815465) (lf 8855392013067104190508) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297862) (lf 1125991177113255974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 111055640870934) (lf 140203773485263) (lf 140203773485263)) (lf 3441009))) (node (node (node (lf 95118293049477) (lf 7527046284777389129752) (lf 95118293049477) (lf 95118293049477)) (node (lf 67624059232283) (lf 9372062984415078187066) (lf 67624059232283) (lf 67624059232283)) (node (lf 999917878962176198) (lf 1107963581577674760) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775456441) (lf 16375513138) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2080579607) (lf 9297996768450533867548) (lf 2080579607) (lf 2080579607)) (node (lf 1515681) (lf 141300398063649) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1126030756914511880) (lf 16980353237) (lf 16980353237)) (lf 2105593)) (node (node (lf 34636696838159) (lf 9371927861033094037534) (lf 34636696838159) (lf 34636696838159)) (node (lf 129207314784459) (lf 1157536164841340948) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551554600) (lf 108861583835156) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539273)) (node (node (lf 1071961176731410598) (lf 8855364992568851546158) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948557) (lf 16778535034) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 1126008766681628694) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3473785))) (node (node (node (lf 783713206245908618) (lf 9372026936926361485336) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094074909) (lf 9150512914241415659596) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 115454224023560) (lf 14564368585) (lf 14564368585)) (node (lf 140204578857179) (lf 115462277578826) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 118759605141657) (lf 8855419025868775440412) (lf 118759605141657) (lf 118759605141657)) (node (lf 117111747322053) (lf 141302814277640) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 1098956382188781582) (lf 17114587355) (lf 17114587355)) (lf 3522833)) (node (node (lf 270353) (lf 9298077839840896450600) (lf 270353) (lf 270353)) (node (lf 5167947789) (lf 141300398063638) (lf 5167947789) (lf 5167947789)) (node (lf 876619) (lf 9076897043945958047764) (lf 876619) (lf 876619)) (lf 3391829)) (node (node (lf 11879686289) (lf 7822338320538517733428) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 1157559257807093828) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407238955171892) (lf 1126035154961088534) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p28461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1c26986e1144e0f540f9817f0dbe28ac36882e70be211b4493c6570fb21f6c37486eb0e2e1be43c9813f01221464081815b00e23e9c4934f778db61b8451386dd145a164c4cf8fe90dbe28ac368852f0a520b9c17082db05e60bfc50f85f108da13347bb85510cae1f64374877f083a029c080886901563f4a7bbc6dd0db628b417f8a1f099a1b7c515846d0be20c0c18086e1144e164c4cf8fcd10660f540bf88150da20b9c17282e105b6070c0c481ab13f218741408c330ba630ec0ec81cb16863ecc02a8065001a23347db80af17563e9c7bb815b124d3f6636d86df14561b8451386dd145a14cc2978fd90aa215544b6834b0b2616442a7899f143a062417f89f90c3a17cc5814fdd829a010c0064f2f8dba1b6c51686d10a420b9c16984d3050e146409f82c902c6040c7974fd98db61b7c51586e1144e1b7451685330a52164c2c8899f143a3fa47f18fdd072a011402e8065106623340bf81f309a60a1c7eb86f70dd21c5c09f81411fb211d47ef88689fd31b6c36f8a2b0a5e0b841248fe79ea621a27f2c05500193f8e36d86df1456287c36e8a2d0be21b845138593133e2bfc58185450c3a3f860c485709faf011402e883302fe3f5a7efc6db0dc2289c36e8a2d102a14cc297852905ce0b8408080c70172164c2c8800d133e287402a83949fbb1b6c3708a270dba28b417f8fdb8b2228727ecc1030db61b7c51586e1144e1b7451686d10a6614bc29482e705b6029c21f814b0bde233432b81310fb6164c2c886eb133e287437c839500ba20cc0f98fd787aa02527eac5e308c13f4e4668065029d3f463ec8fcf8fe61fc27e6c53305ce0b9402e809c9f97106c7b987d89f931b7c37085708ea71e343a94fc78bce150a387c6f10e1d2dae5b5864b16c53f162a0853b0dbe1b747e1c2230c293f063378bb09f7f134c0a04fbd9e961f627ddc2f90e9714e43a587e50f393ee629482e705b6053c04f814c9f6f1b6c29782e705c20b6c04f822501fa2da44fc80a910d13ed6051800c9f672d0c36d853305ce0b94581809b011620ca7d8c5330a5e004c1a54faf81463eb601f800c9f571b6c28485369163136c08d814c915722ac13e8279116122ae455828511bd3ea617683269eef3ddc0a04f858a421b6c7c24fa785a614840b94115823204540064fa58a321aec3fe878e9f471cd410c4f8d84861b5c13b86711f193e86028819a9f3f15240cc4f9d8bca150a7c4c1f5039504a623f843c824f04a4003812696370bac1ec84fd1f2e3e2429b835908fe0c522f0c6e107c6178258ccb1916360ba27cdc5e904753e6637085e09f2f135426b83149f2b1cfc1644f938ba616c27c4c3d91f1214da7c8c35907253e3e17583129f1b1aec7b8cf7105913e2e2f186409f130ce41e04f8785da00327c2c3c1078a16242e44f838b1a150a7c0c2291ab13dfe2f4863e9efb1bc43cd4f7b834608da7bcc6eb0fb53dde28c87170fe61e427bac18309ca01940a64f738fe61dfa3cbc6ef0f2e14627b8c73d0ffb1ffc3fe4f6f890619927b6c10d0eee1c463e887109ed7099472a4f698a8e0c4a7b3c56d0ccd3d960c28f530a5e0ba27b1c14104321c647b0c7dd0e6d3d7e2f485429ebb153c1c74f5b85fe0d2a5a7cb4f16a20ba25dacbc517860ba25d9cbb3176a0ba27acc2ad04d5086e10d81b703313d1e1758f469eaf137421f4f55830a121407f4f53830a03fa7a8c7650eed3d3e2c3854287030d3c1c0432185da0c8235fc6d30d7d3d3636a84d30592050439f8f4b8fe61c5a7a4c6d90bae0b243e087c30e853d1e215840a9e8b1ddc7a1c7d10fd13d062a685429e7f00241934f3d8ffe1e0a3b7c7ff0edd1ec63f287b09e77088c0cd479f8f3e14e2781c6e10dba1b6c55885a71555277636e899513b925d629082e705a604840b8497385ca0b4c2c481de92df1b8436f897512de154c4b947598bd63c0a391c78d0eb11b9e3738722960b0cbc5824f398bca184a79bc01500193cd62c38f338dc21b6c2e347658fa21d92798c22f16f93cbe0b889269e5b164c4cf4f2b88223c523bccbdb08222f1a372c6e50ef13ca61b882fc9e4f0bbc009838906293c961f78f2385fa3c8676a87729e3f005c0064f1d817e0032380c7e50e013c6e22083f09e33083478583ee9e2f1e343bd47a38f4614e278ac53907de1e8e3d18f138f761de2788c33b0add3c3e13586868dcb1b943d18ede9e1b0fc41078f0b8ef61e343984f09988210446004f0784563b9e29c8ee7041d3c16009800c9e071b7c36d82e105a63c0611b86409dff0dec76e49f7815a2da24fac01501b527c637086dd13e227d42c889f69dfb14bc2948015003210fa77dc13101653be61148b949def08ac1074ef58f4614e2779cee70a713bc62bf8edc9ddf3b0c3b24eed8dbe1b7421686129dd7084c774c539041a3b9e3d1872f8f761cba772c3711db93b3e76c8356932b1b8436e8ecf13293b5e76b82f88ed31e343b44ee38f423b7a770c37506a93b7e2bd85389dbb3b641aa4edb80263b2a76cc6e30ec91d5e3ab87629daf1d8476ac7e50e953b4e36f86db08b218fa768c2ff071d3b3e37086dd0b2a165c4f34995932a16444c94ecd80522de2765c03900191d5e3f387569d932ea460e849518511b8e3718ec78f4214e2762c5950b2e2b22761c7d10f413b061f88bd09d7f14cc297831f0689) (q (ReplayFast.packedGroup 6 0xd1c51545778c3a0ccc2bb4b7f81a62a8c2978533068e085457a8bf517f60cbc5154aa38a5e14cc1a38fd294571b8436e86db14f6164453a40d3945615141768a9f1546034c57a8a05803a2dfa4dcc6e10dba1b6c4dc8a0515ad034e2a286df0dba3f0c11185e70bca178c2a08545042a0dd417282db01a6005458bc1cb0335034e0078b17000e3e840694b178a52148417082d3001a027c25f823b06da02dc610822d17052a8e10a86df0dba14a42908be306fe0dd45518b1717ca10b4008803d04463f14006861506da027c2f284be95471b7c36e85290a42184c2a085e50bce0dfc1ba8b1717ca003c01e836d001a027c25f4a9f85ca0b4c16d82e11ec92a6604e8846951715644c54a3f8a9a0662515c5330a5e0d2c17686df0dba1484111854d0c2e1854192842d1fa925ee6008375184103162aa897a81871b7c36e80c50186185a01ac03515fd289e36e86db0dbe2b643708ad70a6614bc1a58a7b0aa600cc57f4a1f8c4a2b02509c6df0dba1b6c56c8625158928162ca89d293731b8436d89b88aef0cb460440378dc21b7c2bb86db15aa21fc4c58a750ab200dc57f49f797e23be45de49b98b2226062cb89cc92931b7c36e80bd0176185a479c6e10dbe14cc29783470add233621b8fb690ef17cc4fb483b845202da378c6f10dfd20ce2f980a916d11cfe0188afe842b1b6c36e8aa50dc22a7c4dc86df0db62a8c3708a9f042a26042aa873f17a9206617282e105b60b4c0f08039001a02fc112473f8dbe1cfc0c986e1042a15c239fc6df0db62a8c3708a9f042a26042aa896d00221b745528a05033217cc2a6854918651cde36f86dd0a5e14a430a86170bce10ea10ac96d00221b6c36f8aa30dba2a9417082db042a17bc2f985f1140a2a2c0c48261019e0892130c53305ce0b94037806d0072026a10ac96d0022011436f86db15461b7455285330a5e0b9c17282e1042a20ec04d803904c223cc03684d3050e062450282430e6e029c466473782f63d8a130c96d0db61b7455286e1153e01644dc42158db61b7455286e1153e284c37086db153e0f540f9817f12da011436f8aa30dba2a94368852f05ce0b8450282810486085443b8101014e086439a87370dd21bac37b873f0e32024416482611f7e23ca130c0710dbe1b7436d82e7028603147d38617129205645d542158dbe1b6c55182430dba2a9414086e1153e07cc0bf896d00222064368852905ce0b8416d82d308ea287c05380a911e6052c01d8a270dd21cd43f8821504c20b243a086eb0fb6194c30f8115147e081c11d80b684c31b6c36e8aa50da220cc4a48111022628fc54c826109921a7a419c6db10320a7c4194a278dbe1b6c55182430dba2a9414086e1153e07cc0bf88190da21cfc1648115001a28fc087829f1291287e36f86db154611d412186dd154a0a043708a9f07aa07cc0bf896d008a1b4429082e705a6086439a86e90dee1c1c39f809101ee0b24038815f02ea252250ec53305ce0b9404e4a13831226e62c989b893f3152437086df037215c24cfc239045602da4b6c2db05ca1b6c3708a9f0dba2a942c981cb1371249e3a582fc8f3b1e7429c48cd8152040443b48698a723bbc1a94833822a28fa40ac7170fe61c1a3e0c6ed0f811d7637086df0dba1b6c56c8ad513a2164402e8aa28e571b7c36d86408c3b2bdc57a832b15fd185e30e853d0c2d0f46008800c816f1b8436e86db145a289c79686db0dc2289c36e8a2d016e3f6a0f8c0a7087d02de36d86df145602dc434824902fa3c7450984710dc2289c1e8881503e20114032805d119a20cc0f98fd70dee1be437d86e90dd61bb438b87090e861e5479780f883e3205436d86df14561b74516875d0be627e405b886904921b845138f1d1426154c23883d10a6614a41ca82f303120cd44b6875f03e206cc378872a8ebb1b6c36f8a2b016e21a412486e1144e3c74509855308e20f4436e8a2d0da214cc29486570b221f7c50e86ed0eba205419a892705e60e5240ac6db016e21a478e8a1300663f3441940b7816e1b6c3708a270dbe28ac78e8a130aa611c436e8a2d0da2267c40a80a7019227e414082430cae1f643748fa2933f02dc36d86df14561b7451685f313f2032440a4927808a1b6c3708a270dbe28ac78e8a130aa611c41e886d10492195c3ed86eb124e05f437c88cd00b220cc0f98094924f011436d86e1144e1b7c5158f1d1426154c23886dd145a249c2c8883300ba287240ac52f05ce0b8407e40b78db61b8451386df14563c7450985530dba28b440a8a1f0be202dc00c83131ed2152c61940b78db6287c29485330db61b7451686e1144e3c745098591143a0e54022838f007a1b7c5158553102a14bc17382e10b26267c02e806300ca20cc4668fb30492090c43489f9001a02dc07e4fd38dc21b7c2a2856e9e3b1b6c3708a270dba28b478e8fda9f6f152c00c83149e3b1b6c3708a271e3a25b47ec86dd145a14bc1708593133e3f3441980311fcd3dde01e800c9e3b1b6c36f8a2b0dc2289c36e8a2d102a14cc29785290b263fa44cf8fcd10663ddc1c78395069600f4022806300ca15444668fb3143e3edc49385ef0be610fc78e89f89f6f1b6c36f8a2b102a14bc17382e108ea21a408080b90019249e36e86db145a0a1c26986e1144e0f540f9817f0dbe28ac36882e7124d3ece36e86db145a) (ReplayFast.packedGroup 6 0x1b4401d8115001a297408b8acb099219bc34f42178dba1b6c3708ad70dbe2b540f28a0d0be600447de8965153e21fc1248475008a207436882e105a6038c0708ac1016e08ec30f863b0ca61f6437487170e6a242410b803b0286003405188771fd6152c30a473582fa134c054861c842f1b6c36f86e115aa2a7c43f824908ea1b4436e8ad703ca28342f98fbd12ca038405b82e105a608ec30f86530fb21ba43f887350502004440e852905ce0b6c0a580a7042e1cac0068949017a2eac55b84cd0d3e19a4132883a8e571b7436d86e113022b5a37bc597042913460838fc0878f2dac5b441e58e5627e436d86e103ca00447de8965153e21fc36f8ad505c20b6c50f83c7044a153c0cb86f71f890f1e39586e10db6079429987410a5e0d240d48a1f1f7a259436f8ad5153e21fc124847502fa1b7456b86d105c20b4c2f7854b0476187c2f1863f0ca6184c18f87db05fe2ab4375821509ee0f1c3c984d08e4f1f0c3934a1f83ca1d0440cc5330a5e0d2a3a0ca9f006d1bde39586e10db606a430f89f9014e262c7de89650dbe2b5454f887f08ea05f436e8ad7103a1b44299852f03261bdc0718ac10c76150c3a08ab70be230cc7d080c500620d2c423805d17e11d0639586e10db6069c053898b00221b7c56a8a9f10fe092423a8045103a02fc40c800d0b86013402a8aad108e08541e3803103de3f5a37bc6dd0db61b8456b8b910d363f0a0f2c6db0dc23fc40c489cd0e5627e450f8fbd12ca2a7c43f86dd15ae1b7c56a87410dee2adc26685f11f8607947ef46f78dba1b6c3708ad7139a0a140538011153e21fc0be8045103a02fc067800d1212098402784d302820bfc423871714ea07ac3f986f69f8b0b84169823b016e03845c88b890c962e523a0c6db0dc2273436e8ad7103a1b7c56a85330a5e14a417082d306961d0453a85f10aee2adc192832308723f147f9c45904753fc61118a1f8db61b847de89650e562a7c43f82e105b608944fc854d031217bc4e6874103ca02dc0708fef143e3e2e36f86db1f15287e36d86df0dc22b542978521172a118450f4fef8dbe1b742148fed8bce184a0f2c6dd0db61b8456b82851f7a259439586df15aa2a7c43f824908ea05f436882e105a607923a0c6dd0db61b8456b89cd050a3ef44b2872b0dbe2b5454f887f049211d40be881d0da214cc29782e105a60d2c53a857706463f140f2c1a313d20a9c0f282c90e821bac3ed86530c3e08ea7e2c6dd0db61b8456b82851f7a259439586df15aa2a7c43f824908ea05f436880b7035603841518fc5108e07ac01982c901f21d04384c7dd0e113f1629982e705ca01ec04d4fbd85c20b4c7e2823b119a1b6c370881d1f7a0f427f5c6df0dba14bc29488770876185a7dec6db0dc2207446682d30a420b9c0b88fe90206187c36f8ad5153e21fc124847502fa011436e8ad70da22cc4051890910ee134c14385ef027e3ef43294fe9801e3f6e04f800c9f8b233436d86e1153e21fc40e86df1fb619042f185eb10ee003c006809f1f8921de36e86db0dc22b5c36f8ad50a5e14a417082db044a10f443b4fdb816e233436d86e1103a3f6c1e84fe79212134c054861d102a03da7f1c74105913f765c88b0301e22da27edc6db0dbe1b8456a852f0a420b9c1698fdb0c4a2b0423080a302e12336173803911993f6e36d86e1153e21fc29785211f8a028c5ca84611fc53f1629082e705a605c2598c52905ce0b6c087814a907709bc52e472b80221b6c3708a9f10fe207417082db16f23f74598800d1fb620ec11286e10dbe1b7436d852f0a420b84169854d1f8a08dc30980b701ce2b041fa872b08c120ee37086df0dba1b6c506883b0a9a3f1430a483b8dba1b6c3708ad70dbe2b542f9883a9f8b1b8436d852f0a420b8416985e30bce08f42308fc49fc7039c5604fdb8dc21b6c29082e705c20b4c04f81711fb53f7e07080b690ef2adc43b8a0c966300e47668b309fbb2de436d86e1153e21fc29082e705c20b4c03881751fb725940708237016d3f662a3856e9f0b1b8436d85331f0a1732268c4d10a313f5e0be80fb012a3f5638487dd0df13f4e55b80cf14193f1656080e7016d3f0e05386db0dbe1b8456a8a9f10fe092423a817d008a1b7456b8b9101ee17c42f98707156e283437480cf0e2e18744844fbf8a9215ba7d9c6dd0db61b8456b86df15aa17c42f98ab70192283239cc7ff0e713e8e29782e705c2003c0804b2f897e19a434f498180a601444c082148def1b8436d83d302f61bdc29782e1012a00cc7a9887e87231b8436d85330a520b9c17282db07220d84020804306ba2b2c04c814d1f4e2ab4423890912ca01d40838b2e9f43092432980fb0fc21c363cc870c9ec7010400640358aae00d2797c6e10db607642e44bf59812306c1cd8c309517027c7d6461d850e05022bbc5770c3a2fd41978bfa90772fb45dd82e105a62e4411b883a818b1b8436d80c50aa62a2a062c6e10db6031453a473f8aaa1cfa796cef90f1d3c7629482e705b63f7406a4f0b8e121f743c946ed8dda1bea77cc7ff0e3d3bbe29785210142117a5f8c01706291f3e3f387ce97071b7c36e86db0bc618fc32086150882089c1088b7f87da3c2c1054a2b8dbe1b74111854d0c29233601d8fa681a72334069431986320bea466c2eb1199034e10a80d315462dfc2bb852f0a66))) (q (q (ReplayFast.packedGroup 6 0xd7c250c1cb0191107637086db0172040c1c88ab7018e2b2c25a8043103a14bc294800d002a006421d43918db61b7c3708ad505ca0b4c16d82e11eca21fc12484750a660b9c0b2809d108e1b7456b828709a605ec368852f0be202ac1c8813d0dd21c6438387d90dd603ec32b87810066154420e8a7505e60d2a1bec52f0a420c8c22f40c78dc21b6c06384e9158214bc29084eb155a0b4c17384ef12ca05d41d8845f07ce1b7456b84d30172040c1a6851100e201e4423807d13d2079c1be86f30f12128433484870146010c097812b05b609b21bec0370dba1b6c3708ad7050e134c0bd82e505c20b6c16986f50e2a024c09e80f11eca21fa063c6dd0db61b8456b80c714ba19bc1be40c7818e127e16d82d304d90df605c8103069a1b7436d86e115ae0a1c269817b0dbe2b5436882e105b6127c3c486f30e2a1fbc09e869f014e17bc2f982251419031e24380b902060d3401b86dd0db61b8456b828709a605ec297852105ce0b8416986690b16127c34287890bd217b4379823b08c21c5405b8ac1027a039c053872a81730d3401b86e10dba1b6c29082e705c20b4c0b8896501722b2c083837d10fe038405b80c71762162c7cd8684818f1b7436d86e115ae0b6c16980c686fb1b6c37082d30a420b9c0b8896509de041c36e8ad7050e134c0bd852f05c20b6c07e80a7027a1c543798789093e031e334866f107502e636e86db0dc22b5c14384d302f60594299852f0a520b9c17080b9018e21fc07e80a71f6604f45d5871d01a61bbc3fc877f0729031e05c86db0dc20b4c290803705ce05c44b286dd15ae1b7c56a852f0a52038c0708ac1016e031c1be8ab707e612fc230858b0c761a1a1bec24908ea0a1c269817b0da20b8416985f1015604f438b861d0475031e01b86db0dc20b4c29082e702e2259407080e30dbe2b5423a80b9090e1b7456b828709a605ec12e89490fea2adc2f880ab027a1c645cf86eb1e1a1e0420d40b98db61b841698521006e0b9c0b8896505b6055c0828a5d01722adc54f887f01560df4334827081731b6c37082d30a420b9c0b88965020a29744a4852f05c21fd443f80fd0db61b841698521006e0b9c0b88965020a29744a487f510fe054c7d980c7017201041b080d3168502e605c86db0dc225b640e800c8feb1b6c37082d30a4200dc173817112ca1b7456b881d0dbe2b54368852f0a5211d412480e301c22b0405b83f308c212fc30f863b0cd2150c3f885ef0a9e10e23f8c28709a61a7c7e8865281731b6c37082d30a4200dc173817112ca041452e81570dba2b5c14384d30dbe2b54368852f05b609bc33484b3014a029c1be8ab7017e02e4506887f0be6090c23a80e30d3e2b043f884610c3b1ba430f87d90ca50df636e86db0dc22b5c14384d302f6059436f8ad50da214cc17382e50be211b434f87f10fea1fe437486eb0dde1e443c0871d0a32107430e837d12da0d6455683cb1531252616d82d30b1609c23bfc28709a61b4429485210bde152c7f78b2e8e83153c18946f78a6614a417282db008607960e58141872603264dc8214806f079437487170dba1b6c3708ad709a605ec0b286df15aa14cc17382e5013a211c1c88ab70efe17bc2f98a0d0282187402389cd03121bdc53a803701921d0237bc1650db61b8429982e505ce027442386dd15ae134c0bd81e50dd21c5c3bf85ef0dbe2b542f98a0d02821874024896d07222adc29786f71eb5050637086db07222adc29982e505ce059404e88470e2e14bc29482e1014e0504080843f129221fa3bfc6e10db607943748391156e14cc17282e702ca027442387f10e2e1b7456b828709a61b4429782e10d3e1dfc053810110fe02a450681410dee0d2c4a4c2ff042a01244dc8aeb031200c44c541418db61b8417382e10a5e029c080887f0152283429982e502ca02744238a75006e05040c4804713991dfe33486db0dc214cc17282e702ca027442386dd15ae0a1c269817b0a52148430e813d0092040c4b6839505fe29d43a08437085612fc615849715951d0636d86e10a660b941738165013a211c29782e102022bb4019887e87231b6c370853305ca0b9c0b2809d108e1dfc38b86dd15ae134c0bd86df15aa14a42f8846d0e82187420e804905e60e423a0c6e10db614bc17382e1014e02ac39541418db61b8429982e505ce059404e88470dba2b5c14384d302f614bc170814115d6029c019872b820221fa37bc9f90db61b8429982e505ce059404e88470dee0bfc10a80491d9a2c4a37bc6db0dc214cc17282e702ca02744238529161e01241c8c39512d9079636e86db0dc22b5c0bd81650dbe2b5436885330a5e14a417382e50e0e1f640f28a0d153e21fc23a824901f203dc05380ab013a2adc42380310066262c53a8189139a1bdc1a58391087d1bde17f86f6872317bc2a88656842f10dc10b41e58db61b7c3708ad50e0e079454f887e842f0e4400641e5848605ec23a80a901ed059636e86db0dc22b5c36f8ad5008a2a7c43f817d08ea09240f28a0d042e3f9c10b80110db61b847de8965153e21fc0be881d0a520b9c16d872b0296040c01d81150e82003452e87ef022e0a7c3798acb0e3e13bc0b2472b842e1b7436d86e115ae1b7c56a81e5141a17cc008881d0e5600344a48b908e831b7436d86e115ae1b7c56a81e5141a17cc1408011103a) (ReplayFast.packedGroup 6 0x1b842b7409980aa1b7436d86df15b200dc173852f05c2040444286250dba1b6c36f8ad905ce0b8402a852f0202221423a824905b614a404c814f008a052c01d854d0bde207c01b86d10a660d2c1a48fb105e61cac0068b31022e25a456882170c3e178c32986130c7e1f6417f831f0fe62a94558876d079e131c1c046fb98122e242238c268de71cfc4c740998db61b7402a86df15b200dc17385330a5e0b8404c810106962214312ca7b0aa61c7a1b0c36113a5026636d86dd00aa026453d80370dba1b6c36f8ad90aa62d8c173852f05c2040457f86fb1109026636d86dd0c4a283c48580550dbe2b6401b82e70a6614bc17081010692221404c80130de609840c4898f0aaa1c7e5b18aff0df703c45c446f38e56153402a86df0dba1b6c294852105fe0e2455d8613015617945b08b6f16be12ec2498ad08c4b1b7436d890b00aa0b9c29782e10c4a040444246258a9a1b7c36e82110c2a178c02a87370e56185c36d8ad9006e02a45b1855314f60bfc3798aa4857f08ec15f436380763ed21b0c6dd0db600dc189c5951549034e53d855317a9015636e86db0dbe2b6440f80370a6614bc29480d300aa1894189853b0a7a152c2a28363071e0d14007803d14f600342a980a11dde30246138b89088e2b12189c0550c4a1b7436d881f0a6614bc1b0834914f615dc21b801706250d8602a86250db61b74069881f0dbe14bc294852115461cac21b80171576184c2f285e308ba2b141b08ad107d22f421b0c4bb097e0d847ed42bf8efe28b202ac05501a614cc29482bf086e0e5215fc6df0dba088c30b405581a61b7436d881f05ce1484169800f00aa0afc00680a102e225a410b85e314551bd62f186ef8a8a150a15fc6db0dba034c02a881f1fd104ee0bf807509ee024437a86fb0ffe1f0c38f871b02ce0afc09d4035806a29ea312c099001e0df62a68f3a842f1b7436d86df15b214bc29082e105a6118411d8ac5016e18940758b94819b00ec7f4409985da085c04c80cd01a6027c78f87f4819b14a429980cd103a032417686ef016e0b8416987f50476178c1b186df0db618fc2a586dd0c260bfc1be835b072520de01b86dd0db6164c023890a903b033440e46ef819a1bbc40ec72b01921fd629987818a520e52395c54b1fdd1bbe1138f8b05ce0b8429780fd019a00dc29084610e561dfc2c986df0db627444e186250ddd1dfe36e86db14261bbc562472b806e1b7436d88610b26221238ec5e31706103c3094717813e3cda38ac7990e391c1e2f185428def064400c87368de700dc36e86db0a5e148417382e105a6118407e823b0b2202dc5098ac5110a1bbe0738b948dd70c241ca40998dd202621b1c5330a520d8c2a146e985b60b4c13544d18a96150a0b2c165120a238408588a482cb059449d810714ad0e465d485d3174d0d8e2a5839481870bb42a140998a52085c17686df0dba148404c8363097e179c2a686150c260fe4006819101850d8e29482db0dba1b6c29982e50bca1a1c2c581e4818703242998529072a0c2c7f7409981321b7436d85e50d11026629482db05ce053436d853305ca0e4420e8a57018602647d388371276041c588804703960d8a061c6db083a295c29482db05ce05341c882170a5e148417082d309a22ec437480c31746124c5d280fd02e22dcc436893b01c2038c05b8ff3149d1ba617686df0dba14cc29483b106d20dbc29d85410646184c30ec2ff0729134636d8a570a420b9c169810702e224ea20ecb9d17c209945e243918dba1b6c485890511c219bc5f0421785ca0b6c0a0c1cb0282085a1b1c6dd0db6274c48b89c909a226a20a0c0410281085e37b82e505a603340a080c906c20d741b18f3303c214a416d82e7029a00dc36e86db042e242c2c988b2842f0b9c7d3853305ca026401b86dd0db6085c2c9884b13de2ac402380771615085e01b86db137a265c48b89c90b52041c5d441418a6614a40a04165821204144af40cf8ba600da066c2e505b6072a061c5330a520e4c06940b98dee003201bc39102ca00dc20e8b24806f02e40b286db0dc200dc4848fb905b614a4173814f0dba207436f80cb0186085c30b40c38db61b8401b890905b6059429482e7029e032c06180b91f72207429980cf1e3a0e4a065c6df0dba032c0668616883b02e436d86e10a660b941738165013a211c1c8852905b600dc484814f1606022c5a1841d002e0e5220ec6db0dc20b9c0b2852905b600dc484814d007e3ee44b640b98db61b8429982e505ce059404e8847072214a416d8037121205347dc814f103a034c5818b2501162d0c05c803f131600c443f80c100190e4616d81650a520b9c36d86e1006e24240a786dd15ae1b7c56a85f10be63f4a05cc6db0dc214cc17282e702ca027442380c905b614a401b8909029e034c36e8ad70dbe2b540c48a0d0be62c0c592808b168614a40b282db05ce1b6c37080371212053401f814f1f72207479b403782ca1b7436d86e115ae1b7c56a853305ce0b9417082db05a600dc04e8f65108e21fc05c821500922bac0788031161a262c0698b250be628340c489b8817314a405c81650a660e4a063cba306f62c4205cc0b90dc21b6c0638acb096a040c01b8165103a14bc29482e505c20b6c1698f6510fe0e4455b841d013e25d443b843b12ca152c07080e3016e2b0411d863b0a86)) (q (ReplayFast.packedGroup 6 0x1b7c56c80370a6614bc5ea8553069229ea05ac0b5006e1b7436d86df01a62b6205ac0350dba1b6c36f8ad9103e00dc17282db00322f542aa898f016a3b6c0a0800c816b015436e86db103e0b9c297852905c20b6c00380b90e2e028c07e80b5044a10f438f88848173001c17086dd0db60b9c297852105a60324053817101fe25a4442817901722de2064c0550dba1b6c173852f0a520b8416d8101016a052c11283c5110902e636e86db12d200d418b82e105a6038405c8a2d063e3dec043408b8dc21b7c19d8fd880df2d0c59e864b168d00d603786db0dba14cc17282e70136212c0bf8035014e022c18b852f0a420b8416980ff02ea22144b48033006229ec4c780b9063e2ac41c08075165a038451681a303b902e636e86db0dbe2b6423a824900aa0b841698ac501c613cc5c880f70e0a1ffc3c1844f0c3e192c5098b89145a27e411e406f8dba1b6c36f8ad905ce14bc17080ff110a11d412480370db61b7429982e505ce026c42583d503e600d400a80a70dbe2b640778fd700de15442a98555144e29ec37e898e80df1b6c36e853305ca0b9c04d884b006a00540458aff00de0cec02286dd0db6207c299852901720e544858049154902f612381b280df1b8436f8fbe806b1b7436d82e70a660b9401a809b109500d60458035002201bc05a89f91d9a2d4205ac05516d21b7436d86df15b214bc29482e105b60f1c1128a0f0bea2aec21e80898bd63b4a037c6dd0db6011405a8a7b05ce0b842978101110a022404580550dbe2b6401b85290252242c0558abb087e0cec03786f2816b1b6c36e82e705c214bc080888500aa1b7c56c80370066050c58183c915d900d636d86dd05ce0b842978101110a015401b852905b6053c05e890b015602a455d8a0f087e153c05a80470092274c552818905fe263c7e48034816b0bcc36e86db0dbe2b6401b8aeb028600c453d898f05fe0624064408b8db61b7429982e505ce026c425852f05a6022c1a489f903c607747c2408b816a1b6c36e853305ca0b9c04d884b0dbe2b6401b8a7b0aa604ec59e8aff01162c8a09dc13b02e7153c0f6413b8db61b7429986e10dbe14bc1a38a7b1f7e15da05ecb0d15da022c59440b58dba1b6c173852105a602d40ba8968816b02d429982e505ce026c36e86db103e14bc05e800f027600f40b9800d068e0f3c53d89f90aed04ee05e80a70dba1b6c05a890b008a00dc29982e505ce026c42583d503e61b84294852107822ac403a813b1672040c083810515a229842608b3707361a0c2e38b3e82e70e2401e8068817b1b7436d80b51216011429982e505ce026c42586df15b200dc29782e10202221400880bd05e6050c53d834902e600c44c7806f16b600b44fc8b5082e71b6c36e853305ca0b9c04d884b016a242c05e852f006e1b7c56c804505c2040444282f3028629ec1a4854700221b84576806f0ae1050e23a83d503e605fc2a98033012a0cd437f87490ebd02f636d86dd05ce0b842978101110a01542998529068e10fc53d8abb006602ac57640b58dba1b6c40f80b506260034030805f06c102d636e86db016a29ec29982e505ce026c425852105a60e740a180bd02e625a21cec0550dba1b6c173852f0a52148417082db0202052c44280a3022e00cc21e845f15a22bf455d83e9158902f600180370dba1b6c36f8ad914f6154c3708eef01420e7410b876d0a7a15ba05ac6dd0db6207c299852f068e004c1d08313001a02d405e888486271b6c36e803700a2014c18989d2817b1b6c36e853305ca0b9c04d884b008a00dc0f983d50dbe2b6423a852f068e004c09482491fae00c44c782d30a420e840a1817312d20d242a380bd1dde02841e78f27042e19140d183c107010e862978533068e004c09486db0dba0b94173809b1096148417082d302022bb45948b5b110a00c41d0898f16ce05d45a68f8512d203847bd8a2c8253015436e86db103e0b9c297852905c20b6c05381010296221401d800d014604a4112871f957602b4507406f8dba1b6c48580ab01522aec50782ff031201ba37ec0450dba1b6c36f8ad900aa207c05c890b106e01244e98aa503120bfc50786fd157617d45b440b985ce14a416d8fb90172053237ec0d91f7203721e2c90b0152283a1d0c6dd0db614cc29085a107420f1455843c980aa1b7436d852f0a520bcc20c83c883c714cc29082e505a6078a1e7c6df0db60b8416980a11dde08dc3228216873b1b7436d852105a60b9c0ba8969103e14cc59e8c091712054c5d3809f001a010c1ce43c9887e2aea0f1c3c503c60e021cecc1b07820e7455843818dba1b6c558803713de16a436e86db15621b844f785cd00ee2cfa182c7990df90c0e0f983d5012107b636f838081330c0c1828fb680ab0f3c36e86db0dbe2b642f782e705c201542978101110a092404c85510da211d432b87db0fba1efc2a6873f06763f2438f831f156200dc1e4854d00aa1cdc04c85510dba1b6c40f86d10a6614bc294852105c20b4c0dc8189046e274c7c581ed08c2175c2f389b90b52150c55289ef12e60e3a38fc6db0dba0b9c17080550a5e040444286df0e3d1cfe1e786dd0db60b9c17080550a5e04044428533068e1cac39f476d8dbe1b6c31f473f8a5e148422f86df0db61c7e15f86258bc618fa15fc6dd0db60b8416982be879f1b7c04c854d0703) (ReplayFast.packedGroup 6 0x192c4c3c79f0f9e18b24c2c58705da1f724c0c28b039525e620883ec92eb1e5c4034973805636624b7c32906451f2612e87c892db153c18a49698c52156c35685d10b8d25962a780190629257e1cb8fa8903b0dd417e47ff9e2e0fb23f8c01903351d5e3ab83528fcf3d441aa47e59e460fb23eec5e51e811f461ba82f88f9712541f847c98c5e0fc435684870d1d078e05181e28f770a847c647b38daa1fc205ac17d016905ee0bd8f4c8f33010c40e423d88de08f237bc54d0ded1e2e36f8f668caf1b5c32b46558dae195209fc17b027d04f60bd813c8d771b4c35d46bd8da61af235bc6d30d6d1ae636986b8811f05fc04746538dae194a04ac17f012902460bf809081f705f407d40f782fa03da07cc17d01f11a7e36a869e8e771e643c547218f321c82399c73b0e651c4e39d87128e071cec38147858fba1e123adc7dd0eb51e263ff87888f571eec3e547a98fa21eca3d2c7e70f551e6e3f287c88f2b1f943d445398f4a14e228cc79b0a311e4e3ca85188f231e4c28c478f8f2214623a2c78f0a310b263a282c88e871d0c16447a78daa13b433584c90f4d25461758eda82cf05e40b3409382fe024a0b4c17902d120f62c5883c929b1b7c7b741738dba05ca3a0c0190e810156177805481330bac04c494985163e221bec01506f90c0e0bf830292370bac5f8490b85d63eda484c2eb1f2d22c60c188b08fd30bac7b4421b802a086a3d0c3c51e0502760c3809c8137061c04d414b8306052a188c2eb062105260c18148829b060c0a6436b85de0daa0bac18102e905c60c081708bbf1b842ef45dd8dc21772187c2eb061d0c56175831488130bc4204440785e2101a202c2f108090c36175830c864b0bb4192432385da0c8a205c2f108151036178840c86cf0bbc1b3436f85de0dba07ec18501f91e362f38eec86d30bbc1b4436d85de0db2355c6dd0d55199e36f86668d9f1b6c36746658dbe1992331c6df0cc5198636f866082df06040b746cd8db61b32365c6db0d951aa636e86a88d4f1b74353477b852a3dd2392c7dd0e491d1e16485191efa1d1a39ec73d05911d2616487490e8d0c9e17683bd064d16ae29c8ee70f4a1e843c687d10ef61fa42d583f08f7314e476187b891c3008c5a5488586ea3bc243fc5290a660e3c59c8b3506ea0c4a2d9c5810b651cb63ff872c90ef1104382486d8056009c596484b84ca15f477346ff8dbe1b6c32082270dfd033e35780ce8dff14e43d28ee70f1a128437f40c98dba1b6c06448478d2630ca41ec6dd0db612e42f486849077117c322483785ce14cc172809a903f192c316481d896a0dba3fac6dd0db612cc34247d38f761f4a3f5c7bb0fd51fce25c86848aaf1b7c2ab47db8aaa30e22abc557130e154c4bc47c38d2600d23dfc5290a42130405184ba8f7b2f040148b988f6f1b8436e8037159219b452847a789361aec3c58799100d1e0e2c086931dbe19dc7a187a08f031f443dc477f8b021abc3b646eb8a6614a4375476d8cf21b8e37187e881833e8c173852905b6030237ec4970e09155e37086df14da2b1c2ac89848897112c37e8c0e8897112c2ab471f8e3e19123afcaaf13c2169c55446fd980e11245c0444b888a112c5c245a98dfa2dd44fb822d176d031606286e10dbe16a4336896f14b2156451945a98dc21b7c36e85a88d0f0b9417082db05a600b45d94557985a111c5ca40c58dbe1b6c01b80c50d0e155c53c473f8cf23d141f8414f8e7e304a060c0c1029d1cfe0158b988e3f089c77347058f460fc237fc77b07e11bf64fb822b1e611bce5ee82e505a60b8416d8bb3133e2ed2343c6df0db603144c6462b84523b9a2d9c6af0b6518063f387b68baf3104616872b180116c63d385388b57189c33c45a995a626242ac8a72894319c43378034889f0dd45d043fb932616944c843e98cd6269a1e7ca390b2628f21e4c9a30cda271a1e3c37b164d0f162d585a9006d0e8603a807712390e7637086db12a225342d3891a8703161476e4361952e2a4c2c989b28627085437086dd14fa16944d7859315010afe46686e10dba277c4a68aab00e620f4027804d14fa165c4dd426f8c962f6a11ec17b0156091407d42178c0218342a141ed8b0616c41a987690f7907962d785550c55078e178812d081a141c0ba417385321aa20a0c3dd09ae14da09dc6d90bad04a636e82570c12198a06ec183029d035e06e800301ad040628d851f072503fe23c850307b214da077c5191e5a05a2069c0151f3d02e62f382f1014210b420540b5849211d428c8f0b01ed015601e8368806b02e402a8011006a00e436e86db103e0b9c294852105b60b4c7f4800d014209ac0b88a6112d2107410b85e90d0e1a242c584bc80ab015417082db0db61b7429780b50a5210fc55d86df15b2034c36d86dd05ce0b842978101110a01547ee40c98bd21a1a05cc2e505b612842998781016b00d400c80b500720104299852905ca0b6c0f240b58dba1b6c40f800d016a022c36e86db05ce148416d82d30172028404f8eef02e225a410b876d0bd209bc20e8a60817302e402a86dd0db61b7c56c82e70a5e0b8416d8b69020222140648abb01a717d41128a0e81731b7436d82e70a5e14a417082db014e02e4080888501922aec055890b0252053a064c0550a5e14a421e83fb07ea1db415f40b982e602d605a86dd0db6)))) (q (q (ReplayFast.packedGroup 6 0x2b24250883680df1b7436f86e10bf22b4c40d83290afa154451d806f0a86179c3ce87b10b320dc47ba897b0c96307c1ba8bfe80df150436e86e10bf219a416d82d300de20de1368a5a80df1b7437085f91036150c334858d0aa20ca436f8ad3147615f429082d309421e7c3ce8ac90f4a1ec42cc859b06e2071452f832506463fc41de85c30c2605d441b89dd00de258c039884494bf1544536857694771b74370866906521b7c36d80890bd618fc24f8a5b09422b247f88ffb0aed17e62fc85530d26164452f866d0cd62f6c33482db05a609b433486df0a6614a42908a3b14e20e3c39584ba94bf19a429985290a420b6c1698215071e2f6c395826d0976297a516ca2d064518a635786288bf32f342a9866906521b7c36e85330a5214847ff859515420e3c7fd85f909762b34800c49317a117e620785330a521b7436f8aa1071e1614395879d0f3617e45ed4fff8b0a3ffc585cb0b0b3d3ffe1b883751eea2f1a7fec79b0f393fee17587409ff314bc29085ed1fef17a42304a05866628127d0cbc706662bc2535cf1307dd29a67d08bf9082a2d624bbc6e10dbe29ac4bb855514d13fd67da8b989fe73e145e54ff18a5214841f984ba978b1b7c36e85e30c26103c5e88b8317893fbe2248b789fd71d2c17b4fe99e5e3f9e5998f9b80462de2567c64b183d29c636f86dd159a19b452945b38f7216ca52fc6df0db62b3c2508a5e94df3e6c5ec483d8dba1b6c5188a710cda29ba064c2db05a6032441e826a8feb17b43fa4fdb87623f6a7efc6e10db60ebc2e34fdd847606a27edcb3f00462e327ecc37105f13f4e1b88fba8fff1ffc2d14fd1882229727e4c52f0a520fcc21c4fc596e60bea7e1c41107d5306e5b983ea967b306c1cf8b3c9f833f3c3c74fbf8ade2f527dec40f1f731d2c17d4fb79f5e18ba7dac01d161127961b88f748ebf279437086df0db61d7a7d9c5a513cd3ebe3e98ef49de73bcc1054fa7984e10446194fa39f4230ac2098b689f43104420c8b609f3f18ec7c64f9b97c21abc5ee4f9798721abc61a45a38b4614e2379cbdd17aa1abc4fc86f29f1b0b84169823a9f171e7c3d285609f0b008457843fb8dc21b6c1fd49ed8cd63b3a4f2c3c50dc21b7c36d89e50b4a27b27becc1b180a0cac5fb49db9826300c1958c38932f16944ed43fb9efa0fec4cb4f7d878a1b8436d89bb0b4e26f20d7c1af15e10b1e3708a8d0dba2a442c989b082ff05fc3c987910dda1c2404982c701f505260a4814d052203627bdc4d509813dd600c83109ee30a540e54f6f837a06a27b4c1fb0bbd3d9e4a3810511e13d6e23f847706413d462e98b0b0b393d362f684b70146102a7a2c087010207e60fc809c9e8319243164cdb803e336a4f0c1cd13c13cee28284609e6306e460381a90332092c796c2b504753c8e3b283529c7b14241df4b8986520c925c3cb89170e0ba24b9c9731c7932de00e8cb69e3b1a7c7e78f9496a30dd45a84cb9997200746e24f0b896e028c56c4a73838a29ca782c1fd03953c0e116820e86c70bc41b14eef85e23eba776c25b12993b860b880869dbf0a3c0fa82e896430c8c23c8460963f2c8458f82e89db7192c2b04ed7803e32ca769c4110bfd3b0e32585fa974f00642a78ba7040a0c441ef8f989c0708042ef4d9b805636826a8c69d09921d1a66dc02918f5324e24a8ee098b700a4016801f18f530261ed8322980f06e40d34bf19ee21af23e8c3330fa12f0600e8c5a9757125476385390eca3c5c4ef4ba988823ea25d3c0190a9e17841028201032d2e96701809f1aa12e860e0821d147d2e7e76a881c972b325400e8d9a96ff0ef45bf4b8580223b2a5bfc3230bc2172a5bac3ed16e70ca4220832496d717b4205840908a22cba1d4c3a9156d0a363478685051a1aaa5afc2510cc52d6e1d4833d06452d461aa84870816103c17e4b4d845a3b9a5a5c5ed067a0cfc5978ad9081611542128536968f0dd44dc4b398142109c2054b378a9610a418a49698c9625a259acaeb08152cbe25284ad0a6d2ca600e8c929627004c1884b118d1a1aac16586ce961f166c585c7b10f392bf62148aed88122bae001831495b317b420649b98a721d4c54b839713712b5e76a82f895ab161c3774ad1873621a2565c3db0bbd2b167a883ee9317161c4c54ac18ba6157a55dc41507d91bbe2f286ee93a312544e8498f9f520c941cb8329131d2ade19b832295630cec191468b8d5a1a2634585410d112abe1cd831c955b1c8416447d58ffe1f52552c33b06492a8e1b88a99881e0c5254bc37510d12a063a587d094f711ec3314a7985d6151c2a14a758696147c2304a6d8032153c0e28a6d14e706b40cb4a6d86e2165418883290abd298632585fc94bb1ffc29c4a57803a336a527c24d047509a61ba84951db9099e1338268947b08740db8a3e945b0e5c4344a278426082a50fc54f0fe109a613482e88533139c14c80dc8fb31f647e7869e83a7074c509c1b5034d283e1c68314941b103c4fbc2110c3127be1ed82051f3127a61ba841305f9278611381aa93bf1f2c1ab895f8882257a4e9c49506460c941cb844113a30d5c7a887ca939b00ec78249c983b2069a4dcc32306520be24d7c3bd064526a620a821316fd269e0e681aa933f0ca44c9c3970645264620987e4931f3b5c1a9498d8076004c175800c93170bac2f284d09313) (q (ReplayFast.packedGroup 6 0xac6054625945e169451a45f9807a0e241b545d786e2155e2bf8868862714cc29482e505b6072c1c98b1506f60c4c5ec4471873e2f6222ecc3d011230a21fbc69d0e8d0f3613085e917b90f061bd8b14869f1d4c17d42098dc21b74531859314cd06be2228a5c823b1b8436d85330a4201bc0d7811d0b0e171c1e08f2f0d0e2f2a08ec06f023a14cc29083bf069e08241e6839b17950f3637086df0ba62aa21a7c06f18160cbc5804209980a0cbc57c41af80de11720cfc57f1d8d01be194806f033e06bc612857f145906be6128371093e2c4c1e3419f833e161c79983bd1fcd067e5ec811d0652174c4c9834f033e3b1c3cf87810f4a3e4c2ae81cd035a069c0d786df0db60b84169820917790d3e2bf857b1839067e17282e105b60b4c2e989931d8e1e7c3c087a50f9e0c947c9855d088207340d6862d034e067c5d9426185da3d3a0f6c22d130d047608e85530ab201bc3de86df0db60b8416981ed041317a478041ed8aa21b8417282e105a608e42d481c312d504761a7832906460e5c176811d090e01bc2998521041207b41e185c30a860fdc1308c25130a17a41e642618aa600dc36e86db04c21a244c285e904ba175c5ee4261865209820f6cbcd04120d3c1948323077a07341cb855317b23e847ba837103d908261a78329064614cc29084710786082400c8fa088e30d3c1948323072e01bc37086db0b9215e42c38c2504c32c24199886913ca300a104c34f0356089c1948323072e0c94176811d090e01bc36f86dd0db614cc17282e105b62f84344825d1f3e150c2bc8f8d01120fac01f8717022a003408f807f013a11c40cd8261042208941b88613081e082460b8b8317c908261a987670e5e08245be801d15e511c61a782ed0a8615e40d5822706523f347ba8ee7140a2bca137c26f17b9113e29482db007200fc0a6434f8aa21b7c36d852f0a42113c22e85e90c7e0d3c22f872b0aed0d3e22e86db089e17a436f863f0a5e148422f86df0db6113c22e85e90c821b7408e84870d120b6c238834f1e9a3d62238cc0d00562e421a7c44f0db61b7c22e85e90c7e0fd41a78b81003a2bda1a7c5330a42117436d86dd023a121c22785e90d0a161c1df85790ab2154c194832b065e2be437086dd08e2155c1a78aab130617cc2cb8a07031226ea2abc6e114fa3dd42ab44718a6614a41b88393071e009c5688951167d11760378c13065e2c22227c553006e01bc1948551089e276c62483f708e2192c310840f1dea3114789872b07da30ba227c11d090e154c01b86dd0db61a2412e845d0bca0fdc22785d78c96188c7738bec88bb1b7408e84870db61a145e58553006e161c22786210c9614cc29083bf0aa21b842978577179a2f645ed839b0e561174553444f960a303a1f5c6dd0db614a429082db097a3d64344411d8aa601bc194855107ee0fac77a879d0a723c4c3d887690b320dc47ba849f023a0d5c1cb83230aed04762a8832906e23dd437086dd15923df45fb82f5156a0c9422083f3023a305a1f5c3f706520fac1b88f75089d155e1cd8bfc893f30941ba8c02889f2f341ba8bc687ef15fc5e643eb9dba01bc6128553065214cc29483f7071e11c420783eb183e1cac77a8a6b182d0fae20786df0db617bc32585f3184217a431f8441089e305c3d183ea889f1b8417082db07e610ac1128a0a87ef01bc61285530652154437086df0dba2a4c77a8f751e263df45fb83250882047460b85ed01120fcc30983cd959e308208ec6df0dba0fac7e1840f1e72307a037c3290dc21b7c36e85330a52148433485f9006e15f4037866b0d2604741e6844f071e2a4c25d83f71dba3fb460f43f78dc214cc294838f0f3a3b542908a93097600dc36f86db081e0fdc7f8863f151a188417e8c00889f11c424f844f1dea3c4c20782f30e56155c22083eb1dba305a2abc0370dc21b7c36d8abd0c4218941f785d6893f19a4294852109761cac22744718a6614a47c7830d00260e4a227cedd183d0f3637086df0a6614a42908ac715361efc2608393131a0e3a08ec06f0bf200dc33686690dc21b7c08e849f14b1047603785f9006e19ac33485290a420b6c169811d0206130413887b6823b0ca42fc837100de3dd42be8037023a13d41e6803713da2fda1e6c551065217e41b8806f1eea00dc08e86b112f6113c34986df0dba14bc294837506fe3df460f8b1d05da02242f1803b0c261c5c21d411d86520dc40378f75089e206c23883cd0d2e1b443c7811d1e96155a40dcadf06ea2b82227c44f1745155e29486690a420ca42fc803700de19ac34b86990aae12ec34985510dbe1b7440d83751efa307c2f386131fe20c9240dc5290a4212ec01b86e10dbe1b7436d8bf717fe0dec2f38613027e3fc431f88fd0c4225ea2abc3710dc223fc7ba813f06fe0dec5fb411d80de1a5c23886d1079a1e5c2ac859706e21a4c2fc80370cd619a419486e10a5e14a42908557023a12ec7ba897b0c42118455e411d80de0dc42fc80370cd60ca4370881b023a3dd44bd86231f1a288a40dc37100de1a4c2fc80370cd619b433483290dc21b7c36e87b71eea25ec3108a4b07fa3fc43098a4705ea2ffa2abc7e1100e00dc33485290a42187c32982c104861afc2d0855709760bc42f58f828aaf1b842ab89c50312282a037c5f90cd21b8436e85290a420b6c169806f0976) (ReplayFast.packedGroup 6 0xe065e685590aca14cc2948393179a16141c0818f06f63c54030840f1216246c5928415161915962c282e505c20b6c1698eff163d15668008bcc8a7f0dd45fc4391872e3c6c7d4436180c217a413043478f723e4a185ca55020a240a123c0a11e8d018629d806105ca0b8416d82d31d9a3fa45d941e98dc21b741b0418f85ca0b8416d82d306f60dd458c40618a6614bc0f480610aca153c1a5406180c22f342a4854d03d2018429985290a9e3d740c78247186230cc5fd8375068e08542ac830b0721091e0f4818f0a6601842948f5d0316153c29f824717fa0dd42ac86250aa60542312c6df0dba2a842c989b4848f14fc0f4818f0a6601842948f5d0ba6091c2acc6e10dbe1b7454e8a9b0be6280229fc53300c214a47ae854f18761b845ff8b030ba60dd41998a6288db12541f7439187223e5a1f4c17101010e667bc879085cf3ebc31441e983d201845e641939412064c4df41e98a6601842948f5d0a9215342a78bd90a7a14ec37086df0dba1b6c0f48c3317f60dd410a8347061630d43578c390d0a0e4454e8a9b05ce18847e48a8c87231b6c36e853d0a761a14243857b0b4a3b641a843478a6601842948f5d042a15242bd86e10a420efc5fa835314fa1da42d1430b8a7a1b6c36f863f088214cc03085291eba08542a7854917f61534370852f011210e46138fa70ffe2a1a0f4c1e9048f0dd42a78bc683d3174c01b853300c214a47ae85490a9a153c2bd853d0dc21b7c36d86d10a5e082454d897d048e1564531834506162b8c1a38a8708da13340f48c410ca618fc3f08ebf14fa13d41cc879683d3091c35786b51ea20a140f48f1c868f2ffc2078fea86171b8436f8a9b0a5e14a432582e70be210e43ce80891daa0bdc60042e78dc21b7c54d85f1150d082637086df0dba2a744bf85551541054610489aa80c314ec37086db00c23f7c2e3812d876e21b45e5406197b201845e8854d025a05442e980610dba1b8429785290a9e10e43bc8ab4825b04b40a886690b421ef42e980370cd615ec1854151825a2f542a287c3025a00d4357852917aa151429780610a8e10e40a8857b0dc21b741738c411802104455a879d0b2a1efa173c12d0af614f436f86db05ca0b8416d82d30c7e110437f8bb484e300d437086dd1f66278a0a8c12d04e20b9c096806104e200dc2e980350d260d1c29e86db0dbe054431f84410af6151437f8bec868f309c2a28c2a84e301840968271068e15ec2a48c270ba6166c349854d18550d1e3d48ee284e30544138812d0af60c2c3358b0a861714f436d86df10ee18fa138c12d0a7a1b6c36f81510c7e11042bd853b06e209c4243870484e319a436e82e505b60b4c1b68043007a09c40e583c909420fa20a8c12d02a20c1c357854d18821a4c2a4857b186a174c5874307806e164401a415182a21abc2a482e78a9a00dc01a85d3108d05462bd879d1ea21ec461a859f0a8a1a4c620412d8db61b7429e853b025a1a145f0412d80c214f429d86dd0db614a429082db05a604b478784be825b0544243857b00c204b46178c491dea3c4c1f8844917310546243857b00c214f436f86db0c7e11040a88705185d054629d80c8829f0104043412d8a7a14ec36e86db0fe50316357873e80c71124382406185ce01842e9854917a90186030815105ce189429d87f505b60b4c096827100c60d6420e80370dc21b7c36e85330a5e296c52c8a390b2e26940c5854f0a9a15240c989fd0be6311461986af018a3104044834480c714ec3fa82d305b605440968271006e0aac37086dd0a52053c03180a1083a052c52d8a5111b619ac0838bb0829f14ec3fa8307006d018e29e840d0a761fd416982db04e20f9c1a6852f0a42119430f841d006e1b8436e8a5b0f4e2942030c53d0a761484169862d00c60c2c030817502e212d405181e31dde102c00886ea80c3189429d87f50dc21b744b18347096a01844ac83b10cd6053a1a3c6e10dba258c16d82d304e22ec43368934861718b45ce82e70ba60c2c096c53b0fea0b6c1698043096a028c136812c861714fc29e853b0a5e14a429082d302ea05c425a80a303c63bbc205830b0dd6033421f854517a9018e31682e70b42189429f853d0db614cc29785290a420b4c01b80350b22164c10a835906ba0e440ba81710762028c777840b06161bac0668063087e0d1c2a2857713590e4601b80350b2208542c986db05ca0b6c48b81cb00ca15241c880a3024918b629d87f50db6148416d82d3020605c4138862d083a24ea316c53b0fea0b4c16d810304e214840b882e70dc21b74316884512c624d4336814e908b0b4c081852102e2174c0a782d305b609c436e841d17aa24e42a287c38d262f6a316c53b0fea0c1e17385a1011229ba030c53b00c2078a173cf9b0c59078e02184b506d9018629985290a7a18941ac80a308160c1c1ca835d0a7e0b9c29082d302ea078c0928061022918b631288450f8618b431283b7166521165c683b71659206e498892301ce215a3e1c6250a763f7c7ed47bf9daa0bf2312c53b0fea14fc16d82d30f3209c42a7853b0a7e1e643fa841d0c491ef65ec8a6f0f7a00dc2a285d317a91ac602b809c8c4b1ac437086db0a6614bc3df8bcb178e0d1c578832d0c4a28ca3dfc3230a6614bc2a4834a8f7b2f8453787c317b51ac629d8f3317b11a1e1ff8fa88c5b))) (q (q (ReplayFast.packedGroup 6 0x30e41e3811d11c5032e08183810a5e14a424f8c0311da13b4264869f0fde1e2424e83e7017e2dbc21d841311d103061c08ff300c21b7c36e85290a4212ec044872b0bce312424f86130c423fc4475405f8a420b4c0ba8171007e02dc02d83810dc21b7436d852905b60304065811102260374344895100be2dbc24f8b0901e221c42c9885e82c3148416981710dba1b6c09e81610222044c3444161827a148416981750702043c0b8803f016e016c0b0840f0be23d3405f8fa300322ffa0b0c1611799016e299852900b60e4a0b0c01100323bf40c788e8827b0e045f0410f8a420b4c0b882e105b6027c08780a3025e30bc5f981430ab2089409e414397e630bc297852105c20b4c11d8461189208b422488c8827b14bc294843d188a17c42f988be80cb0b4c17282e105b63d94269852105a605c40818175007e0e045e680610dc21b7c299852900ca0e4c0a185f10d3e1fe438a813d027e02ac057837b10e2218c2c9885f0312064405b857110ba04bc3ed41438a420b4c0b88175007e019405f85330a520e4c5e680610a5e050c0b080190e6e063c21f89ff106621ba0b0c06105ca0b6c58b41518be627fa0a1c52105a605c40ba803f00ca02fc299852907262f342bf838105c20b6c0a88143032202dc777812f185e08945f985591892057e2248a5c82a3134c08183811fe60bb403086e10dbe14cc2978529164e04fc0978715001a1fe400c818d0d3e15c42f7834b164610fc08e897682872f3403086e10dbe14cc297837b02be00640c681430ae22d8c1a5811d02a1057e5e6837b0a420b4c0b88175007e0e047f982ed0a5e0b8416d800d1dde04bc617822517e615642308c4908920b1a0a1cbcd06f608442bf8ff300c21b8436f85330a5e00640c6857106960c8c1cb83530ec21c0476a80b101e20bf457a412f8dba1b6c090811f0d1102fe7f982ed0e2d0196269852105a605c40818175007e0e047f982ed008a04fc38a87f90d3e17bc2f885f30e2e1484169817102ea00fc1c08065002202de7c38ff280cb148416981710dba1b6c297852905c20b6c090811f01461a24112843d16de21940788b0880b725441c7404f8a420b4c01a8a9f00b605d40b88065050e013a032c5330a5208541c980bb00e20e3c1798013008a00dc01a859307023fcc1768bcd0dba1b6c368812f00ca215405b816302fa11d4090811f01460f540a18303120a1a2405f86f1185e122c28c412f8db622cc5988950809f14cc2948215072602ec0818071071e004c0228035006e0e047f9812f09a604fc38d87150dda1fe4181869f0bde17c40af805d00f22ea4027415f8db614bc294883f06c610f205dc5330a5208541c98ff305da033205bcfe51165016e2998529042a0e4c0228037006a164c1c086db0da202ec02d80b710b621544308179050e134c09f805d0e361c547a588210dda1fe40f983d506061a7c0af8161059219443c740b7804602da0b1c8b300ba20a205fc4d3099a239c17f88f8816f016c05d85330a5208541c98045006e00d42c986db016e245c452805d050e134c417813f06061bb438d40b788ea09240be85330a5208541c98045006e00d45e6857f0da2038407180b7009e017405f81f307aa0c0c37c86ed1ef2058c7db865282c71a7434d874302c61e4a05fc475049214cc29482150726011401a8bcd0afe3fcc36d884110523e7c14384d3027e3e3438c861f01123de4329862d0be22972027c5330a5208541c783930026011401b80350b260e047f982ed0db614bc45989c3050e134c09f871b0e2a1bb43fc83030d3e20c42f785f10be6013c4e0899b001a0fd405f843c80b714cc2948215071e0bcc1c98045006e00d42c98ff300c21b7c36e86db00a6019402d891710c220c407080e3028602dc4e189ad1f3e0c7c17f8613137a02044e080750be22d0a05dc5330a5208541c783930026011401b80350b263fcc17686db0da20b6c081845d0296014c3bd805b122e2184418800d02f2054c0aa824903e60c0c05d830513360a04164445d8a6614a410a838f006e0e047f980610dd61cac22e86ff0c96174c6228c3b0bda098237fcff30a6614a410a838f01162f5222ecff301120f9c2998529042a0e3c0458037070201846248c350bda174c130845c8dd7040c01a83810db614a429084bd02ca097438e86eb0be21bfc5e685330a5208541c7857f1fe61b6c4e9849505fe2aca38ecbcd060e15fc7f9852f0a42187c2308fa9072e0d4c3b3872f1e062fa422489d08dd714a40818521097a00d41c08bcd0db61bac24a86ff985a18b42f48c2e8dd7241443d824908ea1eca316cff30a6614a410a838f011600dc1c08061185e309c13085d318510856183821483d31b8436e81e91366271c2c889c483d3071437086dd1d8a07a21c0c3811fe6022c3168bc68d6b1d3c1cb8f228c5b0e045e680610dc21b7c2b783290b0a2a022b2c18f1432286c2c9899c870315941c08bd500c204745e685850dbe1b745ed872b0bce184c5e3840f06ea3faa314c019032d15967f9838101122f54030811d179a161436f86dd05ca0b6c3498bdd0c9629dc3cf8ef50f4a1eac2b08ec3035a08440ca81991f62072a1c0c381179a16145e884931fe62f340308f15081e0e441b88375062a2f1a1c8cec70eca3bd4789839106a10e0600883808ab3018436f86dd0e39) (ReplayFast.packedGroup 6 0x18436f86db0bd219042a183eb022e016c09286830245045e02880af017e17a436d86df0c7e11043208227179a045c1ba818f0a7e2f8c5ff800f13522d6208bc051015e045c00e8b02822f14a429784390a660e3c36e82e105b600541128a6902a22a2205fc00107022f3436e85330a5e14a429082e105b6311461784bb00320e3c21c8c03093e10445448a850be612544ff8bb1017e0892063c01905a60b8411d80af00a2011c0278bcd0afe14cc294838f018e0dd40c7897b0a7e2ffc007862114d22972063c5290a5e10e42908461018230b4784893f150603ac50a40c18c42188c50b40af979a15fc1c08ff300c21b8436f8089015e17b42f38c49188a192c29c8c390ea615bc04583291806127c17c40af85a60b847f98089047601445e680610dc21b742998529018216a4057872b0f1a0e3c00886f70ac902be7f98089018216a416982e1047601445e685330a520b6c06382250022006477e839301ba063c50a89f1118e17d40578b688227084c77940c7802a0142060c2d305c23fcc044823b00a206a406380150181031e03086df0dba063430a40c19fe6014416982e1011208ec00c806105da150c001852f0a5210fc205848713f23fcc00c81ab039a2f342bf881906460e5c2e18bd906ae1d8c3008f9317a90146023804f1fe6018436f86dd0a6614a429082e105a601440608113027a02dc08d8089018e02842f6823b021e019476683f907fe184c7d483c302320b8416d822505a608ec1728bbd0b522edc5dd8b4f0c42045a08dc04f00a2044c09e8ff305da046c066811c8287007462e411f8f3e1e94560411d8a5e0b8407e8bcd0afe14841698bd116a60474230823b17ba188431188c910ce02ac52e411d85a60b6c17082e5176a2f4403086df0db617a45e286410c7e2f6c11384411351046e09e86dd0db614a429082db05a6026208cc1ab00f601a41c7808b04de2f5208bc21313e504564768941020a28da089c13d05ca0b6c0e58051018202dc023806105c2046c089809f022a045c2f28118822f01847f9826100a203042998529072602dc023811b0226027c17282db03960e0437086df0dba14bc170811d032e066c112861308763dd40458a1d0386045c03f808103460c7c08f85931436251c0758a90823f250c50c80eb1519047629782e101fa1b74294852105b622b44db891310be092423a80e31362118430f87b30bde17c42f9843d044a2662089c2e505b6072c299852907262f3429084bd022607a208dc5ed018e019417282db0396018436f86dd05c202841fc8613023308940cd40658dba1b6c16d82d300c9031e05184b7024903060288047018204f4063803f0232121c093825d179a15fc7f9806105ca0b8416d82d3022a045c79a839706a61d9c39783cd1e062ed208ccff3008e0144060813d018e00fc17282db039614cc2948393179a15fc03081e9096e04541aa87671e26045c1b0826117a217941f783f1081e112418a8f08822f14cc29083c316662f342388312818f0b9416d81cb0a6614a41c986dd0db61ba43448487018e045437086dd022e0f3c37086dd1ece164c4a1810511dd045e4d088ad020a244a063cbcd018e3bc208ac3c11799044e5e88495173903061c0803b0072030408788e08223222448a81091221043e7f980610dba1b6c294852105b60b4c13085ed013103060608bd8819714a429083f30979030601c82e505a607842998521078600ec02380c1073a2ccc0a98b9c81832f341cf8b3280a3011c0278ff300c214cc294852105ca0b6c169805f0182113c08888b10236014c028814b097a17b413083c303c22e747d483f312362f641fd810f019621fa087c3c5132a043a088c6dd0db60b6c1698689023209aa087c6e1078a265a065c6dd02a60afc2c9894e8183017c7f982ed0dba1b6c0658689022a0302065cff305da14a429082db001a045c0a580a10979030629482db02961b7436d852105a602dc0508099897a0196135868880bf0e047da404787021b7436d852105a605c4023811102261a245f0405b8a520b6c00b801301b9011e29082d302e205d401f8ff305da011c09e812f00bd011e032805b0a420b4c0b88175007e0e0436e85330a5e14a4170838f008e02dc04f80a3025e03f45b7843b093e21d40558a88808f1484169817102ea00fc7f982ed0e2e14bc17080fd0a6614a41c7805b00c21b8436f86dd05ca026443a8011013a20e40608a03032206344db85710412011c59140c180c21b742978529042202a439b8b69087e17d45444099979a00440c7406580b6148416981711fe60bb45e686dd0a6614bc29482e100ca0e3c4788375031e033407e8b5910a603c457a406580b61b8436e89070a420b4c0b88175007e013c1c08ff305c20b6c04580650242047c04f80a3025e240c46f8bf302862b9c61c8c2f09da187c2ac85d50f76089446140659fe60bb402fc0190019016e29082d302e205d401f838100ca0a041428287021e058405b805f00b600641c08bcd0132127c45681911179026603086df0dba179430a861301a2004437b818f1159019629082d302e205d401f804f07023fcc5e680610dbe1b74297852905c2019408780b700b6058402f80990bca185430980d1003210ec044823b002206340c781a90b52231a04cc5ef07023fcc5e680610182032c04580130132)) (q (ReplayFast.packedGroup 6 0xd4023858b0fea2f4401b805b08962f2c1f88f131dea15ec5ec8f35076e21b202dc035008e162c3fa8bd1006e2f740288bd90af614e478b8fef07e100de02380350b16032201ac04700b6150401a8fdf025a3cca01acbd900c200dc2e9805b006a178c3798ff4806b2f6c03080350d263fd2030cff50afa1e8c045805b14de178c7fa80610d262fb4335866d0afa1b7c36d83f108821c7a030c099088201847fa84a1011615f4382409980b629bc03085e317b63fd42508bd9011615f437086df0dba1b6c17282e105b60b4c322822701322f542e98ad30b6214e43998f17176a082c2fa83ee813329bc36d86df0c8a0b4c17089f9046d01865ec82db05a6016c537826d01160f9c02380610dc21b7c36e82e514b6169c2d285d313ae290c0ef81e10762026431d81a3149a15c437d40998dbe1b6c29785211075022e045805b17a217ac537408b97a2016c2f380350f863fd2044c30b12b901ee08388de80bf275c4ec866b13a9016e02f805a80df15f477440658dc619da02dc05b008e0bbc030854280bf3fd402f80650d2619ac01b82150ba6018437086df0dba14bc2948bdb17aa184c2b782ff14561bcc4fc8759087501967fa805f09421b8436e82db05a600d403285a7106d01962d0803514de018437086df0dba0b94169806f03be279c2e980651f7d01be2d0803500de29ba032c6db0dbe18fc2d082e505c20b6c16981df17660194016831f179501be7fa805f094215f403086e10dbe1b7436d82db05a61904113826d13ae296c0d185d30ae23b9c5f540658f4209c202fc5a11fea1b7c36d82db05a609b402f8693006a29bc31f86410f0610742208ff50afa011c2d885390dce1c8c78b80650f6e12d47604065844e110401a80610dc21b7c17282e105b60b4c2e985a70b4a2f542b8856f035a0ca40d0831d17662f2c0d1831f04e1017e36f86db00be18fc0328ff480bf3fd402f806597ba033c379405f97b61b7c03086dd0c260b6c169826d1fea017c0448bc480bf0184299852f0a42117c39583f311e60d142bb883c80b7011c2c48bd880a3011c2c48fde809f157c539859c809b026c033404796f20e047f982ed179a018437086df0dba1b4429785290a420b9417082db008e013c183837306f2014402f805b15862b4c2ca89cf0396004403d896702f2013405b806506c6033423080fd0c3e01bc03c846f01e62ae45ab8b61170610f2026c04700b61b7c36e807b12ce3fcc02f805115860b9416d804f0dc22b4c2ca89cf039601847fc826105a600e402680af03c2212459f807313d501ee02f86dd0dbe011c02d82e505b6013c3708ad30b2a273c0e580110a420b4c0b888cd025e02da02dc047009e14bc1708f5300de2bc40be86df008e1b840278591179a0de41b9830707021b4407880f500b625840708079144a187c7c6405b9fe60bb402f86df008e1b84027859105ca0b6c2cb89cb03962f341ba852105a605c402d80cd16b101e627c82ab1f4901be37086df0dba21f42c8888080a3013c18380510c4e187c02386df0dba0b84169806f0b2208ec514406f809e0c1c02886270c3e011c37086df05c20b4c11d8a2480a31104027804707023fcc37086df0a5e0b84028846b088601e4044897b1892022c0378c351ea6174c43e4079985e02646164051870211040288ff31f52013c18384f1179a0de41bd8373008e1b7c36e86d10a6614843cb8793100e1bb435b86bb0b420b0c15582a9078601c404880790b2227ac03d884880f31b8436f896100f2210a028cae701322b92027c05f1fe60144037804f08823ea41cb85571799026636f86db1efd01be7f980610bda09845ec404f80a22f6402f85330a52013c1c9838f00b6011c7f986df0a5e148417082d306c2118411d8957144203847a9887880a3013c5e6857f00de01441a98765033e2f32037c5330a52013c1c7839300be02bc4a8805b008e1b8436f896100de019402386e10dbe14bc1708abf01c63d4c43e40658dba1b6c294852105b60b4c04c83ff00c902be2d080470a66148417282d3078607843af406f806e1b7c02f85330a52013c1c9838f00b61b840238961055613e400883811fe60bb45e6852f0a420b840818363019a03f443e80e3157e118430f86bb100e1c840b3839f0bad016e29082d302ea05c4097895080a314bc17085330a520e3c7f980471ea60e5c04583930dbe1b6c29082d30ba6169459e8aff006a220c01c80f10b262d8c3ae80bb07d1013e02386e10dbe085454d804f14fe169402f804f1e6a3fcc7d486df008e14bc170806100a23d4c43986e11536189417282db0396004418a82ed160203c45b380cd0856032c7648a94809f1b7c023852f05c23fcc03080511ea621cc7ba86e11536189417282db00be072c29082d3009e0c7c54780e3128a04bc0b84051978e011c37086df1536189417282db00be072c00882151fe62f34030852f0a42016c028856f064a29940378c31021e0d841b1846080b715fc2d28a9680a3085437086df15360ca45e6857f05f21d3c3a987650b460d4c1cb8f3517b1013e7f982ed0a6614844a889cd021e0f0a023c051009e0e04299852f0a52148417082d3015e011c00c838f00b6178c2f284610476312424f80c080b7018436f86dd0a5e14a4309861501a210ea023c051018e014405780bf000600040238ff305da) (ReplayFast.packedGroup 6 0x1a543a38399020e20940f988da8733061c0c0882b03e624d2118c52b05b219a4354807b04be148c16886cd0d96187c1cc823088d306040c18937020e237203dc181030601ea1ccc18703060b1408382a7104a22dc1ea85bb11b50b160c3818110560f541e589350b7224b212fc18103060614427810710ad08c616082c5092212240bb84750f2e1f8411840898cd2148c168805f0d96187c29582d90d52061c0c081770a6a0b8c0c280891f32127c12f8933106a29544358a5314a21b54143824908ea07cc1cc86f10e1e1d240ac815504c70c0c09880f684bf061c0c0817704be098c0b4810512b62574416846912b1127e0c381770306061446c89031202209c42888ff04be098c234c6d5049211d40f9874907331f8c118c6930ca50226334852305a2017c365861f0d9a14ac16c86a90302060c2a8808904ca097c131839904622404082895a846305a430f818702ee060c36b824908ea19543eb87df0fc61ce43e0874908d2023c24f810509ee13cc0ab882711ea23ec11881e70b8a18f445a449f8b42061c0c0882d063a079c4ac85bb123911a62d0818703020f24082882d063a0f2c4ac85b912950f262d081870306209c18e83cb11fe16e447a43998a560b6433486a90302060c0bf8697120505fe08284d312b905a60c08183030a21640828850811f1b5c124847507321952044c5a1030e06040bb8183030a24cc41a8a5511b221ac52986d509a6092423a86550fbe1f843e0831d14a216e452084f707961e5a02fc52b05b219a43548187030205dc0c1853505c606140b286d30112127c499883514aa236443584f909a605a423481eb03e607bc0f383c914a225c402f8e031f3215a42b585bd14a628c4520847500660f4c03a879302fe1bb4098808e88d3060c46c852b05b219a43548a5509a60a1c0c0893309f20aac0c2886b030e20d436981770a6a0b8c234874910121f8c35f861f098629447cc85510a12294c2b38a3107a611cc3a345098a560b6433486a914aa061443584750d26195a261c1770e921f1c0c2886b030e20d429882df07aa0c743a3855108ea19945294469830224cc27c82ab030a21ac0c388350da614c416f8177048a08fc124824112e2284452989fb097a29441ea84c30cca117430f8637148a1afc524846912e9130e2a8856d027628c43e284730f2d12f629a82e30ad23e620b4c52b05b219a4354818103060594044849f11b22954143893309f20aac0c388350da614d417185a10bbe29442d381f307aa017c0c2886b030e20d40c0893302ee0b8c16881df03c201c40b48a11034625c401882450943024c376874282d3038411f8aad02d102260c081830ce219b4044449f8302060c335807b80f624e224ec389002617e41b6828b00b60c42245c39b1f1e0c5419483710eae2aba23dc0070b1612cc07f840509ba0b6c028447186463ea41948441058d09ae227826a88cf136c0a644638d962b54367445f8a0e05c222ec2570c16199a217c42f08660142227c32507b23ea2225c36d07ae0dba221c4d7072510e62088a60884f004c507441d87120da21ffc58b051904661eb85ed018e17b456c811908150fee20f87e887f3104c1f743eb88b23ea21f4c57b0f390f3e2c4836e879b0cec2a38572878f06e42b943c58a6a14ac1c781870306004403443c38d82171a1e0c57b1ea10afe20882bf1f850e7e2248f0c818b1604062439d830e06041c0c3b101010dee32c861486f31a4c58543738e123f8a1b0c2870d3d0d5e2a286590ae90d3e1a7873086a7094c12581a8863b07cc1ea813a8627092423a80f91faa024a183c4670a3a118a174c073054e05a2126c24d03ee068c0e142e58492194a170c49707dd0b6e23f847706490b4e26184c109fa11547d441c7838e072402342c787da0afe79082fa85630eac1dd81e900a20ce4192428b80820ec41b541e985da0c7c0f48f7509ba1d02142cfa90b9617342c380e284eb17846048f9884e70c8c7d48479069509c62c483b706d509be0d482b5049600d2136c54f033109ae1a5832484cf1364354418d831a069a127c24f035109862a687068487120c2408740842b1a2434785e50d5508262e381ff8b9e07ec7cc41e980c2140c3a0847700a1068600c854f12da0db47ba847f09fa13541ec8050833f0c8c7d4814189f605020c8cfc10d3d037627280dc831f138406e417d86660be20bcc1d9035505be26e805082cf065c147819882c71424366416186560bea0a8c4b315b1050623c808a827b0e1c19c8050825f0adc2838174825b0ac40ba41238a1614342e7411d83fa0a2c023411b8a0e05ba08cc477022f140c028410f8b92173c4f781a681ff12cc1b640fd88f6199207ac5130a2a145c33682a11e3903ce12d878a81e3090c2f9865281c7141415c863d0d9503462db85de819f3e642ef80cd8d52161c065c6ef0d55032630182930a86161c35440c789ae1374205409b80da01a40ff809a8183109c06d80d504aa3d4a05fc1bd046606a201ac0351dbd02ee01a8b4a816f00d45b540af806a2cba04cc03504cd022e01a814080c300d407f405b806a2c6a028c0350a6d011e01a82e8806f09cc1658274806b011c01a858b0dba1b6c17282e105b60b4c01b8bdd176a016c243868904ba09ac021836f1f0a2f2c02883b117b207842bd8ee71e0e089c0d58bb280b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec35d861f0cc617bc3038372839f14c429182df05a218cc0bfc66508c6198a094c1811026060c14d82a1124a08e40b240eb830202240828187105a204c13d816900be05dc0c180eb121e00c40f78245025205940bf89590db20f540e7829b124a08e44ad855503d6025437c8725017907ae12281ef006204c407d870b0e4e02f20e7c24503de00c416481cf060a08620bfc187030220b40bb853505c6177c2dc82c51296021448e83cb07420a7456d84a0825305a412281870302041441681ef006209ec0bb853505c61b4c15081cf0e920b240988809060a025428883d50d7a25642d085de81d706040448105030e20b4409816900be05dc0c182d90a5607ac07582c1047e0924120892512b6248425e895907aa08e40b281290c3e18dc4aa84f10d76201c3cb817f0793182435541298302060c0828813047205940c3882d07aa09ec29882df02ee04a43328b5f02fe257434485510bde311c34f87f70ff21f043cb86b3063908e6298852305be0b4431a866508c62d7a075c089020a060402f818301d60a7414d82a1123a24940b281a30792113416f82d1047111363608bde87930b8c16881de858b14d417185bb0bbd03ae044810503d6061c0c0882d00be05dc0c182d90a6a14ac17180eb03ce07cc48e895901a2177c14f85a10b7a16ec49e894b02ca08541e984f50d521af40bf897481d7022408281eb030e0604416827b02d2017c29881770e923f8c16487fb0e120c1413c893d01d62484162895b01e617bc304817f06e71a7c4ae42c5811204140c080eb124205a40c3882d02ee07ac13d8fe30e120b241828279127a0a7c4ac87490ff60b6429582c50d5618441a2895281d705dc044810503d609ec7f1870902d202a407580fa868b02ac01780fa858b022413d810500be06040c1817f12ba1a7c2f9859312420624088429f8a6a0b8c2b58f9884f300cc1e9823181f60866098809483d7060436c86d712b212f44ad40eb811206040828169030e00bc416408982d2061c0c0817703060b642958185113a209c14f808912061aac2f780eb0c12181c46080d711ee09dc12080ad08de2b740e788a9097a23fc0f98fe31ec208620e7c03103de0dcc07d40eb8a560b640c1808912061aa435580eb0cf6060c40787dc81d7060c17185350112240c0b48901049211d40758f9911fe14ac16c86a90d5617943478587022b2f5c2e98bd281d7060c48086d70a560b6435486ab0bde060444e829f030e209c40781770a6a0b8c2a88ad50a8a195c2ef87e311fe07cc3a4827904ee22bc7f088c081cf148c168867b0dea118a044c1810306227414f8187104e05a429a869104fa0224480824908ea039c34480eb0aa204540f581e703e622bc45c88ff0b76380a08ac6910d1211d412486d50306061c4138181113a148c0bb82d10e921cf43f187710f8e1cb432a861f0d9e16841e48f4911fe16e42dd88f5117213dc03a83a3005a073a075c691049211d407386890daa060c0c388270a4605dc29a82e305a23e6447f81f307aa1d2416487e3060a1c3407586551e92187c2d086ce81d71a44344818305c614d47cc88ff0aa623943fd87e3030e209c1ea847504921b540c0889d00be05dc2c8858f022a03ac34f85190be217cc0ad81570b620c0c07b87031df503ae23a85310a46060c29a852b05a21a6c26682e511ee187c17f86cf071e0e541a2803d075e0f3a073c6d50306061c4138181113a017c29181770a6a0b8c16880e70d96059427c80eb0aa23e6447f81f30ba62fc2075c1810306227427c86d5030e209c0bb80eb11fe07cc1ea87490e8e1f8c34d865681d706040c1889d09f21b540c3882702ee14d417185df0b421af4401880710123de43a4865703ce1a6c45c87970b7a0f2c47a40e78daa060c0c3882700be06040bb85350c3e039c2a886550fae1f8c3fe874903d6079c0f988af117223fc70185bb0b421ae40b240e78c3e017c36a8183030e209c0bb853505c63e6461b88ff03e615542c98749115222bc3f180f103122302044c27d0daa1a440c08183113a0a7c0c3882702d2017c29882df02ee14d417180890d1205940738f990cca199c61b88ff0c3e17bc2e981f30d7220044048fcf0e921a7c12084cd1182182c47b40e780be060c0c38827160e00cc01888e50ada22a2046c031160d022634885310a460b7c16880890d9e1b2c33185870bca1a32044c181030622740b48635119603845bb405f8a46060c168866900be1b2c04486350c660234118816901ce041447d88cb01d62dda073c181124a25540738b76846306040c2852b05b219a4354818702ee060c29a82e3126620d452a88d910d6292450886d509a60a1c075846b09e608fc1518693171e19647cc8a5103e60f543a3408d8cd2148c16886cb0c3e1b3429582d90d5206040bb81850912125c248823104be01ec36a808d020e0b1440d893108d61e443c2844c811b1b540c0818702ee060c4488825118a235c070823f054611ac22687871e7a1a64387873d0e8a023407c42318302060c24f408980be14ac16c86690d5206040c180890462127e08581090cde228a118c6690a460b44365861f0d9a061c0c184690462127c1628107104a0f541e588db0b72234a24fc25f08ea092429582d90cd21aa403d86d5092212240c38177030614d4171808f0f2e15443f08f990ca6) (q (ReplayFast.packedGroup 6 0x3e6425e8567121a24a40f7824504f101d603c8181030601cc44884cb030e20ac12f805f0a620b7c16c85350a5617440f980750bde1aac333807b0aa216442c9892b022202144978089123e090439a8279008a187449440898302061c4158089008a025401881891219022629a852b072a15240c482ff0ae502160c08187105617dc48f8189121a00c412281b280eb06040c3882b0306224416c852b06c224e435586070c1224bc48f8241068901ce03c825f030e06040bb818305b214ac0c2810709de209403981650da601d446d83d501121aa435582150bde162c04284690c0e182446a88bb01ae131423780ad0f1e2d747b98495083502160c18079020e01d446d84ef030201cc0b286d30a560b6404486ab0bde1aa410a858b04be092423a853b0156021408a40ab8c92061c0c1882511b60f540bb85350a5615442b786570fc21e5c26384c511a23b4446a4089810a061c0c18079020e209403a88db07aa07cc0c0807302ca1b4c04484ef04be017c0bb807b0d12132461f85d3186e02ac234824908ea1d1c3cb869d0fc2195a055c1870306209458380330062233c2b688a6810b061c0c18079020e209403a88db07aa07cc0c0807302ca1b4c04484ef04be017c29882df02ee0b6429585a10d7a201440387c10276154404686a900f613243cb847508d20214333408d85b214ac2c38214810b17bc4008fcf100e05dc0c184c90d3e1e5c140846f1176182c46a40758302060c03981650da602240c38079020e209440684ef04be017c29a82e30bbe3e642d08551016a1af403d86891006201c40484c91ef201d423484bd011a229a03ac187030620940bb824908ea195c3cb869d07961d2446981e70b7a22da039c089030e060c03c8107104a2034277805f0a620b7c0c081770a6a0b8c03a88db0bbe3e6416285b90b6a02d445b88d3010a03ac03d81e700e60f2c5a486d50d822b545a28663168211a4326864f07ed01d60c18079020e203412f805f0a62148c16f82d100ea02ac06f8469047223140708b970d8205fa06fc1870306041c41288b707aa1b64277825f02ee11d407787451df2037c17440ef83060b6429584c911be03dc35440ab80f2041c0c180890a460b440554075811201e4083852303060b4403a80ab8d9e1b3430f80ab08d203bc26488df01ef19ec07540ef80f2097c23a8249030e060c083882507aa07cc36c808909de05dc16c852b011e1d1c3cb85550fc2229c32985ef0d5601ec4558281031222ea055c52305a21b3c0c38183020e20941ea81f30db22034277825f05be05dc16c852b05c608e40e788c511ae038411f846b1716174c5c386590d562e3c6a8807a80eb061c0c18107104a0f5436c880d09de097c0bb85a10b821714469807501d602ac2348239039e231446b80e108d603ba055c475015503ae0c1880d05b214ac26484c511be2354065c2170d5502ae0c38183104a0f540f986d90a6205dc29a87970e8a1f143b7813b074615442a983170692233a044c187030601e40838825101a097c0c082c3055605640aa82a70546059445b88c5058a08e446d846907aa00bc18940798302060c04489330156294403c82ab054e059416289d480f3060c04488d9030224cc40b853505c602ac52885df1f3202d4185828709a616840c2886b00f2294c23a82490196061c41a805f02ee03ac0b284f90d7a201c40487970e920f2c0f38a410b7a2752075c53505c6177c0c38835030224cc0bb82c50b72275452081e709ee0f2c3a340cd8fb2195a05ac2d90a560332055c185011221ac03c8a5308ea0924065818311b2061c41a8181126605dc16c852b03e60f54055830b0d521aac07580b504fe0a0c099813713f6268c7eb8031031225c2075c817030a21ac0c38835030224cc0c182ab02b2055415382a302ca0c4c4ea8a1101ce00c41268970816b02d41ea81f30e8e0b2409a8139060a1c34181815301ed02d60f980b4815707cc23a8249050e02ac05ac15d02b6055c16483050e1a098a055c28709a60f540f9847504921d1c28c815902aa1bc41818131016901e60658089102e0614435818311b2061c41a81811266017c29882df02ee0b6429581690156091411f824112e228444fd84bd047229440b283d509f203ac355866301e60c2c30f8a3109a611cc03c40eb830a21ac0c188d9030224cc0bb85ef0c161824522830b099e11bc0c840cb8112205c0c0893300be060c16c85350a560b8c36c86d30daa2ba45288165061619ec0658f98815702240f5816901d60614435818311b2061c41a81811266017c29882df02ee0b247ca8fe30e1a3f3c39280ab12e200c411e8a45020a199c2a881b2815702240f5816901d6061c41a805f097a02ac1ea8a5083d7205c0c0893303060aac1518165047228420b4c183011223640c0893305b214ac13f828713f60f2418540ab830a21ac0c188d9030e20d40c089330a6205dc1648f950e1a3f3c0948a3101e6041452284cf08de02ac3a3815701ed04a6386830508e609e2082c5ef0c0e0c2c269869e81d7061c41a81ef03e625c425e8a508113017c0c3818102ee060c0b48089020a09ec409882d01d6143c28a851308de11ac239847512a6255449e895b0252073c0b281eb04321d240f781f3121e0a7c4ac42198a6206041228241121e248430580f283d714c416f81811012) (ReplayFast.packedGroup 6 0x17a434687930b161bb42c88593112a04441c9804503120254018888680eb01240c08079021604240c1852b05b21aac451827d099201cc0c388230066227c1ea81f30db2202c0c2884d0a4605dc168824100ea1b3c30f80770f221d1c7bc829b01e2223c11c88a080ef060c0c0880b030a213423584751136073c450407580f201240858181030a060c084884d048214ac16c86ab114609f42648073030e208c019889f07aa07cc36c805f02ee059434482a1187e310c16487470b1e16442d285f70e7611ac52e88690935012e039818300f201240858187030204244118033113e0f540f986d910160614426805f02ee17bc02588a3099209f434f87f90f2e11bc23584751132226c450860b039e22340b2824101e9012e2f78073030601e4024810b030e060408488230066227c1ea86d9030a21340bb804b0c1218444508899049211d426287911ef2195c2a88114809714ac16c86a900e6060c03c80490216061c0c08109104600cc44f81f30db20614426805f02ee14d417182d1111a09dc120807502ca0854150858b05921d2418288090d7a169c44581e100e20c0c022839303962254025811080eb060c0c0888d0a560b6435485e5030e208c1ea880b030a2134291817705a21b3c33d861f0a86085c302889901ae228426280ad011e174c5b2407380f201240858183030204244058185109a148c16c852b05a213a4276848f091a13ac44d8165112e01cc36786cd0c7a18e4066888f0b16150c34686ab0c1a183c44c888d01ae02b41038b5480e7060c03c80490212042c0c0880b05b214ac039827d04ee228c44686ab0c1e0322039c04900f2042c0848181030613b40b284eb112e1714445829d0b420614426880b09d2226c0e788a10492061c4118033113e0f540f9805f02ee3d242a98893063e037c0718c11035600b45df403380f20124084810b0302060c29a82e30bbe00cc27684eb02ca16e444b403380f20124085810900ea01cc0c08183101614d417185df1f3202d4451827d09921b542a8818710460614426805f0a620b7c0bb87970a321e443fc87290e1e1d6c34f85ef00ee224c019833505e601ec4508663160e1b04344407b8bde06040c28183109a14c429582490be203ec0f8889880ef06040c1853505c63e642a88187104606144268085053e2284443803103de02f203ac181030a060c426847308ea224c04288a080e701240c08079021604240c1880b0a6a0b8c2ef8f99016a228c13e86d50b42061c4118185109a017c0bb851107960f4c44b8893015616f404281651116228415081e704922fc2024c07900be061c0c0817703060b6429a852b05c6097c0398811112220ac070807508d20924024851107aa0f2c49a892d0bbe02ac2de80cf0b42059448c807b0552079c1438bf0809301e412f807508d211d412480e10302060c03988910996061c415805f02ee14d4171804902ca13b43cb8519100e1bc438780770bbe168435e82c304f202a44948031053e243203bc07904be01d4234847502ee06040c180731122132c070804902ca13b4077404980f2097c03a846908ea09240708181030601cc44884cb030e20ac0bb853505c6022428c80490bbe039a024c0e100f2097c03a846908ea06040c180731122132c0bb80890a321c3c37887970fc209240c3882b102214d417180eb125a03dc7cc82c50aa202d448c865700f6079c03b85f104f202444978049125103de0c0807301c201e412f807508d211d40c18891099605dc04480ef8a3209240c380e7105503ae070807904be01d423484750302060c0398891099605dc04485190492061c41580ab01cf0e6401780a98e1e1bc4118408980f201d42348181030601cc44884cb1022097c02f852305b214ac16884e9091e12342758931125a02ac49a8089015216fc07380df0d521b2c61b807b0b2618e42aa81110a86062c48640df8d82037a073c181063e0ebc49485531831037e298852308c902a623a818103062244408852305b214ac16886cf0d9a187c31c80cd0b161a342a186ab0c1e17bc306891f05ca24bc0548fca819b148c29a83bf08b23052044c073030201e4275892d01560e64274893104be01d423484750492061c41581831122204429182d90a6a14ac168855101121b3c366861f0c7219543f0812912520c7c71e858b0dea1aac34640898aa201cc1cc8181126a01e412f807508d211d412481831122132c0c3882b1022017c2d080b5063a01ec3e28287060a03342f885f30b22164c497891f1256022408840ab8a6a0b8c2dc85de80eb03840c08073102201e40c180ab01be01d427484ed1262073c0b240e1830201cc408805f03060b6429a852b05c61b6436986d515d224d40b289391f32039c35540df830201cc0c18891102201e412f853105be11bc2358473125e24c449481cf02ca02141cc804901be1994333845d0c6e181c48f892300f60a040548241054a05ea06fc0850732060449a80ab030e20ac17182d10aa215b44868031048a025437c83050e4a1f140d8813b033a16842d381df123101260c081871056060c44885350a560114024861d1255021629a82e3010902ae0c08187105614d417183d507a624d449480858ace3e6203ac0790302060c03988910996061c415825f02ee14d417187970f1e14643fc87291e961bc43878075126a))) (q (q (ReplayFast.packedGroup 6 0x1d5413f446f88260a0209dc3e91e2a3b5409d446d8af60576209815d071511ae0148e3082bb0ca40ae4093800e0c9c0ec8179077a024c043446980463422231c1ad01d507be5eb81731a39043e29d800703b20edc08781ef010e14340b8445f97a605cc68d445d804633ba226c329072e156c2d686490d5a18fa0d8c023036110fe1548e0c8877190c0b1c2b902c510760ba812688370aa46af43fb867e0fde229832487ab14ec003817f05b610ea0b9c28b076205ca1b0c57f06ea0d82128c2510ccd0f4e6e080a31b090f2e06481ff0bb2178218ec31d1b610f266cf80a11a690f0e69b809f1b050e8e69a809f1b010e861d080a1013e38121d0cd55014635321cec57b1d05058676a8160873315246f14345868a15346c9434581460d121c5c4131f710e166f680a31b1d0dce6f080a31b150c5e1b980a1062d0e066a1809f1b1d0c6e24a85391d9e3c5c18d87ca86f334fc04f8d8a86e734cc08180a3062d0d8624a87e7082211b21a7c0291aa50d1e109820c868b15346f843358a9a3a3a196c5491d150c760508d36862f350404f8d8c86270dfc493430b88260c2a0b0c41102c10c2e2088d6883e710640f94305844e05e2181c4b90d190ba612b822483e7084c0f942e789720dba172c02b0042320216cc02b1b750b260108c78858b14ec10442c3865a0cac65442c1803a314a037c26500dd0ac639987ec8557330c00e8dd8855300ac153c02118e90a96015802118f90a8e00e8cc48543373c00e8cbc853f0074665429d9bbe0a6e00e8ccc850f15ec73b41ff8a761b040ff80c882970aec0b840ff882601ae003853b01fd019e033806b09ca052a141c4fd1ef50a063a98f1704ff2dd417d427d807a04d402883a506d509e61f68d1884ef0dbc1b584fb09ae12fa134c3ad0269090612a847d1ea50136148828f04820b5c148828f0099056624a8158834314f40d042638e6603b41074143828633fa12fc1d70355093616782dd03763f72122c57f1a2d090e15e8640848301b41f08066847f0ab40234135870a04d211ec1ab149e069a0f8c2ad03e108c629e82308473192c0f6423188a20b6c2044219842608561168ef2840f15ec1ba8ad0822f0dbc225811683e70d3c10641f1855e06aa0f7c53b03ae06ac15c85ce83d71b0434241e9857605d20f3c4e1087d077e228833f0649073e15e86cc83671ab432041b19a2a00ac67941a18d8219020cfc49506a906461f78b9f0ee5061e2bf874b13d1061600e8c4c830715ec68e418188a20c920aec15d064904ee243813a82ff135426e836c82f70ebc7d4417786520afa0b9c19f06dd046625980a902320dba0b4c4d500a104e609c8fa882cb00a4679415d888229720adc57f04d10566562835482af15fc0aac375124d04f624985851e2904ee794836c82731714323413784ca125c786413587160142099c265092e3c62098c02919f104a61d7811f86463ea41b5811582820dba088cf531eaa042e23e8320820b15f469140ff86d60dbc1b884871e4903ee78a8927090e0dc41b640f7892e15f478a40f58b06122a079c54f056103c62bd834681df160417340eb8af6047a073c57f152d038e01e849c81c3153c0f440df866e04f2068c1a106d501e62f38078819f161c7af40cd8a962bf2065c54b002e10dc7c740c98b0e0f0a05ec34307f502d60208380815b00f420e40ab83ea0342054c58b01fd0256178879881270adc22f409180820e72047c48301e5023617582428113153c7ba408589ce05ca03dc33305f501e6214840900063e3a03bc5ed0a8501d62c085b280e717ac22c840c80bf0edc1e7404b8d5e18ba017c1810306049c0178b9a8093151432c856e808b151432c85708067124c76e40318afa0de2017c53105be061c0c0817703060b64295818500be01e4024810b021221344118033113e1b640f983d500e600c42d0802f02ca023415086a90d7a228c40088050ffa132413e8fcf0f821d1434f813b08ea17bc2a88667114100be01885a100e6060c03c80490216061c0c08109104600cc44f83d50db2202c0bb82d90a5601dc017831d0f8a1e5c26484c51146226435486ab0cf6085a017c0790092042c0848077006201cc0c181870302208c019889f07aa1b6402f853105be05dc16c852b0aa200bc30f86c10d52228c264827d0b261e3c3c881111f9e3de434f85ef0cce22842aa80f1110e0624446402f8aa201dc0c181870302208c1ea81f30db2202c0c2884d0a62148c16f82d90a560b4436586650b0e22841248553112600bc022804b0992131445180cb1131012e03b8183030e060441183d503e61b640bb87930dda008c049402f8306061c0c08823030a00bc42640458306061c0c08823030a21340bb85350a5603e438587090dda1e4404a84c7098a011444a861d113100c6039818300f201240858187030204244118033113e0f540f986d910160614426805f0a620b7c16c85350a56012c35588a3099209f401881650d120a8461f85910b4a174c44a8897186e01d4237846b08e611d444c889b1126228417f86630ac618c41c7835b0a8501d60c081850306213429881770e8a1d1c3fe823f04921aec44788a10c3e2d7a018c18300f201240858181021201d4446852b05b21aac45184c900e6061c4118033113e0f540f986d9030a213429181770a6a0b4436786cd00ee) (ReplayFast.packedGroup 6 0x118c0d343859b92007465d434584f60fa4181ced501ce13a46df427b8af6174c2d88733014601ac13d8303068a360c1168385144e179c70a43858ba60fa40358303068a15ec2d887330f621e540518003045a289c7798211033606640e281ad0b3603ac2ae86910666192430a8c8e868b002c03580770af63b1c3c085b10e660d14781822d005e099451383738bce3a721a2c57b1b76099442586af1dee089c2d789a71b2d00be035800b0a86028c03b80370f3e1f3c2d887331e0608b41328a271de600bc74e821108820fd47a08618860715ec2e983e90f2a3b1c3c082fd0146385c00580770af6174c1f487951d8e1e0417e8551000636e474f802304ca01bc690862b1dd608441d88e391d360c8c7d48a3d0bce0fd44a6861880ef162c03b427b8af6174c1f487951d8e1e0417e8ed506060d142bd85b10e660fa43d887951daa174c035800301ce36bc1168a271de63a14108819b033207140d6827a868b174c1f4857b1d8e1e043ca82fd0491039e1ba82f9133e039a198c2110c350c0e2bd85ed0802179c1928fa906520e5c17c82fb0b5a0dd420c8eb90d5e3aea17ec5eb08b21132017c58b064a3ea422783ad07620d94202802f08fe01442128d31004637f213dc55d0b3619243488614849336e40d0c01d195d067e0538103131e116405240b1803631ea035c0b100d6064e1548dac82bb007c63f40b1816201ac6d441578afe057209fc3af08da36d2072cd93013e351a058c06b01ca02c41e1410f803631fa07ccd83014636c2058c0f90826064c09f80f9042611bc3e68ed30d26043c3998a27041a09742098691044e11c41f380a701ca01ac29e853b014a02c41cc83af08da055a058c2131da61a4c20985fd0c921a4429e853b016210e40ab83af1bd606846f441579bca0c0c6fc413f81f2104c0ab82f300d604fc0c9c57f0989055e23680f8827f15346f384c31bed03e6072806b05e615241c28345083202c405984c302ae0dca059cd91014637ba058c213083215ec1f48eeb0e023b543cd80b301620cc417e807b0bfa17fc13d84d304920dfc07c8815027d04262bf8375033d03fe22c832481cb1424179851901ca1534261806b1b6a36dc208848a81cb0394035831c81cb146417980a701ca0f9c07f810f08de0f541d283af0e061ccc3e6854d0a92177423d841304263b4c10680b302120fe43b98ed505fa165c2c8819288f711b474a40e58a32039417984c30a9215340358db51b2e36dc6d9857b08f6084c1cb8ef313c203c2072c51900d60bcc2a684c309e236d46db857b0426044c03780250456039468c451980d636ba289cdef01423512266c02519f9122e2bd84cc88e7001c5dc81291c99117e67e801b1905043e209847281cb13c45958d010a26340a035c2a900d6117c2a6810f1ce639e40508d5f01ca395a087c029021d117e0148509021d106e7d482c5872e039a160c325011e190a151c01d1991039620c881d0eaa1c0c072410f821e008c0f78e3109e2341a0f7c2a91c5d043e15180a1021e008c28c82c103de34442788e5883df10642a481ef1d02345c2998e8307d23b5403d8ca483df1524179853b000e123c23d81ef08be0e5c2bd80f113c2044a160c54d1d0a13c468f410f8552395c15182c5021e15342458419058215ec1f485b10e02039639980e485830aa473b410f8a92028c1548e71021e0b02162c2a30142106a0ffc2c503fe3cea23dc5490a76001c7d4832306d611e41ee834a865b007462b42a380d638cc23d82a300d60cb40118d190a663a341f48ed50a6f1f4465345338a9214ec0e981d916fd14be00e8ca68a57267c56045298832358a290c01d189d146667584f11ac1145e00e8c90873b15fc1ce451580a202bc21284048a27116420b4511803a328a287c3bb07560142286c45b07763ea2284c57f168d11ee151806b004611ec27cc01d199d11ee03584f11a310a8e03582a90545105e7d4844f0a7a11ea198c331082e0bea23dc3ad08f5082e283808081db03b410544f788b60ee61dc8fa889eb12e41b640e5842602c4072820a889b0c942268fa885ef306c17b44f38afe3582278c53b000e126a262c375098913be00e8c9e87230e4470c427d8046349209dc13b096212a413e44ed8052353a274c01d19690e4604f8d6e80d701ac0c3806b06ea15fc274839109d201ac2bf8375098a1044276809f0a9a007464744ed8a9a007463744eb803a319a274c06b02b60aa4273cd5f013e38321c8c4950721132e00e8c9c898b207435a8470833f067c4e9876106522b5a246c449045a1f5440f406b80d613141ce806b091a104426284cb099a133e00e8cd0899b0fa452e8ed51f89132e1548e70898b01ac2468411098a11c4264c3bd098f008c68b44c5855209a600e8cc282770dbc134836c80d70bcc03584c30a76001c09d857b098904ee003853b00d6126c17984c3091a1044011813b1781131601181ee8987152429d848e8943054c25044bd8c9611240f644a19eda0fba035c2a900d60a1c246841102760074663413b8a76001c09d406b891a1044154806b076e0b0601182c0893f007462c448d8a9a3a14246854d0a76001c24d8492893b089c1088ef2893702440b944938046347a248cd69013e3852247c007075e04a429a8272891b1534245c2a91cf112260118d0c88eb00a472844738efa)) (q (ReplayFast.packedGroup 6 0x9bc64c402f805e0c74001806b01420ae40f9827b005e0b140b3c1b904de06a40cc819702ce0b4429a82df044a380c022823a858b028400e802918c90ae601780a109e60ae213dc02f014201bc00e8c6a805f01bc01785790afa15ec2bf806b0016150c2f684011f5209ec0f9840284f701ac00585430bda000c00382f31bd609ec75a402f80d6000c037802f057207cc1628df3171609bc641801f1b4107ce00583af0b1207cc7d442c5857201bc017800300d60b1452b80291e620bf600e8c9a85a7007466e42c588b23ea41d8822f804634720f9c4010a8504c60cc81670449044e011849e805f0ae401780a305fa028c037806b0006044c0988b7104de0b12098c06b0146000c0f98029026208b47798211033206e47004131975a09bc703411381463842017c2b900de01ac005800300ee00bc0f9811316f6370c1378d99003e31da089c003196e044c3cf87cf004639845e18d1104de0ec47158fa9045e1104025411397de09bc1ea402f801601ac15c807700de000c0f982d3005e044c6dd8b7704ca09bc7838d968227000c5c9826f026100be005806b00ee0c5c116802f1096044c1b94317800601ac014831684df301c0dc819904de065a18bce39037210e2169c0071b660c5c2a082d2862f01ac0058543005e0c5c1b28686862f001c17980231a5a0ec4191836907ba09ca17ec3d3003a322a162cd81003e31ca15cc06f168e01ac001800705e60ae46f18c7d003e086610c8d9c806b0d4c01a42b980d6000c00382f31d0209ee235821983720f120cfc2291095058e15c823682630d146d2801f1909039e321863f02c63ea2037c06f0af6039c10c80e7091601ba073c06f0af615f4073806b001602842798077000e2db40948d7c80df039c037813100d611a40d6855105e6067c181827b1d19067e3ce8ed50a6e39fa098ce3300520c72037c0e7026201bc17985510606067c0508d66833f0e14050806b000610e40d680eb0666319a037c317014201ac005800700de0cb41d78589079e3ea41fe854280df01ac050800b00ee067c76387810f3a1e542e982fd00de0f2469c83f51a9101be3ce87951d8e1e042e982fd00d602840058077033e01bc0d680eb06520c8c1cb85ad0d5e00a46ac406f80d6000c0cc821100de13b2098c0e70262028c162834f012602845a38d3f01422d1c22e434f8f3a3b540508d7b0fa231b2162cec70f021e743ca80a100d6000c2e982fd058a06640d481a706a63cb2162c1ad01d60ca41998323058a31a2098c0a100d6002c001813106ea0d3c18bc31700520e821a7c8691dba0e5c24c819f0bda3d3c3ce87b10f2a0cb42e9896f009d0ace15986ce865b35140148d56833f356c0148d4a82630d3c69f40e7833e039c196813084333a3400383f88263039c2a882f3060604c410c819f083201ac23481ad04f709ec0754469800606640cb81a9034e10e41a982b508d1106666c801d016504c6073819f000e04c42d081290b1211cc0488025167504c63ce87951daa039c10c819f00d6000c00381311c9a367c0118d0b07620c8c19482f905f60dc4207841905160da472785410b16123a098c1310f3a1e5476a806b0006001c1d8832306520be417d8371081e106414583690a82162c01480b31be2123e2e980eb0ab606b4324816704ce184a073c19f01ce122e2bf8e7e88f70ef40ec828502f10c16182820e878b06640cb81670352069c1a981f503960ad41e281c688d32f9c01a444d8c36184c12b80fc865b001c19683f9979e04a2196c57b1d190c0e2c4848e84fb09f4087c023021d09f61968cf88277162c09d4131804a04c213dc333194d039e0cf879d1daa039c27c8de08433067c08180a7014904a62c48128833f067c13d821904fa162465c427d80d6002c2a184011f520ebc1d8827d1b8908660cf806b001608642bc857d0afe150c2f68ea68433067c181879c833f09ec051806b0016001c0cf807707f208642bc857d175e04a47144219801601ac05182190a8616247094219814610042f585e71f520ebc0598e27043238921fcc00b00d6067c03b827b07f215e42be854308023ea41d78403876237e40118d2e87f30fe42c48db503e60fe42c48541005e3a5a1fcc06b0016001c2a182d38802100c192836d06523f4a0f9c00b00d617ac22c8543064a3ea419483651f7a10120cfc0a300d6002c0cf81f30af215f42bf85430bda388a0f9c19f168e028c707419f84f601ac005819f03e60b4c2a185790f3a3b540738dae85a717b420085e7083637ac6f38249842601ba0f9c1f30af20924116879d10963b540738e890b0e3a0a0f9c06b0016150c2f684010bce07cc2be857f1d1107ce192832905a607cc116884b02263aea169c375131d07ce75e8eb904ca07ca0cfc27b00d6002c2f584590a863ea42bc819f05a637942c385bf1bd6191c113884a85a701ac00585eb0a8615e40cf845900520fe422c8325065201ac00585eb0a8615e4051855100060bcc3ce8ed50f2a0bec2078405087206b42b0826b0c92149431f868105a510e60cc849d03510fe6723832708d1067e1ba819e87eb099478343d5805238fa1cccd950452381a198c69106610d160148e3884f709ec1a283859b5215ec2e983e90f2a3b1c3c082fd001601ac03b8385004600a42e9857b1cc238ac68886af076216bc19181cd0652) (ReplayFast.packedGroup 6 0x31407d80a7014a12e41b683711322112473d858b08d903ee03d8159005e01ac005857b0802033c07d87dd06e903ee017807b073e01ac0898029083103160ac858b05c605642c5807b005e01ac2d885390f3e03ec3998f170f9e10441ba85e508d20e7c224822d0f923c0a03dc02b02b201ec2c5802f003a056c661407b805601ec0178e5680f70564017806b00f61044062815f0545031603d8411005e11c40ac806b1cf639e42f28287018901ee017802908e238bc0358003053e11241f687731daa01ea238c15908db01ac234c00b1ebd05660ac8469005e377c0108c8688d300ac0ac802f053510ee0168d9882b310ec234857902b2104c18c443b887611ae0178dac88d311a421d8159082604f46d743038606365a234c1590afa0b8a231c199033606dc0e3445d846a07540d5407b9792328c137807b1ce910ee015802f0a210f7e1ef843a839f15040d586410c8614140e7415988ba0564231831d80420c72231c02b08b910665d2833308311176017815909cd111e2ba843b840a177a21ccd89013e34f220cce1b013e35ca200ce1d013e35d21cfce21013e35e21bace1f013e35da0acc1591b7600ac0ac802f1cf90cc62c4870682b305641cf8da882b315f40ac839f00d6099424b85ab066236e20acc4971e560dd40ac439f805605621bacdb7092e111c3824159805e10e4200802f0832056421d42f78a2236b20acc2f7092e00bc035800b1b5a0e7c73d87070bc615f42c481591ce10bde017806b00062f2473c841104de0b8473a82f71945056664983750ece11a40ac443b805e10642be802f08b9100601784011cad0196032845e880300bc200802f0832118c24b802f00d610ec73c8e7b0663178c1988f1488d3103c0cf4463892e3caa22ec45d1c5d117e2f186590c2511763158dac8663103c77a819f8e5e1fac198820c81ef03dc208819f1c850cc6198867688771dfc1cf8ddc887332cc00e8dbc873f08b41cf441984ca395a18cc79d14ba3b5418c44039cfa161473844019cfa160473b43fd805239121fcc0291c95018e2c1806287eb178c32c80e687e312543be876b13bd0f561f2834a87a7160c72e43c9856219e21a2c01d18c1057e00583448097160402540c582be08b422480c4878b0eb47d443a398ea0e6600d8cf28703008c2904063892a018a1a7c01d19510cce0018f30865b06e40cb430396ee0c0a074c73301d1043674485811d0503a610780e9021909fe208827e8607000c1378db285ef3c8403d42e3882603ea117c57b045e36d2168c22d0731012602486f483db0ec47d440c59de607b420780c4858b007462f40658d22019215fc4c71b5d07ce13381f2809315040248659063e09ce21d863e809319640248575040a2b2a0eec47b0ad60c8a07dc00701f5013e2bd804e827f12e4224836d06e2264208acd95013e3522062c64913ed012e77a87d30095026e0118d968127138404d402f805e0b1406280928227104424640c5827e044c0628c910036341a062c06b07ce04fc08981dd0206001c1d883231f5204542bc85410b16055c1918fa908f2110419482f3069609cc7158e3b092e09940628f0d0e7e0afc71c82270d5a38dc32c864084e7326c00e8da083bb002c00381dc82e70074655411380d6040c1f382f305a20c0c0b9827305ee0e5c089822f01e207340d381ad01d60ccc0118c4e85a3002c001800704de301c16882e301220cb40f042f79b66040c1798551060605cc139839708be03c40e681a7035a03ac1998c7484e7001c19182730a4e147c29a83dd023e0da42c584be82e702440b941f389c60da209fc1f3069e0ebc1d8813f08da08ba09fc13f069d05ce00383b102e60c8c139858b02af149c28f83dd02ad07ce17b83c282af12fc1b44093858a00bc0498157074607cc001806b0afe001c1798187063a0f140dc83810e961f421d1c02f058a055c04981f3030e0e8a0f9c02f058a04240abcdaf0127055c04981f305ef0ae404f84ea8573007464441f3800601ac1ba857f07ce040c24a83611926007405287610ece3b543d88f1305ee103c4e981f31959024e0ab83c91c62024c00e82b88127040c04943c99c620bcc003800300d60f140dc8ca51d0239642bd806b00060ccc231843887430074669415782ae11b41d0834e8127008c00e8cd1012631521d0c4c9099d013e2e9804e82cf000c0b34385803a32921b9c01d19a90d162c38f9c858b00bc1f3806b033a0b14014834506e60e14005800703ba0c5a1c2c34506e60e141a783af09990e1600383b1012204a41a7831686e70d1403583e70206002c003832d1b690d3e2098470868b0d140128cf2868b15ec00383b106463ea419484411dea1e747898ed507e2121c7ec836883bb0ebc2c481291f52150c16882e30a4614c404881dd08c218e42e7428b8cb2186208ac09107620454145432d875e16240948fa90a8609dc29185311fed0b7e0a3809a858b00a4162802f05be0f0a18ecc63013e31ca18bcd45013e364216fc187082611b42388de5077a009467b42c5805200bc0848dae8573323404f8c6883e7088c1be8199038a167c348861b0c2e178c2b68eec82bb196431f406f89320d52017c15d03e600bc037806b00060ae46f6415d805e07cc0ae42b99c662f3c13741f380de00bc0f9427b867a177a0f9c06b000600a400e8cd715f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc00e8aee82ef17a40bb400d805e003212bc431086a0142125c50308c108fe10781ab0576011a10cc66501fa1204204420f835207dc0d5418b840602720c4c1890316186a103c54f032d08160fe8f7083f710940ce41f3849608fa0e8c1d1142507ae00c826c822f05fc08b41cf87b616f47b441bb89ae0d6426041b396420c1a0cec5e70815065615a81fb008d02ae0dc8549032a02ac6034191890619820c3c5e50c36184c24182570cc906162f384290811045e23b811682ef161c0f5416f89aa11dc27d805082b7056c7c741638afa19ca0b0c44b1f560dba0adc3150282102a0accf8f062211dc0b74157867a30242b7413f87120c4209bc4110a5104ce1118a3e823317b428a41158022118a089c41702a101de17780768217162c08c40058a92001203cc54b00f103362f380cc818b010c06241098afe2d4207bc48502150126015804881db0bb47654065807a04a2024c04900ca04241c240e988f62724072c20504e901960ad826900931444011804905e60f9c08180650a4102fe28f81fe80cb03ec02083b103da162c191847900c902d600e8c9480cb055c1a5404980560122031c54904dd0126024851101ca019405a801d05da11241168137194a32c40318ad5195502d61f38449045a04dc011807b05e602fc05a834480cb0394032801d045a112465689a915de319c2a4811281cb01240d040b583da057c02083b106460cf419f84610a3613ec2838369016a015c1ca40bf85de162c37740658052145a024c0bf00ca17a40248545092a15fc64981910ece103c3978f1305161f2c10880ec817f01240848049003a0d8466440658092019405f80d3803a32c205fc49504ca16141f8871301d101960248495069a0d84151840300ca103c14d854504ca0562032c54501a639f2024c04900ca0e12002c00504dd024601180291a0d01962a4858b05de3d7a024c06500920dcc14d83e702061624048813e810b0ebc1f783ed090e110479f83ce80cb15241328497009202fc04285e300ca0bb4069840f02b215e42a140d38cb2178c132849705c204cc3bb877d04223d0c39980e5041e1a4411381b30ce90196132849701a60194207840302b1019613282e100ca1df469487330609034e32c85e304ca39041148137041e110439886430c7e3c5c36482e1046e103c125828a810b034c07b808504ca0b84032877d0e66083c11381791a2d03de0428265092e0b84032877d0e66083c1148e491a120ef41938323088205da069c2651d62104417081330efa084410987331ae2083c06982290372390205fc2ef0b121c1c2c480bf075e03dc06183231f5218ec31c81a90ad6171a07bc3e70206162404880f7082204541148488822b0ebc5d4813681ef099417080650efa1ccc1078229030902fe07b81b9139205840998065042234ac069821319d9024602083b104ee07b2024c5490091021620883a080930124042801d19bd0216024849704ca02140488eaf05da02fc17087770efa1c4407440bf881e104405f8eb68123099424b82ef0122103c2088e95017f1c1c2bc815881230994170877d0e66083c11381b9035102161328497010a103c20884750afa0562042c26505c21df4399820f04520bf2032c265092e1282024c115081e104c2088065012201247598c231d760bb42f186590e0e0a2c22f80bf039e0a4c11a80470376069c0fd8044809301ec1778e7d07f602fc74e85e30516117c149808500921aa413384e31ea60da4000801d01aa31c2048c3f907fa058c2f1828b08be0a4c04880230052343a048c04107620244286832307f60cf40f9805082c700a47294065822a1044207849704ca160403283a102b3178c145845f04221a4410682b10ced01962088159088201940f683f50925057e1778f6280cb057c0ac844104ca125c208840f02c6008c2c080651a55058e207845d02c2178c32c828b08be18fc14986cd0a361aa20b0c4110545057e13285810c56103c0ac844102be178c32c828b0c8618fc125816282bf104426541598b021bf208ac11502be05641b9415f82b2110473e8fa9076204fa0acc26505c2098c3be413f8046348a08ac6e507d9044e00a826e81f7010424d40e58bc60dea03dc29f030e0a7c20980e5027e044c07d807b1bc605846f440e581ca0bcc035807b01f6044c0c38003000e00b410c40e5827e044c07d815f00f605640058379022a11140ce831715aa03942bf8fd0833b160c1cd853914ba1c8c55782f510d104fe035800b02b2033c7af807b02be03ec089813f082615e418c413f86f2081c18b40fb853e104c0ac858b00d6002c08980fb1ebe067403d806b1b72058418140fb82260a7c05381590b1601ec035800707ce04fc2348da5088a26441b880fb01490a7e0af807b005e0c7421c415f80f6044c0ac815f0b1636bc2bc831a82bf056400587dd02bd05861958445058d057e089815f053e01ec2228db702c236ca14fc13f02be187c03d806b0666365a0b0c41107da05843b9415f80f60564035800b1ebe36e209fc02d022700bc6d6807b805601ea07dc58b09e903162c582e680f701ec062802f030e09a203dc02f00f6139a062c159005e031408980fb00d6002c067857b1d45044e062807b005e0e440ac858b05c503ee017807b072205642c580071c3204fc75240c582b2162c017800707ce) (ReplayFast.packedGroup 6 0x14208ac3af156101360358003000e011c0268114868306d40db804685c706d40db854d022a0ad6110804684a70d045b9898883a717943518614815b074c1928fa909ee0bb42a685e30e0e02b42df84010c7e088432d82e304d61a94219861a82ff05fc23f805082d301ac22c8168827f094c15a41398a9a3f1a071c2ef1eed02b609c81aa81270c8c1a2832480ab01ac001800707123c9c09f80ad00aa0b6c19b83b1075a024c02840ad80d6038c1b280ac876b01ac0038f27027e17e40bf847f076a014216bc25900d6000c003832305ae037c028890906d1060619c818080d7153c03540f1835206ac0d681cd01e1026e2978db08123024404d8cf1003e312a04dc0250135096619c83f6849f096412740f181e2267c07543e987d23bcc3ca8227035606a40e681ad0a5603c2239cc5b03fd11c61c6830e88db132c6d144699b26028c6f84463855234540118dac83ff145c6cb40bf86463ea423c80bf036603240ff445f9baa0074660406b88be01ac6d5445f80d6114e00e8ca0889715fc5d544478046349a105c0071f52082c0a5444581b2035c04f877a87bf15d41ef856e8873111c2b74417894601420b8c2b702e1014e2a7805285a30b4420b412581460492019c585006509de28f827686630bbc19843338a920cca0aec5e302b90c5e214831685c317b417042e789ae0b9a09fc013027d06ee27e81ba86e717ac1b9434b89ae0d2a08bc0a3022d0bce23f82f282cf15240b3443185d63c7a217c00304950c460018007010e02041cf831103f10e7e003839f1e890e3e00381d9010d0d6626b84fd06b212ec05181ba80af0f841c9838f00ae3e3a212c0c903650f9623c83e500a110662298050835f104c0d7431187c20c42115cdc7045637ea20bcd8104563652208c0af15b10ace28282b2881b0fb4201c4af00a1100611a8233008d0f261e48f0287fb162c259836682b3000c0ac832486db000c003836d0a760c5215dc041025109fe19480ea84771d4c78b827e8403147c2c482ba801b0bb400641e38476011c1008044824b12d402181e306d215041d683a508161034092847709c201421fdc6a107250cb61d683a5002e095c19683f981be0c52125c33b049509b6194826c829702040a5808287eb001c000829f8a960a7a1d9c36706d6010c25f42bb8766082209bc13705763a3a1f8c01900c50fbe1c1805083230644330841f1f1d0d4e1b3816f1f510a26214819c841f0e9455b41f1851207c410783528217010408543ed881a102c1edc455079f108c02843cd9ffa29821dec027189d054e3498152874f0e1c1c183ad01be0fdc028435386a6011a1d0c53b0a8218621aec0070a7a102422a840b04620d74251833700a10e7e1ec83e501010e6e627802318e90a8e1d3836a8497151c19283230546151c0ac41e9864a092c191407d8a1601f40f442678a9610a42f3830d04ce3e3a1c8c4dd00a107764e483bd03b90dee2bf8ca4806b06a40cc81a7006a065a1bcc4991109054e0a9893886eb344c0118daa815b3ea455b80ac86bb0004187835d06450dce001836188b20d3620684091f52113c27e84d505b60142157cf9915aa177a08ec2af023904ee01e813a83e70a240f9434b89fa0f5c028427b8aea09ec2b841598a06056207fc33b01fd0d16281832c8683192c7c54133802a04ca196c01706223e3c1eb8256863b0c8c19283d701c1014e3bd84e505d63cdc3f8805306390cae27280d4863b0a440a6412d895219fc02883e30b8d0496092812d02550c6e2e583090b8d045e29e84b5022e10320a4c14901a9045e29e853b096a010c08b840a82d314f40b4840c85c312cc20541f59f1207d416581e0845308a41708d34862f152c2f38b3486130af4365430388460c1418185250a360c7c1848b350bd61192184c42306060c1418f85270a4a0c1e2a38348860b0c3c18680030a7a102a181c405080e14f457542fd86ce0da429d800106290bd61d78ab70846107c028845502f5096e2a38f11079a096c53d8aa48013002409442f389ba0f7402842e787ae3e4215ac289055e011a142c2850355081e00c81a7035207ac1038035856a00d2056cf2702de02b2171c48307b20142170c22d1f010b5e22d8fa8845308a41158d48858f11540284137826e399420a8d5c85770c2c735422585ae0b74112415b8142005c215815a85633ea422784fd00a100260048f4e85470f5c1a0831085071024141840c853f179c214815b82b61022064c3d907c60322131c4a900a1056e131815a806b098c01a415984c6056212bc26304ad06561318194822f098c08b416184c605820b7c26302dd07ce13181f2847f098c11f400584c6001208ac2630229018e1318062823f098c08f411984c6046214dc2630a1d04ee131813a8227098c089410b84c6042a09ac2630269019613180648253098c094429384c610ba071c26301c503ce13180f2838f098c0e3414184c60502070c26301c10476131811c81bf098c06f40d184c6034205dc263017502de13180b6815f098c057409984c60262045c26301150186131806080b7098c02d428b84c63eaa028c26300a1011e131804682d3098c7d484fd089e1024118816880bf010402f4277807e05b47a242758a9e18a2138c5ed0809099e001826684df0104138426d86e20222134c5490659099e184840a84c7)) (q (ReplayFast.packedGroup 6 0xcec2c3811b0852107c12d80f70bb62b2c558415988820d320a8c5ed048503160148c74815317b4259858b000e000c03580a906de03141c3840500c23e3a08ac06b02b103162f6838309ba12cc062800702c10316259828902a205dc28283fe804b00b42c58cdb01f6009202ec05d029501ce1c480c50769002617081510bda12cc2c5807308aa0022012c02502c9002608a84df0d1a0024342413d881e04f206cc0d9025909f615c8d828407080c70b403d935e11ec01e89c88487129459c42039c22262470a41bb8bce09f2072c051067a0792057c12d08b217ac0c08325089e3ea410680af04060c0c072400f801e03b209ecee5062900ce0198aa30279036619d85470852036455881bb0619046e08d80b6825b04b414d41e5851e0c92044c31d011107361278f5482bb10040238243035501d60d381a9039a089c03a895f009503360d681a70352073411381e4806300c43498371153217fa045c019086e11144b2407982f601e4066815d09fe022a14dc17b019a06041a58fa8825b116422a84510a9610a4096811b00a10a3e128832282af055c21c428d8d0218fa145c01904950a0e2f5836084fb151406142799b160074646426d894a07ea0b0c5ed072a0e4c214841f0b1605841ff426387ae0e4212ac57d1cf90946228829a84830bcc191423198a2008c63c4225878209b4075420d8c7e094432341258a9610a40668061061903961ec828a817f049400b80e50856028422a830f062a0cdc18f853d07da014426d80be824b005c21580a1062a14f4204409581ca0252021c043096a04941b442098a36147421e414d89460c0c17e40f788460f6c208840d05060c82072c41f06720394118830c812b0824107814d01ee0eb404a420982a614ec2a08aed083e108c1928337078a01420fec325014607f41ee82ff0672100c20342038bd60f5c039840500d60bfc0ac4201815e09c20fec4d709ba101a0fcc20307c21ac20e5c6af07910676112828f039505ee21485e7080905de23b83ce82a7054c22a845101b60e9418f83db01ee0c120a9cab708aa114406d83db01ee0bf20a6c20f01ee0d9a0a0c1fd130104ee02a801301c504d602080f700a20da409a80c701460272092c3b1024904de020814b07ca0c8a096c54b0bce113427184d9062d04a60288129060e004c21184708253108c213411b866e0c341eb8ab6822b0a341598b108223116c20c410f8676151c21c410784ba1a2a082c31502823e3a072c00300d63e3a06cc33b04cd002600480d8813b052c04e81f9059e3b8206dc38707dd036622c82b2818b0104151409586060142042c445033501de227833f0649019615d803787020e8a004c03700120aec13e403d8ad60392004c009075e3ea41918451018a03da004c2bb001216241d7803d06ce0dc4191832905f2008c3a981050a7100f603283af0b12025400480d9029a3ea4191845508a20ca406280f700a20d9c0ce84e506e2360c17c87550e6636a46dd8265041a084406d8db7042634da01bc03d010a019403b83af006e0c8c062c51f00120ebc2c483e30b96171c7d48459061100de06283af0b1202546c380091bae036415d840706ce067422a8451023600dc0648dd300a21a4c27284e31272237c0838a5481ef12ac20b40c5875e12ac251805108a23ea2042c03d1b6101961d78589064605ec22a83f305e60d9a01ec065007a01de17a814d075e0c8c094817b06ba021418a403d80120ebc2c480c506d60d9c01e84ab09460c8c0bd847908b201dc1f1831a818b05ec1d7832308aa114409a82bb0b120ebc04a811b001203641ee814105e60e540ce84e3018a03267378f6b1c1503167378d13006e39ac0a98e0a817f035406280da80cb0ebc15d8065064605ec2238085822a037c282820080cb39941d7858906ce00240bd84fb076613544b2400980120bbc2c485e50a8601941d78ad5017d019603280d9075e0b8408783fc801316241d780d900ca05ec004811506ca0b84191847916b601dc254836709c6146c0bb846080ef01441ca84fb06cd00261d7832302f611e42c4800900ee083c180820906ce1b141314077875e0c8c0bd847901b2021403b82e11eae0ff203bc3af064600241e5817b08820364042858900ee0c8c194811101ee032409b87e51ab903261918329132239ac4c88abb0eea032473341119d2239b417c87511e2626444bc8d7e81ef399417c874d066a3a2c064c7cf0f4a25a203bc3af064605ec23c858906e20d9c25884a901920142004c3af0646162400480f706ce0f7403b82090d8a037a07bc3af064605ec23c8589096204b203bc065075e0c8c1ee839500ee0bbc067817b08f2146c23040d9800e04a2042c3af010a16241918367095212c40bd847900a20ff4064c0c908c102160a680e30109031612a8110810b02141d780c5029a05ec087824106560522042c14d01ee0b5404280d9075e0442042c3af0b12103c7ad813b064605ec1948441021e0ff41a9833705760dd417d87511e260212087c32305fe0d1207bc14d01ee0ebc2c48323021e083c17f8352821f053407b83af1eb604ec0bd83230b120d141fe836706a612c4212408584f20214087434586460f741a24365875e162408a8b5b06a60d1626e8394829b000409440f7875e03142c480d901b603dc09d814d08ce13941b3433f867e) (ReplayFast.packedGroup 6 0x1ec14d405f83b205e402f83b70b12053c090812302e1020e041815e81930aa417b40c78afa3a62041c041076e0764041826e8187088430d4083810607e40d3409d8762010409d809c81773ea413b81b28173104c18940738216162c03980a8816f125409e40af80d6000c09e40a1868619741ef40958a96179c0ad408f814612d41444081802600ec1c682de80db105403640778446035203ac40104bd01b610983cc80d300fc0008fa9010205b40d94049809236ba029c48300a6023c32f8130800300dc000845903da17ac193806905da05a47c140698002116401b850d00ea01dc0ef82830142001c227832702d20dcc1f585eb04020464270826302ce02540cc8069033a065a034c19900d201b404b81c905d209ea04ac325058207042b682370d8618fa03ac03700021164192832707d614342f5807504e6120c029812d04d501d62f582ed02d2150c22c8325015e09ac16d8483051a1012029c20d022e199a025cc97003a3672021c37f02f900be0508430801f03140ff4001818a00046cb80010a2d00260b28d96800300dc0078095030205dc017800101ee0022017c03d006d00060008cb9000236d4000800f025a02547418e971d263a542bf81fd035a081a007c037001e07740008db5000205ca007c001006e03a40078041076203ec0f68043064615e429d85410882115409b84a306d2031c17984e3089a00bc7568dd11d423aa411c8eaa801f000401b80e91d06142473440099562034c029810e8003000401b800f00323bba000c04b001200046dc8dbb037201d2000c04b0012000401b8d831b7236ec6d985811dea01d43cf87d3035a1e940668db7028a09fc0f2404b809613ba029c0a304b600da025c00f008600242d0858d009606ec0ef824d03f60362021c0a3006e03ec2a08042809700dc007803f00121684176858d05721c5c09c81a10af608b477a879f01be1f4c3d280530192012c220841a80a739bc73380cd1cd5003e000827c801300042d080370bda0024029800f0172060405b8177025a0e741218d931b0a363c0778d328173003c2d0800101721684004839d1e9a103c29c87531b5e20746d540b9801209e42848d86801f00042f68037001e06040bb824304f9024e0d6827e80a717b401b81df049a09f401f80a31e1612dc7a680bb01ca07ec27084df0256046c04c853b037a09ea007c5a1001200040078e591c1239541e98f4d081e0552007c1a1001e1684004839c801f08b42d08009000200dc7738ef50a72097439787d30ea60744007854903720ccc0ef827b017607ea007c2ed045a00dc0298385001e0d3a029c5ed05da00dc029803f01463c2c25b8f4d0e2e04ac22881e680a7382c101802f02b1003e05c800f007e028c78584b7057204ac22082990125003e70587d11911000600780530002030c6d78da91b7236ec13286af09321db2029c00f0002168402980f7016e04b41ce8da91b6634dc6db80ef84260fa206cc549037209ea029c00f00020aec6d7400f820600dc1d880fb03da15042288455026e149c09a40018002003c06180531d3e3a1c24c8edd1d9e0dc41cb8fa9156e0a8c4b240538b42040c000800f01a6036406180531cb2398472d8e5f0932192c767895f01dd014e0818001001e03640618053045a2d3477a82650e5e3a745138d6c81a7060406c81fb0a8e0cec0ab400f800213bc07b8207035a06842d0839d045a3bcc1088a1f038a00741128ca880030684000800f01a639641bc8e6081a7030c08980d281933a241638ce8818716842c1810c801f040c0648e6f1caa072c7314001800200bc2294001801e114c0d085ed0b420e74081800109de08b4763879d1de61d9476a81090185000601b85ed069a115405d854d04da09440f283e50652052c0008a3d043213bc1168fb9141a3bca049c22d1e06041c317400f8bda040c2d0803701420544007834d04a20794220845108aa039419483e50296000405f8149081e10b41ce8fb90126395208bc2cd0d99037e77980c39ac2084c74240b98bda1f741be8133085a02e433e8188812b054c04a83251f520eb406f4043822e010c25a834d0186102c22a835b0481044e1328b4c801312cc2c585ed07ce0bb4061816900d6044c170811b042e002205fc24f1ea502de0c085ed014210ac05f80b6825f05d409782cb047d024e7338e6b047239b2029c0a10126014a0fec22d04a503564fa80c1833208140cd40bf817e091c1a58ab680a700542a7818100a5024e2a7809280a7086c21580bf1ea6014c06a40938302024c00b80bf066e03040fe42c786ee26e20fec2c703f90aee2848daa819b3b1c3c0864b0d5e03bc066844117123b6a15cc01106c500260328008818314940604085802a0212159c06b062107ee0fd866081ef10bc07b408b81160df2151c41f07b505361c3814c82730bc409c406f8b0a01ba0fbc549078d04fe0fb813e8487028c121425b8bce05141a680e588a20392087c25b021e2b2c16e86628397161424c81ca8537114c6d5428f9a36008c6d94243881a129c1f641fb8cc62d7c7b74145814607ea060c0a3028a03020fdc4a703f504f62bf813c82ef0eac55b413d827a3c520b2c01f18e905860178daa81cb115407240c5803e031205dc26d0176079208dc68505661a32016c02d1dad03fe00f8cb481ef17b453c854701fe))) (q (q (ReplayFast.packedGroup 6 0xce04581cd019500c6035800300660b62017c06b0006021418a40178a16042a009c089066e0ce4035800312120412006cdaf0013017c0048001002e003421d8dbc801b018402d800d0012001c017801302461ccc00b80a300d200c40628da680d334cc1688a268063099442581350451004e00b800d00c200241f3801300b611b46e38dfd013a212c2344017801a00240098db700c200241f380171b8a37e428982490165005e02d800900c20034009800300c604dc3d5806b032203dc35380171b9637246e180310d26192c2e98ba715a5005e02d800900020184006800300c6043c3ca81370f56001c01780171bfe37d46ef8d4b0c96174c109855b0bf60cbc08b401780b6002400681370fd6048c3998007005e028c3498d8304ca0d1c0b186af1a91002600482a7002e01c46da40178006018c02d800d1bb6083c02a82070316320400d8cfb002e0ec403480a480e300346d6806f8112024c1034061801a03940c9405b80d6002c02d858b1ebd016e02f800d0326014e0358003000e083c0448115020e016c19683a701c20eb41b680d10526150402980e680bf03146cb805f0745009e0008192801b36ac006807b01f10036004806100e2000c003801b0462003401340618552040c001805d19ea37341d88fa90646082c23c806307a90176154846a80af1254057402780e2009c0d880b0809f000405d404b8542117c04b806d027a34ea01cc2cb056e08fa01bc03f03aa0402016c0010191004e00983f50a9610a407b808f005a0c5c186812509f60f940a58036805b03bc07480130bce10a4000835f06b6102c133847901b6141c01c839f0121004e2f3854b085205ec57681530852152c2f38aed02f6135c0098669030a0d6405184c10a02013c016805d00ae012a02ec2790cd203fc06381491b5d00b60c280a3002610a42a585e715da05ec1b88487005a09f403781450ecd00b60098185014610a42a585e715da00b4027817b0cd2135c260850106b200044b98057871e00da027c0130cd20352009c01305b2000414e403987ba0fc41a44013818a00dc039805700262cdc1b884290a963e3c194806100ba262c0318001012a179c7a683dd00720d2423c8271090e061c1fa81d50a3a0efc0438171034a06b40278691005636cc6da8ac10ba61eb43d4812c809f10a42a58001055604cc3b48e75009e39da02ec05705d610a42a580131f1e2cdc1ee80730002012c02e8ad50686080422080f517290176039804b05d610a42a5805700263e3c59b83dd000202542f38f4d00c200e416782af059a0dc41fa8349030e01740e184790d22076c363827504e217340e28487072e04c43b087b1025500e62a580131f1e04641a48039030d0186214854b00263e3c59b83dd00e63d341fa85e7012a000417580cf00c201e41a4805d010600e604686a30c32087401c40798852152c0098f8f166e0f74050807880bb0b3c16683dd0692070c28e8275077e0172030c45d0225015e2148f4d07ea179c2a580010152000c144840904da12b402b806107ca052a02bc54b000202a40018289095a01cc2148f4d04da0fd4186805705ce052a0a9c35f01dd0516132814481eb03d46cd4151888204e200fc01f035d01b600f806c829f007c10a414d803e0b1a0a4c01f0c55051600f819e8283007c18c413d803e12f209dc01f1de504e600f8a5c826f007c77a4135803e3baa099c01f06a904c600f8350825b007c2cc412b803e167a094c01f0715048e00f85b080ef005403b40b9803e02e2027c7b50f5e00644b28ffb06e2013a05fc24f017e3d541fb410984d629d408440fd81fa253419240318a9e00c2082c2b102de0412090c01f1f75043e00f879c81f70a04069c01f0a7100c600c8030807700ec1e840c784ca3a22012c1f303e1007e00f80d30af20484012828701f6006c0c14025803e0484063802501a60194717805f00363452063c01f018e019412a401f81a60e7400f8123048a00f4010810e803f15fc00f8e30822700442a68a3d05c6044a091c01b01a5007e00f80d282430084069c0c506f6034c0908065077a328a090c22f01a70dec090805f01a50486090812300ca07ba091c57f1c6104862bd8e34823f252413a813f143d046e00080ed010e05ac05240838bc6196c210861280f301e422b8082823300445d0854d038e044c0cd81bf0569044e0088112820305ac03f40dd943e05040f540c18032153c0608291008d019e10481010629011e0c780dd062900e601c8011038e019c02341178d26321a027c329009d04561d8810702bd02a62f28429053e2cdc7c780a902020f74221839307f605ec292861308ca19641a4402d800200b2089c1c7032d043e2bf8e7080a3096427b83a900a10436286825902ee0142085c5071f510276014822a802f005c1d8815f02760274159850703d90276175801715160272018c199032e08440e280308107004c041409d841e0272050c5470141042600081e88187153406140818a4e0202083c20f05ad022e111808a81ef108c0a640ef85e2179c26840e98a9610a479340e580d6000c003858b041e047c1d6811502fe0fe206fcceb0036319a06cc01b073502f600d8c888083010472c4083800202f4094405f80be020a063c57b018d03562f382f10a963e0a04bccbf003a374a033c09700cd034e2bd8caa819b) (ReplayFast.packedGroup 5 0x2940938047028e001c079811a802f014c0148001004a014400681ab044e002c1f38035036e03f411e82cb0212149416d8017006e006e1d086170fba1aa200bc051004a003411e81ab00020f9c0358029021214b401a82b7000e006c03f818b036e013c16d80030072066c02c80d7002d00e600680318356089c01c401b8002002403d80231a25005e012800107ce015c029807b0095003600d8051001a00f402d400d80a200041f38017014a004c01a800d027e06d40db803100ca075c1a08221009900e6108813b00a500c600680090422014c0a78051004a015c004806f05a500be01c8052802f00341088035004a014c0048223043e0d040ea8017027608b4690401b8012000403d8452802f006c012800100ae014c0048caf027a32b2006c035001a0d040eb81a3002e015c028800100f603c47344017806a00341a081d700b5003600083e700a200d40db806b0006066c08e82cb03920a540178089066e3d5401880a501ae103c12b8017001a01441dd839e801b0144000800d02a20ee2018c051002600940188127002e05d2017c06b00020f9c001819b052a0a5c0288035036e00a401280fd00ae014c03d810905b6013c30b80d70095009600080cd005e0144012805b8056014402b806f195500be02880e5005d015e004834f005300a4004802700ae000c02d824b0169016e013800100f6015c594800880af000c03140538056327a012c00107ce009201ac06b000600d201bc2110275000601b800100a30aa428880088073053c004402f80ca014a012c057040e06d405f8051007a009421a802f043e01d41a04025840e06d40db8013014a02040608025024e00e40264025840e06d401280dc80af081c0da81b701120cdc009800300c6002c13080331f32029402d80570b1a014427b803d015a0204070812f01820a1408f812680af01ac1988052809f3d5423e8324806f329c015c01d001100a60158008804f00a4004400d83c207d40da82748013002402e82c91b5a0584004c027018a36c4004800d1b5d00c604483370026081c04f80c10316013c093803700fa08f2006cda9001a00c40018d971b72018c6d98057078601b46db898b1b6a01bc0c9403180be00366cb800d040e06b404483290006018c6d980eb18ea36d401e8398801b00346d680311b61017e6cb819300c2000c031806f1b65013604f806b0006013406080670839016e10381b5036e022419b8013001601ac067803300be016c052809900d2100431a86a30d1101a62f481ab03c20af434486470d420442030c00b00d6033c6da405f840e17a422e810d06821a8421980c280b717a40ae822103a5)) (q (ReplayFast.packedGroup 4 0x1d4c633804319c10066016809a800300b404d829b0a9e00ac000801d08c500060158019003a0bdc00582a500520bac00c8001087e0076062801d1b2e007463a801d0732081c0d68089065200f40758db4803b008c00c802f08960074627800b194900be00c82eb003a313c0008c888027004c00d8d04805700bc733828f00320bac000800b1c223a04172802a805f00bc01880c51c5900c6017828b08e500be1f8829a8057112c17b40278372069c19181cf03ed00160dc8005008a06a41ab86f507c608cc11a80ab0442078c0ca8026802f153400b4029803202da013c18d04d100961bf8120800300047d6401b800200ea00bc00100ed004e0008b84801b0004076400b8002057a004c00101c5001e0008f868007000401f8f8680030004013851700110006035800300a200d4012800d047a0b2c000801700aa3c14018819a8003002400b8001000e00cc02b8053001604f4742800b000e015c0298001001204f400b80510066029c2258490801700940158cae800f00240118007004a0024162801700020f9c0048051004a003411e82cb00d6000c0d582ad056e004c0528127008e001c0a38035036e00a407e805700a6002c224813d005e050c108801b081e04e2003c01700a20094006823d059601ac00181ab055a0adc009800107ce) (ReplayFast.packedGroup 3 0x192001400180190002001c06980fb0476103c06c80170285001e0018019000203ec20980de800b001400482ed0036000c00c82bf089602f40094003801a0014003800300160064000827900920102006c019000a0034001800f0896338a007c14d000100160078011002a00740008023000a00a400f82f7004e0ca4010802519c1008600e80150022008c0028029003e0bdc0138329003204a4000401f80320004010801f18cd00a600c80011ad602e467340238002005400c830b01f6050417b401d802a00640008011003a359405c8ce4803b0044000801901a6007409482c308de0bda00ec00101a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28461 : (runProg 6 (evenMask 217) (s28461,get4 s28461 0) p28461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s28461 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1242 96),Z5621,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2125,Z6564,Z2125,Z2125⟩,⟨Z2978,(R (R Z7411 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨(R Z348 u67 67),Z5054,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1532 32),Z5794,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),(R (R Z6773 u68 68) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,(R (R Z7661 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨(R Z617 u68 68),Z5184,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1750,(R Z6016 u68 68),Z1750,Z1750⟩,⟨(R u112 Z2431 112),(R Z7066 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3412⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5389,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1946,(R Z6260 u75 75),Z1946,Z1946⟩,⟨(R u49 Z2692 49),(R Z7294 u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4750,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u82 Z1351 82),Z5695,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2165,Z6624,Z2165,Z2165⟩,⟨Z3005,Z7459,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z441 65),Z5070,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1576 32),Z5814,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2320,(R (R (R Z6819 u21 21) u68 68) u85 85),Z2320,Z2320⟩,⟨Z3190,(R Z7693 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z657,Z5242,Z657,Z657⟩,⟨(R Z1812 u115 115),Z6076,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z7116 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3465⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5455,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1996,Z6312,Z1996,Z1996⟩,⟨Z2787,(R Z7328 u75 75),Z2787,Z2787⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4893,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1425 32),Z5727,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z6704,Z2189,Z2189⟩,⟨(R Z3047 u115 115),Z7597,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z496,Z5122,Z496,Z496⟩,⟨(R u32 Z1628 32),Z5859,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2345,(R Z6846 u68 68),Z2345,Z2345⟩,Z3248⟩,⟨⟨Z697,Z5280,Z697,Z697⟩,⟨Z1856,Z6158,Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R Z7181 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩,⟨⟨(R u82 Z1030 82),Z5493,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2025,Z6448,Z2025,Z2025⟩,⟨Z2828,(R (R Z7346 u75 75) u89 89),Z2828,Z2828⟩,Z3829⟩⟩,⟨⟨⟨Z291,Z4965,Z291,Z291⟩,⟨Z1479,Z5752,Z1479,Z1479⟩,⟨(R Z2238 u75 75),(R Z6747 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3099,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z518,Z5147,Z518,Z518⟩,⟨(R u96 Z1654 96),Z5922,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R (R Z6905 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z742,Z5307,Z742,Z742⟩,⟨Z1906,Z6208,Z1906,Z1906⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7230 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3661⟩,⟨⟨(R Z1198 u85 85),Z5563,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2071 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2892 u118 118),(R Z7370 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5634,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2133,Z6580,Z2133,Z2133⟩,⟨Z2985,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z353,Z5058,Z353,Z353⟩,⟨(R u96 Z1546 96),Z5800,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R (R (R Z6781 u21 21) u68 68) u85 85),Z2305,Z2305⟩,⟨Z3154,(R (R Z7666 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z628,Z5189,Z628,Z628⟩,⟨Z1756,(R Z6028 u68 68),Z1756,Z1756⟩,⟨(R u112 Z2435 112),Z7099,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨(R u82 Z920 82),Z5413,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1957,(R Z6272 u75 75),Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z7298 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4767,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1374,Z5705,Z1374,Z1374⟩,⟨Z2170,Z6640,Z2170,Z2170⟩,⟨(R (R Z3020 u51 51) u57 57),Z7485,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z5083,Z471,Z471⟩,⟨(R u32 Z1581 32),Z5832,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,(R (R (R Z6823 u21 21) u68 68) u85 85),Z2329,Z2329⟩,⟨(R Z3208 u118 118),Z7755,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z668,Z5258,Z668,Z668⟩,⟨Z1818,Z6104,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z7137,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3514⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5463,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2009,Z6336,Z2009,Z2009⟩,⟨Z2797,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z2797,Z2797⟩,Z3793⟩⟩,⟨⟨⟨Z262,Z4901,Z262,Z262⟩,⟨(R u32 Z1432 32),Z5738,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z6712,Z2205,Z2205⟩,⟨Z3052,Z7609,Z3052,Z3052⟩⟩,⟨⟨Z501,Z5132,Z501,Z501⟩,⟨(R u32 Z1642 32),Z5864,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6853 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3255⟩,⟨⟨Z719,Z5284,Z719,Z719⟩,⟨(R Z1869 u68 68),Z6166,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7186 u75 75),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3620⟩,⟨⟨(R u82 Z1138 82),Z5502,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2038 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u115 115),(R (R Z7351 u75 75) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3842⟩⟩,⟨⟨⟨Z295,Z5001,Z295,Z295⟩,⟨Z1508,Z5770,Z1508,Z1508⟩,⟨(R u48 Z2243 48),(R Z6756 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,(R (R Z7648 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u3 Z529 3),Z5158,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1658 96),Z5951,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3331⟩,⟨⟨Z749,Z5312,Z749,Z749⟩,⟨Z1919,Z6224,Z1919,Z1919⟩,⟨Z2672,(R (R Z7235 u21 21) u85 85),Z2672,Z2672⟩,Z3668⟩,⟨⟨(R u32 Z1212 32),Z5583,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,(R Z6508 u89 89),Z2084,Z2084⟩,⟨(R u113 Z2930 113),(R Z7375 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4212,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨Z2144,Z6598,Z2144,Z2144⟩,⟨Z2991,(R (R Z7428 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z377,Z5062,Z377,Z377⟩,⟨(R u96 Z1557 96),Z5805,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,(R (R (R Z6806 u21 21) u68 68) u85 85),Z2311,Z2311⟩,⟨Z3158,(R (R Z7671 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z647,Z5211,Z647,Z647⟩,⟨Z1761,Z6044,Z1761,Z1761⟩,⟨(R u48 Z2458 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3445⟩,⟨⟨(R u82 Z926 82),Z5423,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1972,(R Z6284 u75 75),Z1972,Z1972⟩,⟨(R u54 Z2748 54),(R Z7303 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3759⟩⟩,⟨⟨⟨Z158,Z4812,Z158,Z158⟩,⟨Z1383,Z5712,Z1383,Z1383⟩,⟨Z2177,Z6660,Z2177,Z2177⟩,⟨Z3028,(R (R Z7570 u21 21) u85 85),Z3028,Z3028⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5100,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),Z5837,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,(R (R (R Z6828 u21 21) u68 68) u85 85),Z2335,Z2335⟩,⟨Z3223,Z7773,Z3223,Z3223⟩⟩,⟨⟨Z676,Z5262,Z676,Z676⟩,⟨Z1832,Z6120,Z1832,Z1832⟩,⟨(R u112 Z2483 112),Z7171,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3560⟩,⟨⟨Z1014,Z5475,Z1014,Z1014⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨(R Z2810 u51 51),(R (R (R Z7336 u21 21) u75 75) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3810⟩⟩,⟨⟨⟨Z281,Z4916,Z281,Z281⟩,⟨(R u96 Z1446 96),Z5743,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R Z6738 u68 68),Z2217,Z2217⟩,⟨Z3068,Z7627,Z3068,Z3068⟩⟩,⟨⟨Z505,Z5139,Z505,Z505⟩,⟨(R u96 Z1646 96),Z5868,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),(R Z6859 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3264⟩,⟨⟨Z724,Z5291,Z724,Z724⟩,⟨(R Z1892 u33 33),Z6184,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2628,Z7218,Z2628,Z2628⟩,Z3637⟩,⟨⟨Z1180,Z5507,Z1180,Z1180⟩,⟨(R u48 Z2047 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,(R Z7358 u75 75),Z2840,Z2840⟩,Z3854⟩⟩,⟨⟨⟨Z300,Z5025,Z300,Z300⟩,⟨(R Z1516 u85 85),Z5782,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2259 48),(R Z6763 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,(R (R Z7652 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z567,Z5163,Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5984 u21 21) u68 68) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7055 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3339⟩,⟨⟨(R Z773 u75 75),Z5368,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1924,(R Z6234 u75 75),Z1924,Z1924⟩,⟨(R Z2676 u115 115),Z7257,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3688⟩,⟨⟨(R u32 Z1219 32),Z5589,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6528 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R Z7380 u75 75),Z2958,Z2958⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4620,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1333 u18 18),Z5676,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2156,Z6606,Z2156,Z2156⟩,⟨Z2996,(R Z7435 u89 89),Z2996,Z2996⟩⟩,⟨⟨Z403,Z5066,Z403,Z403⟩,⟨(R u96 Z1561 96),Z5810,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,(R Z6811 u68 68),Z2315,Z2315⟩,⟨(R u54 Z3167 54),(R (R Z7684 u21 21) u85 85),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z652,Z5224,Z652,Z652⟩,⟨(R u3 Z1774 3),Z6062,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2471 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3454⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5436,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1980,(R Z6292 u75 75),Z1980,Z1980⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7321 u75 75) u89 89),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1408 u89 89),Z5721,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2183,Z6672,Z2183,Z2183⟩,⟨Z3037,(R (R Z7576 u21 21) u85 85),Z3037,Z3037⟩⟩,⟨⟨Z489,Z5110,Z489,Z489⟩,⟨(R u96 Z1605 96),Z5850,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2341,(R (R Z6835 u68 68) u89 89),Z2341,Z2341⟩,⟨Z3233,Z7815,Z3233,Z3233⟩⟩,⟨⟨Z680,Z5266,Z680,Z680⟩,⟨Z1846,Z6140,Z1846,Z1846⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7177 u75 75) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3572⟩,⟨⟨(R u82 Z1019 82),Z5480,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2020,Z6422,Z2020,Z2020⟩,⟨Z2821,(R (R (R Z7341 u21 21) u75 75) u85 85),Z2821,Z2821⟩,Z3821⟩⟩,⟨⟨⟨Z287,Z4932,Z287,Z287⟩,⟨(R u96 Z1456 96),Z5747,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,(R Z6742 u68 68),Z2229,Z2229⟩,⟨Z3080,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z509,Z5143,Z509,Z509⟩,⟨(R u96 Z1650 96),Z5872,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z6865 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z738,Z5303,Z738,Z738⟩,⟨Z1899,Z6196,Z1899,Z1899⟩,⟨Z2648,Z7225,Z2648,Z2648⟩,Z3649⟩,⟨⟨Z1193,Z5541,Z1193,Z1193⟩,⟨(R u112 Z2061 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2876,(R Z7362 u75 75),Z2876,Z2876⟩,Z3859⟩⟩,⟨⟨⟨Z335,Z5044,Z335,Z335⟩,⟨(R u32 Z1521 32),Z5787,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R (R Z6769 u68 68) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3131 u57 57),(R (R Z7657 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z590,Z5177,Z590,Z590⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6000 u68 68),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z7061 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5377,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u54 Z1932 54),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2681,Z7263,Z2681,Z2681⟩,Z3703⟩,⟨⟨(R u96 Z1235 96),Z5597,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2116,Z6544,Z2116,Z2116⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7394 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1244 96),Z5623,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2128,Z6568,Z2128,Z2128⟩,⟨Z2979,Z7414,Z2979,Z2979⟩⟩,⟨⟨(R Z349 u67 67),Z5055,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1533 32),Z5796,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R (R Z6775 u68 68) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,(R (R Z7663 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z618,Z5185,Z618,Z618⟩,⟨Z1751,(R Z6020 u68 68),Z1751,Z1751⟩,⟨(R u112 Z2432 112),(R Z7067 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3420⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5393,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1951,(R Z6264 u75 75),Z1951,Z1951⟩,⟨(R u49 Z2693 49),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4751,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u82 Z1353 82),Z5698,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2167,Z6626,Z2167,Z2167⟩,⟨Z3006,Z7467,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z450 65),Z5071,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1578 32),Z5815,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,(R (R (R Z6820 u21 21) u68 68) u85 85),Z2326,Z2326⟩,⟨Z3191,(R Z7701 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z665,Z5247,Z665,Z665⟩,⟨(R (R Z1814 u67 67) u115 115),Z6080,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3506⟩,⟨⟨Z967,Z5459,Z967,Z967⟩,⟨Z2002,Z6320,Z2002,Z2002⟩,⟨Z2789,(R Z7329 u75 75),Z2789,Z2789⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4898,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1426 32),Z5730,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,Z6706,Z2193,Z2193⟩,⟨(R Z3049 u115 115),Z7602,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z497,Z5125,Z497,Z497⟩,⟨(R u32 Z1629 32),Z5860,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2346,(R Z6848 u68 68),Z2346,Z2346⟩,Z3250⟩,⟨⟨Z702,Z5281,Z702,Z702⟩,⟨Z1858,Z6160,Z1858,Z1858⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7182 u75 75),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3617⟩,⟨⟨(R Z1040 u68 68),Z5498,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2027,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2027,Z2027⟩,⟨Z2829,(R (R Z7347 u75 75) u89 89),Z2829,Z2829⟩,Z3830⟩⟩,⟨⟨⟨Z292,Z4982,Z292,Z292⟩,⟨Z1482,Z5757,Z1482,Z1482⟩,⟨(R Z2239 u75 75),(R (R Z6748 u68 68) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3101,(R (R Z7644 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z519,Z5148,Z519,Z519⟩,⟨(R u96 Z1655 96),Z5942,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3322⟩,⟨⟨Z743,Z5308,Z743,Z743⟩,⟨Z1907,Z6212,Z1907,Z1907⟩,⟨Z2668,(R (R Z7231 u21 21) u85 85),Z2668,Z2668⟩,Z3663⟩,⟨⟨Z1199,Z5564,Z1199,Z1199⟩,⟨(R u112 Z2073 112),(R Z6496 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2921 113),(R Z7371 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5643,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2134,Z6588,Z2134,Z2134⟩,⟨Z2988,(R (R Z7424 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z354,Z5059,Z354,Z354⟩,⟨(R u96 Z1547 96),Z5801,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,(R (R Z6782 u68 68) u89 89),Z2306,Z2306⟩,⟨Z3155,(R (R Z7667 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z634,Z5192,Z634,Z634⟩,⟨Z1757,Z6032,Z1757,Z1757⟩,⟨(R u112 Z2436 112),Z7100,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨(R u82 Z922 82),Z5414,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1959,(R Z6278 u75 75),Z1959,Z1959⟩,⟨(R u113 Z2724 113),(R Z7299 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4773,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1375,Z5706,Z1375,Z1375⟩,⟨Z2171,Z6644,Z2171,Z2171⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7567 u21 21) u85 85) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z5091,Z472,Z472⟩,⟨(R u32 Z1582 32),Z5833,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,(R (R (R Z6825 u21 21) u68 68) u85 85),Z2332,Z2332⟩,⟨(R Z3210 u118 118),Z7763,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z669,Z5259,Z669,Z669⟩,⟨Z1821,(R Z6106 u75 75),Z1821,Z1821⟩,⟨(R u112 Z2480 112),Z7142,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3515⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5464,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2010,Z6340,Z2010,Z2010⟩,⟨Z2807,(R (R (R Z7333 u21 21) u75 75) u85 85),Z2807,Z2807⟩,Z3794⟩⟩,⟨⟨⟨Z263,Z4903,Z263,Z263⟩,⟨(R u96 Z1440 96),Z5739,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R (R Z6732 u68 68) u75 75),Z2209,Z2209⟩,⟨Z3054,Z7611,Z3054,Z3054⟩⟩,⟨⟨Z502,Z5133,Z502,Z502⟩,⟨(R u96 Z1643 96),Z5865,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6854 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3260⟩,⟨⟨Z720,Z5287,Z720,Z720⟩,⟨(R Z1870 u68 68),Z6168,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2556 113),(R Z7187 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5503,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2039 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u115 115),(R (R Z7352 u75 75) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3847⟩⟩,⟨⟨⟨Z296,Z5007,Z296,Z296⟩,⟨(R (R Z1513 u85 85) u89 89),Z5771,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6758 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,(R (R Z7649 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z531,Z5159,Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5956 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z7041 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3333⟩,⟨⟨Z764,Z5359,Z764,Z764⟩,⟨Z1920,Z6228,Z1920,Z1920⟩,⟨Z2673,(R (R Z7236 u21 21) u85 85),Z2673,Z2673⟩,Z3670⟩,⟨⟨(R u32 Z1215 32),Z5584,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6512 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2933 113),(R Z7376 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,Z5671,Z1317,Z1317⟩,⟨Z2145,Z6600,Z2145,Z2145⟩,⟨Z2993,(R (R Z7430 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨Z378,Z5063,Z378,Z378⟩,⟨(R u96 Z1558 96),Z5807,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,(R Z6808 u68 68),Z2312,Z2312⟩,⟨(R u54 Z3163 54),(R (R Z7674 u21 21) u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z648,Z5213,Z648,Z648⟩,⟨Z1762,Z6052,Z1762,Z1762⟩,⟨(R u48 Z2461 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3449⟩,⟨⟨(R u82 Z927 82),Z5427,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1974 u118 118),(R Z6286 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2749 54),(R Z7304 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3760⟩⟩,⟨⟨⟨Z159,Z4848,Z159,Z159⟩,⟨Z1395,Z5713,Z1395,Z1395⟩,⟨Z2179,Z6664,Z2179,Z2179⟩,⟨Z3031,(R (R Z7571 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5101,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1602 96),Z5846,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,(R (R Z6830 u68 68) u89 89),Z2338,Z2338⟩,⟨Z3228,Z7775,Z3228,Z3228⟩⟩,⟨⟨Z677,Z5263,Z677,Z677⟩,⟨Z1834,(R (R Z6124 u21 21) u85 85),Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R Z7173 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3561⟩,⟨⟨(R Z1015 u18 18),Z5476,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2017,(R (R Z6402 u21 21) u85 85),Z2017,Z2017⟩,⟨(R Z2813 u51 51),(R (R (R Z7337 u21 21) u75 75) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3813⟩⟩,⟨⟨⟨Z282,Z4919,Z282,Z282⟩,⟨(R u96 Z1450 96),Z5744,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,(R Z6739 u68 68),Z2223,Z2223⟩,⟨Z3075,Z7631,Z3075,Z3075⟩⟩,⟨⟨Z506,Z5140,Z506,Z506⟩,⟨(R u96 Z1647 96),Z5869,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R Z6860 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z735,Z5293,Z735,Z735⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6188 u21 21) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2645,Z7219,Z2645,Z2645⟩,Z3639⟩,⟨⟨Z1181,Z5508,Z1181,Z1181⟩,⟨(R u48 Z2048 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2841 54),(R Z7359 u75 75),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3855⟩⟩,⟨⟨⟨Z308,Z5026,Z308,Z308⟩,⟨(R (R Z1517 u85 85) u89 89),Z5784,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z6764 u68 68) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3127 u57 57),(R (R Z7653 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z569,Z5164,Z569,Z569⟩,⟨Z1712,(R (R Z5988 u68 68) u89 89),Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3341⟩,⟨⟨Z774,Z5369,Z774,Z774⟩,⟨(R u54 Z1927 54),(R Z6236 u75 75),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2677 u115 115),Z7259,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3697⟩,⟨⟨(R u32 Z1221 32),Z5592,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6532 u89 89),Z2110,Z2110⟩,⟨Z2959,(R Z7384 u75 75),Z2959,Z2959⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4716,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u82 Z1347 82),Z5678,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2159,Z6608,Z2159,Z2159⟩,⟨Z2997,Z7455,Z2997,Z2997⟩⟩,⟨⟨(R Z404 u68 68),Z5067,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1573 32),Z5811,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2316,(R Z6814 u68 68),Z2316,Z2316⟩,⟨(R u54 Z3175 54),(R (R Z7685 u21 21) u85 85),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z653,Z5227,Z653,Z653⟩,⟨(R u3 Z1783 3),Z6064,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2472 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3455⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5442,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1989,(R (R Z6302 u21 21) u85 85),Z1989,Z1989⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7323 u75 75),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5722,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2184,Z6692,Z2184,Z2184⟩,⟨Z3041,(R (R Z7577 u21 21) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z491,Z5116,Z491,Z491⟩,⟨(R u96 Z1606 96),Z5852,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,(R (R Z6837 u68 68) u89 89),Z2342,Z2342⟩,⟨Z3234,Z7816,Z3234,Z3234⟩⟩,⟨⟨Z692,Z5267,Z692,Z692⟩,⟨Z1847,Z6142,Z1847,Z1847⟩,⟨(R u113 Z2507 113),(R Z7178 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨Z1022,Z5484,Z1022,Z1022⟩,⟨Z2021,Z6440,Z2021,Z2021⟩,⟨Z2822,(R (R (R Z7342 u21 21) u75 75) u85 85),Z2822,Z2822⟩,Z3823⟩⟩,⟨⟨⟨Z288,Z4936,Z288,Z288⟩,⟨(R u96 Z1457 96),Z5748,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,(R Z6744 u68 68),Z2232,Z2232⟩,⟨Z3081,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z510,Z5144,Z510,Z510⟩,⟨(R u96 Z1651 96),Z5883,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6870 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z739,Z5304,Z739,Z739⟩,⟨Z1900,Z6200,Z1900,Z1900⟩,⟨(R (R Z2649 u50 50) u51 51),Z7226,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3654⟩,⟨⟨Z1194,Z5555,Z1194,Z1194⟩,⟨(R u112 Z2064 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2885,(R Z7364 u75 75),Z2885,Z2885⟩,Z3860⟩⟩,⟨⟨⟨Z336,Z5050,Z336,Z336⟩,⟨(R u32 Z1522 32),Z5788,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),(R (R Z6770 u68 68) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,(R (R Z7658 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z591,Z5178,Z591,Z591⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6002 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7062 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5381,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u54 Z1934 54),(R (R Z6250 u75 75) u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7268,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3704⟩,⟨⟨(R u96 Z1236 96),Z5603,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2119,Z6548,Z2119,Z2119⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7395 u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1245 96),Z5624,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2130,Z6572,Z2130,Z2130⟩,⟨Z2983,Z7416,Z2983,Z2983⟩⟩,⟨⟨(R Z351 u67 67),Z5056,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),Z5797,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R (R Z6777 u68 68) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,(R (R Z7664 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨Z621,Z5186,Z621,Z621⟩,⟨Z1753,(R Z6024 u68 68),Z1753,Z1753⟩,⟨(R u112 Z2433 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5408,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1954,(R Z6268 u75 75),Z1954,Z1954⟩,⟨(R u49 Z2698 49),(R (R Z7296 u75 75) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4757,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1356 u89 89),Z5702,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2168,Z6628,Z2168,Z2168⟩,⟨Z3009,Z7483,Z3009,Z3009⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z5072,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1579 32),Z5816,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2327,(R (R (R Z6821 u21 21) u68 68) u85 85),Z2327,Z2327⟩,⟨Z3203,(R Z7703 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z666,Z5253,Z666,Z666⟩,⟨(R (R Z1815 u67 67) u115 115),Z6092,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R Z7124 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3510⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5460,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2004,Z6324,Z2004,Z2004⟩,⟨Z2795,(R Z7330 u75 75),Z2795,Z2795⟩,Z3773⟩⟩,⟨⟨⟨Z247,Z4899,Z247,Z247⟩,⟨(R u32 Z1430 32),Z5733,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z6708,Z2203,Z2203⟩,⟨(R Z3050 u115 115),Z7604,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z498,Z5127,Z498,Z498⟩,⟨(R u32 Z1631 32),Z5862,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2349 48),(R Z6849 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3251⟩,⟨⟨Z704,Z5282,Z704,Z704⟩,⟨Z1865,Z6162,Z1865,Z1865⟩,⟨(R u113 Z2550 113),(R Z7184 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩,⟨⟨Z1095,Z5499,Z1095,Z1095⟩,⟨Z2028,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2028,Z2028⟩,⟨Z2833,(R (R Z7349 u75 75) u89 89),Z2833,Z2833⟩,Z3831⟩⟩,⟨⟨⟨Z293,Z4984,Z293,Z293⟩,⟨Z1485,Z5758,Z1485,Z1485⟩,⟨(R Z2240 u75 75),(R Z6751 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3103,(R (R Z7645 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨(R u3 Z520 3),Z5152,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1656 96),Z5946,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3324⟩,⟨⟨Z747,Z5309,Z747,Z747⟩,⟨Z1911,Z6218,Z1911,Z1911⟩,⟨Z2670,(R (R Z7232 u21 21) u85 85),Z2670,Z2670⟩,Z3665⟩,⟨⟨(R u32 Z1203 32),Z5581,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),(R Z6504 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2924 113),(R Z7373 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4148,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5649,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2135,Z6592,Z2135,Z2135⟩,⟨Z2989,(R (R Z7425 u21 21) u85 85),Z2989,Z2989⟩⟩,⟨⟨Z372,Z5060,Z372,Z372⟩,⟨(R u96 Z1549 96),Z5803,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2308,(R Z6785 u68 68),Z2308,Z2308⟩,⟨Z3156,(R (R Z7669 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5197,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1759,Z6036,Z1759,Z1759⟩,⟨(R u112 Z2437 112),Z7104,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨(R u82 Z923 82),Z5416,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1968,(R Z6280 u75 75),Z1968,Z1968⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7300 u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4779,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1376,Z5707,Z1376,Z1376⟩,⟨Z2172,Z6648,Z2172,Z2172⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7568 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z5093,Z475,Z475⟩,⟨(R u96 Z1599 96),Z5834,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R (R (R Z6826 u21 21) u68 68) u85 85),Z2333,Z2333⟩,⟨Z3211,Z7764,Z3211,Z3211⟩⟩,⟨⟨Z670,Z5260,Z670,Z670⟩,⟨Z1822,(R Z6108 u75 75),Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z7161,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3536⟩,⟨⟨Z989,Z5472,Z989,Z989⟩,⟨Z2014,Z6342,Z2014,Z2014⟩,⟨(R Z2808 u51 51),(R (R (R Z7334 u21 21) u75 75) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3795⟩⟩,⟨⟨⟨Z276,Z4904,Z276,Z276⟩,⟨(R u96 Z1444 96),Z5741,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,(R Z6735 u68 68),Z2212,Z2212⟩,⟨Z3055,Z7614,Z3055,Z3055⟩⟩,⟨⟨Z503,Z5137,Z503,Z503⟩,⟨(R u96 Z1644 96),Z5866,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),(R Z6855 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3261⟩,⟨⟨Z721,Z5288,Z721,Z721⟩,⟨Z1871,(R Z6172 u75 75),Z1871,Z1871⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7189,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3633⟩,⟨⟨Z1148,Z5505,Z1148,Z1148⟩,⟨(R u48 Z2041 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),(R Z7353 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3848⟩⟩,⟨⟨⟨Z298,Z5011,Z298,Z298⟩,⟨(R (R Z1514 u85 85) u89 89),Z5779,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6760 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,(R (R Z7650 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u3 Z532 3),Z5160,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5964 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),Z7044,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3335⟩,⟨⟨Z765,Z5362,Z765,Z765⟩,⟨Z1922,Z6230,Z1922,Z1922⟩,⟨Z2674,(R (R Z7237 u21 21) u85 85),Z2674,Z2674⟩,Z3672⟩,⟨⟨(R u32 Z1216 32),Z5585,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6524 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R Z7377 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4512,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1329 u18 18),Z5673,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2146,Z6602,Z2146,Z2146⟩,⟨Z2994,(R (R Z7431 u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨Z379,Z5064,Z379,Z379⟩,⟨(R u96 Z1559 96),Z5808,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,(R Z6809 u68 68),Z2313,Z2313⟩,⟨Z3165,(R (R Z7682 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z650,Z5217,Z650,Z650⟩,⟨Z1763,(R (R Z6056 u21 21) u85 85),Z1763,Z1763⟩,⟨(R u48 Z2466 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3451⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5429,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R Z1976 u118 118),(R Z6288 u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2750 54),(R Z7305 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3761⟩⟩,⟨⟨⟨Z160,Z4854,Z160,Z160⟩,⟨Z1404,Z5716,Z1404,Z1404⟩,⟨Z2180,Z6668,Z2180,Z2180⟩,⟨Z3032,(R (R Z7574 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z486,Z5103,Z486,Z486⟩,⟨(R u96 Z1603 96),Z5848,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2339,(R (R Z6831 u68 68) u89 89),Z2339,Z2339⟩,⟨Z3229,Z7807,Z3229,Z3229⟩⟩,⟨⟨Z678,Z5264,Z678,Z678⟩,⟨Z1844,Z6132,Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R Z7175 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3564⟩,⟨⟨(R u82 Z1016 82),Z5478,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2018,(R (R Z6404 u21 21) u85 85),Z2018,Z2018⟩,⟨Z2815,(R (R (R Z7339 u21 21) u75 75) u85 85),Z2815,Z2815⟩,Z3816⟩⟩,⟨⟨⟨Z283,Z4920,Z283,Z283⟩,⟨(R u96 Z1451 96),Z5745,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,(R Z6740 u68 68),Z2226,Z2226⟩,⟨Z3077,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z507,Z5141,Z507,Z507⟩,⟨(R u96 Z1648 96),Z5870,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z6862 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z736,Z5298,Z736,Z736⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6190 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2646,Z7220,Z2646,Z2646⟩,Z3641⟩,⟨⟨Z1191,Z5537,Z1191,Z1191⟩,⟨(R u48 Z2050 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2853 54),(R Z7360 u75 75),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3856⟩⟩,⟨⟨⟨Z309,Z5027,Z309,Z309⟩,⟨(R (R Z1518 u85 85) u89 89),Z5785,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R (R Z6767 u21 21) u68 68) u75 75) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3128 u57 57),(R (R Z7654 u21 21) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z574,Z5167,Z574,Z574⟩,⟨Z1723,(R Z5992 u68 68),Z1723,Z1723⟩,⟨(R u48 Z2409 48),(R Z7058 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3392⟩,⟨⟨(R Z775 u75 75),Z5370,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u54 Z1930 54),(R Z6244 u75 75),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2678 u115 115),Z7261,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3699⟩,⟨⟨(R u96 Z1229 96),Z5594,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2113,Z6536,Z2113,Z2113⟩,⟨Z2962,(R Z7387 u75 75),Z2962,Z2962⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4720,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u82 Z1348 82),Z5679,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2162,Z6616,Z2162,Z2162⟩,⟨Z2998,Z7457,Z2998,Z2998⟩⟩,⟨⟨(R Z405 u68 68),Z5068,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1574 32),Z5812,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,(R Z6815 u68 68),Z2318,Z2318⟩,⟨(R u54 Z3176 54),(R (R Z7686 u21 21) u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z654,Z5230,Z654,Z654⟩,⟨(R (R Z1786 u33 33) u51 51),Z6072,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3456⟩,⟨⟨Z936,Z5445,Z936,Z936⟩,⟨Z1990,(R (R Z6304 u21 21) u85 85),Z1990,Z1990⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7324 u75 75),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1411 u75 75),Z5723,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2185,Z6696,Z2185,Z2185⟩,⟨Z3044,(R Z7579 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z492,Z5118,Z492,Z492⟩,⟨(R u96 Z1607 96),Z5853,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2343,(R Z6841 u68 68),Z2343,Z2343⟩,⟨Z3235,Z7817,Z3235,Z3235⟩⟩,⟨⟨Z694,Z5272,Z694,Z694⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨(R u113 Z2508 113),(R Z7179 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨Z1024,Z5487,Z1024,Z1024⟩,⟨Z2022,Z6444,Z2022,Z2022⟩,⟨Z2823,(R (R Z7344 u75 75) u89 89),Z2823,Z2823⟩,Z3824⟩⟩,⟨⟨⟨Z289,Z4943,Z289,Z289⟩,⟨Z1466,Z5749,Z1466,Z1466⟩,⟨Z2236,(R Z6745 u68 68),Z2236,Z2236⟩,⟨Z3086,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z511,Z5145,Z511,Z511⟩,⟨(R u96 Z1652 96),Z5887,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z6879 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z740,Z5305,Z740,Z740⟩,⟨Z1901,Z6202,Z1901,Z1901⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7228 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3656⟩,⟨⟨(R Z1195 u85 85),Z5557,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2887 u118 118),(R Z7366 u75 75),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3861⟩⟩,⟨⟨⟨Z346,Z5051,Z346,Z346⟩,⟨(R u32 Z1523 32),Z5792,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R (R Z6771 u68 68) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3139,(R (R Z7659 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R Z614 u75 75),Z5179,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6004 u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7064 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5386,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1937,(R (R Z6252 u75 75) u89 89),Z1937,Z1937⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7289,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3706⟩,⟨⟨(R u96 Z1238 96),Z5604,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,Z6556,Z2121,Z2121⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7396 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1255,Z5628,Z1255,Z1255⟩,⟨Z2131,Z6576,Z2131,Z2131⟩,⟨Z2984,Z7421,Z2984,Z2984⟩⟩,⟨⟨(R Z352 u67 67),Z5057,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1535 32),Z5798,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R (R Z6778 u68 68) u75 75),Z2295,Z2295⟩,⟨Z3153,(R (R Z7665 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨Z622,Z5188,Z622,Z622⟩,⟨Z1755,(R Z6026 u68 68),Z1755,Z1755⟩,⟨(R u112 Z2434 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5409,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1955,(R Z6270 u75 75),Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z7297 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4763,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1360,Z5704,Z1360,Z1360⟩,⟨Z2169,Z6632,Z2169,Z2169⟩,⟨Z3018,Z7484,Z3018,Z3018⟩⟩,⟨⟨Z459,Z5077,Z459,Z459⟩,⟨(R u32 Z1580 32),Z5824,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2328,(R (R (R Z6822 u21 21) u68 68) u85 85),Z2328,Z2328⟩,⟨(R Z3205 u118 118),(R Z7711 u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z667,Z5257,Z667,Z667⟩,⟨(R (R Z1817 u67 67) u115 115),Z6100,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z7130,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3512⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5462,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2007,Z6328,Z2007,Z2007⟩,⟨Z2796,(R Z7331 u75 75),Z2796,Z2796⟩,Z3774⟩⟩,⟨⟨⟨Z261,Z4900,Z261,Z261⟩,⟨(R u32 Z1431 32),Z5734,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,Z6710,Z2204,Z2204⟩,⟨(R Z3051 u115 115),Z7608,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z500,Z5129,Z500,Z500⟩,⟨(R u32 Z1636 32),Z5863,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R Z6852 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3252⟩,⟨⟨Z706,Z5283,Z706,Z706⟩,⟨(R Z1866 u68 68),Z6164,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2551 113),(R Z7185 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩,⟨⟨(R u82 Z1133 82),Z5501,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2032 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2834 u115 115),(R (R Z7350 u75 75) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3832⟩⟩,⟨⟨⟨Z294,Z4996,Z294,Z294⟩,⟨Z1502,Z5759,Z1502,Z1502⟩,⟨(R Z2241 u75 75),(R (R (R Z6752 u21 21) u68 68) u85 85),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3104,(R (R Z7646 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z522,Z5156,Z522,Z522⟩,⟨(R u96 Z1657 96),Z5950,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3328⟩,⟨⟨Z748,Z5310,Z748,Z748⟩,⟨Z1918,Z6220,Z1918,Z1918⟩,⟨Z2671,(R (R Z7234 u21 21) u85 85),Z2671,Z2671⟩,Z3666⟩,⟨⟨(R u32 Z1209 32),Z5582,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R Z6506 u89 89),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z7374 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4172,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5652,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6596,Z2136,Z2136⟩,⟨Z2990,(R (R Z7426 u21 21) u85 85),Z2990,Z2990⟩⟩,⟨⟨Z375,Z5061,Z375,Z375⟩,⟨(R u96 Z1556 96),Z5804,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,(R Z6790 u68 68),Z2310,Z2310⟩,⟨Z3157,(R (R Z7670 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z645,Z5203,Z645,Z645⟩,⟨Z1760,(R Z6040 u75 75),Z1760,Z1760⟩,⟨(R u48 Z2457 48),Z7106,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩,⟨⟨(R u82 Z924 82),Z5417,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1971 u118 118),(R Z6282 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2736 54),(R Z7301 u75 75),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3758⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4783,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1380,Z5709,Z1380,Z1380⟩,⟨Z2176,Z6652,Z2176,Z2176⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7569 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z5097,Z478,Z478⟩,⟨(R u96 Z1600 96),Z5836,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,(R (R (R Z6827 u21 21) u68 68) u85 85),Z2334,Z2334⟩,⟨Z3222,Z7772,Z3222,Z3222⟩⟩,⟨⟨Z671,Z5261,Z671,Z671⟩,⟨Z1828,Z6112,Z1828,Z1828⟩,⟨(R u112 Z2482 112),Z7169,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3559⟩,⟨⟨Z999,Z5473,Z999,Z999⟩,⟨Z2015,Z6346,Z2015,Z2015⟩,⟨(R Z2809 u51 51),(R (R (R Z7335 u21 21) u75 75) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3799⟩⟩,⟨⟨⟨Z277,Z4910,Z277,Z277⟩,⟨(R u96 Z1445 96),Z5742,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,(R (R (R Z6736 u21 21) u68 68) u85 85),Z2214,Z2214⟩,⟨Z3056,Z7615,Z3056,Z3056⟩⟩,⟨⟨Z504,Z5138,Z504,Z504⟩,⟨(R u96 Z1645 96),Z5867,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),(R Z6856 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3262⟩,⟨⟨Z723,Z5290,Z723,Z723⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z7216 u89 89),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3635⟩,⟨⟨Z1173,Z5506,Z1173,Z1173⟩,⟨(R u48 Z2044 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u115 115),(R Z7355 u75 75),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3852⟩⟩,⟨⟨⟨Z299,Z5022,Z299,Z299⟩,⟨(R Z1515 u89 89),Z5781,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6761 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R (R Z7651 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z565,Z5161,Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),Z7045,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3337⟩,⟨⟨(R Z772 u75 75),Z5363,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1923,Z6232,Z1923,Z1923⟩,⟨(R Z2675 u115 115),(R Z7239 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3680⟩,⟨⟨(R u32 Z1218 32),Z5586,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6526 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R Z7379 u75 75),Z2946,Z2946⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,Z5674,Z1330,Z1330⟩,⟨Z2151,Z6604,Z2151,Z2151⟩,⟨Z2995,(R (R Z7432 u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨Z382,Z5065,Z382,Z382⟩,⟨(R u96 Z1560 96),Z5809,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,(R Z6810 u68 68),Z2314,Z2314⟩,⟨(R u54 Z3166 54),(R (R Z7683 u21 21) u85 85),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z651,Z5221,Z651,Z651⟩,⟨Z1765,(R Z6060 u89 89),Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3452⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5430,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1977,(R Z6290 u75 75),Z1977,Z1977⟩,⟨(R u54 Z2754 54),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3762⟩⟩,⟨⟨⟨Z161,Z4858,Z161,Z161⟩,⟨(R (R Z1407 u75 75) u89 89),Z5720,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2182,Z6670,Z2182,Z2182⟩,⟨Z3035,(R (R Z7575 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z488,Z5104,Z488,Z488⟩,⟨(R u96 Z1604 96),Z5849,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,(R (R Z6833 u68 68) u89 89),Z2340,Z2340⟩,⟨Z3232,Z7812,Z3232,Z3232⟩⟩,⟨⟨Z679,Z5265,Z679,Z679⟩,⟨Z1845,Z6136,Z1845,Z1845⟩,⟨(R u112 Z2487 112),(R (R (R Z7176 u21 21) u75 75) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3566⟩,⟨⟨(R u82 Z1017 82),Z5479,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2019,(R Z6408 u89 89),Z2019,Z2019⟩,⟨Z2817,(R (R (R Z7340 u21 21) u75 75) u85 85),Z2817,Z2817⟩,Z3820⟩⟩,⟨⟨⟨Z286,Z4926,Z286,Z286⟩,⟨(R u96 Z1452 96),Z5746,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,(R Z6741 u68 68),Z2227,Z2227⟩,⟨Z3078,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z508,Z5142,Z508,Z508⟩,⟨(R u96 Z1649 96),Z5871,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6863 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z737,Z5300,Z737,Z737⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6192 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2647,Z7223,Z2647,Z2647⟩,Z3644⟩,⟨⟨Z1192,Z5540,Z1192,Z1192⟩,⟨(R u112 Z2058 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2865,(R Z7361 u75 75),Z2865,Z2865⟩,Z3858⟩⟩,⟨⟨⟨Z310,Z5028,Z310,Z310⟩,⟨(R u32 Z1520 32),Z5786,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6768 u68 68) u75 75) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3130 u57 57),(R (R Z7656 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z588,Z5173,Z588,Z588⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5996 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z7060 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3393⟩,⟨⟨Z777,Z5375,Z777,Z777⟩,⟨Z1931,(R (R (R Z6246 u21 21) u75 75) u85 85),Z1931,Z1931⟩,⟨(R Z2679 u115 115),Z7262,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3701⟩,⟨⟨(R u96 Z1232 96),Z5596,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2115,Z6540,Z2115,Z2115⟩,⟨Z2965,(R Z7392 u75 75),Z2965,Z2965⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4732,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u82 Z1350 82),Z5692,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2164,Z6620,Z2164,Z2164⟩,⟨Z2999,Z7458,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z437 65),Z5069,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1575 32),Z5813,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z2319,Z2319⟩,⟨Z3181,(R (R Z7687 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z656,Z5236,Z656,Z656⟩,⟨Z1796,Z6074,Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3460⟩,⟨⟨Z941,Z5453,Z941,Z941⟩,⟨Z1993,(R Z6308 u89 89),Z1993,Z1993⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7325 u75 75),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4888,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1419 32),Z5724,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2188,Z6698,Z2188,Z2188⟩,⟨(R Z3046 u115 115),(R Z7586 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z495,Z5120,Z495,Z495⟩,⟨(R u32 Z1627 32),Z5857,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2344,(R Z6845 u68 68),Z2344,Z2344⟩,Z3236⟩,⟨⟨Z695,Z5278,Z695,Z695⟩,⟨Z1852,Z6156,Z1852,Z1852⟩,⟨(R u113 Z2509 113),(R Z7180 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨(R u82 Z1028 82),Z5490,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2024,Z6446,Z2024,Z2024⟩,⟨Z2827,(R (R Z7345 u75 75) u89 89),Z2827,Z2827⟩,Z3828⟩⟩,⟨⟨⟨Z290,Z4957,Z290,Z290⟩,⟨Z1476,Z5751,Z1476,Z1476⟩,⟨(R Z2237 u75 75),(R Z6746 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3087,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u3 Z517 3),Z5146,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1653 96),Z5914,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z6880 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z741,Z5306,Z741,Z741⟩,⟨Z1905,Z6204,Z1905,Z1905⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7229 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3660⟩,⟨⟨(R Z1196 u85 85),Z5562,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2070 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u118 118),(R Z7369 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3862⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5053,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1531 32),Z5793,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),(R (R Z6772 u68 68) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3143,(R (R Z7660 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5183,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1749,(R Z6008 u68 68),Z1749,Z1749⟩,⟨(R u112 Z2430 112),(R Z7065 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5388,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u54 Z1943 54),(R Z6256 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7290,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3708⟩,⟨⟨(R u96 Z1241 96),Z5618,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,Z6560,Z2122,Z2122⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7397 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28461 ok28461)
