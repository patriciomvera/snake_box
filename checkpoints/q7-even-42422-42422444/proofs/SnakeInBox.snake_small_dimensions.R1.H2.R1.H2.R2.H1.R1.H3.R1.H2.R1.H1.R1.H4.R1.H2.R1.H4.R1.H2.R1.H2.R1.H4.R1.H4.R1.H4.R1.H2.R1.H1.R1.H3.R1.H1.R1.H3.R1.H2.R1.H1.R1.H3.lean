import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s12094 : Store4 := (node (node (node (node (node (lf 1122313) (lf 1941733) (lf 8043600158137004769310) (lf 1122313)) (node (lf 270365) (lf 9445854497302006923448) (lf 15839010924) (lf 270365)) (node (lf 4228309023) (lf 3473729) (lf 4228309023) (lf 4228309023)) (node (lf 5436465169) (lf 7527055287578597376016) (lf 5436465169) (lf 5436465169))) (node (node (lf 42333143965709) (lf 68727060930637) (lf 8043744273325080887326) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 14020102025499227422780) (lf 137448349712396) (lf 8560118009301034123400)) (node (lf 178125984563269) (lf 3539287) (lf 178125984563269) (lf 178125984563269)) (node (lf 8120901657) (lf 7526983236581629083676) (lf 8120901657) (lf 8120901657))) (node (node (lf 82209907429036952849072136) (lf 69826572574799) (lf 9150566947541339553850) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 1056893) (lf 409642) (lf 3825655833)) (node (lf 8560262142083443753096) (lf 3375481) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 14832853205) (lf 7600842270470639566876) (lf 14832853205) (lf 14832853205))) (node (node (lf 50031738740763) (lf 9445818464106941382832) (lf 88520215838734) (lf 50031738740763)) (node (lf 12752224443) (lf 3424537) (lf 12752224443) (lf 12752224443)) (node (lf 130305886871693) (lf 3359103) (lf 130305886871693) (lf 130305886871693)) (node (lf 778333) (lf 8043681221830785957916) (lf 778333) (lf 778333)))) (node (node (node (lf 92369178460297) (lf 66528037642281) (lf 7822257243650597011486) (lf 92369178460297)) (node (lf 1319069) (lf 69827377979483) (lf 9127149576) (lf 1319069)) (node (lf 516157) (lf 3178821) (lf 516157) (lf 516157)) (node (lf 14027448525) (lf 5829873772398985314328) (lf 14027448525) (lf 14027448525))) (node (node (lf 112160656195725) (lf 132507057873069) (lf 9371927861033094037534) (lf 112160656195725)) (node (lf 1062952877965025420) (lf 9445872513899808129212) (lf 137448483930126) (lf 1062952877965025420)) (node (lf 125358554316997) (lf 3440993) (lf 125358554316997) (lf 125358554316997)) (node (lf 67626206978075) (lf 8043492070646436053020) (lf 67626206978075) (lf 67626206978075))) (node (node (lf 46731190542357) (lf 140203907735759) (lf 88520216551438) (lf 46731190542357)) (node (lf 8120639513) (lf 2105597) (lf 13288128554) (lf 8120639513)) (node (lf 128656686547147) (lf 3473785) (lf 128656686547147) (lf 128656686547147)) (node (lf 6376087631) (lf 6863008536317934354460) (lf 6376087631) (lf 6376087631))) (node (node (lf 51129237069845) (lf 1007667) (lf 1318934) (lf 51129237069845)) (node (lf 8389107771) (lf 3391773) (lf 8389107771) (lf 8389107771)) (node (lf 8707854109071898083468) (lf 3539327) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1056857) (lf 8043744272225569259548) (lf 1056857) (lf 1056857)))) (node (node (node (lf 614413) (lf 132506789159081) (lf 9150422816960100646942) (lf 614413)) (node (lf 15369347241) (lf 1144052860663447770) (lf 1044912086343434252) (lf 15369347241)) (node (lf 499761) (lf 3211591) (lf 499761) (lf 499761)) (node (lf 14631485652) (lf 8043492068447412797464) (lf 14631485652) (lf 14631485652))) (node (node (lf 43432789811215) (lf 132507057823917) (lf 8043618181331607306286) (lf 43432789811215)) (node (lf 3288702993) (lf 115457138711704186634747966) (lf 13288128538) (lf 3288702993)) (node (lf 13826064583) (lf 3539297) (lf 13826064583) (lf 13826064583)) (node (lf 6241869909) (lf 6862945485923151052828) (lf 6241869909) (lf 6241869909))) (node (node (lf 84628054252200188107210772) (lf 140203773485231) (lf 1107974028146950152) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 3482023) (lf 15972810794) (lf 16711622837)) (node (lf 59928551661581) (lf 3219847) (lf 59928551661581) (lf 59928551661581)) (node (lf 6376054815) (lf 7600896313666168111132) (lf 6376054815) (lf 6376054815))) (node (node (lf 85837127663781805736230924) (lf 140204444672215) (lf 1318938) (lf 85837127663781805736230924)) (node (lf 8389107757) (lf 3391789) (lf 8389107757) (lf 8389107757)) (node (lf 61029271330831) (lf 7600761199080276983824) (lf 61029271330831) (lf 61029271330831)) (node (lf 1777825) (lf 9371927859933582409756) (lf 1777825) (lf 1777825)))) (node (node (node (lf 614427) (lf 16846282987) (lf 7600977379558972555294) (lf 614427)) (node (lf 100617059377319) (lf 2072701) (lf 9395585036) (lf 100617059377319)) (node (lf 1548449) (lf 3490125) (lf 1548449) (lf 1548449)) (node (lf 16577650887) (lf 6420178592157042720796) (lf 16577650887) (lf 16577650887))) (node (node (lf 927837191354318991) (lf 139104127590605) (lf 8043699252721969889338) (lf 927837191354318991)) (node (lf 16174686383) (lf 9445881521099733975230) (lf 15972810778) (lf 16174686383)) (node (lf 40136939708425) (lf 3457393) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389369941) (lf 9297933718055750565916) (lf 8389369941) (lf 8389369941))) (node (node (lf 50029859676187) (lf 111225898279995991730552880) (lf 88520081621004) (lf 50029859676187)) (node (lf 67624193450011) (lf 3457297) (lf 67624193450011) (lf 67624193450011)) (node (lf 121509793849541) (lf 3441021) (lf 121509793849541) (lf 121509793849541)) (node (lf 14967070935) (lf 8855274910680699322396) (lf 14967070935) (lf 14967070935))) (node (node (lf 34636696870927) (lf 13872528070710259286072) (lf 13154656324) (lf 34636696870927)) (node (lf 4228341815) (lf 3359031) (lf 4228341815) (lf 4228341815)) (node (lf 113813078204559) (lf 7526983229984559317008) (lf 113813078204559) (lf 113813078204559)) (node (lf 1917156) (lf 8043555122140730982430) (lf 1917156) (lf 1917156))))) (node (node (node (node (lf 22541666230281) (lf 1876165) (lf 7379535385880762466334) (lf 22541666230281)) (node (lf 270361) (lf 1153058409375531192) (lf 1126029660020228204) (lf 270361)) (node (lf 4228243487) (lf 3506497) (lf 4228243487) (lf 4228243487)) (node (lf 5436448785) (lf 8043618164838932889616) (lf 5436448785) (lf 5436448785))) (node (node (lf 42334217707533) (lf 68727060930605) (lf 8855419026968287068190) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 114852675792889672121417788) (lf 9529802766) (lf 90673421238059478307651596)) (node (lf 117111747322053) (lf 3318163) (lf 117111747322053) (lf 117111747322053)) (node (lf 14564384981) (lf 7600770212876601507868) (lf 14564384981) (lf 14564384981))) (node (node (lf 82209907429036952849055752) (lf 69826572574767) (lf 9298140900131284402234) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 1056889) (lf 135247849472042) (lf 8120639541)) (node (lf 1663051) (lf 3408249) (lf 1663051) (lf 1663051)) (node (lf 14832853197) (lf 8043564128240474112028) (lf 14832853197) (lf 14832853197))) (node (node (lf 6107389979) (lf 9445818463007429755056) (lf 10805690382) (lf 6107389979)) (node (lf 137451705696443) (lf 3473689) (lf 137451705696443) (lf 137451705696443)) (node (lf 130305886822541) (lf 3383707) (lf 130305886822541) (lf 130305886822541)) (node (lf 778329) (lf 8043699236229295472668) (lf 778329) (lf 778329)))) (node (node (node (lf 900812294652559497) (lf 128108474212521) (lf 7896044219945569435678) (lf 900812294652559497)) (node (lf 1319065) (lf 69827377979451) (lf 76968632729612) (lf 1319065)) (node (lf 516153) (lf 3195205) (lf 516153) (lf 516153)) (node (lf 14027448521) (lf 6862891440528599253016) (lf 14027448521) (lf 14027448521))) (node (node (lf 918828892453732493) (lf 139104127639757) (lf 8043618178033072422952) (lf 918828892453732493)) (node (lf 1071961176731410598) (lf 1153060608667254972) (lf 344090) (lf 1071961176731410598)) (node (lf 1630279) (lf 3473761) (lf 1630279) (lf 1630279)) (node (lf 52232909840411) (lf 8855148809891132719132) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 30238650343447) (lf 140203907735727) (lf 1319041) (lf 30238650343447)) (node (lf 12416639145) (lf 2105593) (lf 13556596778) (lf 12416639145)) (node (lf 128657491853515) (lf 3506553) (lf 128657491853515) (lf 128657491853515)) (node (lf 8523604059) (lf 8043600157037493141532) (lf 8523604059) (lf 8523604059))) (node (node (lf 33537051025421) (lf 2023543) (lf 137449758998550) (lf 33537051025421)) (node (lf 4094074909) (lf 3473693) (lf 4094074909) (lf 4094074909)) (node (lf 1695823) (lf 5829873768000938803216) (lf 1695823) (lf 1695823)) (node (lf 106390194915959185433296928) (lf 8855419025868775440412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)))) (node (node (node (lf 221199) (lf 136904835670185) (lf 9297996769550045495326) (lf 221199)) (node (lf 15302230184) (lf 1144052860663316666) (lf 9395453964) (lf 15302230184)) (node (lf 466993) (lf 3293511) (lf 466993) (lf 466993)) (node (lf 14564368581) (lf 8043618169236979400728) (lf 14564368581) (lf 14564368581))) (node (node (lf 43433863553039) (lf 139104396091597) (lf 8043618184630142189620) (lf 43433863553039)) (node (lf 3288670225) (lf 115457138711704186634616894) (lf 13556596762) (lf 3288670225)) (node (lf 14362935495) (lf 3309933) (lf 14362935495) (lf 14362935495)) (node (lf 6241869901) (lf 8043537106642709839900) (lf 6241869901) (lf 6241869901))) (node (node (lf 84628054252200188107210760) (lf 140203773255855) (lf 1125988426656464904) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 3514795) (lf 16509747242) (lf 16711622825)) (node (lf 100344827939109294114947084) (lf 3375485) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523604047) (lf 7822257242551085383708) (lf 8523604047) (lf 8523604047))) (node (node (lf 17044242358287) (lf 140204444672183) (lf 111061479538730) (lf 17044242358287)) (node (lf 8389107741) (lf 3457325) (lf 8389107741) (lf 8389107741)) (node (lf 100949364644900102929432590) (lf 8043483056850111528976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1712289) (lf 6862945487022662680606) (lf 1712289) (lf 1712289)))) (node (node (node (lf 614443) (lf 16040943819) (lf 8043699237328807100446) (lf 614443)) (node (lf 89464347826477860678582280) (lf 68727732019293) (lf 9395650572) (lf 89464347826477860678582280)) (node (lf 1515681) (lf 3359055) (lf 1515681) (lf 1515681)) (node (lf 5973401625) (lf 6715326497336932417564) (lf 5973401625) (lf 5973401625))) (node (node (lf 44533509398537) (lf 139104127590573) (lf 8043708259921224646714) (lf 44533509398537)) (node (lf 16174686381) (lf 9445881521099197104318) (lf 16509747226) (lf 16174686381)) (node (lf 99135754527527676485861384) (lf 3482023) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6241820701) (lf 6715398554930970476572) (lf 6241820701) (lf 6241820701))) (node (node (lf 50031738724379) (lf 111225898279994892218925104) (lf 10805673996) (lf 50031738724379)) (node (lf 32439015923739) (lf 3490065) (lf 32439015923739) (lf 32439015923739)) (node (lf 130305886871749) (lf 3473789) (lf 130305886871749) (lf 130305886871749)) (node (lf 14967070927) (lf 9150422815860589019164) (lf 14967070927) (lf 14967070927))) (node (node (lf 52228882915343) (lf 113643749955258445145505848) (lf 1044946175029739594) (lf 52228882915343)) (node (lf 4228341807) (lf 3375425) (lf 4228341807) (lf 4228341807)) (node (lf 8781650092566125297862) (lf 8043492064049366286352) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709733) (lf 6862972508620426952734) (lf 15906709733) (lf 15906709733))))) (node (node (node (node (lf 40133852274697) (lf 1908841) (lf 7527109338470707314718) (lf 40133852274697)) (node (lf 270353) (lf 2056315) (lf 1126030759531855982) (lf 270353)) (node (lf 8523341871) (lf 3522881) (lf 8523341871) (lf 8523341871)) (node (lf 5436416017) (lf 8043681215233716191248) (lf 5436416017) (lf 5436416017))) (node (node (lf 42334217805837) (lf 1639378441600868428) (lf 9150566932148176764958) (lf 42334217805837)) (node (lf 11068532865974057410572) (lf 14020102025498287898684) (lf 9529868302) (lf 11068532865974057410572)) (node (lf 125358017413317) (lf 3375457) (lf 125358017413317) (lf 125358017413317)) (node (lf 14564384969) (lf 7822131141761518780444) (lf 14564384969) (lf 14564384969))) (node (node (lf 79724190736521) (lf 1648386740367253582) (lf 9371927876426256826426) (lf 79724190736521)) (node (lf 3825541145) (lf 1056881) (lf 137447141163050) (lf 3825541145)) (node (lf 129207314784459) (lf 3424633) (lf 129207314784459) (lf 129207314784459)) (node (lf 14832804045) (lf 6862999529118679597084) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944730714125) (lf 1007735) (lf 10804871190) (lf 15944730714125)) (node (lf 4094124077) (lf 3490073) (lf 4094124077) (lf 4094124077)) (node (lf 8707854109071898132676) (lf 3441023) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 778321) (lf 8043708243428550230044) (lf 778321) (lf 778321)))) (node (node (node (lf 221197) (lf 136905372803273) (lf 8043618172535514284062) (lf 221197)) (node (lf 1319057) (lf 68727731871803) (lf 882782497342177292) (lf 1319057)) (node (lf 516145) (lf 3293509) (lf 516145) (lf 516145)) (node (lf 16174948559) (lf 8043483061248158040088) (lf 16174948559) (lf 16174948559))) (node (node (lf 1171471) (lf 139104127639725) (lf 7527055302971760164908) (lf 1171471)) (node (lf 1071961176731410574) (lf 2089087) (lf 409626) (lf 1071961176731410574)) (node (lf 179225630408775) (lf 3490145) (lf 179225630408775) (lf 179225630408775)) (node (lf 67626341195803) (lf 9297870667660967264284) (lf 67626341195803) (lf 67626341195803))) (node (node (lf 47832447000599) (lf 132507191861423) (lf 1071945231127920648) (lf 47832447000599)) (node (lf 16711622839) (lf 2105585) (lf 15570108458) (lf 16711622839)) (node (lf 128657491869899) (lf 3539321) (lf 128657491869899) (lf 128657491869899)) (node (lf 6376087583) (lf 7379535384781250838556) (lf 6376087583) (lf 6376087583))) (node (node (lf 51129237069837) (lf 8523817079) (lf 10804871194) (lf 51129237069837)) (node (lf 8389107765) (lf 3424553) (lf 8389107765) (lf 8389107765)) (node (lf 52232104534031) (lf 6420169578360718196752) (lf 52232104534031) (lf 52232104534031)) (node (lf 1826977) (lf 9150566931048665137180) (lf 1826977) (lf 1826977)))) (node (node (node (lf 352271) (lf 16846266603) (lf 9371783745845017919518) (lf 352271)) (node (lf 15302295720) (lf 1135045110511911098) (lf 1125976880844062732) (lf 15302295720)) (node (lf 96718788214909369626001440) (lf 3424585) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120960776315076) (lf 6198817663272125448220) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 43433863667727) (lf 139104396091565) (lf 8043618185729653817398) (lf 43433863667727)) (node (lf 7583703057) (lf 115457138711704186097745982) (lf 15570108442) (lf 7583703057)) (node (lf 14362984647) (lf 3309935) (lf 14362984647) (lf 14362984647)) (node (lf 8389369947) (lf 6862963500321660567580) (lf 8389369947) (lf 8389369947))) (node (node (lf 84628054252200188107194376) (lf 62129856946281) (lf 725157614727577612) (lf 84628054252200188107194376)) (node (lf 67624059232283) (lf 3547567) (lf 16778215466) (lf 67624059232283)) (node (lf 100344827939109294114897932) (lf 3391869) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 6375989279) (lf 7896044218846057807900) (lf 6375989279) (lf 6375989279))) (node (node (lf 34636696870935) (lf 136905775308983) (lf 2105386) (lf 34636696870935)) (node (lf 16980091067) (lf 3506477) (lf 16980091067) (lf 16980091067)) (node (lf 122609439695047) (lf 6346391609265000529936) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445732885817342951584) (lf 8043537107742221467678) (lf 9445732885817342951584) (lf 9445732885817342951584)))) (node (node (node (lf 1155085) (lf 16846250187) (lf 8043708244528061857822) (lf 1155085)) (node (lf 10920940896786848227336) (lf 68727732019261) (lf 107761535320076) (lf 10920940896786848227336)) (node (lf 1450145) (lf 3359063) (lf 1450145) (lf 1450145)) (node (lf 5973385241) (lf 6862900449926877265948) (lf 5973385241) (lf 5973385241))) (node (node (lf 82208726765350394861289480) (lf 139104127393965) (lf 8043744288718243676218) (lf 82208726765350394861289480)) (node (lf 12617973941) (lf 9445881518900173848766) (lf 16778215450) (lf 12617973941)) (node (lf 8560262142083443769540) (lf 3506545) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6241755165) (lf 6862972507520915324956) (lf 6241755165) (lf 6241755165))) (node (node (lf 3959676955) (lf 132507192107241) (lf 1125988426924900364) (lf 3959676955)) (node (lf 67623924949019) (lf 3522833) (lf 67623924949019) (lf 67623924949019)) (node (lf 112713566560397) (lf 3506557) (lf 112713566560397) (lf 112713566560397)) (node (lf 14967038159) (lf 9297996768450533867548) (lf 14967038159) (lf 14967038159))) (node (node (lf 52231030431771) (lf 13872528070709319761976) (lf 17248632906) (lf 52231030431771)) (node (lf 4228341791) (lf 3408193) (lf 4228341791) (lf 4228341791)) (node (lf 8781650092566125297806) (lf 6420241635954756255760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638241477) (lf 8043564129339985739806) (lf 15638241477) (lf 15638241477))))) (node (node (node (node (lf 40134926082057) (lf 66528037642313) (lf 7600896314765679738910) (lf 40134926082057)) (node (lf 1319071) (lf 8523849851) (lf 17249026170) (lf 1319071)) (node (lf 8523341855) (lf 3547567) (lf 8523341855) (lf 8523341855)) (node (lf 7583965201) (lf 7600977371862391160848) (lf 7583965201) (lf 7583965201))) (node (node (lf 94568470151309) (lf 132507057873101) (lf 9298140884738121613342) (lf 94568470151309)) (node (lf 15906218125) (lf 1153060609606779068) (lf 135249460641806) (lf 15906218125)) (node (lf 125358554284229) (lf 3408225) (lf 125358554284229) (lf 125358554284229)) (node (lf 14564368585) (lf 7895918118056491204636) (lf 14564368585) (lf 14564368585))) (node (node (lf 29139004497941) (lf 132507192090799) (lf 88520082333708) (lf 29139004497941)) (node (lf 8120639529) (lf 2105599) (lf 13153894442) (lf 8120639529)) (node (lf 129207314800843) (lf 3449251) (lf 129207314800843) (lf 129207314800843)) (node (lf 6376087639) (lf 8043591149838238384156) (lf 6376087639) (lf 6376087639))) (node (node (lf 33537051025429) (lf 974899) (lf 129753177489430) (lf 33537051025429)) (node (lf 4094124061) (lf 3522841) (lf 4094124061) (lf 4094124061)) (node (lf 8707854109071898132620) (lf 3506559) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 761937) (lf 8043735265026314502172) (lf 761937) (lf 761937)))) (node (node (node (lf 352269) (lf 136905372803241) (lf 8855274911780210950174) (lf 352269)) (node (lf 12148121769) (lf 69827243499579) (lf 891789696731136012) (lf 12148121769)) (node (lf 499769) (lf 3162439) (lf 499769) (lf 499769)) (node (lf 14027432137) (lf 6862900447727854010392) (lf 14027432137) (lf 14027432137))) (node (node (lf 25840603766799) (lf 130307900154029) (lf 8043618180232095678508) (lf 25840603766799)) (node (lf 3288719377) (lf 69827243729007) (lf 13153894426) (lf 3288719377)) (node (lf 118211393167559) (lf 3514795) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846119115) (lf 9371657643955939688476) (lf 16846119115) (lf 16846119115))) (node (node (lf 47832447049751) (lf 140203773485263) (lf 10805641224) (lf 47832447049751)) (node (lf 12416622745) (lf 3449251) (lf 15838576682) (lf 12416622745)) (node (lf 1679437) (lf 3187075) (lf 1679437) (lf 1679437)) (node (lf 8523604055) (lf 7527109337371195686940) (lf 8523604055) (lf 8523604055))) (node (node (lf 85837127663781805736280076) (lf 69827109511255) (lf 111061479538714) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 3457321) (lf 4094009373) (lf 4094009373)) (node (lf 61028197556239) (lf 6862891436130552741904) (lf 61028197556239) (lf 61028197556239)) (node (lf 1810593) (lf 9298140883638609985564) (lf 1810593) (lf 1810593)))) (node (node (node (lf 352283) (lf 15906726091) (lf 8043681222930297585694) (lf 352283)) (node (lf 1368103) (lf 1144052309766652090) (lf 909804095509184524) (lf 1368103)) (node (lf 1564833) (lf 3457357) (lf 1564833) (lf 1564833)) (node (lf 12618104422856315822102) (lf 6346391615862070296604) (lf 12618104422856315822102) (lf 12618104422856315822102))) (node (node (lf 113260302041231) (lf 132507057627309) (lf 8043681238323460374586) (lf 113260302041231)) (node (lf 11879702697) (lf 140204578889967) (lf 15838576666) (lf 11879702697)) (node (lf 57729259987013) (lf 3408241) (lf 57729259987013) (lf 57729259987013)) (node (lf 6241869853) (lf 8043555121041219354652) (lf 6241869853) (lf 6241869853))) (node (node (lf 32437673631771) (lf 111225898279995991998988336) (lf 88520081489932) (lf 32437673631771)) (node (lf 34638576050203) (lf 3440913) (lf 1126035154961088554) (lf 34638576050203)) (node (lf 114912724082885) (lf 3416479) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523603999) (lf 8043618171436002656284) (lf 8523603999) (lf 8523603999))) (node (node (lf 52228882915351) (lf 140204310192311) (lf 2105394) (lf 52228882915351)) (node (lf 12685058221) (lf 3522861) (lf 12685058221) (lf 12685058221)) (node (lf 131405532717255) (lf 6862900443329807499280) (lf 131405532717255) (lf 131405532717255)) (node (lf 1925349) (lf 6862963501421172195358) (lf 1925349) (lf 1925349)))) (node (node (node (lf 24740957921293) (lf 1941613) (lf 8043735266125826129950) (lf 24740957921293)) (node (lf 15637749897) (lf 14020102025499227553852) (lf 129751768203276) (lf 15637749897)) (node (lf 1613893) (lf 3424599) (lf 1613893) (lf 1613893)) (node (lf 5973286937) (lf 7379409283991684235292) (lf 5973286937) (lf 5973286937))) (node (node (lf 82209907429036952849072140) (lf 1957999) (lf 8855419042361449857082) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 1056895) (lf 1126035154961088538) (lf 93696104730989123407855638)) (node (lf 8560262142083443769480) (lf 3539313) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389369885) (lf 7527055294175667142684) (lf 8389369885) (lf 8389369885))) (node (node (lf 6107160603) (lf 9445818464107209818288) (lf 88520215707662) (lf 6107160603)) (node (lf 67623924883483) (lf 3408153) (lf 67623924883483) (lf 67623924883483)) (node (lf 121509793849485) (lf 3539325) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114587343) (lf 9371783744745506291740) (lf 17114587343) (lf 17114587343))) (node (node (lf 1318945) (lf 1153058410315055288) (lf 1126027460996972648) (lf 1318945)) (node (lf 8523341883) (lf 3440961) (lf 8523341883) (lf 8523341883)) (node (lf 8781650092566125265038) (lf 7600833256674315042832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908965) (lf 6863008537417445982238) (lf 1908965) (lf 1908965))))))
set_option maxRecDepth 524288 in
private def p12094 : Prog := (q (q (ReplayFast.packedGroup 6 0xe2e046808706ee02d42074349810e0224208805907b5062e043808903150a6e046808706ee061c0c0840f0492101a06ec0870112022c1c58059071d0356169834b04f1032e14281ed022e0a1c15c826b03de0464154808d010e01fc0f9811d0116032c131829b01aa10341c184430726110421f82c101e603240d080b501ba0b54173847700f201d413bc2c900ca014206ac08d010e01fc06a80d90722015c212842706f609dc211429b811a01fc044808b07ae0fbc1f68373071a0fac06a80d904ef0b0406481a1016a11dc06ec34d04f1032e14281ed022e0a1c15c826b057607bc08c82a9010e0224102844501ba035406c829b019607461f680570849032e1c8826b011a01fc04482c301920684040834106920d3417c830f08ee11bc22f80cb00ae07540e8807706e60f941f480bf015e094c13b83ba819708fc046808706f6032c057842304960ff2237c23f011a021c237805706f6032c0c0842304921072237c23f011a02241b980cb03020fac12483e4853707bc08c82850552021c044846107de0a6c240446180ae06fc2134391810e0224045839100ae0e3222fc2c30192068423e8080888b08fc046808700fe0224045840d0706110c1eb839308820b040df80c9034202041a4834b061e032c21f8249087607540c082d287bf07cc08e820f04c50a1e0438089050e0eba1eec04105a20b32143c1ef02320a14154833903ea0a1a19cc08701120a3c14584e683eb021c044828903170f742094129843a06bc1c38191038a04a40fa40d181a20a0a099c133031604d20fec215052d06260a58189029903d610e80f483f7086c0a641db83e607bc0b2808d011200a20ecc1f303de07f40fc81fb02d100de0468087006d0706046808702f200da0d3c461002e117a0d2c1a508e6005c23741a58032006c23641a385c20bfa0c7c0f30541032e05a818704b102de06481a100a60ce402040a1819602dc04c80a0831b032413c4129834e068c099412582f2052207bc2030252052c09281a703b607040c581f481bf076406f4093812603dc04a41218272048206fc1a5031d02e60c6824d01720982066c0cd09c20a0a069c0d309c501be0df832309b20bc4151806f01be028a061c0c304f1091e114824704bd0e1e0d7814a831f0e1c0c741dd870e07720fac1f5070f0f7c222821d070d13a60a7816b0291139e243842687bb01641ee44e583ae041c27243f983ae041c18243e387c6106c02b843887ef0e5c1fc805b07ed121e221805707dd11f6167832488eb102c1ff804d071d1056144841487e309b4159430386460c0a1efc47d003611d21aac13702420c26184812c868f03cc0df835d05490d1619182fc817702ec12f4343868a0ac207ac297052203d4155433b819a09fa0fec1fd03f1089614c822486630d0c19182a0865b0b4c1b3432b84ae0ca6187832685b30b041aa408381060b62183c2c109dd0b760ce82dc8093067402442cb85820fc215ac2c309e109f616584e884f70b0c13e4081858609ea037c08100dd01c6040807085670afc15942b1857e0ad2042c2bf056100f6042803c84f30b0c13c429f85820a7a021c085008500fe042803e84b70b1412d405581060152028c08300a1014e041805285430b0415042a585820a92151c2c10545095e162825685ef0c1c17b431786760c5a179c33b05e50c7e1a3831e862b0d1c18a41eb866207aa193c32b03d50c9619481ea86070c9c0f54301864a07aa08ac30302290b3618081148083021402042c9810a0f7a163c2c509e50986166826084bf0b3412f42ab85920aaa141c2cb05050af616382bc85030b2c140427f859609fa15dc2c705750ae616382b885530b2415442a785920a9a176c34705d90c1608a81eb065a0c1217dc2fb022911de08a830706091116243826908ed0e1e16482c7035e0a42143c28708850e0609b812086f30e041c3803506f1070e018803307f901260408049018a01520c7c18f038607d212cc2c504b10fc607982a283bb06940ee818b03e90b6606481a103d60b64028432f82ba00a216ec04903760b72063c0c701390b6e19782da87bf02d40c3803e875f11141f883df00c20eba222c4e7082a016422244f5824605a21a7c34f04b5139e02d805708510d5607981bf05420d5413c4129840604a2174c083037e011c17442ef86760bba16ec08305b90b861a382e085ff0bfc08a436384fa139c08a435781060154021833985c20d1c16b42f986c60be2172c32f05c90ba6079807085bf07ac16cc2e1068e0ca2168c2d105b10b7602a82df00e10b5616a82dc85bf0ba41ab82de861f0b4419c413b8276047c0ca430986120c3a279c0b5030e096a278c0ed054913be07981bf04fa0a941aac34306470d5c1aa430d86460c32276c20103f10b9e16a82e689d70b1c0ef81f489d3083c14143b989d203a407283b889d30ed407883dc89cf0b3c17f4239847207e2272c1eb05660d8419244e38596138a105c20b03f1098e166826285fb0bf408a434589ca0452196c2d506610b3e167834485e30d5c17842d385a60cb40f54319865e0c62272c2fb06c30d8c1b044e384260a0a270c21503f607e226fc1230281137610181f889b708640fc44d986ae0ba21a8c2c504b20d3e08a833906760c0218ec36306390c6e1b1831a86270c8c1894309869e0c22188c3510621) (q (ReplayFast.packedGroup 6 0x98a0c7c039010e0224025839d036e01fc169835d0072021c044804b073a06dc01d808701120e7408c81ef031e0596155841281db086414b409d81da01de04783c48097017c01cc087011200e42068077087e012c0838103075e0594218404b811200e41eb8087081a07cc08e8077087e097c0c6848701e606fc11f808b0726012c22081a1019202740468383007601fc0e983af03ae0ac41b3836905a611dc0c080af0876093421841d383e6047412f808d0706021c206807f02ca0924218843b015e07540c0830481070cc413d4077811600e41c9804b0882027404483d7011a0e0c043840d00fe04640f7807d03d1014603b8187016a0c1408a806900da0b6c17282c900e6014203bc0b500ed01f605a81a1019203cc041807780fa01ec03b811505b60b9413b408381e606fc0c380b50342032418281eb00f201d416a82c900ca020a025c09d0072022c1c9808907ae02341c18087081a00ec0f8811b00fe04640f7804b018a0304215843507be065c21f83af030e0aac13f80d3090e09ac21b81bf033e139204ec039010e1034044811903de0b040f4404b807208840fd804b01160e4c046838303e2046c03f82ff05da074c21580030506081404e41d3807208840fd804b03a50886043840d0112041c08083af032e10d20fdc08900720f5c043840d023207bc07981e98556121a0e9c08b072602241eb808d070607c403f81150372034c21b41b985ca0b6c0cf80ca809702341c180b3016a10ac1ef843e807300ec046808700fe02241c8804b00ae039c1bd803903c607a40cd819f0342108420b8425017e031c1d780fd035211dc05980b507ea036c21141a983e2021c06280d307e903f60f8811b06d20acc135827e818f07c408d827104fd02fe043808901f203fc20080bb832e0eba01cc0870096015c046837b01ce0e4401d807f011202ec1fa80030166031407e83af0072108c1628187009e03e42008197084a082405f804305ae0bb406340bf818a02cc001806500aa0b8c17780c6809f03140598003022a013c16d80be80730234043837b00fe07cc08e825f0492059420e803907fa06040e180fb08920f7207ec391018a0234043805706f602cc00180e700fe07cc08e82bf01fe013c23b811500ca0da416d804303ca061c1588423047e097a05dc0870096015c046837b072200ec03f8089023207bc05d80fd021603040648401084a0f7c2118187032e0ebc0d1826b04ea10840e782b306ce0b4c1558460834707c419d419783e209cc19d40fd8096015c043803b011203f407d80f901fe0ff420083af01320634213819704a2068c0f68117052a0ae20d1c08704d609cc16c8424832f047408b80aa831b04640f782aa82cb07cc08e824b04bd03f6025805701760234043837b007601fc044811903e607bc08e80fd016202bc05a83f707fa108c123825f01b608fc126824b082e10741d78297030a074c15482b108c20cb207ec04b00ae01fc05d80e708ee0d7c08c81ef0556012c07380570076021c23082a1084d036e0f9811d0422098a065c005030a030e02a80bf80ca010a05dc087058a0b0c21183df0849021610e81f88097022408c81ef00960aac1f7404f800602cc0d18054809b000409f404b810e02241d480fd011a0dcc1c881f3053203a402583ed019206840268293009e081404280b1015e02d41db83c307d6092c05d408583420324160807f06c5013e14c80c90342013414982c1011202341b981ed00fe07cc08e811704c60fac05a818708ee0d34027808106a209ac11f82bc809f0d7c14c829300760a7c044811d03e6098c1f5820707c20d7c1a68087007608841f182a1034207c40f6808903e607bc08b81b9031a0f9c1358123057a059409e817703f501361608089011a0dcc04383a9007607b403f81f3023a045c241804d05720ebc0eb804f040a098c1f580b504aa0d0a027c089058202341b9807f009e0fac05a8362809f021c04483a903ae07cc08e825f047e0ac41b282cf04f501361608089011a0dcc01d808700fe07cc135804d040a02041a0834d06c211dc05880af016a0edc1e183eb0176092c11f8085075d0136135803b09060b04044808d06e601fc0f9811d04c611fc1f580b50412088c23b83b3076e0d34061808f078d012e14c839103e2046c0258293050600ec044808d06e60134229800500060f8410983b2809b0234045804d04260022026c08d0116027c005404b853207b408b804b057a0ae410c8294809703a4160808701120ea407e808d06e60e4401d807f03e6047413582730796012c060846b056e097c1f58465016a036c17d82f9017d00ee0f68089022e0a1414382b9019609cc138803b032e0e44026805707d2013c1e5404d810e1004210804d08d1065e043840d087a10d4027c04f08d100ee14281ed022e0ae413582bb03de0464154808700fe022c0d481ad01aa03740c582c10076016414d84750816066c192831f032d00ee1608087011a01fc044839d06de0f241ea804b018204040cd819708ce0c8418e829d05ce0bec180803b00a5035604380890719032e14381ef02320a1415480870112032c06a838d80c2016c14683ac81ab0a140f68117057209ac15d808d01120d2406a829b00b20dbc0c3818107b209241e840d581ba068406481ef02320a14154818b058206b40d4807f01a9) (ReplayFast.packedGroup 6 0x784033825701da0844130806b01b60a8c01d82490496070c20e406b811a021c238800b00ae0dec0738039043e022411a83f7003e0292033c1e1005a021c238800b00ae02341bd8039043e07b404481f3022e08fc0b8841d02fa05fc0a18217025e10840e783af05760a54048841b0042054a023c07f0016039c17e805108ee0d7c166830f05a20234043847100ae0dec01c821f03da022408b8047007e078400f802107ee0f8c11e823701b603b41518083050a00ec11f82ba80a3023404384710016015c1bd80e70072087c0448183030e0f8c0768233046e036c1fb801f00dd011e166830505a201b401f400b81160e4c005809b03420b0c0358067011a0e0c043840d08e200e403f811903de011c21f807d016a061c028844300f201d40818101054e02dc2188097042a00040018005085610dc10580a0808f021c2068471007207b404481f3023a045c023810702060ebc218824b04c201c627082ba808f022c1c9800b01360684161806b00ce02341c18039043e01fc04481f3023a023c1028261008e11dc038835f085e007c22d802b0466036c0df82a4808f022c1c9800b013606841618067011a0e0c043840d08e200e410f807f011202c4057842f0862011c11b824b01b610e41d781bf054a060c0eb8302811f0b0c10f830704f6110c1a6823508ee02c4217400b80d6019c046838301160e4c2388039043e07c408d807f0442112c141820502f610fc13e820d0856002c001844e80d7022c1c980c90136030404b80c50856044c01c81f1023604640f7827d019a10fc153806b01b501c602380db037e02341c18087081a00e410f81ed03e601ac21f82370872060c010807105a20c5c01f8153005a00bc0188143086210ec126817c80e302341c18039008e036c035843f046e10e4010808b0726046c08c82eb05d202f4219406b837e0b04033808d0706022c1c98087081a11c401c821f03e2046c03f808900fa061c04d828304420814163833d067e0c3c16d847702c20304215809701a6065c21b83af033e075c193404780ce02341c1808b072600e411a823d087e10e401081bd00d60bac038808f008e10ca047c11b023202f2035c08d0706061c05a8039043e07b40f982d1062e0c3c164815304ae00b40b78143047e05f421d406788e200e4087811101de01ac075806701e610bc2198443046a10fc047808d0706061c04583930072087c0f8804306ae0b6c0d0833d0136096c10280d0811f10bc219808d0706022c1c98003011e10aa0bdc0b5030e0d3a0b2c18706520b1a076c08701120fac02b8422800f021c044847103da045c15c83af03e2046c140839100720234045825d041e0834005816501da000c003838482cb021c04483b300ae0fd20b0c003018a010c035847681db114c22882af0899026e238809b0881036e23880870112139a04dc0870112074204bc471010e022421a83ff00b20f22048c2150471020e05a8256810302d40c3832a8097085c0b0814a807700ec146828b085100ee20a840c807311c401d8063007100ee01c803b011a021c03f8089023207cc0f7811d01ba012c1ce83770136025c1a480c9010207940c38181081e101c12f8165049a0aac11f83af07f6062c08280af01e60d0a040c03901ba025c1a481a10192026c043808900960e740db808d06ee00ec03f81f3023a020c1d781cb05a607ac1b382d505ce020412f823f0562043406580c30806000c06d83f2810300e406e80970692068403f80870112012c1ce81b70136020c1d781cb05a60d741a58367019200ec08c81ef0102024411f80ed05620aa408482a10315020613680808123021c025803901ba02241ce80970692068404d81b700fe020c1d781cb081e0b4c01d811903de0aac0c58293068e095424240838072037404b83490342032404d80870112012c1ce81b703da01fc08b809105a60d2c04182bd04d609e2041c09b0072037404b83490342021c044804b073a06dc03f809105a60d2c06481f3023a020c131820504f5020e043804b02f6101c11f809b0072037404b8349034202241ce81b700fe02440f582e705aa0c0418d80c9011a0ddc0f881f30716020c06580c3080600040a0813f040604ac0b9803307f609440fc417b813600e406e809706920684043808900960e740db807f012207ac17382d5019202341bb81f103e60594127838b0106032c20180c3000213740a040c385ce0b5406140918072025c1a480870112012c01d811903de071c0e4840b080e0594207808302f6093c0c682a9090611fc0c5822304120fdc0fc809107e505de043812f02ee100c103847a831b04640f7818c82f707b408c81ef022e0af415d818f03da07cc0cc817a831f08740c6c2ab0529020e102804b010e00e406e8097069206840648089073a06dc01d818d031603cc041416583e60474124825e812f026c043804b007202240ea8097031e071c0e5840b018e0eba04dc087009604640f782c102c9025e043804b011200e406e81f1023606740cd819f0812102c20180c7075e07a414181d30716021c20781d5011a0ddc08e8117040a084c1f98003018a010c16b82db05da0cf404d8259012e08fc12180ab07f507a6043808d06ee02241ce81f303de007401084f50809074e0f9811d03a50756043808d06ee07cc08e8187030a103c20181d3841a))) (q (q (ReplayFast.packedGroup 6 0x11c4023805906de073400e80dd019206841618039043e07b4043807f022e017400583b1009207ac19382d305aa0c5c1ae8057076a02c402183cf0466014c0c583b9050a0a2418283af02060aec12583bc80af0174044821f046a062c15a807680870234044836f03e207cc0588023008605540008005023e0f34108814080a7017410f8089046e08cc1dc82a3031501260038471008e0164044800b076202341b7801d01ba03241618039010e060c0c08185079e0f441e6823704220ed402b80b1075e041c02f8048801700e4238800700b20174046808906de073400e80dd0192068416181ed010e01fc08b8055030606041e783d10466062c02982850512002a029c059011202341b7807f01ba073402e805503060f3c119818b046e0ee400180b3043e0124151807506b20b84029405d811206d40d9818b04660f3a02ac0030166014602881eb05aa0102024c08d01120dbc10f807f03ce060c1e7823704660ee40c5847706be0a8a023c01d08e2001c06e80c9007207c40468087011207bc1bb839d00920fcc0018055075e011c02f8183030e1014207823704660fdc14980ef003e117416e8163032a102202ac08700920fcc0468377003a001c238803903da045c02a8183030e0a6c202840f0576089c119829480ab0374043808d06ee000c0598089073a06dc06481a10586087c03f811903de030c1af833f03d606b40e482cb080e062c153804d081e138402b404d84120b1a024c087011a0ddc2388039011207cc08e8049071602c405783f707f608dc2028183008e015412582608093001c0438089073a06dc0468377003a11c406e80c903420b0c01c821f00fe01241d781cb009a100c02e805f008e060c0c38181080a103c2038237046602e41fb818b07f603bc15181050689011e2388007010e02241d7805f03960e740db801d01ba06841618039043e01fc08c81ef05a60d7416580470315017e08c81ef050a0a9c0fa405d810e02341bb807f040a084402e404d800a061406181ea8093001c0438089073a06dc0468377003a11c406e80c903420b0c01c821f00fe0124026820500aa01760b2840e80ab07b408b8054809b021c044839d011a0ddc0f8807f03e60474026840f04c2015c11f829b0496101c18081eb07f60c6c16a82e7018600cc0b980cb000204ac09f8402809b087c0f6807f022e020411f805c8093021c238800701ba007401c821f03da045c0f281ab0392071c203840b0092015c207804d00bb00f415d404d810e02241ce808d06ee03240d081f103e608fc0bb8083067a0cfc0dc80c3009a100a02bc1f3023a09241304049810e079410f81ed022e0814024825b081e015612e80708093021c0d68089073a06dc10f811903de0cdc19182cb03161384153401d800e11c401c821f03e2046c046808700fe0224045805500b206dc02d8377071e104400e80d3050609f4201820500ae103c1c5819f058a0b1c19e81b905a603040e580bb012d0076003847100aa0164043805b07e611c4003805500b6022c0438059071e02341bb80030166104401c821f03e2046c044828300ae0124021801d003e00841fb8405045e0762024c087011a0ddc08d81f10506015c102808b071e000c05981ef05ae0b6c1708315067a012412d8409081e0834201819f0275015e0c38185081e0834201405588e2001c02a80870112017c1ce4055800e018c238405180e601ec16f8052807f047408b8253015900ee01c803b007b0854276403b823207bc153402b845a08ec0fc40078112001c1eb8471010e01741d4400b875e092415d400788e200e410f808d010e002c1c8805706f600ec02880070216036405f809b034200ac06d846105960d641ad82e105a200fc02a8065002600f201fc4710016015c043808d06f60e4401d8051000e042c01c821f01b200ac23080db05960d740dc841706b60c3c07d83fd01f21004000800307ea02841028211058e03b2015c47100160e4402b803b00a2001c05f809b0342021c04480ff075e03ec1fe80f90802035c046837b01ce00e410f81ed00fe07cc01580ed030e019c1fb823d083600840de806b067a0b6c18c82d3007e054c0b6802d02861074129817c80d70234043837b030e047408b825b0106082411f83f500d302640554067830e007c05182f505e20b6c19b804304b60004001820501420fd2015c087011a0dec0448233046a106c015802108b10146046808708e2002c02b837b0072022416282c101da109c1198235083600ac0108446809f092c14a82ba8077023404384710016015c1bd80b501da00e404480b107ee08c411481f8800f021c238800b00ae039c1c8807f011204640f7800703c6066c0d0819f0842026c20b80c703520ebc23b80fd050a0a9c19c4007810e11c40058057072200e410f80890076030406484010136065c1d7804f01b61184149833905960d741a98361000e073c21082750345001e046808708e2002c02b837b00fe0b4c0c382b301da09ac003404f807204640f7804783fa0a9a01dc08d010e11c4005805706f6039c1c88039043e07c403f808903e60b3423b82fd022a0bcc18b830f06be0b940dc841700a2013c023803b060a11840de806903760f8c02a841f0466000409180ed028208140bd403b88e2002c02b808707ea105c046837b01ce00e410f81f3023a) (ReplayFast.packedGroup 6 0x10e046808906fe00941b84041810e02241e0802f074500fe08f80a703b600fc00581f8807f046408b8145043a038c000402d83fe00b201ec18909d60532016c09f012900ae10e814c80270074009800b010a07e4256826704d200ac0cc84be802700740058085005a004c00b84c304ca1312009c199026a05e400984a4805b002c04281f904ce09a40158199002e135a015c21d026a05e425e80130951007600e80190079007601f84b28017002c01580190955002e00d800b003a005c258400b802a07dc016800b094a07dc0058040805b005c259402b808600ac00984ad096611c41338269097600b425e4043803a1322015c02b09950106133826908c6129c01684a8807f006400b84ca805b0664016403d803612aa016c135026605d4094402b894607dc005c1c1024a05e4098800b0269007601580170056006c00e84b2805712ac00c84cb003b00ac00e802d001a126a016c4ad00570074015800f002e124a015c02b003a00f4006802c807b00f4015c01d040200ac24f800d096d00ae015800d007d00ae0ff801d03ee12d4249813700560c2c188812d02d605340d7803a807f007424c403d840612ba016c203093900ae0a88380803b080c015801d002e12ba015c4c7003b00740158017095900ae260801d83fe080401f802b0082099c134803d002e0ccc19a84bb097a00b400e84b88083005c25b402b83fe00aa01fc4cf099a00f4199833504ce09a426984d5003a00b4268403d826e07dc189830d025a13a41c0403b84d212f2016c1f7035e05340b5802c807304e401c4009808a002201cc309024100b612a8245055a07dc0a58291029e0892015c4b5002e1332013c089011a009a00ec2b7000d002e06f814c800f06bc001804b02be03d2002c0f70291000e10e8386800307b40438089022e00e410f8471000e000402d8061000a0ebc005800303c207940e483a300760eb407482a306b60c3c00e82bb042a0a5200ec089011a021c1b5823f0492020c1d5400b823207bc14282a701a9000e043808908e200141d7801d000e000402d808b00c20e240d0808d06d60b0c01c821f03da01fc08b800b021203ec1cc803f00060eb4151835d05a6060c0c383a10756089c0274003807200741618471000e000402d8061010e022c04483890342002c08480f9073603ec1cc803f005a0bdc06b810d011a0dac10f807f023a045c0018327061e00f41d0804107ee08d41d58081009a00aa020c023014500f6001821f010e0224119803d075500fe0438089023207bc0da81b3075a0e8404882a6807b0224046808706d6047408b804d04ae00ae1ca823f00d1002e043808908e200141d7801d000e000402d808b00c20e240d0808d06d60b0c01c821f03da045c005833f00560fdc07280b1005a079c0da81b3075a0e8411983ab04ae08fc04882ba805b0d7c10f808700fe02240f582a300060eb2015c089011a021c1b5807f005607ac0c18187074208dc1d5402b810e0224015400b803a11c4003800100b6021c045808900c20e24064808d06d60b0c01c807f005a0fdc005802b836a06cc1d6823d0741002e2388089010e001c000806100fe0074161805b011a0dac0458389019200b41fb8039001600ac1d6402d81ca02c423b400b803a11c4003800100b6021c045808900c20e2406481a1011a0dac1618039043e01fc07482a308ee0d7405a80b105a60eac1fb8183046e0e82002c01d08e2001c000805b010e022c0448061071203240d0808d06d60b0c01c821f00fe0a3c0e580ff000a0eb40da80e905460d741af82d308ee060c0c380b107420eac11b83f6800b000407f800703960a3c00e847100b6021c045808900c20e24064808d06d60b0c01c821f03e201fc0f98005036606c41d083a5046608f41d583f7016a03940bd8477040a081c1b4839f05620acc091824104de04f41d1812f074d001601c8471000e000402d8061000603fc0e5828f003a021c045808907120684161807f06020d841f8400381120234043836b0306061c1d082330755000600e8471000e037406481a1058600e4046807f0112011c0e6805906de002c1ec80b5030e00041da800300a206d40d9818b047a0f3a001c089000e11c4023805900020ed401c80030056062a001c00708e2011c02c808901ba02341b78003076200041da800b07b2061c05a81cd003a03240d082c300fe06d40f58049013a11da000c08d0112001c238804700b20dbc06e8039007a06d40d981b103160f3c1e9822b000a000c00083b0800b00e42388007007a06d40c5804700b202240d983cf045604640f782a703620f4c046836f00160f6400e821f008200b40178031077a0f4401f8296800302241e7808d06de0014000820b07990106046808906de061c05a81f103de010416d833d058e081c0ca812307990006046808906de07c40f98001000a137c1e6403d811a02240038471008e01641b7800b07b2061c05a81cd003a03740d082c30072087c03f811903de020411f8043031600f41534049803a11c400380dd03420234044804700b20dbc00583d9030e0b0c0e6807f03d60b5401c821f02ca08140648055076202d403c8103020201041de809700020282021c01d034201fc00381cd05860b4c1ae80c908e200e410f81ed010e022408b80f105460fe414282bb075d002e0468089000e)) (q (ReplayFast.packedGroup 4 0x740078001001a001410e81af000e000c0c4802b03be053c0b5817f098e132401c848900120062008c01b0019003e00584c0801b0054005c00b003a021400640098016027c01680930012033c05e400d802e0092000c01300021264000800d09550006008800f000200a2007c0110046003c013821d003e005c2468021092100a6134800f0941009e13480170929001610e8004802b009c2604011802a0044259402784d2135200cc0130992131c01084cc802b006400a40118032004200dc00b09b5005600b800d092d00060d7821d0016000c0a6800102b2064400a81268003055c0e2815b035e0002008c0110036122a012c03b095900060b481670326087400080f48047005c007848e8043000c10e81af029e05340b58354803f07fc0fc400582ba0012000c001007900160008004802b0774000c021040600840fc808d0112046408e811701c200040d2832f042e051410d8147015200dc0568015003e069a010c0210046115c007846c8047008c23c402188f2008c00b800d08b1005622c801508a9007e0468087011200841bc8025085a007c1df4025805e00cc20c4023811a0224013803f00510086046808700820084011802506ea00d41be4023811a021c044836d006a0daa010c0870112008c0188021072d010602180210081) (ReplayFast.packedGroup 0 0x980110016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12094 : (runProg 5 (evenMask 217) (s12094,get4 s12094 0) p12094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h58 h66 h67 h82 h85 h89 h105 h115 h122
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u74 := (R u105 (R u73 (R u65 Z441 65) 73) 105)
  have u75 := (R u105 (R u73 (R u65 Z447 65) 73) 105)
  have u77 := (R u105 (R u73 (R u65 Z450 65) 73) 105)
  have good : Claims4 f s12094 := ⟨⟨⟨⟨⟨Z141,(R u113 (R u82 Z2555 82) 113),Z5253,Z141⟩,⟨(R u48 (R u32 Z793 32) 48),Z3103,(R (R Z6678 u58 58) u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z3617,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2039 48),Z4817,(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩,⟨⟨Z262,Z2748,Z5298,Z262⟩,⟨Z1040,(R Z3181 u58 58),(R (R Z7035 u58 58) u122 122),Z1040⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3724,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2261 48),Z5064,(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨Z378,Z2795,Z5744,Z378⟩,⟨(R u32 Z1419 32),(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7640 u58 58) u85 85) u89 89) u122 122),(R u32 Z1419 32)⟩,⟨Z1870,Z3858,Z1870,Z1870⟩,⟨(R u112 Z2375 112),Z5107,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z634,Z2891,(R Z6122 u85 85),Z634⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z3434,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z1960,Z3880,Z1960,Z1960⟩,⟨(R u48 Z2456 48),Z5152,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2646,Z5261,(R (R Z188 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3108,(R (R (R Z6826 u58 58) u85 85) u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1627 32),Z3632,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2058 112),Z4904,(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z2764,Z5306,(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1145 u85 85),Z3208,(R (R Z7171 u58 58) u122 122),(R Z1145 u85 85)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3760,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2305,Z5068,Z2305,Z2305⟩⟩,⟨⟨Z472,Z2821,Z5883,Z472⟩,⟨(R u32 Z1432 32),(R u112 (R u96 Z3306 96) 112),(R (R (R Z7657 u58 58) u85 85) u122 122),(R u32 Z1432 32)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3862,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u48 Z2403 48),Z5127,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z678,(R u57 (R u49 Z2911 49) 57),(R (R (R Z6282 u58 58) u75 75) u122 122),Z678⟩,⟨(R u32 Z1523 32),Z3452,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z1976,Z3886,Z1976,Z1976⟩,⟨(R u48 Z2466 48),Z5178,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z2673,Z5265,(R u5 (R u1 Z201 1) 5)⟩,⟨(R u82 Z922 82),(R Z3152 u121 121),(R Z6940 u77 77),(R u82 Z922 82)⟩,⟨(R u32 Z1633 32),Z3644,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z4932,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩⟩,⟨⟨Z309,Z2773,Z5537,Z309⟩,⟨(R u32 Z1215 32),Z3233,(R (R (R Z7458 u58 58) u77 77) u122 122),(R u32 Z1215 32)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3764,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2349 48),Z5077,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z588,Z2828,Z6022,Z588⟩,⟨(R u96 Z1452 96),Z3335,(R (R (R Z7682 u58 58) u85 85) u122 122),(R u96 Z1452 96)⟩,⟨Z1943,Z3868,Z1943,Z1943⟩,⟨(R u48 Z2408 48),Z5140,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z697,Z3031,(R (R (R Z6338 u58 58) u77 77) u122 122),Z697⟩,⟨(R u32 Z1534 32),Z3528,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z1997,Z4760,Z1997,Z1997⟩,⟨(R u112 Z2483 112),Z5186,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R u113 Z2718 113),Z5277,(R u5 (R u1 Z212 1) 5)⟩,⟨Z967,Z3158,(R (R (R Z6979 u58 58) u85 85) u122 122),Z967⟩,⟨(R u96 Z1650 96),Z3677,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u105 Z2229 105),Z5059,(R u105 Z2229 105),(R u105 Z2229 105)⟩⟩,⟨⟨(R Z351 u67 67),Z2777,Z5720,(R Z351 u67 67)⟩,⟨(R u96 Z1236 96),Z3260,(R (R (R Z7483 u58 58) u77 77) u122 122),(R u96 Z1236 96)⟩,⟨Z1822,Z3829,Z1822,Z1822⟩,⟨(R u48 Z2360 48),Z5100,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z622,Z2865,(R Z6054 u85 85),Z622⟩,⟨Z1482,Z3395,Z1482,Z1482⟩,⟨Z1955,Z3876,Z1955,Z1955⟩,⟨(R u112 Z2428 112),Z5144,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z738,(R Z3075 u58 58),(R (R Z6558 u58 58) u122 122),Z738⟩,⟨(R u32 Z1573 32),Z3572,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2016,Z4775,Z2016,Z2016⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z5217,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R u113 (R u82 Z2558 82) 113),Z5258,Z158⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z3104 u122 122),Z6686,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z3618,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2045 48),Z4854,(R u48 Z2045 48),(R u48 Z2045 48)⟩⟩,⟨⟨Z263,Z2749,Z5303,Z263⟩,⟨Z1119,Z3182,(R (R (R Z7115 u58 58) u85 85) u122 122),Z1119⟩,⟨Z1749,Z3756,Z1749,Z1749⟩,⟨(R u112 Z2269 112),Z5065,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z379,Z2796,Z5745,Z379⟩,⟨(R u32 Z1426 32),(R u48 (R u32 Z3283 32) 48),(R (R Z7641 u85 85) u89 89),(R u32 Z1426 32)⟩,⟨Z1871,Z3859,Z1871,Z1871⟩,⟨(R u112 Z2376 112),Z5110,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u5 Z638 5),Z2892,(R (R Z6158 u58 58) u122 122),(R u5 Z638 5)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3436,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1969,Z3881,Z1969,Z1969⟩,⟨(R u48 Z2457 48),Z5160,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z2670,Z5262,(R Z192 u67 67)⟩,⟨(R u112 (R u96 Z822 96) 112),Z3109,(R (R Z6934 u77 77) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z3633,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2061 112),Z4910,(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨(R Z299 u66 66),Z2768,Z5368,(R Z299 u66 66)⟩,⟨(R Z1196 u85 85),(R Z3210 u122 122),(R (R (R (R Z7431 u58 58) u77 77) u85 85) u122 122),(R Z1196 u85 85)⟩,⟨Z1765,Z3761,Z1765,Z1765⟩,⟨Z2310,Z5069,Z2310,Z2310⟩⟩,⟨⟨Z518,Z2822,(R (R Z5943 u58 58) u122 122),Z518⟩,⟨(R u96 Z1444 96),(R u112 (R u96 Z3309 96) 112),(R (R (R Z7664 u58 58) u85 85) u122 122),(R u96 Z1444 96)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3863,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u48 Z2404 48),Z5133,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z679,Z2999,(R Z6290 u75 75),Z679⟩,⟨(R u32 Z1531 32),Z3455,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z1977,Z4751,Z1977,Z1977⟩,⟨(R u48 Z2471 48),Z5183,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z2674,Z5266,(R u5 (R u1 Z205 1) 5)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z3154 u121 121),(R (R (R Z6943 u58 58) u77 77) u122 122),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u32 Z1636 32),Z3649,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u105 Z2164 105),Z5007,(R u105 Z2164 105),(R u105 Z2164 105)⟩⟩,⟨⟨Z310,Z2774,Z5603,Z310⟩,⟨(R u32 Z1218 32),Z3234,(R (R (R Z7465 u58 58) u77 77) u122 122),(R u32 Z1218 32)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3816,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2350 48),Z5083,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z590,Z2833,Z6026,Z590⟩,⟨(R u96 Z1457 96),Z3337,(R (R (R Z7685 u58 58) u85 85) u122 122),(R u96 Z1457 96)⟩,⟨Z1948,Z3873,Z1948,Z1948⟩,⟨(R u48 Z2409 48),Z5141,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z735,Z3032,(R Z6462 u85 85),Z735⟩,⟨(R u32 Z1535 32),Z3531,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2002,Z4763,Z2002,Z2002⟩,⟨(R u112 Z2485 112),Z5197,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R u113 Z2719 113),Z5280,(R u5 (R u1 Z213 1) 5)⟩,⟨Z1014,Z3166,(R (R (R Z6989 u58 58) u89 89) u122 122),Z1014⟩,⟨(R u96 Z1653 96),Z3680,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2249 48),Z5061,(R u48 Z2249 48),(R u48 Z2249 48)⟩⟩,⟨⟨Z372,Z2778,Z5727,Z372⟩,⟨(R u96 Z1242 96),Z3261,(R (R (R Z7486 u58 58) u77 77) u122 122),(R u96 Z1242 96)⟩,⟨Z1844,Z3830,Z1844,Z1844⟩,⟨(R u48 Z2361 48),Z5103,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z628,Z2866,(R (R Z6090 u58 58) u122 122),Z628⟩,⟨Z1483,Z3397,Z1483,Z1483⟩,⟨Z1956,Z3877,Z1956,Z1956⟩,⟨(R u112 Z2429 112),Z5145,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z739,Z3077,Z6606,Z739⟩,⟨(R u32 Z1574 32),Z3614,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2024,Z4779,Z2024,Z2024⟩,⟨(R u113 Z2549 113),Z5224,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z2628,Z5259,Z159⟩,⟨(R u48 (R u32 Z797 32) 48),Z3105,Z6698,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z3619,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2048 48),Z4863,(R u48 Z2048 48),(R u48 Z2048 48)⟩⟩,⟨⟨Z267,(R (R Z2755 u50 50) u53 53),Z5304,Z267⟩,⟨(R Z1121 u18 18),(R Z3184 u58 58),(R (R (R Z7125 u58 58) u89 89) u122 122),(R Z1121 u18 18)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3758,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2273 112),Z5066,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z380,(R (R Z2808 u51 51) u53 53),Z5746,Z380⟩,⟨(R u32 Z1430 32),(R u48 (R u32 Z3284 32) 48),(R (R Z7642 u85 85) u89 89),(R u32 Z1430 32)⟩,⟨Z1905,Z3860,Z1905,Z1905⟩,⟨(R u112 Z2385 112),Z5116,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z676,(R u57 (R u49 Z2904 49) 57),(R (R Z6246 u75 75) u85 85),Z676⟩,⟨(R u32 Z1521 32),Z3437,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z1971,Z3883,Z1971,Z1971⟩,⟨(R u48 Z2458 48),Z5167,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z2671,Z5263,(R u5 (R u1 Z199 1) 5)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3115,(R Z6936 u77 77),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z3639,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2064 112),Z4916,(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩,⟨⟨Z300,Z2769,Z5422,Z300⟩,⟨(R Z1198 u85 85),Z3211,(R (R (R (R Z7441 u58 58) u77 77) u89 89) u122 122),(R Z1198 u85 85)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3762,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2311,Z5071,Z2311,Z2311⟩⟩,⟨⟨Z522,Z2823,Z6014,Z522⟩,⟨(R u96 Z1446 96),(R u112 (R u96 Z3310 96) 112),(R (R (R Z7675 u58 58) u85 85) u122 122),(R u96 Z1446 96)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3864,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u48 Z2405 48),Z5138,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z680,(R u57 Z3000 57),(R (R Z6302 u77 77) u85 85),Z680⟩,⟨(R u32 Z1532 32),Z3510,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z1992,Z4754,Z1992,Z1992⟩,⟨(R u112 Z2476 112),Z5184,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R u113 Z2712 113),Z5267,(R u5 (R u1 Z206 1) 5)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z3156 u121 121),(R Z6945 u77 77),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u32 Z1642 32),Z3654,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2188 u74 74) u122 122),Z5057,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩⟩,⟨⟨Z320,Z2775,Z5658,Z320⟩,⟨(R u32 Z1221 32),Z3235,(R (R (R Z7476 u58 58) u77 77) u122 122),(R u32 Z1221 32)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3824,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2351 48),Z5091,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z591,Z2841,Z6030,Z591⟩,⟨Z1476,Z3339,(R (R (R Z7686 u58 58) u85 85) u122 122),Z1476⟩,⟨Z1950,Z3874,Z1950,Z1950⟩,⟨(R u48 Z2410 48),Z5142,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z736,Z3035,(R (R (R Z6484 u58 58) u85 85) u122 122),Z736⟩,⟨(R u96 Z1549 96),Z3533,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2014,Z4769,Z2014,Z2014⟩,⟨(R u112 Z2487 112),Z5203,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩⟩,⟨⟨⟨Z247,(R u113 Z2724 113),Z5287,Z247⟩,⟨(R Z1015 u18 18),Z3167,(R (R Z6998 u58 58) u122 122),(R Z1015 u18 18)⟩,⟨(R u96 Z1655 96),Z3716,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2255 48),Z5062,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨Z374,Z2780,Z5738,Z374⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z3262,(R (R (R Z7487 u58 58) u77 77) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z1865,Z3831,Z1865,Z1865⟩,⟨(R u48 Z2363 48),Z5104,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R u5 Z632 5),Z2867,Z6098,(R u5 Z632 5)⟩,⟨Z1485,Z3399,Z1485,Z1485⟩,⟨Z1957,Z3878,Z1957,Z1957⟩,⟨(R u112 Z2432 112),Z5146,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z740,(R Z3078 u58 58),(R (R Z6620 u58 58) u122 122),Z740⟩,⟨(R u32 Z1575 32),Z3615,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2027,Z4799,Z2027,Z2027⟩,⟨(R u113 Z2551 113),Z5230,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z2645,Z5260,Z161⟩,⟨(R u112 (R u96 Z813 96) 112),(R u57 Z3106 57),(R (R Z6708 u58 58) u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z3620,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2050 48),Z4868,(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2763,Z5305,(R (R Z294 u66 66) u69 69)⟩,⟨(R u82 Z1140 82),(R Z3207 u122 122),(R (R Z7170 u58 58) u122 122),(R u82 Z1140 82)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3759,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2279 112),Z5067,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z471,Z2817,Z5879,Z471⟩,⟨(R u32 Z1431 32),(R u112 (R u96 Z3300 96) 112),(R (R (R Z7649 u58 58) u85 85) u122 122),(R u32 Z1431 32)⟩,⟨Z1911,Z3861,Z1911,Z1911⟩,⟨(R u48 Z2402 48),Z5122,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z677,(R u57 (R u49 Z2908 49) 57),(R Z6274 u75 75),Z677⟩,⟨(R u32 Z1522 32),Z3439,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z1974,Z3885,Z1974,Z1974⟩,⟨(R u48 Z2462 48),Z5173,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z2672,Z5264,(R u5 (R u1 Z200 1) 5)⟩,⟨(R u82 Z920 82),Z3121,(R Z6937 u77 77),(R u82 Z920 82)⟩,⟨(R u32 Z1632 32),Z3642,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2067 112),Z4926,(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨Z308,Z2770,Z5459,Z308⟩,⟨(R u32 Z1209 32),Z3222,(R (R (R Z7450 u58 58) u77 77) u122 122),(R u32 Z1209 32)⟩,⟨Z1796,Z3763,Z1796,Z1796⟩,⟨(R u105 Z2338 105),Z5072,(R u105 Z2338 105),(R u105 Z2338 105)⟩⟩,⟨⟨Z531,Z2827,(R (R Z6018 u58 58) u122 122),Z531⟩,⟨(R u96 Z1451 96),Z3333,(R (R (R Z7679 u58 58) u85 85) u122 122),(R u96 Z1451 96)⟩,⟨Z1924,Z3866,Z1924,Z1924⟩,⟨(R u48 Z2407 48),Z5139,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z695,Z3005,(R Z6318 u77 77),Z695⟩,⟨(R u32 Z1533 32),Z3512,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z1993,Z4757,Z1993,Z1993⟩,⟨(R u112 Z2480 112),Z5185,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R u113 Z2713 113),Z5272,(R u5 (R u1 Z211 1) 5)⟩,⟨Z936,(R Z3157 u121 121),(R Z6974 u85 85),Z936⟩,⟨(R u96 Z1646 96),Z3675,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2212 u41 41),Z5058,(R Z2212 u41 41),(R Z2212 u41 41)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2776,Z5712,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z3248,(R (R (R Z7480 u58 58) u77 77) u122 122),(R u96 Z1232 96)⟩,⟨Z1821,Z3827,Z1821,Z1821⟩,⟨(R u48 Z2352 48),Z5097,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z621,Z2864,(R Z6042 u77 77),Z621⟩,⟨Z1480,Z3394,(R Z7687 u85 85),Z1480⟩,⟨Z1951,Z3875,Z1951,Z1951⟩,⟨(R u48 Z2411 48),Z5143,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z737,Z3044,(R (R (R Z6524 u58 58) u89 89) u122 122),Z737⟩,⟨(R u96 Z1556 96),Z3534,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2015,Z4773,Z2015,Z2015⟩,⟨(R u113 Z2507 113),Z5211,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨Z261,Z2734,Z5293,Z261⟩,⟨(R u82 Z1031 82),(R Z3180 u58 58),(R (R Z7028 u58 58) u122 122),(R u82 Z1031 82)⟩,⟨Z1712,Z3719,Z1712,Z1712⟩,⟨(R u48 Z2260 48),Z5063,(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨Z377,Z2787,Z5743,Z377⟩,⟨Z1383,(R u48 (R u32 Z3274 32) 48),(R Z7488 u77 77),Z1383⟩,⟨Z1869,Z3832,Z1869,Z1869⟩,⟨(R u48 Z2364 48),Z5106,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u5 Z633 5),Z2890,(R Z6110 u77 77),(R u5 Z633 5)⟩,⟨Z1486,Z3433,Z1486,Z1486⟩,⟨Z1959,Z3879,Z1959,Z1959⟩,⟨(R u112 Z2435 112),Z5147,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z777,(R Z3101 u122 122),Z6670,Z777⟩,⟨(R u32 Z1576 32),Z3616,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2028,Z4805,Z2028,Z2028⟩,⟨(R u113 (R u82 Z2552 82) 113),Z5247,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12094 ok12094)
