import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s21077 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9298239979323086733370) (lf 1138821) (lf 1138821)) (node (lf 67623924949035) (lf 1126034055449444360) (lf 67623924949035) (lf 67623924949035)) (lf 1794139) (lf 3244315)) (node (node (lf 44531361898509) (lf 1157533965415399438) (lf 44531361898509) (lf 44531361898509)) (node (lf 1663171) (lf 9224263827654508593166) (lf 1663171) (lf 1663171)) (lf 106390194915959185433296928) (lf 3228003)) (node (node (lf 103914386186381) (lf 1157540566109143108) (lf 103914386186381) (lf 103914386186381)) (node (lf 13758980237) (lf 127550328487974) (lf 13758980237) (lf 13758980237)) (lf 16175194289) (lf 9298077826646756917264)) (node (node (lf 131403519221903) (lf 1125981278890524680) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158293) (lf 1108000964973576234) (lf 64327135158293) (lf 64327135158293)) (lf 13946306041455445884986) (lf 9297978763947629002798))) (node (node (node (lf 2751602697) (lf 9372081009808703979598) (lf 2751602697) (lf 2751602697)) (node (lf 8389107757) (lf 76969169731596) (lf 8389107757) (lf 8389107757)) (lf 122610245066907) (lf 3260715)) (node (node (lf 117108525703317) (lf 84671052693530) (lf 117108525703317) (lf 117108525703317)) (node (lf 5302198343) (lf 891794094777745428) (lf 5302198343) (lf 5302198343)) (lf 66528037642313) (lf 3277173)) (node (node (lf 122608365592731) (lf 1157562556744679498) (lf 122608365592731) (lf 122608365592731)) (node (lf 114912858267791) (lf 945863679390810150) (lf 114912858267791) (lf 114912858267791)) (lf 1675407239156768852) (lf 9372080980121890029592)) (node (node (lf 11879686289) (lf 111055640772616) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 1126015363751493682) (lf 134705007206597) (lf 134705007206597)) (lf 14020102025499227422780) (lf 8043735274921919152174))) (node (node (node (lf 42334217805837) (lf 10804838408) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243487) (lf 78068144455694) (lf 4228243487) (lf 4228243487)) (lf 6241869853) (lf 3506497)) (node (node (lf 14362787998) (lf 108856349081633) (lf 14362787998) (lf 14362787998)) (node (lf 119310502125765) (lf 1044919782924927002) (lf 119310502125765) (lf 119310502125765)) (lf 7449960491) (lf 3416479)) (node (node (lf 11544100996) (lf 693631310173929480) (lf 11544100996) (lf 11544100996)) (node (lf 5436465169) (lf 1098989367538040870) (lf 5436465169) (lf 5436465169)) (lf 1684412239320891446) (lf 9371783745845017919518)) (node (node (lf 16443187381) (lf 137447141097480) (lf 16443187381) (lf 16443187381)) (node (lf 14564384979) (lf 9224444002425929318470) (lf 14564384979) (lf 14564384979)) (lf 140204578693311) (lf 9371846808334429126708))) (node (node (node (lf 7527046286980775231620) (lf 76968364351500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 1125977980355821582) (lf 1564861) (lf 1564861)) (lf 6376087583) (lf 3195219)) (node (node (lf 102815008792731) (lf 141301337702442) (lf 102815008792731) (lf 102815008792731)) (node (lf 113813212455051) (lf 7748515301152875118618) (lf 113813212455051) (lf 113813212455051)) (lf 69826572574767) (lf 1135014320024813612)) (node (node (lf 1342130966965354539) (lf 882783596853706760) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 50033618231379) (lf 134148203626538) (lf 50033618231379) (lf 50033618231379)) (lf 136905641238745) (lf 9371900844932887904296)) (node (node (lf 8120639529) (lf 945864778902454280) (lf 8120639529) (lf 8120639529)) (lf 5973385289) (lf 3252619) (lf 8855419040162426601526)))) (node (node (node (node (lf 10000375941) (lf 9372080998813587701818) (lf 10000375941) (lf 10000375941)) (node (lf 138001528610971) (lf 693631311247785996) (lf 138001528610971) (lf 138001528610971)) (lf 50033349713947) (lf 3391773)) (node (node (lf 97316511015053) (lf 1157559254183215118) (lf 97316511015053) (lf 97316511015053)) (node (lf 1459212463857270853) (lf 9076707889463073259534) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2105567) (lf 3178857)) (node (node (lf 8117414157133615939732) (lf 1157560357318737988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832738445) (lf 137447141097510) (lf 14832738445) (lf 14832738445)) (lf 16577896691) (lf 9298140877041540218896)) (node (node (lf 1071961176731410574) (lf 882790193923571720) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 102762974726248130400518164) (lf 891820483057057842) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139105067229403) (lf 8855274920576303972398))) (node (node (node (lf 40134926016521) (lf 9298239996915272777818) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685107357) (lf 945832893065084940) (lf 12685107357) (lf 12685107357)) (lf 120410684874907) (lf 3162419)) (node (node (lf 117110136348821) (lf 1157536165243994138) (lf 117110136348821) (lf 117110136348821)) (node (lf 118211393167559) (lf 1125981278890672148) (lf 118211393167559) (lf 118211393167559)) (lf 1621361844068098120) (lf 3277175)) (node (node (lf 270367) (lf 1157562557281550418) (lf 270367) (lf 270367)) (node (lf 131406606491851) (lf 1107993268392067110) (lf 131406606491851) (lf 131406606491851)) (lf 134706483601589) (lf 9371729701549977747484)) (node (node (lf 16174686353) (lf 134148203528200) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 9224317900536851087428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599005) (lf 9371900848231422787630))) (node (node (node (lf 95117487743115) (lf 141300398063624) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819325087) (lf 909805195020779534) (lf 12819325087) (lf 12819325087)) (lf 8389369885) (lf 3227973)) (node (node (lf 12416393365) (lf 111055640772641) (lf 12416393365) (lf 12416393365)) (node (lf 128107132035269) (lf 1125984577425555482) (lf 128107132035269) (lf 128107132035269)) (lf 16980517069) (lf 3359103)) (node (node (lf 3691372583) (lf 882782497342062600) (lf 3691372583) (lf 3691372583)) (node (lf 7583965201) (lf 1071972167417741350) (lf 7583965201) (lf 7583965201)) (lf 135805995245751) (lf 8043564134837543878696)) (node (node (lf 1098981675520925844) (lf 115454224252936) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804653068499) (lf 9224444004624952574026) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099197104318) (lf 9371927873127721943092))) (node (node (node (lf 43433863667727) (lf 1157552656979132428) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105535) (lf 945833992576712718) (lf 2105535) (lf 2105535)) (lf 14967070935) (lf 3342675)) (node (node (lf 837756402579759242) (lf 141303753916458) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 927853687049044106) (lf 8560181047596826542106) (lf 927853687049044106) (lf 927853687049044106)) (lf 13503584176538449985582) (lf 1135024766928781398)) (node (node (lf 11879686285) (lf 1044913185854963720) (lf 11879686285) (lf 11879686285)) (node (lf 120410953392339) (lf 1098986069003108394) (lf 120410953392339) (lf 120410953392339)) (lf 9445854496202495295672) (lf 9372062974519473537064)) (node (node (lf 12416639129) (lf 1126008766681628680) (lf 12416639129) (lf 12416639129)) (lf 5973286937) (lf 3416479) (lf 9372026953419035902006)))) (node (node (node (node (lf 13221666949) (lf 9372026963314640552008) (lf 13221666949) (lf 13221666949)) (node (lf 1126004373065261210) (lf 891789696731234316) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 121510733439179) (lf 3359007)) (node (node (lf 1220629) (lf 81366410862612) (lf 1220629) (lf 1220629)) (node (lf 178126521466949) (lf 9224317870850037137422) (lf 178126521466949) (lf 178126521466949)) (lf 1777873) (lf 3244399)) (node (node (lf 10551960966121102983182) (lf 1157555959406379078) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 43435743043599) (lf 115454224252966) (lf 43435743043599) (lf 43435743043599)) (lf 16577880275) (lf 9372080975723843518480)) (node (node (lf 3288670225) (lf 1044919782924828680) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785989) (lf 1126008766681628722) (lf 121510330785989) (lf 121510330785989)) (lf 138005018534075) (lf 8855337970971087274030))) (node (node (node (lf 13624254603) (lf 9372081016405773746266) (lf 13624254603) (lf 13624254603)) (node (lf 12684992669) (lf 9224470992137856385036) (lf 12684992669) (lf 12684992669)) (lf 8191345281055680184474) (lf 3326259)) (node (node (lf 954862087519248516) (lf 1157559254988521498) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 117661570228418) (lf 1098959680723828756) (lf 117661570228418) (lf 117661570228418)) (lf 132506789159081) (lf 3187075)) (node (node (lf 1319071) (lf 1157559260625666158) (lf 1319071) (lf 1319071)) (node (lf 122609439662223) (lf 1044943972181000230) (lf 122609439662223) (lf 122609439662223)) (lf 1135041812513849524) (lf 9371846795140289593372)) (node (node (lf 168229171806259) (lf 107756703268872) (lf 168229171806259) (lf 168229171806259)) (node (lf 9003002017000365523092) (lf 8781560015069509140550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827243729007) (lf 9150566940944269787182))) (node (node (node (lf 86321394720901) (lf 141301337702408) (lf 86321394720901) (lf 86321394720901)) (node (lf 17114325175) (lf 1098956382188912654) (lf 17114325175) (lf 17114325175)) (lf 14832853149) (lf 3293511)) (node (node (lf 32437673631771) (lf 141303216980006) (lf 32437673631771) (lf 32437673631771)) (node (lf 1044953874766045382) (lf 945840589646413850) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16913399980) (lf 878296495806578716)) (node (node (lf 57727649128457) (lf 1098955282677071880) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448465) (lf 1099005860212703270) (lf 14027448465) (lf 14027448465)) (lf 1144050661371592886) (lf 9371729708147047514152)) (node (node (lf 65424633258023) (lf 891820483057057800) (lf 65424633258023) (lf 65424633258023)) (lf 16577650899) (lf 1056893) (lf 9371846809433940754486))) (node (node (node (lf 113811198828687) (lf 1157509776159227918) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515697) (lf 8781532962685419290638) (lf 1515697) (lf 1515697)) (lf 14967038159) (lf 3490139)) (node (node (lf 981886983952621706) (lf 141301337702450) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 42336231399437) (lf 9076870025646728658970) (lf 42336231399437) (lf 42336231399437)) (lf 131957436039342) (lf 9371648630159615164432)) (node (node (lf 1417357) (lf 1125977980355592200) (lf 1417357) (lf 1417357)) (node (lf 1089988771796639938) (lf 1098987168514752554) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 69827377979451) (lf 7600869301964008489006)) (node (node (lf 16711622837) (lf 1098989367538040840) (lf 16711622837) (lf 16711622837)) (lf 16711885015) (lf 3547567) (lf 8855364999165921312826)))) (node (node (node (node (lf 581641) (lf 9150666037728258162766) (lf 581641) (lf 581641)) (node (lf 8389107771) (lf 1071933684510408716) (lf 8389107771) (lf 8389107771)) (lf 121510733373595) (lf 3260711)) (node (node (lf 1243039678521868309) (lf 1157540562887917588) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 918844288368394372) (lf 9224480000436622770190) (lf 918844288368394372) (lf 918844288368394372)) (lf 2900074) (lf 3457393)) (node (node (lf 12819095707) (lf 1157552661139882058) (lf 12819095707) (lf 12819095707)) (node (lf 114912858300615) (lf 135247849472038) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867093) (lf 9371846792941266337816)) (node (node (lf 11879702697) (lf 2818883592) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319253) (lf 1098989367538040882) (lf 134704470319253) (lf 134704470319253)) (lf 1135045111048782010) (lf 8855364992568851546158))) (node (node (node (lf 909811796654784651) (lf 141296639508488) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 4228341791) (lf 7305604285601620901902) (lf 4228341791) (lf 4228341791)) (lf 9224371956382669815962) (lf 3350935)) (node (node (lf 14429905055) (lf 17247322150) (lf 14429905055) (lf 14429905055)) (node (lf 57729259986953) (lf 882790193923670042) (lf 57729259986953) (lf 57729259986953)) (lf 131957033337000) (lf 3309947)) (node (node (lf 12148121769) (lf 1157562559563251828) (lf 12148121769) (lf 12148121769)) (node (lf 8781650092566125297806) (lf 1126008766681628710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528440148023) (lf 9372026939125384740892)) (node (node (lf 64324987412501) (lf 127550328487944) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907539) (lf 8781695123058330501190) (lf 65427317907539) (lf 65427317907539)) (lf 140204578889951) (lf 9372026949020989390894))) (node (node (node (lf 112711552966797) (lf 141303753916424) (lf 112711552966797) (lf 112711552966797)) (node (lf 516153) (lf 891790796242894862) (lf 516153) (lf 516153)) (lf 16980353229) (lf 3260747)) (node (node (lf 1270046982769180699) (lf 17247387690) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1486246156383649867) (lf 891797393312727066) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1957999) (lf 981891931620196380)) (node (node (lf 127555698294953) (lf 693632409685573640) (lf 127555698294953) (lf 127555698294953)) (node (lf 16174948553) (lf 108856349179946) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445950812216) (lf 9371783751342576058408)) (node (node (lf 3825655861) (lf 1098986069003108360) (lf 3825655861) (lf 3825655861)) (lf 9076798002144061571270) (lf 2105597) (lf 8855392018564662329398))) (node (node (node (lf 927837191354318991) (lf 141296773971982) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105505) (lf 7453376396575170412558) (lf 2105505) (lf 2105505)) (lf 17114587295) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 141303753916466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027432139) (lf 107756703268902) (lf 14027432139) (lf 14027432139)) (lf 13577380161132323012656) (lf 7600959357463881646096)) (node (node (lf 61026049810471) (lf 81367216062472) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610195) (lf 1098989367538040874) (lf 64327403610195) (lf 64327403610195)) (lf 69827243630683) (lf 7822239238048180518958)) (node (node (lf 1531963) (lf 1108000964973576200) (lf 1531963) (lf 1531963)) (lf 14564368537) (lf 3457297) (lf 9150566947541339553850))))) (node (node (node (node (node (lf 1597573) (lf 9372026955618059157562) (lf 1597573) (lf 1597573)) (node (lf 67623924949019) (lf 639588115450806284) (lf 67623924949019) (lf 67623924949019)) (lf 51133398278219) (lf 3277083)) (node (node (lf 26939175854089) (lf 1157536164438687758) (lf 26939175854089) (lf 26939175854089)) (node (lf 1728707) (lf 7748542316153569624078) (lf 1728707) (lf 1728707)) (lf 1827037) (lf 3260771)) (node (node (lf 121508719730843) (lf 1157552660737228868) (lf 121508719730843) (lf 121508719730843)) (node (lf 14027432133) (lf 130849266024486) (lf 14027432133) (lf 14027432133)) (lf 16175145169) (lf 9150512881256066826256)) (node (node (lf 131404458745999) (lf 84664945688584) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 1126015363751493674) (lf 48933972254741) (lf 48933972254741)) (lf 13946297033705294348346) (lf 9371765740242601426990))) (node (node (node (lf 4899151881) (lf 9372026969911710318676) (lf 4899151881) (lf 4899151881)) (node (lf 8389107741) (lf 945832893065019404) (lf 8389107741) (lf 8389107741)) (lf 138003676356811) (lf 3309867)) (node (node (lf 117110136316053) (lf 141297579245594) (lf 117110136316053) (lf 117110136316053)) (node (lf 5839069255) (lf 909808493555662868) (lf 5839069255) (lf 5839069255)) (lf 66528037642281) (lf 3342709)) (node (node (lf 14966579343) (lf 1157552661676752978) (lf 14966579343) (lf 14966579343)) (node (lf 122609439695047) (lf 1044942872669356070) (lf 122609439695047) (lf 122609439695047)) (lf 1675407239156768820) (lf 9371657643955939688476)) (node (node (lf 16174686381) (lf 115454224154632) (lf 16174686381) (lf 16174686381)) (node (lf 121510330671253) (lf 1126034055449444402) (lf 121510330671253) (lf 121510330671253)) (lf 14020102025498824769596) (lf 8855392014166615818286))) (node (node (node (lf 1207006483456327693) (lf 8657354760) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8523341871) (lf 78068681326606) (lf 8523341871) (lf 8523341871)) (lf 8389369941) (lf 3522881)) (node (node (lf 10330573028833030774804) (lf 108862456250406) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 128106595147973) (lf 1071941381091803162) (lf 128106595147973) (lf 128106595147973)) (lf 8255266891) (lf 3441021)) (node (node (lf 12080971908) (lf 76968364179464) (lf 12080971908) (lf 12080971908)) (node (lf 5436448841) (lf 1107996566926999590) (lf 5436448841) (lf 5436448841)) (lf 140204444672215) (lf 9371927861033094037534)) (node (node (lf 12685058197) (lf 107756703334408) (lf 12685058197) (lf 12685058197)) (node (lf 135804250415303) (lf 9224471024023693590598) (lf 135804250415303) (lf 135804250415303)) (lf 140204310388927) (lf 8855364995867386429492))) (node (node (node (lf 1171471) (lf 76974471299084) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 882783596854001678) (lf 1564857) (lf 1564857)) (lf 6376054815) (lf 3227987)) (node (node (lf 120407194837147) (lf 141302814277674) (lf 120407194837147) (lf 120407194837147)) (node (lf 120410282221707) (lf 9224254827052323602458) (lf 120410282221707) (lf 120410282221707)) (lf 62129856700463) (lf 1144021519950659638)) (node (node (lf 1342130966965370923) (lf 891790796242665480) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 185823237144659) (lf 137447141163050) (lf 185823237144659) (lf 185823237144659)) (lf 9445854497302812360920) (lf 9298140890235679752232)) (node (node (lf 8120639513) (lf 1071965570347876360) (lf 8120639513) (lf 8120639513)) (lf 8120901717) (lf 3285391) (lf 9371927874227233570870)))) (node (node (node (node (lf 1155205) (lf 8855365006862502707272) (lf 1155205) (lf 1155205)) (node (lf 104466222637210) (lf 76968632827916) (lf 104466222637210) (lf 104466222637210)) (lf 67626072694811) (lf 3440925)) (node (node (lf 7674638256168252850316) (lf 1157560353694859278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1459212463857270853) (lf 9224281842053018107918) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1810649) (lf 3211625)) (node (node (lf 8117414157133615939724) (lf 1157562556342026308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8117504253868195217548) (lf 107756703334438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846332147) (lf 9371927853336512643088)) (node (node (lf 1450033) (lf 891797393312530440) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 945863679390810162) (lf 119311307530437) (lf 119311307530437)) (lf 140204578857179) (lf 9150422825756193669166))) (node (node (node (lf 40134926082057) (lf 9372026973210245202010) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058221) (lf 1044912086343630860) (lf 12685058221) (lf 12685058221)) (lf 138003407855771) (lf 3227955)) (node (node (lf 810733705035423876) (lf 1157540563290570778) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 963883583378350274) (lf 882786895388819476) (lf 963883583378350274) (lf 963883583378350274)) (lf 1621361844068098088) (lf 3408249)) (node (node (lf 270365) (lf 1157555961688080488) (lf 270365) (lf 270365)) (node (lf 122609439694991) (lf 1126007667169984550) (lf 122609439694991) (lf 122609439694991)) (lf 139104664330421) (lf 9371765730346996776988)) (node (node (lf 32439284441139) (lf 135247849373704) (lf 32439284441139) (lf 32439284441139)) (node (lf 8117540287063797563540) (lf 9224444001326417690692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980598973) (lf 9150548926545760272430))) (node (node (node (lf 112709673787531) (lf 108862456250376) (lf 112709673787531) (lf 112709673787531)) (node (lf 17114325179) (lf 945833992576614414) (lf 17114325179) (lf 17114325179)) (lf 14832853205) (lf 3260741)) (node (node (lf 14563877013) (lf 111059332055078) (lf 14563877013) (lf 14563877013)) (node (lf 128107668906181) (lf 84665751126042) (lf 128107668906181) (lf 128107668906181)) (lf 16174915757) (lf 3383707)) (node (node (lf 1324087980348211239) (lf 891789696731021320) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448525) (lf 1098993765584617510) (lf 14027448525) (lf 14027448525)) (lf 1144050661371822294) (lf 8855220874082240544808)) (node (node (lf 1499191) (lf 130849266089992) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 9224471026222716846154) (lf 14967038163) (lf 14967038163)) (lf 9445881518900173848766) (lf 9372026952319524274228))) (node (node (node (lf 96217938911371) (lf 1157555955514064908) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548473) (lf 1071934784022134798) (lf 1548473) (lf 1548473)) (lf 14967070927) (lf 3391829)) (node (node (lf 981871590655615114) (lf 141304022384682) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 981896882577490058) (lf 8781541976481743814682) (lf 981896882577490058) (lf 981896882577490058)) (lf 140203907735759) (lf 1144046259834699888)) (node (node (lf 1450157) (lf 1071934784021839880) (lf 1450157) (lf 1450157)) (node (lf 133605092925651) (lf 909835981346619434) (lf 133605092925651) (lf 133605092925651)) (lf 2056315) (lf 9372080988917983051816)) (node (node (lf 16711622839) (lf 945866977925742600) (lf 16711622839) (lf 16711622839)) (lf 8120901657) (lf 3449251) (lf 9372062982216054931510)))) (node (node (node (node (lf 1613957) (lf 9372081006510169096264) (lf 1613957) (lf 1613957)) (node (lf 137451571470490) (lf 909804095509151756) (lf 137451571470490) (lf 137451571470490)) (lf 138003542139091) (lf 3408159)) (node (node (lf 29139004497941) (lf 88520618459156) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747322053) (lf 9003083042754686468110) (lf 117111747322053) (lf 117111747322053)) (lf 2105561) (lf 3285391)) (node (node (lf 86441664369572614550798350) (lf 1157559257941311558) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 52232104534031) (lf 127550328553510) (lf 52232104534031) (lf 52232104534031)) (lf 16846315731) (lf 9371648634557661675544)) (node (node (lf 7583703081) (lf 1098962979258581000) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785941) (lf 945866977925742642) (lf 121510330785941) (lf 121510330785941)) (lf 1144052860663513306) (lf 9150485876150976970798))) (node (node (node (lf 10403045515) (lf 9372063014101892137072) (lf 10403045515) (lf 10403045515)) (node (lf 16980091053) (lf 666610812726706190) (lf 16980091053) (lf 16980091053)) (lf 9224371956933029675162) (lf 3391797)) (node (node (lf 12282224793) (lf 1157560354500165658) (lf 12282224793) (lf 12282224793)) (node (lf 1646665) (lf 7748524305053594992660) (lf 1646665) (lf 1646665)) (lf 136904835670185) (lf 3219847)) (node (node (lf 1319069) (lf 1157560360137310318) (lf 1319069) (lf 1319069)) (node (lf 131405532684431) (lf 1071965570347876390) (lf 131405532684431) (lf 131405532684431)) (lf 1135043461982617780) (lf 7822338307344378200092)) (node (node (lf 1482805) (lf 108856349114376) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 9002920943954426413126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69827243663423) (lf 9298140893534214635566))) (node (node (node (lf 112711552868493) (lf 141302814277640) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226783) (lf 1107963581577871374) (lf 12819226783) (lf 12819226783)) (lf 14832804045) (lf 3162443)) (node (node (lf 50029859676187) (lf 141303753916454) (lf 50029859676187) (lf 50029859676187)) (node (lf 1044953874766045380) (lf 1098962979258712090) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 16107798700) (lf 900827138327379996)) (node (node (lf 57728185999369) (lf 1107962482066030600) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027432137) (lf 1099009158747635750) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 9371765736944066543656)) (node (node (lf 11437512784544570728486) (lf 909834881834975240) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 135804653068487) (lf 1056889) (lf 7822347328837284118582))) (node (node (node (lf 783713206245908618) (lf 78067875979278) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515681) (lf 9002893891570336563214) (lf 1515681) (lf 1515681)) (lf 17114587351) (lf 3318163)) (node (node (lf 1286173) (lf 141302814277682) (lf 1286173) (lf 1286173)) (node (lf 44535388872717) (lf 9224470999834437779482) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262788145326) (lf 9371702673355143708688)) (node (node (lf 1433647) (lf 693635708220506120) (lf 1433647) (lf 1433647)) (node (lf 1089990970819895490) (lf 1126008766681628714) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 68727732002907) (lf 6863008546213539004462)) (node (node (lf 12416524441) (lf 1107996566926999560) (lf 12416524441) (lf 12416524441)) (lf 14564384921) (lf 3178765) (lf 9371873833230728282170)))) (node (node (node (node (lf 319503) (lf 9298239990318203011150) (lf 319503) (lf 319503)) (node (lf 4094074925) (lf 1098955282677284876) (lf 4094074925) (lf 4094074925)) (lf 138003542139035) (lf 3162411)) (node (node (lf 1243039680132513813) (lf 1157555956050935828) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 954873085387358340) (lf 81366679339028) (lf 954873085387358340) (lf 954873085387358340)) (lf 1990851) (lf 3482023)) (node (node (lf 14966579355) (lf 1157555959674814538) (lf 14966579355) (lf 14966579355)) (node (lf 131405666967755) (lf 137447141163046) (lf 131405666967755) (lf 131405666967755)) (lf 68727597867061) (lf 9371900836136794882072)) (node (node (lf 11879702673) (lf 3355754504) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771141) (lf 1107996566926999602) (lf 134704738771141) (lf 134704738771141)) (lf 2072701) (lf 9150512897748741242926))) (node (node (node (lf 1155085) (lf 141296773742600) (lf 1155085) (lf 1155085)) (node (lf 8523341883) (lf 7748326143371455447054) (lf 8523341883) (lf 8523341883)) (lf 1810525) (lf 3375425)) (node (node (lf 12215107736) (lf 107756703236129) (lf 12215107736) (lf 12215107736)) (node (lf 57730333745221) (lf 891797393312628762) (lf 57730333745221) (lf 57730333745221)) (lf 1117024664621220008) (lf 3342715)) (node (node (lf 11611218053) (lf 1157562559697469558) (lf 11611218053) (lf 11611218053)) (node (lf 8781650092566125265038) (lf 945866977925742630) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69826975031351) (lf 9372062967922403770396)) (node (node (lf 11363464596172608782356) (lf 130849266024456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65426781003847) (lf 9003056051943247773766) (lf 65426781003847) (lf 65426781003847)) (lf 140204578889919) (lf 9372062977818008420398))) (node (node (node (lf 6346382602072256233604) (lf 141304022384648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516145) (lf 909805195020812302) (lf 516145) (lf 516145)) (lf 14832738461) (lf 3293515)) (node (node (lf 1270064576834273307) (lf 141300398063658) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1486246157188956235) (lf 945840589646479386) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 69826572574827) (lf 1135014318951071772)) (node (node (lf 1342104577880981547) (lf 78067875823624) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027399313) (lf 111055640870954) (lf 14027399313) (lf 14027399313)) (lf 113643749955257345633878072) (lf 7600959370658021179432)) (node (node (lf 8120639543) (lf 1107993268392067080) (lf 8120639543) (lf 8120639543)) (lf 5973401685) (lf 2105593) (lf 9371900852629469298742))) (node (node (node (lf 927837191354310794) (lf 141296774037518) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9445588753034933305504) (lf 7748524301755060109326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 778329) (lf 3539297)) (node (node (lf 86322065875085) (lf 141304022384690) (lf 86322065875085) (lf 86322065875085)) (node (lf 121509793849541) (lf 108856349114406) (lf 121509793849541) (lf 121509793849541)) (lf 111225898279995991730552880) (lf 9371846788543219826704)) (node (node (lf 61026049810447) (lf 882786895388639240) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327672045651) (lf 1107996566926999594) (lf 64327672045651) (lf 64327672045651)) (lf 69827243630651) (lf 7896026214343152943150)) (node (node (lf 33539064487979) (lf 1126015363751493640) (lf 33539064487979) (lf 33539064487979)) (lf 16711885001) (lf 3178773) (lf 9298140900131284402234))))) (node (node (node (node (node (lf 1597579) (lf 9298276008120105762874) (lf 1597579) (lf 1597579)) (node (lf 67623924883483) (lf 666609713215078412) (lf 67623924883483) (lf 67623924883483)) (lf 67626341195803) (lf 3293467)) (node (node (lf 44531361898505) (lf 1157552657113350158) (lf 44531361898505) (lf 44531361898505)) (node (lf 1613893) (lf 8781559984283183562766) (lf 1613893) (lf 1613893)) (lf 1827033) (lf 3309923)) (node (node (lf 121506572181645) (lf 1157555959272161348) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832738501) (lf 134148203560998) (lf 14832738501) (lf 14832738501)) (lf 16175145137) (lf 9298086833846011674640)) (node (node (lf 104465417232526) (lf 84665214124040) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135043605) (lf 1108016358136594474) (lf 64327135043605) (lf 64327135043605)) (lf 13946306040904549089338) (lf 7600896323561772761134))) (node (node (node (lf 22541666230281) (lf 9372062998708729348180) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107381) (lf 1125976880844193804) (lf 12685107381) (lf 12685107381)) (lf 138003676356763) (lf 3326251)) (node (node (lf 99516339626117) (lf 141297579278362) (lf 99516339626117) (lf 99516339626117)) (node (lf 5839118407) (lf 945837291111497748) (lf 5839118407) (lf 5839118407)) (lf 62129453998121) (lf 3211639)) (node (node (lf 14966841503) (lf 1157559258746617938) (lf 14966841503) (lf 14966841503)) (node (lf 131405532717255) (lf 1071964470836232230) (lf 131405532717255) (lf 131405532717255)) (lf 1675405039931916340) (lf 9371702679952213475356)) (node (node (lf 11879653521) (lf 127550328455176) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206549) (lf 7748542345840383574084) (lf 134705007206549) (lf 134705007206549)) (lf 16980599029) (lf 9150539919346505515054))) (node (node (node (lf 1207006484530069517) (lf 17247289352) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12819325111) (lf 882783596853903374) (lf 12819325111) (lf 12819325111)) (lf 8389369933) (lf 3547567)) (node (node (lf 10330573028833030774792) (lf 108860308766758) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 128107132035271) (lf 1098962979258679322) (lf 128107132035271) (lf 128107132035271)) (lf 8255266859) (lf 3506557)) (node (node (lf 12081004676) (lf 76968632614920) (lf 12081004676) (lf 12081004676)) (node (lf 7583965257) (lf 1126010965704917030) (lf 7583965257) (lf 7583965257)) (lf 140204444672183) (lf 9372026940224896368670)) (node (node (lf 16443220149) (lf 108856349179912) (lf 16443220149) (lf 16443220149)) (node (lf 14564384967) (lf 9224317903835385970762) (lf 14564384967) (lf 14564384967)) (lf 9445881521099734106334) (lf 9150566944242804670516))) (node (node (node (lf 25840603766799) (lf 141296639721484) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564849) (lf 891790796242960398) (lf 1564849) (lf 1564849)) (lf 8523604047) (lf 3277139)) (node (node (lf 102814874558603) (lf 141303216980010) (lf 102814874558603) (lf 102814874558603)) (node (lf 120410416439435) (lf 7453376403172240179226) (lf 120410416439435) (lf 120410416439435)) (lf 69826438324271) (lf 1135017070347386952)) (node (node (lf 1417261) (lf 909805195020582920) (lf 1417261) (lf 1417261)) (node (lf 185823505580115) (lf 891820483057057834) (lf 185823505580115) (lf 185823505580115)) (lf 9445854497302812229816) (lf 9371927866530652176424)) (node (node (lf 12416639157) (lf 1098987168514752520) (lf 12416639157) (lf 12416639157)) (lf 5973385241) (lf 3318163) (lf 9150666024534118629430)))) (node (node (node (node (lf 13221601413) (lf 9150512912042392404040) (lf 13221601413) (lf 13221601413)) (node (lf 137451705696443) (lf 76969169698828) (lf 137451705696443) (lf 137451705696443)) (lf 67626072629275) (lf 3473693)) (node (node (lf 936845490254913678) (lf 1125977980355747854) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 178125984563269) (lf 8781596013080202592270) (lf 178125984563269) (lf 178125984563269)) (lf 1810641) (lf 3309929)) (node (node (lf 8117414157133615890572) (lf 1157536168196784198) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1695823) (lf 108856349179942) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 9372026932528314974224)) (node (node (lf 3288719405) (lf 909811792090447880) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771155) (lf 909835981346619442) (lf 134704738771155) (lf 134704738771155)) (lf 140204578857147) (lf 9371783754641110941742))) (node (node (node (lf 9597722763) (lf 9298276025712291807322) (lf 9597722763) (lf 9597722763)) (node (lf 12685058205) (lf 7748524300655548481548) (lf 12685058205) (lf 12685058205)) (lf 138003407790235) (lf 3277107)) (node (node (lf 954848893111279748) (lf 1157552657918656538) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 113263121064130) (lf 891794094777778196) (lf 113263121064130) (lf 113263121064130)) (lf 1621361843598065704) (lf 3424633)) (node (node (lf 270361) (lf 1157560359734657128) (lf 270361) (lf 270361)) (node (lf 131405532717199) (lf 909835981346619430) (lf 131405532717199) (lf 131405532717199)) (lf 1135043461982863572) (lf 8043618171436002656284)) (node (node (lf 168228903354419) (lf 137447141064712) (lf 168228903354419) (lf 168228903354419)) (node (lf 9003002018649834406036) (lf 7748542346939895201862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445872513900345000124) (lf 9371909855430677545006))) (node (node (node (lf 112710479093899) (lf 141300532297736) (lf 112710479093899) (lf 112710479093899)) (node (lf 12819292335) (lf 1044913185855160334) (lf 12819292335) (lf 12819292335)) (lf 14832853197) (lf 3293509)) (node (node (lf 972878685320454292) (lf 141300800765990) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8560262142083443769540) (lf 882790193923702810) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980222125) (lf 963877532305375248)) (node (node (lf 1384489) (lf 909804095508938760) (lf 1384489) (lf 1384489)) (node (lf 14027448521) (lf 1108000964973576230) (lf 14027448521) (lf 14027448521)) (lf 1144050661371822262) (lf 9150368779262130241576)) (node (node (lf 65424767508531) (lf 134148203626504) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164807) (lf 9224471030620763357266) (lf 135804116164807) (lf 135804116164807)) (lf 2105473) (lf 9372062981116543303732))) (node (node (node (lf 113810124955787) (lf 1157559254048997388) (lf 113810124955787) (lf 113810124955787)) (node (lf 1548465) (lf 1125977980355887118) (lf 1548465) (lf 1548465)) (lf 17114587355) (lf 3424597)) (node (node (lf 981886983952629915) (lf 141300398063666) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 981897982089117834) (lf 9224263834251578359834) (lf 981897982089117834) (lf 981897982089117834)) (lf 139654084813006) (lf 1144052856904466556)) (node (node (lf 12684992653) (lf 1098956382188716040) (lf 12684992653) (lf 12684992653)) (node (lf 133605361361107) (lf 945864778902454314) (lf 133605361361107) (lf 133605361361107)) (lf 69827377979499) (lf 7822338316140471222316)) (node (node (lf 12416622761) (lf 1044946171204288520) (lf 12416622761) (lf 12416622761)) (lf 14564384981) (lf 3482023) (lf 9372080996614564446262)))) (node (node (node (node (lf 122889) (lf 8855401038958056620110) (lf 122889) (lf 122889)) (node (lf 137451705688218) (lf 945832893064986636) (lf 137451705688218) (lf 137451705688218)) (lf 121510733439131) (lf 3522847)) (node (node (lf 46731190542357) (lf 81372517810196) (lf 46731190542357) (lf 46731190542357)) (node (lf 112713432342661) (lf 9076870019049658892302) (lf 112713432342661) (lf 112713432342661)) (lf 2105553) (lf 3408241)) (node (node (lf 10551960982613844549646) (lf 1157562556476244038) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 61028197556239) (lf 130849266090022) (lf 61028197556239) (lf 61028197556239)) (lf 1126035163149394130) (lf 9371702677753190219800)) (node (node (lf 7583703057) (lf 1107970178647539720) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 1044946171204288562) (lf 134704470319301) (lf 134704470319301)) (lf 1144052860663513274) (lf 9371846805035894243374))) (node (node (node (lf 13624270987) (lf 9372081028500401651824) (lf 13624270987) (lf 13624270987)) (node (lf 9298010295745849426076) (lf 693632410490978318) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9224371956933029609626) (lf 3424565)) (node (node (lf 14429708441) (lf 1157562553523453978) (lf 14429708441) (lf 14429708441)) (node (lf 57729259987013) (lf 84665214222362) (lf 57729259987013) (lf 57729259987013)) (lf 136355549880520) (lf 3244411)) (node (node (lf 1319065) (lf 1157562559160598638) (lf 1319065) (lf 1319065)) (node (lf 8781650092566125297862) (lf 1098987168514752550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827109511255) (lf 9371873816738053865500)) (node (node (lf 33538661834773) (lf 111055640805384) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 9224281872839343685702) (lf 1761367) (lf 1761367)) (lf 115457138711704186097745982) (lf 9371927869829187059758))) (node (node (node (lf 112710479093893) (lf 141303216979976) (lf 112710479093893) (lf 112710479093893)) (node (lf 17114325167) (lf 1125977980355788814) (lf 17114325167) (lf 17114325167)) (lf 16980353237) (lf 3195211)) (node (node (lf 50031738724379) (lf 141304022384678) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 1107970178647670810) (lf 1663051) (lf 1663051)) (lf 138554572898476) (lf 954870333855924252)) (node (node (lf 15637815465) (lf 1125976880843948040) (lf 15637815465) (lf 15637815465)) (node (lf 16174948557) (lf 1126030756914511910) (lf 16174948557) (lf 16174948557)) (lf 66528440393833) (lf 8043618178033072422952)) (node (node (lf 16577454263) (lf 945863679390810120) (lf 16577454263) (lf 16577454263)) (lf 14967038151) (lf 1056881) (lf 7896134305132256542774))) (node (node (node (lf 927828394321764490) (lf 78073982926862) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2105529) (lf 9076680867865308987406) (lf 2105529) (lf 2105529)) (lf 17114587343) (lf 3375457)) (node (node (lf 15944730714125) (lf 141303216980018) (lf 15944730714125) (lf 15944730714125)) (node (lf 51132458639373) (lf 9224480007033692536858) (lf 51132458639373) (lf 51132458639373)) (lf 139654017433774) (lf 7822203192758487072784)) (node (node (lf 61026184060971) (lf 81366410756104) (lf 61026184060971) (lf 61026184060971)) (node (lf 1089990970954113218) (lf 945866977925742634) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 68727732002875) (lf 7379517380278345973806)) (node (node (lf 16711622825) (lf 1126010965704917000) (lf 16711622825) (lf 16711622825)) (lf 14564368585) (lf 3244301) (lf 9371909862027747311674)))) (node (node (node (node (lf 581647) (lf 9372026966613175435342) (lf 581647) (lf 581647)) (node (lf 8389107765) (lf 1107962482066243596) (lf 8389107765) (lf 8389107765)) (lf 122610245066955) (lf 3195179)) (node (node (lf 86321931657349) (lf 1157559254585868308) (lf 86321931657349) (lf 86321931657349)) (node (lf 954875284410613892) (lf 81367216209940) (lf 954875284410613892) (lf 954875284410613892)) (lf 1982658) (lf 3506545)) (node (node (lf 105014032031887) (lf 1157559258209747018) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912858300559) (lf 891820483057057830) (lf 114912858300559) (lf 114912858300559)) (lf 66528305913909) (lf 9372026936926361485336)) (node (node (lf 16174686383) (lf 107756703236104) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 1126010965704917042) (lf 119311307415701) (lf 119311307415701)) (lf 14020102025499227619420) (lf 9298086850338686091310))) (node (node (node (lf 24740957921293) (lf 141297176444936) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309039) (lf 9002704740385986658318) (lf 4228309039) (lf 4228309039)) (lf 6241869901) (lf 3408193)) (node (node (lf 14362591384) (lf 107760797122598) (lf 14362591384) (lf 14362591384)) (node (lf 57729259970569) (lf 909811792090546202) (lf 57729259970569) (lf 57729259970569)) (lf 8255299691) (lf 3375485)) (node (node (lf 12148121733) (lf 639588113840177160) (lf 12148121733) (lf 12148121733)) (node (lf 5436465229) (lf 1044946171204288550) (lf 5436465229) (lf 5436465229)) (lf 1684415537923154006) (lf 9372080982320913285148)) (node (node (lf 11363716799950966136852) (lf 134148203560968) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441748167) (lf 9076843028238220197958) (lf 119311441748167) (lf 119311441748167)) (lf 140204578824415) (lf 9372080992216517935150))) (node (node (node (lf 7526974222789667537028) (lf 1157503178955145228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 466993) (lf 945833992576647182) (lf 466993) (lf 466993)) (lf 6376087639) (lf 3342667)) (node (node (lf 1270064576834289691) (lf 141300532297770) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1486246157188972619) (lf 1125984577425653786) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 62129856929839) (lf 1135014319756378152)) (node (node (lf 10994736881380318609451) (lf 78068144259080) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 16174948497) (lf 115454224252970) (lf 16174948497) (lf 16174948497)) (lf 136905775554793) (lf 8855364989270316662824)) (node (node (lf 8120639541) (lf 1126007667169984520) (lf 8120639541) (lf 8120639541)) (lf 5973401673) (lf 2105585) (lf 8855401025763917086774))) (node (node (node (lf 9346855575561) (lf 882794047180668942) (lf 9346855575561) (lf 9346855575561)) (node (lf 1614019) (lf 8560181040999756775438) (lf 1614019) (lf 1614019)) (lf 761945) (lf 3162467)) (node (node (lf 103914386186389) (lf 1157533969039278148) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758980293) (lf 111055640805414) (lf 13758980293) (lf 13758980293)) (lf 13577380161131920359472) (lf 7822338300747308433424)) (node (node (lf 61026049777679) (lf 891794094777597960) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 1126010965704917034) (lf 64327135158341) (lf 64327135158341)) (lf 69827243499579) (lf 8855256906177794457646)) (node (node (lf 34638576115755) (lf 1126030756914511880) (lf 34638576115755) (lf 34638576115755)) (lf 14564270233) (lf 3326229) (lf 9371927876426256826426))))) (node (node (node (node (node (lf 13020250244) (lf 9372062984415078187066) (lf 13020250244) (lf 13020250244)) (node (lf 138001394393243) (lf 693631310979350540) (lf 138001394393243) (lf 138001394393243)) (lf 67626072694859) (lf 3326235)) (node (node (lf 82209907429036952849055752) (lf 1157555955648282638) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 46734412161093) (lf 9002920913168100835342) (lf 46734412161093) (lf 46734412161093)) (lf 1827025) (lf 3342691)) (node (node (lf 8117288054694580748428) (lf 1157559257807093828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758931085) (lf 135247849406502) (lf 13758931085) (lf 13758931085)) (lf 9445818464106941382832) (lf 9150566924451595370512)) (node (node (lf 130854635831471) (lf 84665750994952) (lf 130854635831471) (lf 130854635831471)) (node (lf 102762974726248130400632852) (lf 1126030756914511914) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204713140467) (lf 8043618181331607306286))) (node (node (node (lf 40133852274697) (lf 9372026971011221946454) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685107373) (lf 891789696731332620) (lf 12685107373) (lf 12685107373)) (lf 138003407855819) (lf 3457327)) (node (node (lf 117108525670533) (lf 141297579343898) (lf 117108525670533) (lf 117108525670533)) (node (lf 1468220762757857351) (lf 1098959680723795988) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 66527500509225) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 1157560358258262098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113813078204559) (lf 1098986069003108390) (lf 113813078204559) (lf 113813078204559)) (lf 1675407238955171892) (lf 7822203199355556839452)) (node (node (lf 16174686377) (lf 130849265991688) (lf 16174686377) (lf 16174686377)) (node (lf 134704470204565) (lf 9224281871739832057924) (lf 134704470204565) (lf 134704470204565)) (lf 139105067245789) (lf 9298113871936450363438))) (node (node (node (lf 1207006484530167821) (lf 17247322120) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819325103) (lf 891790796242862094) (lf 12819325103) (lf 12819325103)) (lf 6241755165) (lf 3178821)) (node (node (lf 84628054252200188107194376) (lf 141300532297766) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128107668906183) (lf 1107970178647638042) (lf 128107668906183) (lf 128107668906183)) (lf 7181262891) (lf 3539325)) (node (node (lf 30239724216359) (lf 76969169485832) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416017) (lf 1044950569250865190) (lf 5436416017) (lf 5436416017)) (lf 140204310421719) (lf 7379481348182792060968)) (node (node (lf 16443154581) (lf 111055640870920) (lf 16443154581) (lf 16443154581)) (node (lf 122609976631495) (lf 9076870052035007725642) (lf 122609976631495) (lf 122609976631495)) (lf 9445881521099733975230) (lf 9298140896832749518900))) (node (node (node (lf 43432789811215) (lf 141296639754252) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564833) (lf 909805195020877838) (lf 1564833) (lf 1564833)) (lf 6375989279) (lf 3293523)) (node (node (lf 120409073901723) (lf 141303619682346) (lf 120409073901723) (lf 120409073901723)) (node (lf 981897982156300482) (lf 7748524308352129875994) (lf 981897982156300482) (lf 981897982156300482)) (lf 69826438094895) (lf 1135020368882270286)) (node (node (lf 33538124898317) (lf 945833992576417800) (lf 33538124898317) (lf 33538124898317)) (node (lf 185823505596499) (lf 945863679390810154) (lf 185823505596499) (lf 185823505596499)) (lf 9445854497302006923448) (lf 9372026945722454507560)) (node (node (lf 12416639145) (lf 1107994367903711240) (lf 12416639145) (lf 12416639145)) (lf 8120901705) (lf 3350935) (lf 9298239977124063477814)))) (node (node (node (node (lf 1220741) (lf 9371873840927309676616) (lf 1220741) (lf 1220741)) (node (lf 1126004373065261210) (lf 882782497342275596) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 104576584825608357357895706) (lf 3490077)) (node (node (lf 936845490254913676) (lf 1157562552718147598) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 178126521434181) (lf 9076743918260092289038) (lf 178126521434181) (lf 178126521434181)) (lf 2105565) (lf 3211631)) (node (node (lf 1302559) (lf 1157552660871446598) (lf 1302559) (lf 1302559)) (node (lf 61028197556295) (lf 111055640870950) (lf 61028197556295) (lf 61028197556295)) (lf 16846348531) (lf 9372062961325334003728)) (node (node (lf 3288702993) (lf 945840589646282760) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530389) (lf 945864778902454322) (lf 119311307530389) (lf 119311307530389)) (lf 140204578660539) (lf 7600959373956556062766))) (node (node (node (lf 10403029131) (lf 9372063002007264231514) (lf 10403029131) (lf 10403029131)) (node (lf 16980091061) (lf 9224317869750525509644) (lf 16980091061) (lf 16980091061)) (lf 9224371956933029675210) (lf 3309875)) (node (node (lf 954862087250813060) (lf 1157555956453589018) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 117661167575234) (lf 945837291111530516) (lf 117661167575234) (lf 117661167575234)) (lf 136905372803241) (lf 3449251)) (node (node (lf 270353) (lf 1157562558757945448) (lf 270353) (lf 270353)) (node (lf 131406606491847) (lf 945864778902454310) (lf 131406606491847) (lf 131406606491847)) (lf 1135043461982863540) (lf 9371783744745506291740)) (node (node (lf 168229171789875) (lf 3355787272) (lf 168229171789875) (lf 168229171789875)) (node (lf 9002984002601856041108) (lf 8560199086184591867974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087) (lf 8855419035764380090414))) (node (node (node (lf 112711552835723) (lf 141300800765960) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819292319) (lf 1071934784022036494) (lf 12819292319) (lf 12819292319)) (lf 16980353243) (lf 3342661)) (node (node (lf 1269787) (lf 141302814277670) (lf 1269787) (lf 1269787)) (node (lf 972891882211819716) (lf 891797393312661530) (lf 972891882211819716) (lf 972891882211819716)) (lf 16913400012) (lf 1135014318145765392)) (node (node (lf 57727112241161) (lf 945832893064773640) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 1126015363751493670) (lf 16174948559) (lf 16174948559)) (lf 1117028513516011702) (lf 9297942731852075089960)) (node (node (lf 65425170161715) (lf 137447141163016) (lf 65425170161715) (lf 65425170161715)) (lf 14430134471) (lf 1056895) (lf 9371783759039157452854))) (node (node (node (lf 113811198697611) (lf 1157562552583929868) (lf 113811198697611) (lf 113811198697611)) (node (lf 2105533) (lf 8560172033800502018062) (lf 2105533) (lf 2105533)) (lf 14967070879) (lf 3391835)) (node (node (lf 981886983818403978) (lf 141300800766002) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1679437) (lf 9224317877447106904090) (lf 1679437) (lf 1679437)) (lf 139654084812974) (lf 7822122127965194256400)) (node (node (lf 1548461) (lf 1107963581577674760) (lf 1548461) (lf 1548461)) (node (lf 981902380739748034) (lf 1071965570347876394) (lf 981902380739748034) (lf 981902380739748034)) (lf 69827377979483) (lf 9372026947921477763116)) (node (node (lf 12416622745) (lf 1071967769371164680) (lf 12416622745) (lf 12416622745)) (lf 14564384969) (lf 3514795) (lf 9371846811632964010042)))) (node (node (node (node (lf 319497) (lf 9371927887421373104206) (lf 319497) (lf 319497)) (node (lf 4094124085) (lf 1044912086343532556) (lf 4094124085) (lf 4094124085)) (lf 138003542139083) (lf 3227943)) (node (node (lf 46732801187861) (lf 141297176592404) (lf 46732801187861) (lf 46732801187861)) (node (lf 954875284611965122) (lf 9224443971639603740686) (lf 954875284611965122) (lf 954875284611965122)) (lf 9445732885817342951584) (lf 3441009)) (node (node (lf 10671579279) (lf 1157540566511796298) (lf 10671579279) (lf 10671579279)) (node (lf 61028197523471) (lf 134148203626534) (lf 61028197523471) (lf 61028197523471)) (lf 2007157) (lf 9371765728147973521432)) (node (node (lf 11879702701) (lf 1125984577425457160) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1071967769371164722) (lf 117112149942421) (lf 117112149942421)) (lf 1144052860663316666) (lf 7822347324439237607470))) (node (node (node (lf 13624369291) (lf 9372081032898448162936) (lf 13624369291) (lf 13624369291)) (node (lf 4228341815) (lf 7231817309306648477710) (lf 4228341815) (lf 4228341815)) (lf 9224362949183415074970) (lf 3359031)) (node (node (lf 14429905049) (lf 10804871206) (lf 14429905049) (lf 14429905049)) (node (lf 40136939708425) (lf 84665751093274) (lf 40136939708425) (lf 40136939708425)) (lf 136355549880488) (lf 3277179)) (node (node (lf 1319057) (lf 1157560360539963508) (lf 1319057) (lf 1319057)) (node (lf 8191291231262545068174) (lf 1107994367903711270) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827109511223) (lf 9371927859933582409756)) (node (node (lf 64325524299827) (lf 115454224187400) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426915254355) (lf 9224317901636362715206) (lf 65426915254355) (lf 65426915254355)) (lf 140204578889967) (lf 9150666020136072118318))) (node (node (node (lf 112711552835717) (lf 141303619682312) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114325151) (lf 78068681359374) (lf 17114325151) (lf 17114325151)) (lf 14832803997) (lf 3244363)) (node (node (lf 50031738740763) (lf 10804936746) (lf 50031738740763) (lf 50031738740763)) (node (lf 50033081294923) (lf 1125984577425588250) (lf 50033081294923) (lf 50033081294923)) (lf 16913105068) (lf 963877533110681628)) (node (node (lf 15637881001) (lf 666610811518697480) (lf 15637881001) (lf 15637881001)) (node (lf 14027432081) (lf 1126034055449444390) (lf 14027432081) (lf 14027432081)) (lf 66528306077753) (lf 9297996775047603634216)) (node (node (lf 135252682408119) (lf 1071964470836232200) (lf 135252682408119) (lf 135252682408119)) (lf 16577650887) (lf 2105599) (lf 8855364996966898057270))) (node (node (node (lf 927837190414786698) (lf 141296773939214) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 2105521) (lf 9224254820455253835790) (lf 2105521) (lf 2105521)) (lf 14966972575) (lf 3408225)) (node (node (lf 85837127663781805736280084) (lf 141303619682354) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912724082885) (lf 3355787302) (lf 114912724082885) (lf 114912724082885)) (lf 1974385) (lf 9371765723749927010320)) (node (node (lf 25841409253391) (lf 81366679191560) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1071967769371164714) (lf 1744981) (lf 1744981)) (lf 68727731871803) (lf 7600878309163263246382)) (node (node (lf 16711622809) (lf 1071972167417741320) (lf 16711622809) (lf 16711622809)) (lf 16711885013) (lf 3326221) (lf 8855419042361449857082)))) (node (node (node (node (lf 581671) (lf 9372062995410194464846) (lf 581671) (lf 581671)) (node (lf 4094009373) (lf 1125976880844161036) (lf 4094009373) (lf 4094009373)) (lf 138003676356819) (lf 3244331)) (node (node (lf 99516339658901) (lf 1157562553120800788) (lf 99516339658901) (lf 99516339658901)) (node (lf 1630279) (lf 882786895388786708) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3178869)) (node (node (lf 122606218076303) (lf 1157560357721391178) (lf 122606218076303) (lf 122606218076303)) (node (lf 131405666967751) (lf 909834881834975270) (lf 131405666967751) (lf 131405666967751)) (lf 68727329169461) (lf 9372062965723380514840)) (node (node (lf 11879686313) (lf 108856349081608) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771093) (lf 1071972167417741362) (lf 134704738771093) (lf 134704738771093)) (lf 114852675792889672658288700) (lf 9371873826633658515502))) (node (node (node (lf 42334217707533) (lf 2550407176) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228309023) (lf 9224065669270903930894) (lf 4228309023) (lf 4228309023)) (lf 8389369947) (lf 3473729)) (node (node (lf 14362787992) (lf 141300398063654) (lf 14362787992) (lf 14362787992)) (node (lf 114912455614661) (lf 945840589646381082) (lf 114912455614661) (lf 114912455614661)) (lf 7449960523) (lf 3391869)) (node (node (lf 12081004712) (lf 666609712007053320) (lf 12081004712) (lf 12081004712)) (node (lf 7583965263) (lf 1071967769371164710) (lf 7583965263) (lf 7583965263)) (lf 1684415537923153974) (lf 8855256897381701435422)) (node (node (lf 12416622741) (lf 135247849406472) (lf 12416622741) (lf 12416622741)) (node (lf 135804250415315) (lf 9003083073541012045894) (lf 135804250415315) (lf 135804250415315)) (lf 140204578824383) (lf 9371765743541136310324))) (node (node (node (lf 7527046280383705464964) (lf 1157509776025010188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96718788214909369626001440) (lf 1071934784022069262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523604059) (lf 3162451)) (node (node (lf 87421711769739) (lf 141300800765994) (lf 87421711769739) (lf 87421711769739)) (node (lf 120410416455883) (lf 7453367395972985421850) (lf 120410416455883) (lf 120410416455883)) (lf 69826572574799) (lf 963877534184423468)) (node (node (lf 1342130966160048171) (lf 78068681129992) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1728595) (lf 130849266090026) (lf 1728595) (lf 1728595)) (lf 136905775554777) (lf 9150512894450206359592)) (node (node (lf 3825541145) (lf 909835981346619400) (lf 3825541145) (lf 3825541145)) (lf 8120901719) (lf 3187075) (lf 9371909859828724056118))) (node (node (node (lf 26939175854093) (lf 1157532865903755278) (lf 26939175854093) (lf 26939175854093)) (node (lf 1630403) (lf 9002902898769591320590) (lf 1630403) (lf 1630403)) (lf 729169) (lf 3195235)) (node (node (lf 121506572230805) (lf 1157536168062566468) (lf 121506572230805) (lf 121506572230805)) (node (lf 14832738507) (lf 115454224187430) (lf 14832738507) (lf 14832738507)) (lf 16175194345) (lf 9150503874056812068880)) (node (node (lf 91277957943850287122137102) (lf 909808493555515400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 1098993765584617514) (lf 46734814781461) (lf 46734814781461)) (lf 67627146502203) (lf 9150404811357684154414)) (node (node (lf 32439015923739) (lf 1108019656671526920) (lf 32439015923739) (lf 32439015923739)) (lf 16711884953) (lf 3408153) (lf 9150666026733141884986))))))
set_option maxRecDepth 524288 in
private def p21077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efa02cc36b0bba176426784d10bae123c13c826f0ea61b8c395805902191b8e04b85d70bb61fac2ec87ed0b9a124c13c82750d5e078c37147538bae176c3f585d90fda124c24785170a320eb43ed46af844611242ad85a30d5618ce36086be86d718cc1b580910bae1abc3a985db0fd6078404b85cd092609e413a8c7b0ab60fac371c0cd0e2d18ce1b580910bb2175c2ed87eb0fda09d413785170a3607243df436b8bae176c3f586af0ea607841af85dd0bb2133c26880970fda1734249827904ea18cc3ed8c7b06d6156c28d87bf0dc61f7c37b80250e2e028c06647df892a09e413b89388dc717742ed84b710a50dae2e685d90bae1fb42ed87eb012e0d7c357875303c218cc3ed86e307be1f7c1b5849c98f7175c2ee87e90326176426784d1012e173424a827904ee1ab42f5869709fa0d2437b893980a6023a319c51907c6110c2ad83870c661aaa3e7c5db0bba12da326c6730c991abe2ee85d909a2175c2ed87eb0fda1b8c13782690d5e127428981390f7e146c49c87ce8d5f143424e43898d5e1b0a04bc5d70bba1fa42ed87eb09421f4425187530bb21fb42e6848f04f209bc26884cf02721efc28d821d18f60a1418382930fb60f8c22185a30d8617ac33683890122025c086872a98f3125463c4c7b8bae176c3f585dd0fd212843e88495093e31e624982d298ef24bc48c840712451f3e10687ce98eb03542bb88b4927324e4473820111ed31ce1468c718932191c358867c98df112411180f718db183c2f786c50b4531a601980f09803045c075468185e2300230fc3cf18bd17860af861f0bc21a046344c6b8066001a634c4c70931319e0b28bd698cb17742ec84ce98c7175c23a849698c308f40ec825e98bf09fc1584c5d84d2122409340e581ca001a628cc510861316e285849c98b30fd41d64c578526114c1854c558896113414e4c5389822f5e24c8bd702bd0cde1a68337092d31461b783710a2610d2627c27d0535085e10b825e866f0b0419b4c4d84fe001a364c02f00b519ee2f8867a835708dc0d5466b8266116c02c810a8c671b0433542178c761b2c36441bb85be10c20d5c21703b206ac12f86330375312e0de825f0c6718cc360863c98930374623c6630c031a9c3004c45896615a2621c50f0939225e14982d29127224c44b827a91af236446b827a916f22dc45c827a988309141054c3f8d2618825fecbfd02c130f632b8662987718145f5c6730d711a6614082ec855709fc15544fb8baa13ec12f86990d3618fa418c6a70d6920865fe82da9037071c0a2467f8cfe12622bfc5dd0bb2175c41084e1103515ee0bc817d10f115e624a827904ee014c045456d8bb2175c2b685750af615fc41845738a222faa2b6c5d90bae15b43fe8573101115b62bc856d0ff519463398650987305dc0b14c37861a2fd22f3c5e70c4930ae2638c0385ba2ff40b14881879e03022f1c5e30bba175c27682690bb2175c1378c030bc630ac1968325110130ae13485d90bae123c244826f185610c261ac00f000d30ae2898c2a984b17742eb84ec8caf1a9c32b45e38bb2175c13782690bc6300e105859691f30df43ea45e589822f922f1cc350bca123c61284010bb6175c249827704ea09a40c38c030a16143c1d488f903ae23c447a88f711b223b40bc837d0bc61ea429b87a4986b123c2448c25086230ce2ee85d90ffd30c61be8c2f86ca30b61488bdb97de197a498c011000d17ee35885fa922703d406d47d789ce13843eb48b3876a0d9a428c51b0a321f760d78c2706c9199e33986668d071a0c24c47d589320d94341c6830ccb1a4c33245e5984a300c285850f0b22179400b88508f070b0c25a45e584d209d40eb848f091210c414084010bba17642f287831262133c17782df05fa241c45989370bba175c249848907b2244c1dd87dd0fbe137c3ea48b397b60d9c32f85df0c8e0a3415982ac8f07123c24484310bca09a413a81d711661e0c3e9c01710a91e0e20085dd0bb2124c247827704d2061c2f184cf05be0bf41d488db06fa1f4a2f1c5db0bae13040bc84990f061dfc34185350bc619941b348b3926622cc47484c103fe303a2f2c1d1116617940ff88e88fff0bf426745e583a224dc49984010bba176c2eb8c2d06ca199433385e30bca1a0c31781af185e201c3ff84db093130be2ee85d90bae146c24c880909b62002616c28106ee0df44848013053a0b8c0034c038bb2175c6014c2b84161652614c3670362309e33386730c5d30962ec85d70a26300e601859498470744607c499181e06c2610c00f01611f4e3e9877909c61f6260fc0f50135220600d801f110130760e881b098371a0c24c4c19981e126260bc6b10be530565ea8656982706e4608c499035e303e3418c0d8d2618b2605cbd902c130261778bf8980f12fc26088de980b14ec3dd4bf597ea0b72601c26f04d2082a600c2db17ff2fc41464bfd8c462fee339865a97f32fd416d4bf7801a2fa25e8c4c117a12fd65f0865697e70b6c1488bf18ca62fbe358864697db176c2eb83cd0a952fae2ed85d707a2152a5f4c02d000d2f9e00f88dc97cb12645eb816297c71a9c30f4be18bc22f7e34084988ee3176c2ec87710f36146c3ce4bdd879e0dd25edc3b505612f465e88bd989322f5e30f8bd58d4e1a025e9c1790982058a5e8c17902c52f3e47181791255) (ReplayFast.packedGroup 6 0x9bc0158739021600cc02540838092175c2ee802b0e7209bc2478279021a1bac04e8006810309bc024848f04f2175c2ee802b0e7204342ec88350bb620cc28c851b10e101fe09580c708fe03da025c6eb000d00ae02585e90c1217642eb85dd106a112409580490bb620cc24a827904ee023c3868085104602dc28b851b0f9602043a9803d0ede04e403f88110056028c059407f8bae177424a804b0bd231940428823092601fc44b40818bba175c04288230c12124c2478091010602041d940b78bba175c02585e90d7e176441a8223089217342d140838bae177413c827509260244066871d01261f2c24a82770092023c38688110056020c09c803d0edd02ce2eb85dd092a09dc13c8049011e1c342498275019a20f4013871c810b175c2ee86bf0bb220d411184490bb620cc2e685190b45020e2eb85dd092a09dc13c8049011e1c342ec883504461124095849304ea03e441c8091004e033438e407f8102175c2ee849504ee09e4024808f0e1a012c2f486bf0c12176441a82230892176c41985cd09260b3c25b807f007a1dbc09c87170f9501fe0958493091e09e413a80f9012203341d583b3079e12ec05f404b8bae177409580490bb620cc2e684950926123c13c82770bfe1aac025871d07d6078c06280c30122025404788230e1a009c408808105a601fc1d940818526319203fc517093e156a025c0490bae177424a827904ee1efc2eb85db0bba20cc05b882707be19dc30985d9106a112409580490b9a012c12c81db00b202cc3a284630902045404280811071012e35585d70bba012c3e585db106602dc41383df010619dc31e86130bb220d41118449025601242e6826f04d2097c03f881d0ab214e402c80b30e8a118c11c84811006082c06781bd0222021441c40838bba175c04140b78bae177402587cb0c7a176441a8223025601242ed88330b9a125413c8277016a02dc3a2805903b608fc12f808f0e1a020e0c8818f0ece04e43b7407f892609e413a80cc809718f430985ff0bb2175c2ee8835044604ac02485db1066173424a827904ee0774108871d009611ec1ef8827016a02dc3a28059047e097c08a806301161c3403f808280cf0e9c033407f8bba175c12d807f022a02d43a240838bae17742ed883300960f7c413847b0bfe084438e81dd0c7a184c2ec8835044604ac02485cd016a02dc3a28059047e097c08a80831071012e2eb85dd0bb620cc2ff82110e3a124c13c82750096024406641bd8cee184c2ec85d70bba20d4224812b0092176c41985cd092a09e413b853900b202cc3a2846309020444031808101161c32025c5d70bb6177441981dd0bb220d428d85cd0d56156c2ff82110e3a19dc249827904ea012c066406780ce001a025c49f0bae176c2ee883303ba176441a851b0366088c224812b01e6012437585cd092a123c244827904ee023c3868c650f7220441a38481001e308400381bd00ce18d41cb85eb0c161b0c07b859f019e101402547b9892a124c1698011052602c2108c1dd02560fac04980c280cb176c2ec83950a1a14b2024c5dd0bae1bac0058049000d012e2b58433105501262ee85d90bae09e413b8269005a00bc108818518ba1ee43a280650e1a012c02484d4842317642eb85dd106a123c244826f04d200b4017803110ee178c1088435111e200c2bb882a920717742eb84ee90e3208c05487ca903b17642eb85dd106a176c41985190a36208c05187ca8d9705ec46846378d9618da033c5dd0bae1254247827904ee09bc18582e3006a00dc170882b0116042c62e881d0e1a1ce43a2806701a621c247ecbcf119d212646388dd02f224423f6c8db120a05e445f47eb806a001a3f1c5dd0bb20bbc2674753844603e238bc51b0ea511f623e87e28ceb17742ec84d08cdb128c38b45f98c2219d22f6c5ed0bf11846365861087130e2433645f38ca6177c2f980468fd309f43ed47e391fa240c15c88488fb7004414e46a58d661a923e8c5db0bb2175c284854b0a9a14bc1da81cb03660d8c61381ac8977176c2eb827504d2075c28483d70a950a8e151828e88fb11f415e84ba8f7f023c38644bb856e243a015c5dd0bb612ec2eb88330e3a1d9c40884a70056214a395c5dd0bb6125424982cf09691c5e01288528def176c2ec8493091e14bc299850d07551b8e01780068d5b074402c469598e20a4233ec67d093117be24c8c1505b111fe30486c10bfd11f64268849056a214a1f3c00b000d0dae2ee85db096909760188006825b00dc0034097809e001a02cc0970bae176c3f585dd0fd217643f685cd0926123c26884cf06d6016423e847f07c60f9c1f587db0fa21c5c14983a90756145c050872b0446168c35f85e90fbe1a5437b819509f901661b585dd0bb2133c2eb85db0fd61fb42e68493091e122402c809104ba145c28c851b0fb61efc1d480a301520bf438b872b025a112411185ef0bd2182435f80f70b42033c21887e308161a5e20689168bdf175c2ed87eb03c604b42ff80c284bb016404880970bae176c3f585dd0fd217643f685cd092a09e413b86970e5604ac22482230d5e168c12e86bf0d8a17a42f786950c1e13f407c83490076023c37b469780b217742ec84cf09a2025c2eb85db0fd61fa42e686e30ab61ab42f586970fbe1bdc0ca834909f91d4e10e85a28dc7078c0ee8717013e)) (q (ReplayFast.packedGroup 6 0x15622b6c5b10b09156e261840d05b915662c28be10d6913ee2ee85db09f514ae25184a50f2514a62ec85d70ea21d3c2b7874889f71edc3a584a70f2113ce134827503ae221c43b888b10f616c435644e7822e0302271c1df0bba175c3f884e10fe511fe0e58c0e88f718942c286390d75118e2ee85db0bae1e143c6878b0f121dcc29b84df126511863418366888713145f243e987d224421f5c4c70bb2175c3cf879d0ae215bc60143e9803e23421f2c75d0ebe12843ad43e38b6213a208ac5db0bae04521efc5dd0bb61e6c3cc84a10f1d045608a83df0a6e14d43bd43df8bae176c08a80590a721eb21a3c11700f50cf60b284d085c71acc347428b84ea09a40eb804b00b109e6343849884b715f42bb809c84b32f9c45b423f840a2f9211ccc6709a1087e26385ee843b0bbc2f74211856a0a320f1c82102c5078626385e083bf139c271802a83bb22bc206893483b710340dec4c317f106ae3c7880f09c2202a0c8c46d0b9504f623983d8822b1dfc60287aa82230d740d4808c821b0d4c226849681f314ac22a85ac81af04cc08640b587de11c41a6849680d304a419e8069090217e408a406b843a17440c68c6100d602d206ac4cd0fb5034e0078142817304ac10f803d01f102d62e884430a3e168a04ec0b5001602e4016809c81a3143c2ca40b58bb21774267849504ee09e404780d10172123c134830b006a02d41938077184a061a05ac5d70bb2125405a80d1817217642eb86ed04de09a40098007006600d41058809004e029605280b2818f17742ed8782818b002437140b98172031400b8876818b005405c40c3911222142aa888a817320ec00d8844816f14445f640b58bba176c24982cf102612d423e409d8bb2175c3768006812b04ac111844918da1d4a049c12b18dd009601286748103004c0034025804a09fc61a8080810b19e430740838a121272040c007027a004c37b406b8c6618f2032c27f064e0bb2024c27f0a1a2f72013c095004e080c10288d8804f23ac0ff88fa804b145c2eb848f04f209bc13480250216009c01a804904160294059809d0106020403580650e6e1cbc39180d70129019613782690416029405980850126019403f408384de09a4105848f04f2042c01585dd0bae05cc2798083016e1fcc271886b016a22ba05bc48f04de09e408582690416020c2ee85d702e613cc015809501aa205c271886b016b03d444d40838bba175c0b984f30056176439e87350e6e1cbc2718082813b09bc134820b006a029405980630bb2175c036806f0102027439e87230e6e1cbc2bb80d7116902ce2ec85d70b2d02962ec85d7091e122421a84310a26165204ec26f04d2082c2ec85d7013a165c042409d825617642eb85cd10121ff43a084490446168c230824101a61b1c08985f10c2902162eb8085012b229445a8201114d024e2eb87fd0e82034c45488ab080e22d2013c0270ce9022e01585db0bae201c2518758810b0354068874280ff1254247830b18c9009e012848f04de09e4085826904ee082c01c85dd0bb2133c17185d70b2e0b846128189010212ec02c8027028e22e4468817b10ed009e13782770976016401282690416175c01c85dd0bb2133c171859705c230940c4848f04f2042c04082ef1866059413f85db004e14cc1bb82ad056601fa013c49504ee09e404585d70272009c37940818bae0204394407f8fda0a2c32385df0c36052446a88a3117215b41028160804f09a41378025007217742ec84cf05c230942eb82e30416165c0e38139097601640158195069204bc247826f04f2042c13b827504d20624013807f0102021445180f5112502162ec85d7028e15ec3b2876b0eb2020e2bb8934810317642eb87bd0f6a31d43c6407f8bae2174432886710de217c0bb82050f1900960128c64804f00ac2ed85d90bae1cec39e872f0e4a1cd439481db043208dc25184e309f50096137848f04f200dc024810d092a09dc019808b019e000413f802b0bba176c2ec85d7091209a41858065004a315c040852f0a1612d4157842f041a03b405a80b900b2020c04284a1106e1f34387873b0e3e1124111809303b20fa4013807e810b00ac2eb85cd0df61cc438c87ef0f8204bc0ca80930355020e244848f085e125413b82790116175c434891910a62214491892f00fa101c38540818a52019e13f849c8097233c49681d111e5009624784950616019413782790092043428b827f0bb617642eb8493091209d413485330cea0a6c29681390586142c066842f041a012c0338837104a1c3c3b4871f0892088c1f28095004a077c03f406784f209d424980cd005617642eb85cd01060fac0f180670e2202043794083805617642eb85cd0e361c5439083e303c2020625186ae80cf00ac2ec85d70cda1d943b0876b0eb215dc04a889e809700ac2ed85d70e761c94378866d0e2501262ed85d9092a123c632830b074e071c299402b81020124015804b10d900ae63280490bae1774015873904de123c13c810d0bb21bac2ed8083010a019c29940858bae1774015873904de01242478279038e0432041c5db0bb202940538532809731942eb85dd092a09dc13c8049011e1c34040848f04de00ac39c810b021a1bac249885700fa222401980830e3a009c408804b00220c2c167832705da038c03a404b8bae177413c8049091e) (q (ReplayFast.packedGroup 6 0x11f60ef85dd0bb6175c3db84df0f750ad615a8493092a0b34481848908920cd423e81aa856b112448188e5120a246c488892b056a16cc2ee85d905de0bc426a817110d516ce2638c7289fb00c418082e8889313f422443e589f6077c1f241ab8bba175c0d581df0f22137c3ca44fd98661caa224c90307d217742ec84d1120630cc0b287e308920d2227cc2010cd9112622488dd1092314a224c449056a007c45f444984ee09d41378269003e22fc45b84c118e50d26487801910a5088e15a8c72832b06541a48223089204ac362869d0b42168c27c84fd0aae16cc12f41eb83d6159a432c107021608b4057485f891612141fc83f318a12176225843490af004c14c484584a6049a41ec1f3019920ee43e887f092d20e6289842b06e520de59a8835803226a2419c07b105f01d40cd808e9057005c4ea4829802e2742413c01713111cbe0ff872e904b0acc157482387e60332410cb0d103f00644cd481d942a00b4525481b940e00b451a481786ee10041b946ed8dda0512409c42b0e95204600f8b88901f0a0c371480d850631aa405c22b032e09ea404c0171389052e0e8814a900707440d647fd8aaa148a3fbc37d154d040608081c88c5b050c0a081b302ca06b4316815e8fe706cc0a147f1803226723dfc7b90f7e291a3f7c01713911f6e00b89e08f9b005c4c54217869e0ab2097c217025d1f2e0f681588f8310245ef84990cae199c35447bf84fa004c63547bd82ae07040a147b9802a267a3d6c7190f57188c31786b68f3f002c5f4470d8cba179c38686588f3b0d8c15983b5055d1e6e39e865c8f33260c0ff899a8f1f0f3c30f82af069a1e3a3c9c2ef05b51e3e157874b058e1d4a3c5c31f0e751dee2cc859504a206423b7c31f058a0ab23b5c1610ed318b40d7476783fe30723b2c3cf055d1d86186861e8ebf0b0c14c46af8aaa1aba34fc2b30d3d1d7628983728eb700644d14759803e252a3a9c413083e125a3a7c00d05311d361ca83708e97144c1ba46c38d860d9a3a4c2dd0e8f30f41b2474587020d8a3a1c565096d1d061bb83648e7b179c0af473b857e0ab239cc2c305591cde2cd85af0b2d1cd60bd815e8e6300644a142a7861e0a9a397c1d10cb51ca6186810f00f51c9616182ae8e4712e425a81f50e430fc42b2471f802a267238ec27d09391c6e1598377189d1c46388829a8e33004c3338bfb081219ac1b2871785de0ddc14e47158aaa149234dc69b09311c4e08b80728e230ddc1b1470f97be306c5f1870d981a1ada379c2070de51c2e18685ee8df706e40d646f786ae0232379c20904f516f62de84ec8de319dc314404580fa0112376c1b3035d1a7e34f82ac8d5319c416e83b50d511bae20482ad055e0c341da82dd187a19c2365c4090ce21b0e61e866a8d830ccc15645a78a16169c2cc46bf84fa001a35dc27d18b51ade0ff86b5835e0584359c1b302ca0512120c27f18b501a612080688d630acc15646af8a7a12a42d784f709d91aae009829c8d530c3462f46a78aaa0e0429246a184fe19e234fc30d05b11a6e33383628d2f004c0a24693987a0b6a348c51f035d1a3e01780fb01dd1a2e13f86e28d1310240ff82dd036218c432e467980161b8a339c40905b919c620483668b9f0e9c3f442ed806e0bb206ac27d01a916d62ed8c4481ef04ac07b412f8b9e16d2043c12f010d13f62ea84fc8b3f17442cf45a38ba2168a2cec5d10b3916862e885a089f3175427c46398cf219c2318c6390c61181e31c86068bfb18e42fe45f78c7217da302c6730c09189e34d86268cdf1b0433746878d261a82301c6930c0517d635385f48d0b1acc34546778d621a7a320c6b10d1112663428498890319dc240425f8c82097a31fc63f04bd04a613e8bf6822704a408941918bae064207cc5d901f10a6e009829a8d07003c40d467b84fa31522bfc35318ad04ce0ef857e811f04dc047408d826e0232084c13302110a6613e8298820f04cc083410b8266042a174c28105d1141e2ee8506853b09f414e437185060dc21b7c28306dd19ae26382da852f09f414b42af84fe0aba156c27f05590dce141837286eb0a0c1ba42e785020b9a066c13501990bae14082ea8ad3176c2b445cb8bae172a2b3c5db0acd15962ed85648ac7176c2b141278262049a2e4c5d70b91171e2eb85c68b8b175c2e245ad8bb216b2088c137022108c6118866a8cdb06c431681608c87097c240867b0c8518ee31d825e8c8b097c32286428cb706c40b1862d987e18b2323c11700e918f620084a6856309fc19982b0868f00cc1a34635987a0d9a312c49917aa1a421f1c4bd07c5186e48f83bb122d185600c88448c270a0c289849c8c1f176c2eb802b103e1284407460b8b0a2fac32d4541897a130c48d40d18bb2175c06844a7822e31a2252c5550a810f962ee83e5094a129c251880a894b17742ed8819094a2032176c42905d914de29b87768c1314643d445378bb6175c3cf85370f3517fe34986a88bf31a4c35b45f1804e118a27dc5db09f50f962ee85db07c90c5e18b85f1122114ae5ec8c3889f713ec295874d09421d1a0bec5f902ee05f447245f98d9622e218bc315062e24322f8c311123517ae2f58697115517ae2058407115117a62ed85d7005620bc251876489e713cc44745e18bba176401588290ae21fda0d5c5dd0bae06aa2efc4bd0b62) (ReplayFast.packedGroup 6 0x1f9202cc3e9014a17642ee84cf05de013c01282fd018e00ac0ef84e50bdd015e2ec85dd099e0fa402781df043900ae13a826903ae077c015828b00b2137402b80978bde247a02bc5550932306c33f8bfb0bfe1a1429e83b5055e0acc256814705b22332012c04b07d2025c0128509013a04544844025814a025c25d85090a1a142c02783e90bba1764267890305fa0c1c012848f091210bc26d80b7032a16c4469817900ad02de27082430bba176424a84890fce1f5c3f0833908be10fc2b780630b3a248435e84090c2222d408981170e7d025e2ec85dd099e012c48382fd123a0fa402781df05de025a04ec50b0a12242c2d88908809f012c2ec85dd099e02942ed85d70926123c027809d0f76030c10780b70a1204ec05285d7091e122417e80c7085e1ed463b80c70bb6175c3dd802b04ee09d40be420f8bb6175c02787bb0056012c052827704ea083c48480c702fa24b2107c5db0bae013c3dd802b0096029413b8275022a031c145817d894605643a8413b920e0ea43044115917e09d413481d70d5a23b2061c04f009609d4134850f0186075c45f88ed0d5a2422027c04b07d217742ed85d90926123c13a8269022a142c289850f03ae030c45f88ed12120ea448381d1009e1dfc28c8780818717642ee84cf014a031c17e850f0a160fa417784d104fe240c061891d097e08e447340c384ea09a40eb80c311a6233c09d88cc818705942ed85e30026030c477891f123207442aa877e8187125424484bf02fa31ac19c853708fa0c54061417d97ae23a209dc4bf0aaa11f42f741158096029424a8493091e122413a8269022a12ec27181d7016e317c157813b02fa22fc4768907041e0c9c00d883a841f2404247848911fe10bc203844882fb17642ee84cf014a09fc4818495091e1224137826905fa0a5419c842f18d6083c2f587870ae21eca09dc8d5002e216a08ac04b07d202942ee85db0bb204541da83d7079e0ae43bf877d0f02137c0be877712160aa4063813b0ee90456052804b0bb21774267827f1206176c2eb8495091e122413b827518be04542a882af121224ec469829505fa031c42c8159067224b40a78c6b086a14a215cc04b07d217642ee84cf014a123c24483b507ae0f3c26d81950b6205f448482fd123e10bc20387b2832b235449d81d111f505f61f484db009617642ee84cf091e12242d8856f12120bf421783670f5e199c231413b894224ba027c7d909c21de2025c04b050a17742ec84d1099e029413f85db0bae1734249848f04de09a402782d506020ae409d856b0a260ea40be82df05c20c9c2cb85790416033c61a80d705da1ea43d187a50f4e1c9c3d086f50882065422f8639081d0bb6176892506fe2272176c37d070a22620bec13b0a260ae4027804b07d209bc134817d0416164401b869882fb123c1428493075213ec059842d05da05f43c242ed85da0df447088f103fe22aa27dc5dd0bae1ea43d184df0f2d0bb647388f703fe22c209dc2b90bb21774267804f00961344052827f120613ec09d82ed0a6a15261eb8c5e82fb17742eb817d0f190bb628a826904fe09d40eb82ed0a6b0b8400342ed84de09a410682ed0be113ee0258285014a125424987cf09f61454169876489f731e4279c3d7055d138e2a483cf0a290ae602783e90bba176426884cf014a0ae401a83270fbe01da26dc9270b6224a215cc27704ea09bc134857b057222da02bc8eb0b6223a2027c0a5050a17642ee84cf092a123c18584d100ae013c626417d89be1e2204bc4bf0bdd012e14285dd0bb2134426780a504fe1254247804b0616015c04b404b8bb2177426785090a160a141f484d1014a240c24a84930096127c0be84b785a60ab20bec285093e09fc24a849305c20c9c279817d096e0b4c27d44b78276001a025c165009609bc134820d0bba176425d8059096e1dcc3be878109b615c413c873d11d512de02c85dd02fa1f5c19384f288c7136c24c404b84de09a4106827f0396012c3e7813b000e00dc170802709c6118a224c5db0bb2175c3da87b10f660fae2b8885087d3240c3e988d087bf19fc34284ac856b101c36140a5814a240c1f440a5814a04ce00f8614814b240c05285dd0bb612dc09984490e560fac25f849509120cd442483df05690fae1878317918e005c42642b982f605e443b42b591ba21241f58914826711244868019109d029622484951206122419a80a50266246a0d5c17917ad04ce4868919092a124c42782d1057206aa052c90302660ad424a848908920cd429a8001014a221c18b85b2814b029429a41dd85de1352052c903026600cc457800111ca131c15a84950892124c137826905a20a6417788f504161c3405281dd0cd516ce443892b12221254249827705a22154046829905720c1c37c807d10d514d615a83e584fa0202099c449092a240c2448335092604cc16881aa87bf1254481848908920cd42ee85d90472134435d88e702721dc2099c4bf089212544818489066a0acc2d9830f02660f7c11c88e28267240c47e8495120612242248335026616cc18782b3097e0ad41f282b90c1e138429a885b0ade2fd229ac5db0bba206413e85d90926122426886bb093a144c287813907b21f0c40a851b0a6a24da2d9c2b3092a240c2448449066a243c2d9884907bd16ce46e84bf03be08e62ee85d90471)))) (q (q (ReplayFast.packedGroup 6 0x6e401542398bda183210ec14d0959078e009814083c3199c16e830d1166317a0c4c3b5186e317a0afc2190c850576019864682b70f5c0eb4133881a0814615411388120d92068c37d051d031e01780fb00c1030e1bf8694816700dc21482ea81170eec34d407f86ee0a3a037c5e702c5015e0088298804f19dc33e4025843a015c03789190bb2175c14589210166247c01285950b2e142c2898401123a23bc48b80c306ce198435284a503a22332012c1f9043a01bc14589210bba176403f849b0a26133c26880c302ca01bc10e891711be009c159802502e61254247815b0116188c18586670e21030e059806f004e0acc10e83b5055e0ae203fc71d00fd02ce037821d0516248406881e30225022e10e805700de2464013830711fe0af4427406f84720bb4037808b18ca0bbc38584c7097e2392045c6b1004d01be01281730bba176413b827504de09a40c38c2518ca134418682ef02ca045412c4057804e0acc1b5402780ae009c0638133062d009e013821d1232238c26380c300de3094632830d05de02cc16c406f804e087448c88e30116009413b8269031200cc03788ad18be0ed43f186cb0c3e248a061c027069102ce10e80271232131c01281730bba176432e85e7067a057a045c05700261afc02bc4950926015c04580b3061a12da059c02700ae238c10e80c31231022e013834900af17742ed8495092612d412d82ce804f015c10e80b30226078c01388df123a08740458573122d022e068821d12421314100802502e617742ed85d90bae11fc2a883b509a205940ae86230c42199c6068363035e147c28e8804804f015c08981e301a202cc10e802502e617742ec827704d20b7c01381e1056a022c2618187030a15cc61284a709a204e418685eb0486300c47342b58396065447541e183c6034405985dd0bb617642eb854d0aa214441da84d1099e059417781e1011604e41218925056a239a121c3e9048623821f4c5db0bb2101c1f487f90a361fea1f4c5db0bb2175c3e287c707d61f220f0c02502e6078447540278226015c0f180d1004e0b7c012827704d2129c0c242df80ae044c0f180d1043a123c2448573085d078e10e802502e6176c2ec85d704de09a40fc820d0416143c2c9854b0a9a100421583b5039630a448b88e1032b131c32d4113843a09dc13a826f04d223bc11c88d68167176c2ec85090a5a0ddc297821d004a05cc2ee848f0912044c33a84cf05de02cc09c8195080210bc06881f905be1f4447784c703c50b7e10e8449122d06562ed85d90a1214b41bb85d704de09a42c9820d011624a43e888fa8167176c2ec85090a5a0ddc47087d111b1015e2ed85d90bae02cc0ca805704720b7c28585950b2614b429781f908020ddc0d987dd11b10b7e059819504720b7c25f88e505db30941768879002a211a176c27704ea09bc13482ec85bf00942ee85d904ee09a426782ef07d209f400985ef17f20c342048c2505be22921f4c8e711b60df46388288822b131c220405780ae3094186828b016623ac061c02502e617742ec84c704f217bc2f380c280af0654145848f043a0d7c244842f016600940b9827704d224d402b88eb031209e45ef85e7022a058c20481f9094e22d20cac28b07d202cc01281730bba176447584c717be2f8c0af816509aa0bbc2f7830d184a06521f4c0b307d2238411cc02502e6131c11c4449804a05cc2ee85d90bae142c33a84cf0b260594177840111c219ac263879a87d3144c2eb85d90b2a09bc13485930856082a089c283093902ce059807f822601fa059c21d11be087414589210bae176448f827d0bba134462d891d0aaa0fa42ca88ef0a2602cc2008165004a05cc009844902be301c48d8c2508c2198433486850c6212b40a681430366117a230c91706ce0ae41998883002a213a22fc21d10062332224c5d90516087449085d7123e09f462d891d0aaa0fa42ca8513122e02cc20086230cce0d9c12d82b887d308742ee85d909a20594012817303f2237c009815b0c3a18844778685181a12b40d7814d0fe50a2e14583e888831e6c16c408b8882022a12dc0250bba175c13b8269030e061419984ec8117022c12d85e8888317742ed85d90882096c2b78801100a128c3ab44418bb2178422084a30ec615c43aa44418bb6176441685710ff10fa6012827704d2061c63282ef0bae1774276830d043a237c26185ee85db22dc1998be680ff087403f42df98d60622121c4c5093209e45fd85e704850ae630d890c8517131401281730471090e262802502e617742ec815f02c6059412d879309a9087601285dd0bae09dc1348187030a0cb4276420f8aaa14f20efc3cf06e90776260815e832b09dc134818682fb11ec0b1414786fa1a6a09dc2f10bdd04562ee85d917c6195c16e866b03be030a089c1710ce9030e0af816503b902de319848080a300cc074805100e50296638828e813b0bbc1bb86aa812f08046074059880e0d9a027c40708c10096052827f004a1272025c53f0bfe306a015cc1903590096027804b12061fb42ec85dd099e0bf41f4804f03be0bbc48180250a1e015c01585ef1199015e25f8541124100ae1f4804f02f217642ee84cf05fa015c46f40258bb2177426780a5018e0bf401283e9009e077c17785db04ea09a40eb802b09c2139404b805911de233448c81d10aaa) (q (ReplayFast.packedGroup 6 0x244a436c37f05d21a64177840110d921de2d285308c73130431c48718b12135a437cb7b09822f1a436cc2d053521ae12089f090d309044c94867961212f4581485b82e20b7a42cc85916ea130c5c14859898a131c5e2485596fa12f45bb454786660ac427f854709d9106618c832304ee0bfc20c82ea83c32fec0f0479d86fa1e72429c2ef0b36135a0c4c201035d013e2038189009d2146261840711f1213e00a89ac8a7f0df429f87c4909b10245a2469385e21a4a424c01b14d5211e10285de907b0c9c62f483b802a269a416c015148120965f181650f5118961bf8624903315ec400c663100219a240ac7d30c621bea405c55d0a95201e00d8a82900b005c4db480197c618c435b47fb8b3606cc29847f98b9a059434147f380362992314c6290cee1c523f6c01b14f11f9e1eb82b080df07fc6078279029201ba3e9c37f0fa51f961c28c1e87a70e14557433186620c8413b438387a60cc462f428d851a126215dc2bb07060a3a3f1ca4106662c0a3ddc7bb03611f8620482dd187a0a6a3efc32f18bd10b621682ea8e7f1cfc15847d9840206c23ebc1ff17a513ee6248364826f04dc27d47d38cd2193c3ce477d86fe1df43e446f385221bcc1b2477d85661df23e8c17b02c51f3e1018b7287870f0c15744fb8a720c9c27d472982e61ca23e4c37f01491f1e204849917ea199c15286708d27102434987c586fa044a083c45b020d1f0e1bf837d15611eee06e86050c5d1e460dc87908f6f00644cc47b5885a1a623d9c01f0eb51ec600b89d88f5f01ec23784328f5307fc0b047a7840205823d2c3850d2904261f683aa80bf016c02f845b02111a7e235885c851b19345fd869f05191e8e32686670f3b1e7414747a181f602b237bc05b0dee018221ccc7108711cae3958a8b098a296a3cdc0f301b51e5e1f683b28e7b102439e430987fa0b4a082c009061204140304795898209e23c9c245042915ce19185728f2307fc0d7447b8d32182423d478f890612141d9478d8b6e164a3c4c40903fe1f723c3c40905b51e1600f87568f0308145e9477f877a0aba3bec73f055d1de61638777878a0aba3bac44b08a60baa3b9c01712cd1dc626382dc8ec70744614475d864a317a3abc01712c51d56192861e8ea70f041b847518032256a1d8c4990c9a1cfc1d844fb89f61a623a7c42708c211f434c474994a21d1e00b896c8e7f0ed434d43b1904a0a3a1d7c3b109160eba39ec74705b51cbe20387d48e57130c2638a608e4f101c26187d48e23080c20587dc8e1b0c94385c2ad18be0ba408686988df30ba434c82ef080230ba37ac7d50d2a1bce20082ef05d505f6262817c8d13131c3444495857e125228cc51905d116760f3859c82b70bf40ad40938ba2024a365c011074e313a2c8c01d0b21176616585d88baf00d42eb40c78012031a231c50f08c5110e26382d8826f00d409b433588ea0cd21f4c3fb08850d761ae83e88d8b0ff441e4439857a0a3a21bc439090610da361c44f0b591afe0cb81848d7b002c0b881408d5b191436385a08d3b151c24e41ab898206aa346c51107a20dd233ac4ff09dd08e61968698810f08e404346358c6a0b6a323c40717f118e60bc872e8ab712fc101840d0ab616c430546338af209da2d3c44d0b4d18961568c5f0a830acc1da85408c3707bc051861587f20332308c1a1011d0e6e1cd83a104ed183e17e82ea8c1b0abc1a68c5e8c130bac1a586988be30d3c28345ed82e216d418380f989a603e426b45eb872e1fa22f4c62b0cc606bc1b281b30bc70ddc05845e1800230022eec4c10931176e1608c4e88fb0d2c28982ed0a261d2c23e83728bb30e2c627429b86fe0d92139c38f07820dba133c27d0535056e220846b05d504d616184b8826309cc0988267026a02ec0ad80bc826f04dc09885d7864e01d22e6c66b098e2ff229ec2bd0aaa0a3c29e84ac8b6b002c0b8814486cf102c1b345b38066045c253845181d2114406b459d83ca050a19ac27f050213ac1a783348b23006c3dc457b88160d922bcc3f507da0aba2b9c3c718bd15be241848d067115460b7816b042915360b4816d042915061b1853f97b60a3a29ec64d0d1914e601a832705d114a613f82a90a52215c229829a8a6703542994537865a0ba229ac351011d14a605a847105360fb413b451980260a74175885707ea11ac225834d04ed13ee1568c5f021b11a408644e985e20a32272c4070e91138e203836489c3116c06b44dd88ae035a26dc14503da0502264c2bd051912ee303865c896f0d6428344a588a609da251c1410456050a250c4270e9504361f7810c892f0c5416e449585f60b0413b4493833e089c10a448f881a161207cc013045e132407c829c89131344269822f08b216b223fc019003e268223ec3ed08f711c413b4097898a025a231c5b70a95118621382ea88bf00d4175444987a214441b8444383ea16d2220c2fd05d10fae1ff81f701990fa60d4808e87770fbc1fe80be86d700240554349884e1d7219ec3070e9d0cde27f831704aa13b218bc4ff09e10bb6226845306e50b7e18482cf89fe134a012c02510150ae6012878e856b00943a9428b804a1bca086c025021902d601280b484f7009419b4277804a125a10ac02504f5084e1098261042909d629c880684df080422142698c4a13a212dc201182109661c087d48487) (ReplayFast.packedGroup 6 0x21160aa814080e311bc4228433086e00d4038844d05d1125e25f8496908b11bc4224ae3821e0ed40604065806a01921e6c3cd0b3f0dd41c4c37118be1834235844b0af209da1c3c59f07120e1a3c9c2250f252b86235834b04ed200e23884a48c5306e431488028e731c9439c82c308e208c21dfc51106e60dc420883bf04ed2b7e07880eb045213821efc55507bd07760bc81dc95630c5425f82f105b1235e00788d692730ab462f82c1127121960f9815888b70bf429b423180220a64627834b0c950136118845b04fa30d434b804d045a042a292c4170b1609dc1ac84ec81970abc05e80cb05a50d46039835100f502e60138524815b21940564087817200f4043484b88d60ce22e3c2550b8d1e0e1c886aa8e43005c4f441358f0604d40fa87210e491c36425870c955f07d410a43998a1a0e641b84aab834e12c425b4a798596313a27bc4f711d529962b082768ae3131c34a453188de049a26fc0cd04ee07a423880c0896709dc198893488cb1784635423b86a609da029c35700a507de1ff81f70ac904be2ea823b09be15c4232812e87d312cc1f485670a1214c21e4c51107920dd252cc49d0b121b0a2b4c56902b2067c3414177949605dc57f4a57844a091c10a451f981a19942fc81af06ca147c2c1477589fe13b21a8c351120118ce30483cf0e1a0c9c191836f0eea18ca2d7c58502c616bc0b984f492770d3413b493987aa09da49bc20303fe270249ac3d518bd24ce00b89be863f0c7c13b492f860e0a72337c66f024d0f4e1e98b6707022aaa3e1c7c316d1097e31181978c0a036a07bc197030d021612f808501ed24b608b80e88b2713ac2c9492b84da09c40e4410d80220e5c086492988d6317a48ac0bd01820fe448a4927822e02f234fc61f03be0f3c15c877908d61a7c306841504ed0f8e25e831507c60b72492c34b12470b2414c469f86e21a7c1ba48fb8a1a0e54086453d84d607b447d414f880e2fd2086c10d06e104c60a7853c821b04c408644a582621292325c1310c95228e09888a28cab04c432a447b826211ea470c13111c11e4e0988792892704c42494633826218ca20cc13108311c2e098870a866304c4198474f82621d3a386c1310e190e6e098839a8a9b04c42a6455182621542294c1310a5111f6098847c892b04c424a451982621462012c13100490ae609882b8856b04c415a428b82620a2a05ac131016924860988c6284f704c413d4277826209da10ac131042911560988323064a09dc22a8920889f04c417e829d052e000416182c1057e056c386860f04ee113c490c4cf09ae068c25b491f864e110231ac4c3080e18d211cc0350471014e0298610923b05ac0d38140923700d40ad411f8066047c4194919822e139c48bc0bd122b07a40664079849a01e2488c2fd0882000414c490f83661a5a29bc0350a6d243630289128a9f143c2a7490b85de135a484c1d10df5230e17e82989097001424e48418a221272098c1311096230c00c8840909704c400f801710951cd626087348f1b000c24e464f8a1e1e32325c39d074609da2bac64f0c9619343188687093206bc2ba8526920f067c0ac40d9821e0362482c4530759124e007849292070bc45f9449381a6124c0a243f387e60fe41b84901834a023a47fc1390a61228e1f6845504ed19be12780be88b30c2c22c84d08903120457288a3175912062408bb7081a2b9a240c409080e2bb2096c2810259103e240866f081d1e4e0f2879291fb140424448fb815602bc22b810a91ef005c4fa48f591ea23dc204840b174d23de5d4840d174923d65718ae1080e2b7a319c633067523960098142909b21345a78abf081a2cea426c84d0816101c55e484d909a2b2232ac77511c90f8e32a82e385c60f8a3fbc7f716422c9c1c08a9e8fef23d43fb8aa491eb0e141bf8b4a91e714341b9456387f6158a2dec32f0b7923c607980e891df0f1406680ba91db13fc475c4d3099e23a611988e788aa16b2472c3ed08f5238e17c82e891c3112c1f6846904ed237e09c84b8821b043462748dd85e20b6a46dc20d049203aa086c29d021a0dca252cc4f05320fb425244b58f6e2bea10bc2c5042e12d20bbc17702f62d221e9c37d07a5236610087dc91af071c0a147b5864e1ed237bc32d0df1119e07d86f680d3119c0344419806e106227cc4c509f123561408c42812b174404a474d8a1a1d32216c03708591ed601b87b491a703ec07448d184fe2fa2113c2270415233e2d28592919b005c4ef48c790021f120cac1ff03291bce334864f0de5194614087ea854f0c9c1564137806a04da143c4bf061e126434d8651054e0a1c2f748bf802a262a45cc4c709822ec245bc6990b1613b245ac4c70e1d22ce2d284d691630dfc15148af86fe1c9a456ca97097e2a2a455c32d10d91576284855d0a591fee60685f9035e1fec2c142a38cfa1a6c5f782a2915322a45da84c716e522a626284c316d5229e4538bc109822dca453c4c5097a2dba452ca59098a2a02451c40b1769227e2d284ce913b05c4341489b834a023244cc1730d5316bc33a465d881219a432e86a8912f101c14d48938036295a447c01712bd05f62d8817c9117131c25f8b5e911300544d748878036259a442c4c304f1220e00d8a5c90ff0e1438a487d898e2cea43dc2570b95013e261804e8adb12f42b64879988e))) (q (ReplayFast.packedGroup 6 0x9e42f385cb142a283400987270a4a0ddc0a6826705660f7a2e5ca1b141a004c3098a1f098622142f38525029a0f7c159826706ee0e5c01381b9140914960a081650f4e282a209c39500050fbe289871c878b144c1c8841306e50ad62ec82b506ab0c0c49143258a2204320c8c75503210b4e20e83548323149419283c505ce0ab43ae83ef08d21f0c246844b0322113c16945b985fe0be413b45a18d4a1a143574525864a0ab43ae83ef0e1a14942d082e68a4b0c94156875d07de108c29245b78e3e29122d3c80515fd0f161928c5f078a168617f823a8b1f211410a423b855a317c1ea823a83230c9418b877509fe06442c785c70e1a161c26782f905fe0ab416382768b1f0c943ba82810d3a1d720c8c1910eb915a600b89fa8737071410a4041806a0bf43e8860f053a19ec1cd83ac807f067c557403d807a1bbc01f8732807b00f402086fc8acf00d429b8239065a11341a387ae84d312fc1344561802e270a2afcb2b080e2c822aec3d51251137618c88e2815302a426e4545861a087a2a1c0370e9d14b65eb84988a0b0df415145018ba2174c29044678012119a272c409185d12e60f68a5688f30c0429b4473805e234a12ec28104b911b640d8033005e280a025c5550095111630482eb05fe09da21dc32b04ed10c610282e287ff0b043bf43f1865209da1f5c01713990f9e521801513350f0e16083c287c30f1413b43d980362be21c3c4c5098e2e9a1aac41104ed0d2e1bb800307a50d0647780c0843300441cb8c4e825f0864097433d870218a219ac1f50ad10b362618646823f121c08f425f8986139207cc0f90d2d095e140808284ab091c2a8424b85020f9a124c009178d08ae284880a844f00d448f422180262472105c44d15c107c623c887a83d70cf418381710d7a2aac26941e78f2a179c39a41a984fa24c20d1c4c7168906760ff825f02c50646238847309d904e600f89c48223079c05f40b7888a175405b85a081cf202458640e1884a09da043c255048e1652001c00318b5016e1a58ae11242233a014c77b048a075a012c2470049000e43b80030a16169429681f105020a0c014805b010e0382071c48b09220c2a070c5990b2a11b4218848b091a11342b384cf0b6e024e0d18506810f000c01480870492089a043c50b0b4a21dc29680030052021c04984cf03461e4c070409383e205c4141827d0502024c467824b0aa103861f580ba8127113421884870615021e0e3887680b7142c2d2852d00b613fc2b0855d050609fc04385990b2a1dec236813d10f60302043c00300b6169401488770456142c29681f1034608542b0855d05060a0412582490f26233c0438bdd0861021e141827f09060f64060405b8a16169443b852d03e2000c13e8281099e23fc2a886bd09720d4c185844d0b4e092c467402990ee000c09c850b0b4a14b443b81f1000608ac01484cf00b6021c00288d70aa21af4270824b04ae03a2043c27d050216942858595119e0824226854d0615016e2d2850b0a5a21dc0f88003045600a402d85950412154202dc4cf06a612440f8855103e216ec46f85668053169428581a3051608542cc85950b7e17042dd841b0052124428185668053299428340038a16169429688b309a20d5462d8281000a000c13f827d05060fc40f580e708f2095c01485990b4e0c2c13b843107fe157c49380e30322016c2808110805307ac4598c5b05020a0c073825708f2169426883350a1614b41aa827f07e209f4002887703e2145c2b582250b1e08542828501034e06740d482cd10f601dc2af8545024e09dc05f80cf01c210ec1f58091041600a436c86d50da21b6c369836107c208841c3402981261b9437386e10dba1b3c1a08029010d082e36f86e90d9a2f6c36b40e78b4a142c2ca88cf089a11bc073843083d7142c2d2852d116613441aa8c5b04fe0a0c1f8887706aa169428580c1017a0ffc0f58595119e08943c9844d0a0a140413b8425041507ae128854503d616e427f85ca87e30fc40cd88cf0a8604f20cdc44d08d209da03ac00500f601d40cd8a56859b0fec1664bdd88d203025edc03d012906ee226846b0375082e2838265041516e62d2850b0b7210942368595044a31022dcc1f1119e09442dc81d68843108413b4bd9882a0e4c1b74bd5884e0b9a3e8c2fd11860fd414e461d85fa11040ad8bd485c712f43e8817b05c618725ebc64d0cce1e7243cc40b10f215ea5eac7e900ae0d3432543e780620f9a5e7c37718412f1e07d86c884630c8c18c80110c9608c424a829c90070b0c4014841850621025bfc00111f5178e60b8bef008e0a4407985e28f870b9c174803708650f4e1e987c316fd1a8e2fe86a2856b0ad413b4ba5857e0c0c14b42b5890a121c15a851317492f0617b827690ef142c43b4bb580362572467c50b119d0f3628883cc974b0f2c1ba4b89872a23ca5bbc3190e750e6e48d803507360c74220436b81f60daa38ac0350e9d063e1e3839104ed009e0138714810f063c0434691803e26ca327c34d06b601d22cdc59b0cca303428785b70c9e165420081f90d220d92492c31d05d1200e15782ad124a200a5bac513021908a623284a70452035a0a7c4c3029d0cbe0a688e4863f0cbc18f4b69850209fc4ef48d9880e23625afc4c504b5093e122824f01d12b960e1821482230444046835709a5) (q (ReplayFast.packedGroup 6 0xcba069c1bf01a5151626384bf09862e1a093c2d5024d0ef630f8779079e09fc27f831f077a0b3c47684cf046629643234127898622b2066c61f0eca0f3c1ff827b0c521b942a281270199213e00d813290972b940a247bb87fa18a2146c2f1051915c617885708f33131c2618b088d0b131c2618b628cdf0bc426441338b3e0f343cc8133149a294c3378a45002623ec52a84c314a215543424799879a167c0998015134a0e2400a89ab135215543cc86858c3e0c343b282b30cfe2fd42f7868508020bbc27bc4a909ee191a3ccc4c313591e0e3178623040205840d786a982ca243a34fca53002a26aa337c63309861052319c49917f619341e782af0c3e0acc186828f0cde0b7219cc4ff059e133c0b785ac82670f9c15c83b70c3e0c341e682d5067218cc52a8a3514a6080420681330ab6182c0b986a9149d18ce00a89ab0f3226b44c182e3081a04cc3dd89a680ff01fc32343b7905a266219cc61f07121de41e7833886f70a0c1bd439187160eda1bcc38b0721032e30680ca858b0b141bc45af85fa23aa160c2fd0581119e01784668a7b07cc29e45238c66187a225c4b70a450da6225836889730bf426b445585f61e0a054c22d01510fa60cc84b8869b13142d741e5869a1152095c1f507d100a60f28028810b04ac04243c7898612fc5aa427b879e0ffc1e385eb0b9611dc13d4415909e295219cc41506331a7c28883cf0c1a187c392884b0672191c08d8319110202f40f480a103ae091407647bb9132182a13dc78304f5105618f8415077a23b4323430980660c22221cbff08851cee190873a86130f5c27989270c1a0ff418481a912311ca600f8bac8d1310ac41c80a7814e2442327c64f0325065620481ff032a1a2439487ba924710243734921802e251a40bc377102d247e00f87da923b005c4f540a798d6029c2324917803e2332488c46508ae08a2480c01f13a1064e08b81928c7b07e431e48ff88a60eaa09dc4bf02751b5e26386d691df005c4f948e3802e26f2470c0171375237e00b89ee91a7005c4f848cf802e274a45fc01712f922161788c3090f7007c4044877802e26ba431c01f1719218600b89c6908b005c4da482f988625ba40dc009101d205e00189bc88a31144078457f800616942bf84ce8a63144c0ef83cf083e0dc431489150c2a098c298480b8506316a374c0f317c617a2231c6e908c51fee0e58ae28f9f005c4d847c3802e25ba3d7c01b002e25923d3c01f16d91e6e00f8b8e8f2b12845ea83c1079616e202acc6b00aa11922eec01b002e17744b54793802e25123c7c01b12d51dfe00d888e824f098c09343b986ee0d841dc477b802e006c4b0461d802e2ed212ec00904b9010601a861d00811dce00b89b28eaf006c3ab4771803629ea3aec01b0ee51d5600d8a7c8e870dfc3704741801a24ba39ac4ff09a10a1e25f82868e4700b439142a5880e130c24c8bf50cce0a9402c4287861e0a1c151836117e908ee18f823a8e6722fc51c460b8986182c3b846e78faa0ddc37347238012001a38fc50f0e391c36187814e8dfb19943a087fa8ddf002446846e98aa61482373cc0905391b962f5827d079e0dec30f457d802e2652134c30f02f2130c5f28bf50afa09a2370c2f10d291b7e00b89588dbb005c4cb46db880202941bb86468db3005c4c24389879e0e2236bc2f117f2205c34a459f8a260f3c2cf46d5946a00544c146d3802e263a368c017130d1b3e13f8c428d9b15442448696831306cc0c44533838e1a0c1d385328d87004c1d380ae8d5f0c0c42b469d8d3a2af21c4c50d07120122352c01310051a7600b898c8cdf0ddc20086468bcb05ec2f2436986d20422323c3cf06dd02de50b8a13016e28722e2c01d12b504ee187813a8a570804295455f8abe2c7a23ac4750b8914ae262852a8c5319bc05e4609963617c600b89ce8bab147c60d45d3987a138a2e8c171059d172e1e784208a8b03340f48880877f14441df841d06e50fc6173835986360fc21a7c34f06b2244205ac3950e9a02d414b4525840606ba160c7ff0c1e0b04269443b869a248218ec31d08750b0611986c2836f0b040db45238be22442281c3cb02462452241c483090a0eb21c8c39105a609dc189837489f3074427c42c187160b0414b41b796ee148c19181b68843245c06043c7877a0d4c14982c108420dba1bdc37b072e11342358c50877b1134229836e85530aa45ac87cf159d0aa61de82a9040a2e421decad904022bb21bdc39706dd0c661ba836f0a1a1e3a154c20303fe2dca0c7c503078e0ef41bd83190552063c14b45038e760f1c1de837b0a05148e5bb850385a60b9a255c48d09220eb45d243b98f3602c21dbc37b07222f5449d829886f70bec5e043798a061c8a1a2c08f12020d741388742867f113c17e8b7711c2183c17380010552230a189c46908e20b9a155c035124906de3c18276832700cc417834682bf14e42268064816f02dc2638a0a816f172c50a8a0d14361554430867d0c8219dc292815f0d36009c290808b076a0edc1dc81b3036e2844472814d07be12ac159834514160aac05b854482bf172c50a8a0d143619f433b864109322fec13c86310026155413e886310c20ddc1bc837b0d56099c17782b30f0e0f7c2548a07029a064c6358143140606cc16c802b0a4606bc19f8313039a073c0af45259436) (ReplayFast.packedGroup 6 0x30341b342738a1a09cc479433b89fe0cea1fec87f0d461f921f1c3fd05a10d9e332820308160d9c1f181b0883300dc20c43b98af60ee41b3431f863e24e2238c4c708e113de00688fa89930a0462d44bb85fa10b2259c1b90d4d12862008c08892b00d45ad448f98e2132202fc08900bd040e20d828b020511ee204888488ef131c4374475911613045cb4107820e0a72238c40900060ddc39e836505de198c41288b2812712e404987fe88c31f045ad418f8d0a063a22fc2f10c69063e0c78b5a836f15140db411f88d6047a1c8c30f072105f6205820502f90cae2198035090e0cac41941ad82f606b222cc40b0851110e177845e879f10241e74431881a237425d89128853244c61d856c88331064385441f864e18921fbc3f70a950ffe14187ea837b02d4053415b867612142388477084102ce20381bd0e2e1f52053c44102b60b041a7833a80ab0a0c3f58055014e02ca1c6c50d071a1d4a1c8c5b1081a0e421bac57505210dbe141868884e719541ba40b3806a10a408b8adf01650156141842900a9029e01a82830852029c2f0827306de03fc23d405580aa02ca1f1c7fb01b90f661ab820b02b90e46102860a86930bf4289846106920de4000848707210f3e07a819c821b143408643cd802209f43f543c78816244a062c281018902d617e8b7f08aa02d21dec03511550e3e1c783be816b02d4220423f82f208fa18ec035063a16e41744399898e130c4e0438985621b041bf854086e30df437042c7858e24621a8c00110050b3e27f8459059d093612684f2847708ec167431980a227ea18bc11706a10936221854882930e040a4414b82f2052a122c165181a1bb20fbc2f1098e126410f864d061a1ac427441e985e20b320efc201181506b620383e2829306e401340cf86fe0206101887880ff0ed42d0405184de052404b4049879e01fc41e805100921a7413f80cf010201240fb807f079a0f3c15880490b3e1d9415981e900fe0f341e782b10092167c58f8b43168a077c0d682030db615620f4c1b711de308c00b820313e9012603f859f03d201241e782b10c66130c25f801713f907a616a827f00a20934040c6e503d20914040424d809215840288316848b01fc036861e83d30f3c13f80bd0b96245442f864680a301fc1e683cf04fe045c0198c6b124e139c0f481d704ca0934122807b00e60144190808e862f012416a859f00fe0f341e782b1062e1d3400986e50a8a0c641b88ad515e204cc57a437183a2005c4b9824313250c662a2870f06e224ca18bc07f0092167c1e683cf05620c6418b882686e315146118017126d0c5e18b801703a2276a18cc4c3097e2eaa18bcc0f0406049e00b89dc80f301e40eb404980920f3c03f859f05621514319404985aa01fc13f80490026203400386e5024d0b8648687aa824f0f3c03f8c5f07fe01b42e5404985aa167c03f83cd079e0ac40ef8b2b164a2ca45858049164e049c59187790c1a187c259830d05c2156c55c41278b622f7c02588310396139c55c8203024d01262cf83cf00fe1434024839906e21574172c85d022e2452170cbd912310ae607a840d032d09ee25f88e084eb12fc58141f790c22c3a0c3c271030d079620682051225040e08180ee834713140d141df878e2cfc25e8b4483bb0c5c2e38774835b2cfc2d88b44831f131c2628b9c82970744316814d0296185c30c8be3181a077435481ac824f16c424740cd85e2076a03fc0cd00fe07dc09386df1469049e066819100fe0f341e784a1024e2a545278a6b152e074404b8a5e824f01fc0c78127111e290a0c7c0cd03ee0f3c3bc83bd0c1a1d942b982d304ee18a432383930c361b140a14127819a01fc1e683cf0942049c25e8203181e306c0e586031102043c06e84010c3e148c32382e10af207943b2412794aa2a6431c8a6080ff03340c783cd00fe049c06681f704f603340fb819100362b1c5648ab503be2b0a0fbc429006e148a03fc3cd00fe07dc00d8b1883ef03340c8807f024e222400d8b1506322c6a03fc3d9024e07dc0ff80cd003609d426280cd079e09fc1de8c5f055e001c3d582b305ca01fa13ac1910bca2d520fbc1f700362c1a0fbc127019e084c15c801b019a06445818b090b62219c1e78c5f07120c8c23a86290fea07dc13a8c0e8573080c15c43d9824e03340c883cd07b210c400d8b2b06322c9213dc01b156d0336066841f04f60f34544427b883e03345338a4914b6167c54582010e56308a0dbc27b10aa13045e4418f831e06dc1578c5f06461252218c01b1651107e066801b002a26821dec001079e18343b2861f0646148c21487bb05a501fe326807e86331d8421842e38406304215cc01b161109ee262885483bf187c100830d05c503361e680cc826708045e840cd819a049e1e788130a620f3c409851303be107c3148371057215ba066c389019a0b5413d884f019a049c09982d509ee29c453b8a7514c629cc2d881d1009629bc18c861f077a28da27bc84f019a049c31943bd861a156a066c3cd05aa0334427861300ce143416a872b079e187c15783bd061a0acc427867d0c662fd42f7864114ea29cc537840105de155427b4443861a0acc22140cd879e1f7c066456f801e032405184df8286241c0a2427b879e18343b2861f019a0ffc13d856f08ee1b9426f80bc826b13fc09a432f8366))))) (q (q (q (ReplayFast.packedGroup 6 0x6c51e86391525060600b89fe814709fc0078007108a028c01c869d03fe2f4407588de814700cc3d74087919e016e328877a809714f40ac4005803e1f6c002805b0146007c007877304f6021c0c088cd098e005c4f389e503a2308c0fc804a8303003c3288756810f2eec5de8219175e131c00d88c7184623e453e863d15d1016e00f87db0a1e00140438313003e00140078181048e0cd4263801b0e1e0d5400b89e506fa016c21c89e306f2262a1aaca7f06fa10e44b14335803e310c00b8b68848f091c26388d5175d091e5dd800f04322ebc4638ae900b6006c5dc837914f9086632887548303007c13d40a38a16021e46b81c70b4a000c297839f0669012e33e867706fa155447c804b0a42100439b405b86fa0bea002c0d30146142c34188d7038e0b8c2d280030aa214bc1cf83a5010e12bc62d889f000a014c02d80768147028c17180eb81a6003c07585bf0aa205040a2815515c903ae0758674804b034c007824709260fa4012814081d7034c00781830302154442540a385c6007c07587db001e194413d8219177e22e4007814711f21c3c1da840101462baa10cc00f043219441aa4219801e005c10c87cd13ca0de626088f90c7a2f421aac4c1001e2ecc0a388f90e1e0ed420080a30d3909ee0268828843313040bc840903fe1f5c374819c81d7007c171800f16da2dc45b780eb0ca22daa075c04d16ca12fc0a388f9076a10042048acf014700cc0518926813f027c05d40a3822e129c0758209013e124a026c04d16ea086405183cd0efd0866051827b0432131c43b4219843209ec051801104fa0b2663586d112461fba13dc0a310c10866051877e834f007c3f9416980220e742ed40a386aa09f4391816906aa04dc008821901460e8c00b85750a89028e0d381d1014605a20d3c27d002205a46358137034e0b24387857c84330d5413e872302d20d5409b82190746156413d8844843308640e8816906aa028e0088803005606cc051421982d20d5409b827d002231ac0d38b8116f62b5410c87c086ab05a40268355046308c41bc437b8c7225aa1bccb77089e0bf4325842305cd0d561aa861d06f2131c3d7437982d2004400d801702960de44b54355834e0882164c01106aa11da110c01b0f8508660088b7b097e0d545c2416985c6007c008804102d21dcc26388cc82d30b8c0088041003e05a409441eb860e05c435e84db0442134a085c10b03d505a63878168825309f45b68b6b124604a20d3c71f009905a6008827d002e31ac4c5412998d62b3a091c1690a9a0a2c08c8472821b069c0ac410b860e1742058c5510b1d01e613081c3092501362718129009a138c1cb8049002209f403c83a30bd60c0c62783e318d602b203cc04d09c60f34086801104fa08642ec82c9064a0d141d1827718d60e5c00880b102460f2c060837b00f102c613580ad021607bc058452b80920f8c10c44e3809a12de02482e2844308840ac4355874615d211fc0c9015d03961aa80e4809b08fc0264461803e1c821d3c093096e09b42d6438387060f0c39d827686f30e8c0088574867319444b84313803e1dca17bc017138104ae468861c81cb00441bc404d809a04ac072801f11510396008804d0256039400f8b7316da02cc5b5412b822a004417e87d111861fa4092c8eb069e0b42072c01f002209f445480e518d6120409286e7171e1c3c57341258ade2e32072c7710fda006c0598a80817b039405540a3802209f463584e2809b007c3b980a3022a007c02640a381a6045400882fd11860b7c17b87e901f223ac1898551155604940a180a3017904561d386830d96235c2e781c70a661334095404d91521f6c1d180d3022a004413e8721101208041718c6b09021e0c5fd866706ca0ddc3f482ef009a096c2f48bb117c62f4a08ac27d093a13fc19c86cd0a2a0bbc13083370b8616b4186867509a205cc0c18165022a1fb217bc2f710ae1aac164864a85c7006c3c2423f847e0bf42e7833e84b7101c335423f802209f440183a30aea156c2958c6b0bda138c0d981b705c6201412d8b9f047e2b6a171c4e30366157423082e30db111862308aca8abb096c24c8bdf17c61b4438c8781172d14ae0db855d11061dfc100852b17a22a322aec61d00221dfc00d820101662f44542455b836e004413e855b18d615745c185731741138e00884e28aeb1e2c18f85790bb5156e00d855a8ab30ccc3c5893889c71564472409d97f6199c335809d09c515ce3878aee8adf1c3c34e455d97be306c24c8be3181a157436e86b70f822df22aecb63173a1c6456e455b802e25c22acc53d09bd0fee34188d707f6067c432454b803e2eca255c01f1785040e1358102878b0124255437b86f617aa15ac3c505690f6624883d88927034c24943fb838e1b0a0abc0090f41034e0ab80d282570fec0954463880e17521d1c30507461fa219fc191089e0cfc2d787250896024c13688e685f7306c34d86870b360ed423142f780220bdc17d83798c9629e413b42df85fa13fc47682c100020a72167c19104760b3a0dec049016a06f417e8001053a23ac1a7837884770b7c3bc823a8a8b130426389ee87330e644fa84c51369024e3ff834f012512f625e8a5f098a2a5a25ec4c1097a298223ac88b08ea2d6a233c467034a09222a0c2fd0bd514c600c895c8a47103448943678c06) (ReplayFast.packedGroup 6 0xc4007865100360144548404b8062012c3418165004a003c02d8651035621240c881a680b700c40258025001e19443418165000a006c12b8017044213e419c404b809a003c025805b0049012e01880250096001426084c5002e27f400f819113d101ce00a84bc80970094025800f0ca21dfa025c02500620a0400787eb05aa00140078c1b04f2126400d870f181a1a1c2f3864d0e8e0df447c814701a21404148845d087a0f741a180730402012a039c88d081d012e00786b48063009400786510c390096039868302e2009403c80730d060594007804d009600c400d80af14522e2c53482f1024e2b6c123879a815f01cc002802510b21a0c0b2803103be012a018c005004a216403c80730d0605940e3800f009a288c0188b6680970014012885900f201cc3418165038e003c0268ba9145e00c6178812a804b01e4065802500e61a0c0b2804b080e00c408f84c711ae1a0c0b281c7001e137c0f980ab015e03cc1bb80ff145610e44a340ff898e0bc42f988dc8063012c039807901961a0c0b2811f0061012e007807311ae1a0c00d8025033e071c00284df0096098c135820d002e03fc4b8402580f2032c039868302ca009408f813103d22482098c073009a1a0c0b28079019600942b0811f898e077a012c0050be2001403c80cb0036003c45a86dd002e00944b840cb90ee01e408f80cb001e04c400b801f0c3a091c4d941318f26130c20388dd0cb2005c1b3898480f301cc3418165000a211403c88591726077c5e24079908a01cc0e3813110c2003c3d78079048e245a03cc201098a003c34e87ab1002181403c4131800a23da082c3670d3901e61dc869c80e70bdc1aa81b700e604c42628079048a001400d8a69005a05c408285ad03b60a2456d41db9216076a17bc35502620804262800f056f306c13c8c0d0bce1ad2144c27b0942031a0dbc07306aa04c42628b93001e201c387869d048e1ca2039c07306aa04c40db885100a20faa0dbc07306aa04c42628079001e16d40d981b7173208040d7862b17c630e454388d10a9506de2da81b3000a003c1be81b70036299c4688862836f09140078201036e0bdc3ee41b7898a2062098c355000a06dc42c80051742003c387801b1522007c09841b786aa01cc03c81b7001e00141448ba3116a2bcc34584aa851305c42638005001e0df400d84990c9a199c3e2837514da2b7446880c71722273c17782b705110dd613c86310b6a06cc00287d5035e005c20081f90d1e265a0dbc00517961af42da8171173a0dd40db848911fa13fc3e54375800a003c00d870f11f21a74545840101f60dc60178c0086ab01e4002811f06aa21645ae85b5036609e4318852515a21a843d34355823e01cc03c8355080e130c1b888f916c10dc62da81b30d7a05c420384c311f2126413c802b0cce18c40e580590a4a0ed456984e708cd0d56039811f00f22de45ad837d0b6a06cc388869d00f205c406382ef0b6a06cc039837516f10bde34e840104f703ec01788db0d1d091600781c302da05120c7c2010a3d049e102840d0b99047e00282f680f301e41f5807900e61fbc4308921000a063c1b8407b880e240a03cc073000a007c03d811f00f201445e64079800a234c03c800f05e2049c100840704b617341228658824f001400b8a00823f01cc00f807b023e00140934131976e091c577412780a215a208fc00506fa047c26383710e4e005c4aa411f800a047c26288f6823f1ebc00b800f0e1e1a7412389de80f7238c402800506fa211403d8727144901ee1be8005001e2214203840916e62b5c00d82470e561b8203cc051146101ce018804d0f62032c026882b009a00141c380730402118c02688ce80e701340028126804b03fc08b803300f20094106807b00e6099429a40ff894e00cc49680ff023e10ba002c6130009021e00d865114d1001604380050fdd04ae2f1867c810f04ac0438005001e09ec36782410efe19441aa84c708ea2e6c5cc89c701d60df40988b9486ab003c13f8c6b0da2003c32888d10482005c4e389cd0d26251a19ac01b12bd09ee0958087000a003c1208b6104f6003c4498c4d11a2125423d8a2084f72b2c30e824784fe31aa10cc21505160474239412b800a21ea043c005006301342b04005800a021c018827f001e04ac6358219098e1c3c369421980622012095c0310eb9021e018800f010e194448e4087800a086401880870036297454184c103222a32043c2790c6209fc007801b000e29745478a83006e1d9c51d4031800a00c4043812b098e003c468827f002e01bc00d86e312b104ae007812a810f0014043803104fe003c1238c6b04f6131c120801700de25041b8899284f709fc0078c6b002e25144c282f10812221440b8c2e848f001401880870c3a006c00b81f7127908663678004810f001413f8087001e31ac018804d0196131c00b870f131106064eb89db0c722622065c04d0f9d021e026877a8063001413f800f000e021c46880310f5d028e2a68140810f001404380a3001e032c09681910ca21b3c30e82210036005c1bd8958819709fc0078007009a1ebc635869d108a07fc06588ef183a005c317864d0cce09043ce89f0819715241eb806d0195028e02688cf009a003c02d4087800a003c0268087001e028c46a8651032204b4120861d03022f5c2ee41818302)) (q (ReplayFast.packedGroup 6 0x7b40e4822d044a08bc30e83d3005a01843e582ef03ee12fc26884ff11c107de34a8b670e7a24b456641db80920c4c077c04101de1ebc00588d1122d0746141879e835701ec02040ef81de01042da80050d7a07b40e48225045e07dc11681b302e2131c005801b0e1e007c263800b0056074400b81ab005a01841778bf90802129c4c4898b049a26520d5c9630d422562077c1ab008216d400286bd03da072449587cb0b6a08bc112822d0efe002c0b884c7005a1e7c030827f09360bbc2688bf909fe10040778599090200640ed41f782e20c1c26b41eb84e224ac26f41db939e271413489ca835701040ed81aa83bf08040eec4c7056d076e00b80490506131c005801f0e1e07720d5c04910f5028e00580a28303102406e4139800a04e20bcc2290916246207cc2fd01260a7447480f88297006c00b89568273007c45f4071824a08e429b8567089a01c419541278532316414e411982321142083c40b0d3902ce01980d08103131c00980b280f7002c08581ea80df0da41fb83b280bf00b4005854d00be0852027c40b0df9010600b807b0082270c009827d135e01bc024804f0102272c260801b12be04dc16489c68103001402489c912f2064412089c7139a131c1c0801b0e7e257a027c0130036257c0278651138d013e4e78049009e2722037c0170272010600b807b010201044d881070d2226dc009827d100626e400289770482310c4de833d137d010604086130102005c03d817900260014020806f024e200c0a5818112fd052e009819111aa04dc3c784c10036052c4b7418193da1b3c4f9833d10d5049e009827d000a131c3d6801b024e25cc6358956824f131c00987ad04fa200c093899103560cf44344127802609f44018c6b12d220bc19e824112d901be009827d00de27ac46a812680df131c00d896718d601bc4c74041803e06040ed89df05c6004c02041dd8036069a0edc01304fa131c3d6801b003e069a0d5cc431329069e4c58c6b12c5060600f89e082f325244ea8179003e274413f81a713a6064446a812d0301069e002897b098e006c4b08c6b131207fc3d580f50812065a0bcc005003e27440d389d3032223544eb89db098205e400d863912c206ac4c441a7800a25ec4a4801f13a2000426381a713ae05e400d896103560f3c4c441ab822e030c4ed81d10cb607e42d9826104d6075c1a041a7800a25ec12089d903720e0400d878912c203444c44081802e06ac040810780921a42040c01700f6069c0d58005002618744db894512ee270413e8c6b0ca226141098437126e020420580f506ee041c39641ab80f6005c0d381ab002600140ed893f12aa131410088fb182625420edc04903b6007c4f441db8092004c0028201036e181400f82e312fa20341ff898b0a46277a0d5c01700f6069c0d581dd00a2004c4fe84c100360ce40ed41dd83220e6400d805103b7004c13e89fb13ea25c463587ad132d06ae3ac81a7003e06aa0dbc4c50f0506ae009827d000a25f44f489e1098a080400d878312c6181463583c71315069e4d881a7009224020d3c949000a2774100897b0036258426289d5003e274413f81a718d6262420582e0834f27544ee801b12c208042628001034e275c0bc865b02c6072c0e8862113b60d9c27983d713120eec48c41a793aa06443f380d10562276c47a83b50ec5067e02082fd0fa2230c14e83ad0906123433d85a905a20b9c19d87fe82670bf43e88093053a16a41d64125865a14dc11c83d9032503de00982fd0fa20b7c4618125053901de0c883270bae01dc12980f682630c141d0829c8257142c3c6411f85fa1462067c3850761030e1eb84f3058e0c2203dc01f000a005c03d89af128e25e44e2804913920dfc2b889c7083e0cd203dc07b002e007c06180cf000a25dc36789bf03a201244db8241102a26f2067c11f019d049e0c8804913ee27e444386390f6a263a08fc049026e0904443811f06fa0ec4260801b0255047e00d896c819f0014067893f129a131c367895303a2090c1208950819f001406781f712fd033e067837f0762131c3e9863104821b3c4f8890913e5033e024894f03ee27aa061c00512fa26cc06180cf13c20dfc08f84c113c6006c1de8962823f1f5434a840108860b8a067c71505c5030e4a5800512fa277c26382f10186277c26389e105c60dbc037898a80f7005c00f800500f6273c4d7894712f22714262804913920dfc07f89c70faa006c200806512bd01ee00b801f000a047c0248127136e27044bb8945019e0dfc4c2807b006e21b400d832712b901ee4e0839900f626d2093c01f002e047c0938005026201444c0413180920644098837f00a227f426087d5003610040328970826327ec09989f68257064409b896a824f007c00b811f0732049c0288954824f0124002831900a226043a189f481ff0bc407f411f93d201444d940ff86fe174c12d40d1822e1b04199864e819b038c47f40cb8ef21062057cb6d155a2dcc44b8b6a804b0c9c01b802505d1021e0c9835702b901e619681dc804b0be40c94005810e0094024804d102201e4007802507fe0a0c3918c6b010e0124002801f1722289c5c680cd15b1021e012800500920c4c00b801f00a227a203cc4b70049016e007812c8097003c0df823e8063003c0df853d028500960258025001e021c012804b000a) (q (ReplayFast.packedGroup 6 0x140b886830486068c03f812500a2131c57c8b05156a06ec58080eb047605520ddc051098e001415e853f15fe01240dd407f847e01fc03181bb00a101fe002806300fe0c1418182430aea0c7c14a877680ff01fc35541bb803206ae59684c715f501fe03f823f00c6068a03fc1ab04fa0fbc0398c5b188608fc1bb88570566014426384d900c6049455a8b05160e095c08986610032005457d82610fc61a94158807f160106ae13e83ef00e6316c621823f00c60494028869d00262cec5a18b41161e006459686a50aea2cf41d18aa315fa1e4437884b280e708fc031824280e30b9c1b6821480c7018c039819100e214dc0d5407180a200640dd807300c60c04038835f0322014400b822915f506ee14480728357014400c8015114901ce031805100e6018c028829900c604940d582ff045e229c032819f086506ae03180510a7209d20d3c2cb074d067e19189348273005c0aa40778176030441181ef03ed018e002805100c601dc01a826a80ef0014031874f049a04e422082e90d32089417784010df230c41bb800300ed04e6002806300a204e4193826a80c70644002805100c600d40aa406383220014028806304720552031c06304e2067c0d581bb00a20bbc1408c5b0322001420081a700322cbc6188b348377018c1388281024a0ba417581bb093906ae17e84b9053a1c7400085890c1d067e0318271055206ac2208001033d06ae03182710502316c1548125056e108c20b83a907f20fb40d585370c5106ae0318271024a0aa415b840106ee064400282ef00a2069c61781aa856f0a0462d823905ce0bfc1d4848507f20fb431442a98322014400282a8837706ec4384271884e144c3ca874b06e611f4194831b1146164c26a424d95fe13045a4419f85fa0a743e881910d761c740cf83a307e20d64211858b0c960d3c276422595f213045924077960a13045a9406380ee00d411284c1000a0144138819100c508960288005006a20b203bc74f000a014403b8225049a0014028826b84d61304031426b905a0142112c00509fa0adc1938139858e13041354077823e01dc002805115fe2be4112822f0df2005457d8327148101de0028051098204e40c884dd0c22005403b8a4e82730a0462d8125023e0a0461a8138858f08bc5994139875e00143fb856b034e0b1c379822f0c622aec58681390f222a820d3c1a700a10b1e0d58050856f0a0429b832d099622dc24e42a9865a055214cc04904eb00644534243848609d457e42438982131c59f41f3802e068a092c1f30486092c092828983220014138c15500a109ae1388050848707cc0288005048609ac00c8afb0f6a20b2135c0510982006459987b500c5090e1448866846b03ac13541198016003c0b5816f023215420f9c005048609840f9805105322bf42608b3f003208d4596429983e6001402884c7097e2c0c00c8afb046b1a8406841f3800a014401b803304d5070e26f81eb039205642514143803222a207ec5ab02de070c07e823481bf07bc0f98142815700042ce81bf019202ac06f80ba852f2c3c2638af6851313042628b5484e3006457d41a38f32068c57e426b802a0982134caa3098e2a6a130ca41098e292212bc87d15fd094e1a385350e2509360c8815580320552121c01500a108fe00b8050845f0064028422b85fa0e2c14b4079908208e420e807880a3001402840f7832203da028c999098e01444d0421d8a8612ec5904051845608bc10e8999050213144d68c5b135206444cf80510b8908be4ce821d045e087417e85370b8908be0c8899e845b06e4550422b9332087411489a3133213144d687150b8908a60c884c51672184c597422586ee0df40018b04843b266426089a6842b0eb4482867b05cd02760db84070139084e635898283f300644d241db843a23920e8cb0d15762c745988b37166a2a8450881b907f90716013871b07bd07061df838f072609dc16983c8833306644d041ab80322cba0d3c0191639069623f8b2c8333005452441558f72291a0a5c0190b8904e659a8003167104a6550801912e9043600a89a882171644084c751148d041e00a894281df1fc458e40af9672028e00c89ac813700544d14063802a293a02fc9a9002a2942028c37d006a1bda027c407020d010601a831d08221112014c44907a21a3428182e4800b06ac002401b8406013a002c0410052001400d800b11a2052a014c13900370104005802903b60104005802904fe03bc62d805f11a2187400588d1003622d4028868b147d017e020800b005223443bf4029922e03bc020809b0146018c00587bd00be142c002810b0b4a000c2da817109ae114c30a8613021202bc01480be815f16ec11540a380161ef42a680a3028a05541cd4063813603bc02f80630081026e077804100be16942da86bd02e213440e0810c80c716940b8873480bf0b8c2308041001603bc02f87bd10f6007c03181d10b6a071405881b3005a00140288b6d16ca101c1bf80af0fba197c0fc82a90bf60474478809a80bf010401680ef000a16d435e81c503821f2c1328199034a1c4c02f4063803e21ec02081d104fa22a4031800b0252005c48f87ad034d0466145811883ef07cc09f40ef81de06ae125804081df010407781ab0016007c5b581db91a21eba0d5c1ab000a03bc0ed8041001616d435e81711256) (ReplayFast.packedGroup 6 0x6a151c0171815063e00b818e8533005c2184297802e123a14ac0170f490a3e00b8922851b005c3d64289802e10e2143c0170ed509e600b86e084eb005c3404271802e0a32013c017004d067600b819c84db005c46e426b802e0f7a0f0c01703c1051e00b814684d3005c3d54261802e0a8a12cc0170cb9095e00b87c084a3005c339424d802e200211dc0170e1d08de00b88f8846b005c3f04233802e1e1a111c017044508ae00b87a8842b005c34a41f7802e1f520f9c01717f107be00b85ee83b7005c33641d3802e1baa0d3c0171835069600b8bde8333005c35b418b802e0b620b1c01705b5058600b82dc82b7005c2c14157802e16020aac0170b09044600b8160820b005c60740cf802e058a049cb2716961fdc272407f80322cd2038c049106d011622a82fd016a011424f8071012616b413682330896134a038c2fd009214dc0854045808a0bf405a8541009202e403f81bd00021f4414e85af00e20d3c0ad40b9816a0bf422a80350556246c1608277034e08aa022c2fd016a012416f853702aa2692015c12d157d00360f980cf020a2c7c015800d168100ae00b8b0f020a2c7c59e811106ee1aac133835305de004c05c8aa304f218c42f385f704fa00ac0f18165008a08d434e4045934231ac023804514261a841f181568057005c0828b1f167a02e4551811106ee2c3c33e8641033200ac02581a504f218c40d7823704ce0acc00988cb119205340e284ad0aae074c31b87cb031618ec0fd8afc834b004c26f419986ee099c15981b30a3a076a088c017020a2c7c0098b3d01722a8c34d83b503322d0c01381b311ca137c06481108333005c3ea8105163e004c13e835f034a21340cc823f165906660828b1f0026091c0cc41a5820a1c7c58f40b9802e2c3c24c86670cfa19dc13c8631037212cc12c86fb07021d1405c8527035e2d0c0e583b50aa615dc2a78b44820b033c0d2837d020a2d020d2c017167a10e44d04189802e1f22082c017167a268421c837706fe2a8c0078188819f033c1268b1e819f033c0828b40819f07cc00b81a51546033c4588b2c819f005c0d280cf154506960f981a5001e08ec4d0822f0d3904160f78b3b002e2bf44d0847f165a09fc62d8b4503ee2a8c3418215001e05940b08b0f0c4206ec123810483ef005c12681f6801b07bc59d801706be26840068a1300262c3c57e81bb049a0fec5518019165a3134019869d03fe1eac30289130d762132126c01310060692006c1a513420034121c8d1037508fe635814a84770df458787a30c4618bc00b800f046b1adc57e422f848e06ea114c01704f1089600b8504842b0804587420f98d606ea0fbc77d163d07ce59d81ef809206920ddc015008d030612880c0830f094405d412f84c6061a08fc0170f8d042600289a281e7048407640eb802e31ca045c0170cfd011e0318017149603ac5248109148a290c0238a55023e1d24079837d148e022c52982fb050e293a08fc017023e291c0238a5500060ddc0318a4b02120a8c522411f808e090452a40478212291407580471491042652180631496042452a80eb1492027452041098d761d240758a49025e0422075c0eb006e28d45208001002e1c3c52140eb81d6047c52241ab82aa1ce40d583fb0e9106ae08481ab025e29220d5c1090022145c0c881a9046203e20d4c2c3118504be521851701e62914352851701e629140d4812f00c6292c38e85490a1e0c340a78a54825f005c0318a4b070228cc0088377149a256c4398a530aaa09e460d867d0d56099c02586310d0e17fc32082ef0566137c5fc85ef07be12a40d9836102a605443fe81af025e083a0d4c017149a145c0798a451486018c52581ab14a605243978a33035229520d5c01700c6292c397871f14a906a613f856b1886005c4ad80631496290c439887514a6003c0d58a450e7206a45268c1b12461b9c3438a35080602ac52084df03ba06cc0fd81fd038a1ff40a981510d5906ae521801700c6292c1be800f04fe30d4370846d0f8a200452041a38f4604920c4c04b038e137a079c0f30e91050e5eb812481e7005c031852d1495011e00b81430e92018c52584070312280c17888dd0ca6196460b8665053628cc0e3868302ca011c0798bcf06c906260a187491486062444e8a328313018c5258407053619a431885b5031229020a1c06310a2292a075c01700c6292c0758a3306fe1bd2092c017093103ae1408c34814f005c37a40a587aa030203fc33f014d01ce00b838517ea0a84052406380920422028c049162100c61bb80030fed005e0398063002e014403f8031045e03ac0248125047e00541c48260824b001459d40318062018c002826881d70014596407f802e01fc0318005163d005e00b804900c601443098142802f01fc02884c701d6005c57c40eb80a2018c0f98125098e014400b8ab500a203ac03f8031098e0d2c00a8019002e044c32f8bef051e0acc039806303561b0413040eb80c6001412b403180c600c400282428063068c028801700c603ac092807f00a200c400784df052e06cc0e381bb098e2c0457c8ab5160a0af400c853f15f6012457f41bb80a201fc03181250d3a2bf458f8b4103fe06bc00c862f035601245eb82568347018c02881a3047e08d20d1c005034503ae0318051000a03ac00c8015165a1bbc52440eb80c6)))) (q (q (ReplayFast.packedGroup 6 0x22613f8c5b000e00340248031008e022424e808f09fe041c17882910c92195c0c5830d066e1dd427885870d7e1cd2047c08f008d0296017804900ae027c018842d05de0854017809f04fe316c0038057043a2a7c594801701962c8a04fc02f04fe316c0038049014a050c04f89a2814b00bc02b899d013f003c117408980920494044864d142a268c3378b46811f04945fd8049011228545588b4881130df400a8088811b04943338363076a07dc200827f011200540bc80468113267413c894280ff1a84017407d861a07ba030c00311661a0c066402f80ae2c740178b2f00fa2844004817100c22a8404488b280fb00bc5978057163a01fc003807d06fa016c13c800c810f06bc359811080ff2cbc02b8b1d0ad601fc046800c80ff000c2d2850b00ae2c74597803b1542235c0e38683073e14bc0b5816f03ea00fc14585950b7604f42df81f1018100be02b8b1d0a26150c0068afb005e1b5c508402f9072204c1f68057001200bc00581710b6a202c26d892b0766040c0e44067924e011a02bc613007a0014009827d18d6042a01ec067074605a402b82770236021c03383a300ae05a413b86cf007a075c052403d807a004c033827d037e037c05e403d8026019c02b8169007a03c4055806700ae004c0b4803d01da021c367807f09be075c04f408780ce0e8c02b816904ee004c01e807f0012098c13282090b8203cc26f81590b2e02a406a814080ff019c1d1801301a60394212807f01fa02c409080f106a20014033801301a601fc1d180e5084a03f4058812118d2042a03fc207041202c2033c6bb00ce01f4002801304fa08fa03ec00500c22cba033c067057e1aba033c06700261aec35281c303d6136c2ce80df0a0e021c2678305017e0f8408d80ba80cf1b3c0098241026a0f140e184db00ce0a742ed8305099616f413b406784820f14009848300ce1294157406784820ddc00986cf026a12ec0e1826303d601ec1e2808f015e061426d808701be1674002807f016e019c00683f50ac60a4c01e84cf00fa163427a8529017d02be199815c80fb165c275815d008e01f400a89a5004e26aa03ec0af00fa266c0dc8974815f02bc05a82d70e02146c37f40b58e12146c38340af8e06146c38240878b5213340934057857e0c0c02b406195421efc58e808705de10b4006803b142200bc00586bd02e216d40f6810100c1023602d8aa1167210b4044c2ef010f0dfc10a4029864a00a2031c0491041017627b8089016a1d3402e856b0a1a01241e583c117120bb41058435010e0b8c0314089872a1aaa031c59100c501d600f8019134e250c21489aa80bb104c0028053809202ba004c00901f60dc402e400980ba0024029846f08d611cc044814509b601d4391408980a611bc2398469084a017407d802f02da083412784e680a7014c0b880c680a701740468089018a206c004844d00a610bc12284db0431023607d80090119017600480fb00ba02360b886c880bb01741ab889b0d790176064881b018e01740b6827b011a1234243825d085d032600480c90246092406b889b0281032606481bf06d5035e1248357018d017607d802f001201740d080c681270894003404586920112040c049096900ee1bf8278805b00ec0168998807700ec3528af8807726640dd800d00762a6c13f877901020ed462f8919061a08d455a4081828e117c0038c5b161100ee01d804915fe003400780811332001c46b873915f20bc457b8015008e091c55a823303a6196425883670afe2c22040c00d00922bfc39c8af900e30df413c405f86fa085201ec67b01c1001e4d481bb007a003c41a8b3500e22d2c58b8081000e2d4c58282b1048e0ed4562824d0ce100f6049807f010220d459a89a904fe01c45a58b17160a001c5a9849d09fe017c28a85bd0ef21dbc13b82cf10b616a40b2816f099e00f400a844d09c22b142328046812701fc59389a900e22d2c5a882bd01260624553409380fe2c9c41a8b3513522d4415e81bb001e020403f8b2700e22d2c377824714362b1420482748103001c5a9800d032220da03fc9a900fe001c5a9801304fa2c140248191169600344d48015008e31ac562828d162d017e13f800716a612742a381ba805b005409b8046800f26a403f810d000e003402f804916961944032800f08021fdc0fb4007821a2c9c58289a9005a006459a827f00be01245a5879f0102136414b8b51162e001c0b2816b007a2b140198c4d04a604bc08c403d84b2179c11540078d9e09fc3cf82d5007a038c04984db000e159426882170b520c2a049c2d504fe01243cf80e30002003c0498ac5022e246456f82c5033500f6024827f0f3e286c26984d706ba16ac2d48007001e00c406b83af007a1db2003c049169609fc0a08007096200cc0e98ac4805b043459389a900be0bc450d800b005a313403f410d89b2020441a8b3513522c5c086801304fa083a086c0491696004c5828ac5051a00340d4823102650206040807116950206086804716ae2c141af8149001a09b45538081164e1fdc07f825f14360c3c00588d1166902065828149001a02045ab426d829200345ab8b0504da027458b426d964e003c5ab8149001a101c0868047160a1c3459a88d1048e286c562826d17f609a458b4149821a011c4d4813700fd005e00b8148838b005c0e2401b802e) (q (ReplayFast.packedGroup 6 0xec0028023001a01bc038800705e200fc07f840704021fe45504037800a008c006803f006611c455d4035802200fc0028057165d00be0088005165e00bc011c07307ca008c01a80370e6501ce0118005157601cc0378005006e029c58e40738046001455d80370502001461a8aa080df00440028b2e804700440118b6d171e07fc11d822905460414007800b0c0e05940e58ab3145a03d406c8076804700144cf806f001e004c005822915422c7450885fd06fe062407a8023013101be0028afb0476039a031c27d051e084a02ec00b0485015e04e805280ab101c0c740518ed2033a026c5b5140d012e4d2822f158101261008205156d010601a83e48053001458a40118c26012400880a9000a2ce446088c515f608044208b37005213645af809704de0a8c0e681cf0436063431f86270b2205fa014c005166e080446288c11666069c5af809704de0a8c2d885df0bf206cc0e681cf02ea059410d81570c8a051421f86c7001e08b42d14011809600440148613000a021c02980b500ea0014141812500e6028a014c005029600a411c8041071a0152025c04910f6018a022c0f7013d0046022804d00c6015c1cb8741009a17ac18186130746004402e804b003a011c014880d00a214ac0564057809a00440248283133e015c6358015035501163098049008a01bc0548005001a014c57d8aa100f6267c00981b7142218140f28139101a2aea022c005008901be00f80630c26014c006801303be1eda02ac4010e2a01fc02a853708b601e417780a9003e2c2c1118b1280ab100403f805500de1c54304800515ee2adc58a8847163101be208841d00820f0424887150a2211240e0809307e602fc0ea85c900dd01fe38a80550ca20b54024808108f214dc22d807905de00140078007016221040e8807f00eb01d457c40818052194402a82d500920a0c002879f001e02c455d80a1154100a6014801f0c26014c040807584022d7c15181b302ca1a5c055402985061e7c00f8029001a0494039873080531944007801f05aa02c402a82830f3e00a44208125045200643268631108626644d289ab107e269c4c1894312ea1f641008b5f04de08440e685df0576073c0da817505e60bd420286428053007c3db82830052006405c82d5003a011c3cf80b10ca200d402a8201001e260c4ba8049108201d420082eb04e60bbc03f800681730a0c00e80470f3e0064014800d134e04ec4a140b5800a052a014c0050f6e02ac00982b5000a052c002805300260a0c1ff8c6b0052003400c898313560e444d34041883a0102058c00d0e2a014a057c005161502ae00287f08153012407340a786fe029a027c04f02b5006e5858ab900362ca2017c00d01522aec0178033080e014a054c00d081200ba052c2030531028e00c879f1285028650880f5161a080c0cb8124811b03ac00a82b3054e011a03fc2950251014e029803b80fe00345a780a3167200ec046407f81462ce40248b4f01422cac03f837f1552003c32884148143089c046407385e219345fd84e90542062a01dc03b1656004c123828f159100ee13f879f143e01cc5648247001e00ec554407f9672012403f4073935a01cc0068015008e1944007841f1551027e00980f8812706f422d80b8811f088434f408d800a1052043c005001901fe0d18b4e80e7095c08f8b3880cf00cc55d406180662ae202fc1ff169e0ae40db403f800a2bea00dc509003500f6024803f133a004c04e828d135a00f44c1403f850a0b544ce805f00c2101c20489ad007e260a030c05f12860bc40f081631862188c3178659000e1994120829b135a25d4100800f010d017e13f800b0cf2260c20481e104d1015e55d8afb161a003c11d405189fe1b34133833703060b2c21d84ee805f01ec58e808d161a01ec58e824b113a16d40068afb154206cc1bf8789157600bc46c8b388067001402f800700a200cc02b82250fe1017e002805f0992018202fc005103e00ce002807f00ae2c2c019802f0482001c02886a1141a017c17880cb00190146002805100ce01842a1875a80cf00143098b1080a30014017807f00a100ce033829f000a01fc1f3800500ce0a7c03f8b130092015c5858033189a003c4cd80310511019e0338005005d019e02b801f0fe2007c40f806103f210b4177822280c301fc006803f014a0184001837704c2018440587b300fd018602b807f0012018404987b31072204c3cb8457003a203c2f0804680c3002403f8401085601840038237000e01cc5524061885601fc3d9800900ae10ac018840106ca198c32b800308360eac1fc836900fe05841888066807f01fc02b87f100ae023c01f8613001a00c413c403f80fe052c047800d00fe015c019809f06be029411280070a16000c2d2806111ae071c0b7852f007e082408e80e90b2a02840c340a580fe015c3f8409f80ae027c1b78b20813f01fc178875b10720ddc10a408f811e184c50a408f80fe015c0448a0e811b08dc0034089844a001c001837704c101fe017827f188601fc017804904fe015c62d8007013e02245908a9f1652267400b8b2303761de413f8c5b0066023c08b80d106420cc41a2841b0b521c4c2538adf09ae04bc12a408980fe027c02b80a5005e003402480310112023c186808d05e20a445f8818a811b01240468a14811f0574156835b0325) (ReplayFast.packedGroup 5 0x60008005015e006e00e820103fe01845954001803a0014015800d00020774585400f802200745908be30cae20c4088825b02b605944294001815e0074002800f153e2674015800d0002044414381db0c4618840dc8019002a199c0038023008e006c0958b2a803700442fc8b21003e006c0618b2880030074008800500562674590800f0032008c000800d005a06c431580151062011c0ca8ab90066030c0598b2b0abe2ca42b68b24805b0074008800502ca003c54f899d0056003450788bb1642072c03b810f002a011c08b8ab9081203d40c084fb033a180430280310c561ae459581af00d6013a015c00501de001409b85b6801700740bd8015135605f44c140098022026a001c0090022001401d800b000600d2005c00b005600b40088005001a09c402e8a14805b0044084402b80220092005c011001600963d980228017004400289a3000a0054023853905de0232004c02d0022001400480870056268c005856b002a011c0088019004601940cf802502be10ca015c011000a2c4400e8011000a002404381a5034e2f8c6068199005500b60048087000a00b400781250cce00dc2bd805b0ca21b5201bc009010e00b4007812d003a06945f1800506fa001c341816500920442016c0670012021c1bf837d049600145028895112206945f18a9d003a08045af809704de04440ec818d047a059c6254009803a0014004802d03d222bc502800b03be2a72016c01d002200240028aa5162209bc10082a302e62d7c0b281b303be04fc000800b1346285400a80a5008e0c5c55f4009801200740088005001e077c5884009803a024400282cd034a04940d382f10c0220c43338009005a01340e3800700aa2ada016c01d080e08143e28036801300740d288310cae2f8c0a7830d059a0bc4203800f000a00241528023048e011c24b8a19069a0804506401f80b2101c29d8154803b007c0028999000a06ec00e802d0ca2021a00ec03f005a2344123801d04ae282200ec271003900b60058005005a015a033c1a304c2008a016c49f007e2664505802d005d015e0078005007e00745808a9b13320dfc144403f8022169a00ec0110b4e015c01f801c808b09f40418044803b019c011801d0a6100fe009800500ce008c13e8651001a047c01f4067802600141db8651048e003412b8ab480af001457c401f803e12d201fcc6b1569007e00f8022806f036c04a815a806b049404487a30045000e1bb837d000500b60168b00805f006401140038006001a011c02f00460014508402381ce01bc01b803f004600140068b1d00260a340338034806f00440378023000a00340388007006e))) (q (ReplayFast.packedGroup 4 0x74011800f000a027400bc6bb0075003e00e8011000a045400989a316222a9400a83e5008e20741238abf0482017a001c01d0002021c006802300260014003800310ae1aac3af82b306ee005c0078b13051a012a007c005000e004c3af885705661aac1bb8017001e007400289ab010e004c58c828d045e2b1a00bc011000a2d345a3800f804e0cbc135400380020f94177808700fa00040068023055a0acc177800f00220ab41598c5f076a0d441778005000e021c04581f30006014c2038b4d0b422d1a001c2ef055a0acc00b807b0005005e008801d045218c40d28be3000a0d440038013002d003e008801d06a200140038013034a08a45f18631001e011c00bc24711a202dc00b8b1103322afa00bc01d000a06942fa808703e60d44009825708062b1c4508ac1156e260c00b826b03ba0544010815303fa07ec0428042801f004400e8087043e0014007831500762d2412b80331585003e00e8011043e0b3418a8b48801b004400780010f66003400e400f800a207a006c013000a09f40a5801904261944146800c800700cc01c4001800602bc008801d000a0004125800d0b6a06cc45e8b21003606bc028862f0c5618145fd8667001e00cc00f8ab8801f00440068b2b0abe003a00fc409022619c406e80db04a208cc1ed844700d1) (q (ReplayFast.packedGroup 3 0x1c0438013000a018a004c011004a004400080050006268c2a483d707ca0f0c004842100da06ea004c01d00220014000800316221c7c0298013074615d41c1817704dd001e00480070d4a0002004c001000623540224007800a042c0208000800700340118001000a004c00186510012001c0d4800b001e269432881ba801f007400280470026079c0b2869703c606cc0a681c5011d002e3288047032220ea004c011000a008c00986510322011c00b8005025a0024005883a80070074000800d0046004c002808700060454007801916322a74120805300f604c45068575005206b40238247156e012422c40198022) (ReplayFast.packedGroup 1 0xe8009000e021c002800b000200f44cd4001800a00540238003001600041c183c307ca15241eb806d07461082005c023000a00bc0a580090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21077 : (runProg 6 (evenMask 217) (s21077,get4 s21077 0) p21077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h73 h75 h82 h83 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s21077 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5748,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1484,(R Z6882 u68 68),Z1484,Z1484⟩,Z2295,Z3445⟩,⟨⟨Z357,Z6136,Z357,Z357⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2471 48),Z3769⟩,⟨⟨Z705,Z6544,Z705,Z705⟩,⟨(R u118 Z1960 118),(R (R Z7572 u83 83) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u118 Z2870 118),Z4874⟩,⟨⟨Z1184,(R Z6763 u68 68),Z1184,Z1184⟩,⟨Z2146,(R Z7671 u85 85),Z2146,Z2146⟩,(R Z3127 u57 57),Z5530⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5837,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u32 Z1534 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2334,Z3522⟩,⟨⟨Z498,(R Z6299 u83 83),Z498,Z498⟩,⟨(R u3 Z1772 3),(R Z7218 u83 83),(R u3 Z1772 3),(R u3 Z1772 3)⟩,Z2645,Z3847⟩,⟨⟨Z766,Z6628,Z766,Z766⟩,⟨Z2010,(R Z7590 u83 83),Z2010,Z2010⟩,(R (R Z2967 u50 50) u57 57),Z5056⟩,⟨⟨(R u96 Z1241 96),(R (R Z6810 u68 68) u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2179,(R Z7717 u89 89),Z2179,Z2179⟩,(R Z3182 u54 54),Z5567⟩⟩,⟨⟨⟨Z267,(R (R Z5978 u68 68) u83 83),Z267,Z267⟩,⟨(R u32 Z1580 32),(R (R Z7095 u83 83) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2352 48),Z3618⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6413 u83 83),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1846,(R Z7417 u83 83),Z1846,Z1846⟩,(R u49 Z2694 49),Z3875⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),(R Z6716 u68 68),(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨(R u48 Z2039 48),(R Z7609 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3023 u51 51) u57 57),Z5267⟩,⟨⟨(R u82 Z1348 82),(R (R Z6828 u68 68) u85 85),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u75 Z2219 75),Z7793,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3253,Z5616⟩⟩,⟨⟨⟨Z298,(R Z6049 u83 83),Z298,Z298⟩,⟨(R u96 Z1643 96),(R Z7117 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2405 48),Z3699⟩,⟨⟨Z647,(R Z6468 u85 85),Z647,Z647⟩,⟨Z1901,Z7446,Z1901,Z1901⟩,Z2796,Z4364⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6738 u68 68),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2084,(R (R Z7640 u85 85) u89 89),Z2084,Z2084⟩,Z3092,Z5402⟩,⟨⟨(R u32 Z1431 32),(R Z6849 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2253 48),Z3322,Z5698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5752,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1508,(R Z6934 u85 85),Z1508,Z1508⟩,Z2313,Z3452⟩,⟨⟨Z382,Z6160,Z382,Z382⟩,⟨(R (R Z1733 u33 33) u50 50),Z7150,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2475 112),Z3793⟩,⟨⟨Z720,Z6564,Z720,Z720⟩,⟨(R u118 Z1970 118),(R (R Z7577 u83 83) u85 85),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u113 Z2921 113),Z4896⟩,⟨⟨(R Z1198 u85 85),(R Z6783 u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2162,(R Z7688 u89 89),Z2162,Z2162⟩,Z3137,Z5538⟩⟩,⟨⟨⟨Z160,Z5864,Z160,Z160⟩,⟨(R u96 Z1548 96),(R Z6985 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2339,Z3553⟩,⟨⟨Z504,Z6320,Z504,Z504⟩,⟨Z1796,(R Z7226 u83 83),Z1796,Z1796⟩,(R (R Z2649 u50 50) u51 51),Z3855⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6652,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2017,(R Z7595 u83 83),Z2017,Z2017⟩,Z2982,Z5114⟩,⟨⟨(R u96 Z1247 96),(R (R Z6815 u68 68) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2183,Z7753,Z2183,Z2183⟩,(R u118 Z3192 118),Z5571⟩⟩,⟨⟨⟨Z276,(R Z5992 u68 68),Z276,Z276⟩,⟨(R u96 Z1601 96),(R Z7099 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2364 48),Z3635⟩,⟨⟨(R u75 Z594 75),(R Z6417 u83 83),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1856,(R Z7422 u83 83),Z1856,Z1856⟩,(R u118 Z2774 118),Z3880⟩,⟨⟨(R u3 Z953 3),(R Z6721 u68 68),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u48 Z2050 48),(R Z7614 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3041,Z5335⟩,⟨⟨(R Z1356 u89 89),(R (R Z6832 u68 68) u89 89),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2227,Z7814,Z2227,Z2227⟩,Z3261,Z5646⟩⟩,⟨⟨⟨Z320,Z6080,Z320,Z320⟩,⟨(R u96 Z1647 96),(R Z7121 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2428 112),Z3706⟩,⟨⟨(R Z665 u73 73),(R Z6488 u85 85),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1920 u117 117),Z7455,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2813 u51 51),Z4688⟩,⟨⟨(R u82 Z1133 82),(R Z6742 u68 68),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2110,(R Z7649 u85 85),Z2110,Z2110⟩,Z3104,Z5416⟩,⟨⟨(R u96 Z1445 96),(R Z6855 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2260 48),Z3331,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5785,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1516 u85 85),(R Z6962 u83 83),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2326,Z3460⟩,⟨⟨Z459,(R Z6181 u83 83),Z459,Z459⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7157,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2481 112),Z3821⟩,⟨⟨(R Z746 u11 11),Z6588,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1990,(R (R Z7581 u83 83) u89 89),Z1990,Z1990⟩,(R u113 Z2933 113),Z4903⟩,⟨⟨(R u32 Z1218 32),(R Z6787 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2167,(R Z7704 u89 89),Z2167,Z2167⟩,Z3150,Z5547⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1559 96),Z7035,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2343,Z3561⟩,⟨⟨(R Z510 u73 73),Z6340,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7235 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2673,Z3866⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6692,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2021,(R Z7599 u83 83),Z2021,Z2021⟩,(R Z2997 u114 114),Z5156⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6819 u68 68) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2187,Z7772,Z2187,Z2187⟩,Z3222,Z5578⟩⟩,⟨⟨⟨Z284,(R Z6004 u68 68),Z284,Z284⟩,⟨(R u96 Z1605 96),(R Z7104 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2378 112),Z3649⟩,⟨⟨Z621,(R Z6436 u83 83),Z621,Z621⟩,⟨(R Z1869 u68 68),(R Z7427 u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4132⟩,⟨⟨Z1008,(R Z6728 u68 68),Z1008,Z1008⟩,⟨(R u112 Z2065 112),(R Z7620 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3050 u115 115),Z5339⟩,⟨⟨Z1375,(R Z6839 u68 68),Z1375,Z1375⟩,(R u75 Z2231 75),(R u48 (R u32 Z3280 32) 48),Z5671⟩⟩,⟨⟨⟨Z346,Z6112,Z346,Z346⟩,⟨(R u96 Z1652 96),Z7133,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2432 112),Z3739⟩,⟨⟨(R Z670 u73 73),(R Z6508 u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1931,Z7484,Z1931,Z1931⟩,(R (R Z2836 u115 115) u117 117),Z4767⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),(R Z6747 u68 68),(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R Z2133 u73 73),(R Z7657 u85 85),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3109,Z5513⟩,⟨⟨(R u96 Z1452 96),(R Z6860 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2274 112),Z3339,Z5728⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5832,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1523 32),(R Z6967 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2330,Z3503⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6208,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1761 u114 114),Z7172,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3829⟩,⟨⟨(R u75 Z762 75),Z6608,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z2004,(R (R Z7586 u83 83) u89 89),Z2004,Z2004⟩,Z2958,Z5020⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6806 u68 68) u83 83) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2172,(R Z7709 u89 89),Z2172,Z2172⟩,(R Z3156 u117 117),Z5562⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z5956 u68 68),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1575 32),Z7073,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2347,Z3613⟩,⟨⟨(R u75 Z557 75),(R (R Z6404 u83 83) u85 85),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1828,(R Z7413 u83 83),Z1828,Z1828⟩,(R (R Z2677 u114 114) u115 115),Z3871⟩,⟨⟨(R u82 Z920 82),Z6708,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2027,(R Z7604 u83 83),Z2027,Z2027⟩,Z3009,Z5189⟩,⟨⟨Z1317,(R (R Z6823 u68 68) u85 85),Z1317,Z1317⟩,⟨Z2201,Z7783,Z2201,Z2201⟩,Z3249,Z5583⟩⟩,⟨⟨⟨Z293,(R Z6024 u68 68),Z293,Z293⟩,⟨(R u32 Z1628 32),(R Z7109 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2388 112),Z3666⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6452 u85 85) u89 89),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7435 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2787,Z4172⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z6733 u68 68),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u112 Z2073 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3075,Z5372⟩,⟨⟨(R u32 Z1414 32),(R Z6845 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2236,(R u112 (R u96 Z3306 96) 112),Z5689⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6124 u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1657 96),Z7137,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2437 112),Z3763⟩,⟨⟨Z697,(R Z6528 u89 89),Z697,Z697⟩,⟨(R u118 Z1953 118),(R (R Z7568 u83 83) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z2864 u54 54),Z4860⟩,⟨⟨Z1161,(R (R Z6753 u68 68) u89 89),Z1161,Z1161⟩,⟨Z2139,(R Z7664 u85 85),Z2139,Z2139⟩,Z3119,Z5525⟩,⟨⟨Z1466,(R Z6867 u68 68),Z1466,Z1466⟩,(R u112 Z2281 112),Z3395,Z5744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1485,(R Z6888 u83 83),Z1485,Z1485⟩,Z2300,Z3446⟩,⟨⟨Z359,Z6140,Z359,Z359⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7145,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2472 112),Z3771⟩,⟨⟨Z707,Z6548,Z707,Z707⟩,⟨(R u118 Z1962 118),(R (R Z7574 u83 83) u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u118 Z2878 118),Z4880⟩,⟨⟨Z1194,(R (R Z6780 u68 68) u83 83),Z1194,Z1194⟩,⟨Z2151,(R Z7672 u85 85),Z2151,Z2151⟩,(R Z3130 u57 57),Z5531⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5849,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u32 Z1535 32),(R Z6975 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2335,Z3524⟩,⟨⟨Z501,(R Z6300 u83 83),Z501,Z501⟩,⟨(R u3 Z1774 3),(R Z7219 u83 83),(R u3 Z1774 3),(R u3 Z1774 3)⟩,Z2646,Z3849⟩,⟨⟨(R u75 Z768 75),Z6632,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z2014,(R Z7591 u83 83),Z2014,Z2014⟩,(R (R Z2968 u50 50) u57 57),Z5072⟩,⟨⟨(R u96 Z1242 96),(R (R Z6811 u68 68) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2180,(R Z7731 u89 89),Z2180,Z2180⟩,(R Z3184 u54 54),Z5568⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z5979 u68 68) u83 83),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1581 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2360 48),Z3619⟩,⟨⟨(R Z588 u11 11),(R Z6414 u83 83),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1847,(R Z7419 u83 83),Z1847,Z1847⟩,(R u49 Z2698 49),Z3876⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R Z6718 u68 68) u83 83),(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨(R u48 Z2041 48),(R Z7610 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3031,Z5306⟩,⟨⟨(R u82 Z1350 82),(R (R Z6829 u68 68) u89 89),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2223,Z7795,Z2223,Z2223⟩,Z3255,Z5628⟩⟩,⟨⟨⟨Z300,(R Z6051 u83 83),Z300,Z300⟩,⟨(R u96 Z1644 96),(R Z7118 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2408 48),Z3701⟩,⟨⟨Z648,(R Z6472 u85 85),Z648,Z648⟩,⟨Z1906,Z7452,Z1906,Z1906⟩,Z2797,Z4512⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6739 u68 68),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7642 u85 85) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3099,Z5410⟩,⟨⟨(R u32 Z1432 32),(R Z6852 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2254 48),Z3324,Z5701⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5764,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6959 u83 83) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2314,Z3454⟩,⟨⟨Z403,Z6164,Z403,Z403⟩,⟨(R (R Z1734 u2 2) u33 33),Z7151,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u112 Z2477 112),Z3794⟩,⟨⟨Z721,Z6568,Z721,Z721⟩,⟨Z1972,(R (R Z7578 u83 83) u89 89),Z1972,Z1972⟩,(R u113 Z2924 113),Z4897⟩,⟨⟨Z1201,(R Z6784 u68 68),Z1201,Z1201⟩,⟨Z2164,(R Z7690 u89 89),Z2164,Z2164⟩,Z3143,Z5539⟩⟩,⟨⟨⟨Z161,Z5865,Z161,Z161⟩,⟨(R u96 Z1556 96),(R Z6986 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2340,Z3557⟩,⟨⟨(R Z506 u73 73),Z6324,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1812 u115 115),(R Z7228 u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R (R Z2650 u50 50) u51 51),Z3859⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6660,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2018,(R Z7596 u83 83),Z2018,Z2018⟩,Z2991,Z5137⟩,⟨⟨Z1255,(R (R Z6816 u68 68) u83 83),Z1255,Z1255⟩,⟨Z2184,Z7765,Z2184,Z2184⟩,(R u118 Z3193 118),Z5574⟩⟩,⟨⟨⟨Z277,(R Z5994 u68 68),Z277,Z277⟩,⟨(R u96 Z1602 96),(R Z7100 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2375 112),Z3637⟩,⟨⟨(R u75 Z595 75),(R Z6419 u83 83),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1858,(R (R Z7423 u85 85) u89 89),Z1858,Z1858⟩,(R u118 Z2776 118),Z3881⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6722 u68 68),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u112 Z2058 112),(R Z7615 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3046 u115 115),Z5336⟩,⟨⟨Z1360,(R (R Z6835 u68 68) u89 89),Z1360,Z1360⟩,⟨(R u75 Z2228 75),Z7816,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3262,Z5649⟩⟩,⟨⟨⟨Z340,Z6088,Z340,Z340⟩,⟨(R u96 Z1648 96),(R Z7124 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2429 112),Z3708⟩,⟨⟨(R Z666 u73 73),(R Z6492 u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1922 u117 117),Z7457,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2821,Z4720⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),(R Z6744 u68 68),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨Z2112,(R Z7652 u85 85),Z2112,Z2112⟩,Z3105,Z5417⟩,⟨⟨(R u96 Z1446 96),(R Z6856 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2261 48),Z3333,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5788,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6963 u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2327,Z3462⟩,⟨⟨Z471,(R Z6182 u83 83),Z471,Z471⟩,⟨Z1749,Z7167,Z1749,Z1749⟩,(R u112 Z2482 112),Z3823⟩,⟨⟨Z748,Z6592,Z748,Z748⟩,⟨Z1992,(R (R Z7582 u83 83) u89 89),Z1992,Z1992⟩,(R u113 Z2936 113),Z4920⟩,⟨⟨(R u32 Z1219 32),(R Z6790 u68 68),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2169,(R Z7705 u89 89),Z2169,Z2169⟩,(R Z3152 u117 117),Z5548⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5870,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1560 96),(R Z7040 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2344,Z3564⟩,⟨⟨(R u75 Z544 75),Z6344,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1818,Z7258,Z1818,Z1818⟩,Z2674,Z3868⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6696,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2022,(R Z7601 u83 83),Z2022,Z2022⟩,(R Z2998 u114 114),Z5158⟩,⟨⟨Z1307,(R (R Z6820 u68 68) u85 85),Z1307,Z1307⟩,⟨Z2188,Z7773,Z2188,Z2188⟩,Z3226,Z5579⟩⟩,⟨⟨⟨Z289,(R Z6008 u68 68),Z289,Z289⟩,⟨(R u96 Z1606 96),(R Z7105 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2385 112),Z3661⟩,⟨⟨Z622,(R Z6444 u83 83),Z622,Z622⟩,⟨(R Z1870 u68 68),(R Z7431 u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4152⟩,⟨⟨Z1009,(R Z6729 u68 68),Z1009,Z1009⟩,⟨(R u112 Z2067 112),(R Z7627 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052,Z5362⟩,⟨⟨(R Z1385 u11 11),(R Z6840 u68 68),(R Z1385 u11 11),(R Z1385 u11 11)⟩,Z2232,(R u48 (R u32 Z3283 32) 48),Z5680⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6117 u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1653 96),Z7134,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2433 112),Z3756⟩,⟨⟨Z671,(R Z6512 u89 89),Z671,Z671⟩,⟨Z1937,Z7487,Z1937,Z1937⟩,(R Z2838 u115 115),Z4798⟩,⟨⟨Z1148,(R Z6749 u68 68),Z1148,Z1148⟩,⟨(R Z2134 u73 73),(R Z7659 u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3113,Z5521⟩,⟨⟨(R u96 Z1456 96),(R Z6861 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2275 112),Z3372,Z5731⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5833,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1530 32),(R Z6968 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2331,Z3517⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6220,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1762 u114 114),(R (R Z7215 u83 83) u85 85),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u113 Z2518 113),Z3830⟩,⟨⟨(R u75 Z763 75),Z6616,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z2006,(R (R Z7587 u83 83) u89 89),Z2006,Z2006⟩,Z2959,Z5041⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2176,(R Z7710 u89 89),Z2176,Z2176⟩,Z3158,Z5563⟩⟩,⟨⟨⟨Z247,(R Z5960 u68 68),Z247,Z247⟩,⟨(R u32 Z1576 32),Z7075,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2348,Z3614⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6409 u83 83),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1832,(R Z7414 u83 83),Z1832,Z1832⟩,(R Z2679 u115 115),Z3872⟩,⟨⟨(R u82 Z921 82),Z6712,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z2028,(R Z7605 u83 83),Z2028,Z2028⟩,Z3018,Z5191⟩,⟨⟨(R Z1328 u18 18),(R (R Z6825 u68 68) u85 85),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2203,Z7784,Z2203,Z2203⟩,Z3250,Z5585⟩⟩,⟨⟨⟨Z294,(R Z6028 u68 68),Z294,Z294⟩,⟨(R u32 Z1629 32),(R Z7110 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2389 112),Z3668⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6456 u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7437 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2789,Z4184⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6735 u68 68) u83 83),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2074 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3078,Z5374⟩,⟨⟨(R u32 Z1420 32),(R Z6846 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2243 48),(R u112 (R u96 Z3309 96) 112),Z5692⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6128 u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1658 96),Z7138,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u48 Z2457 48),Z3764⟩,⟨⟨Z702,(R Z6532 u89 89),Z702,Z702⟩,⟨Z1955,(R (R Z7569 u83 83) u85 85),Z1955,Z1955⟩,Z2865,Z4867⟩,⟨⟨Z1164,(R Z6754 u68 68),Z1164,Z1164⟩,⟨Z2142,(R Z7665 u85 85),Z2142,Z2142⟩,Z3120,Z5526⟩,⟨⟨Z1471,(R Z6868 u68 68),Z1471,Z1471⟩,(R u112 Z2285 112),Z3412,Z5745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1486,(R Z6904 u83 83),Z1486,Z1486⟩,Z2311,Z3447⟩,⟨⟨Z360,Z6148,Z360,Z360⟩,⟨Z1712,Z7148,Z1712,Z1712⟩,(R u112 Z2473 112),Z3773⟩,⟨⟨Z715,Z6556,Z715,Z715⟩,⟨(R u118 Z1967 118),(R (R Z7575 u83 83) u85 85),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u118 Z2879 118),Z4881⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6781 u68 68) u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2156,(R Z7683 u85 85),Z2156,Z2156⟩,(R Z3131 u57 57),Z5534⟩⟩,⟨⟨⟨Z158,Z5851,Z158,Z158⟩,⟨(R u96 Z1546 96),(R Z6981 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2337,Z3525⟩,⟨⟨Z502,(R Z6304 u85 85),Z502,Z502⟩,⟨(R u3 Z1783 3),(R Z7220 u83 83),(R u3 Z1783 3),(R u3 Z1783 3)⟩,Z2647,Z3852⟩,⟨⟨(R u75 Z769 75),Z6644,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z2015,(R Z7593 u83 83),Z2015,Z2015⟩,(R (R Z2970 u50 50) u57 57),Z5087⟩,⟨⟨(R u96 Z1244 96),(R (R Z6812 u68 68) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2181,Z7741,Z2181,Z2181⟩,(R u118 Z3189 118),Z5569⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z5980 u68 68) u83 83),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1599 96),(R Z7097 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2362 48),Z3620⟩,⟨⟨(R Z590 u11 11),(R Z6415 u83 83),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1850,(R Z7420 u83 83),Z1850,Z1850⟩,(R u49 Z2699 49),Z3878⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R Z6719 u68 68) u85 85),(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R u48 Z2047 48),(R Z7611 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3032,Z5309⟩,⟨⟨(R u82 Z1351 82),(R (R Z6830 u68 68) u89 89),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u75 Z2224 75),Z7802,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3258,Z5644⟩⟩,⟨⟨⟨Z308,(R Z6052 u83 83),Z308,Z308⟩,⟨(R u96 Z1645 96),(R Z7119 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2409 48),Z3703⟩,⟨⟨Z652,(R Z6480 u85 85),Z652,Z652⟩,⟨Z1912,Z7453,Z1912,Z1912⟩,Z2802,Z4584⟩,⟨⟨Z1095,(R Z6740 u68 68),Z1095,Z1095⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7643 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3101,Z5411⟩,⟨⟨(R u96 Z1440 96),(R Z6853 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2255 48),Z3326,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6960 u83 83) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2315,Z3455⟩,⟨⟨(R Z404 u68 68),Z6165,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7154,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2478 112),Z3799⟩,⟨⟨Z723,Z6572,Z723,Z723⟩,⟨Z1977,(R (R Z7579 u83 83) u89 89),Z1977,Z1977⟩,(R u113 Z2927 113),Z4900⟩,⟨⟨(R u32 Z1203 32),(R Z6785 u68 68),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2165,(R Z7697 u89 89),Z2165,Z2165⟩,Z3144,Z5541⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1557 96),Z7002,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2341,Z3559⟩,⟨⟨(R Z507 u73 73),Z6328,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7229 u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z2652 u50 50) u51 51),Z3860⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6668,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2019,(R Z7597 u83 83),Z2019,Z2019⟩,(R Z2993 u114 114),Z5143⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6817 u68 68) u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2185,Z7769,Z2185,Z2185⟩,Z3207,Z5576⟩⟩,⟨⟨⟨Z282,(R Z5996 u68 68),Z282,Z282⟩,⟨(R u96 Z1603 96),(R Z7101 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2376 112),Z3639⟩,⟨⟨(R Z617 u68 68),(R Z6420 u83 83),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1865,(R Z7424 u85 85),Z1865,Z1865⟩,(R u118 Z2780 118),Z4028⟩,⟨⟨Z989,(R Z6723 u68 68),Z989,Z989⟩,⟨(R u112 Z2061 112),(R Z7616 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3047 u115 115),Z5337⟩,⟨⟨Z1364,(R (R Z6836 u68 68) u89 89),Z1364,Z1364⟩,⟨Z2229,Z7831,Z2229,Z2229⟩,Z3264,Z5651⟩⟩,⟨⟨⟨Z341,Z6092,Z341,Z341⟩,⟨(R u96 Z1649 96),(R Z7127 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2430 112),Z3710⟩,⟨⟨(R Z667 u73 73),(R Z6496 u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1923 u117 117),Z7460,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z2834 u115 115) u117 117),Z4732⟩,⟨⟨(R u82 Z1138 82),(R Z6745 u68 68),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2115,(R Z7653 u85 85),Z2115,Z2115⟩,Z3107,Z5474⟩,⟨⟨(R u96 Z1450 96),(R Z6857 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2269 112),Z3335,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5824,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6964 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2328,Z3467⟩,⟨⟨Z472,(R Z6183 u83 83),Z472,Z472⟩,⟨Z1751,Z7168,Z1751,Z1751⟩,(R u112 Z2484 112),Z3827⟩,⟨⟨(R Z749 u11 11),Z6600,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1993,(R (R Z7584 u83 83) u89 89),Z1993,Z1993⟩,(R Z2942 u89 89),Z4951⟩,⟨⟨(R u32 Z1221 32),(R Z6791 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,(R Z7706 u89 89),Z2170,Z2170⟩,(R Z3153 u117 117),Z5550⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5871,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1570,(R Z7069 u83 83),Z1570,Z1570⟩,Z2345,Z3566⟩,⟨⟨(R u75 Z545 75),Z6348,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1821,(R (R Z7411 u83 83) u85 85),Z1821,Z1821⟩,(R (R Z2675 u114 114) u115 115),Z3869⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6700,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2024,(R Z7602 u83 83),Z2024,Z2024⟩,Z3005,Z5171⟩,⟨⟨Z1313,(R (R Z6821 u68 68) u85 85),Z1313,Z1313⟩,⟨Z2189,Z7775,Z2189,Z2189⟩,Z3235,Z5580⟩⟩,⟨⟨⟨Z291,(R Z6016 u68 68),Z291,Z291⟩,⟨(R u96 Z1607 96),(R Z7106 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2386 112),Z3663⟩,⟨⟨Z628,(R Z6448 u83 83),Z628,Z628⟩,⟨Z1871,(R Z7432 u85 85),Z1871,Z1871⟩,(R u118 (R Z2784 u117 117) 118),Z4164⟩,⟨⟨(R u82 Z1028 82),(R Z6730 u68 68),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u112 Z2070 112),(R Z7629 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3054,Z5368⟩,⟨⟨(R u75 Z1405 75),(R Z6841 u68 68),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u75 Z2233 75),(R u48 (R u32 Z3284 32) 48),Z5681⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6119 u83 83),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1654 96),Z7135,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2435 112),Z3758⟩,⟨⟨Z676,(R Z6520 u89 89),Z676,Z676⟩,⟨Z1942,Z7488,Z1942,Z1942⟩,(R (R Z2839 u115 115) u117 117),Z4819⟩,⟨⟨Z1152,(R (R Z6751 u68 68) u83 83),Z1152,Z1152⟩,⟨(R Z2135 u73 73),(R Z7660 u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3114,Z5522⟩,⟨⟨(R u96 Z1457 96),(R Z6862 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2279 112),Z3375,Z5742⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5834,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1532 32),(R Z6969 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2332,Z3519⟩,⟨⟨Z496,Z6224,Z496,Z496⟩,⟨(R Z1763 u114 114),(R (R Z7216 u83 83) u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3831⟩,⟨⟨Z764,Z6620,Z764,Z764⟩,⟨Z2007,(R Z7588 u83 83),Z2007,Z2007⟩,Z2962,Z5053⟩,⟨⟨(R u96 Z1236 96),(R (R Z6808 u68 68) u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2177,(R Z7711 u89 89),Z2177,Z2177⟩,(R Z3179 u54 54),Z5564⟩⟩,⟨⟨⟨Z261,(R Z5964 u68 68),Z261,Z261⟩,⟨(R u32 Z1577 32),Z7079,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2350 48),Z3615⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6411 u83 83),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1834,(R Z7415 u83 83),Z1834,Z1834⟩,(R u49 Z2692 49),Z3873⟩,⟨⟨(R u82 Z926 82),(R Z6713 u68 68),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u48 Z2032 48),(R Z7606 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3020 u51 51) u57 57),Z5192⟩,⟨⟨(R Z1333 u18 18),(R (R Z6826 u68 68) u85 85),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2217,Z7785,Z2217,Z2217⟩,Z3251,Z5586⟩⟩,⟨⟨⟨Z295,Z6032,Z295,Z295⟩,⟨(R u32 Z1636 32),(R Z7111 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2402 48),Z3670⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6460 u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7443 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2791,Z4308⟩,⟨⟨(R Z1064 u17 17),(R (R Z6736 u68 68) u85 85),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u112 Z2076 112),(R (R Z7636 u85 85) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3080,Z5393⟩,⟨⟨(R u32 Z1426 32),(R Z6847 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2247 48),(R u112 (R u96 Z3310 96) 112),Z5694⟩⟩,⟨⟨⟨Z354,Z6130,Z354,Z354⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7139,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2461 48),Z3765⟩,⟨⟨Z703,Z6536,Z703,Z703⟩,⟨(R u118 Z1956 118),(R (R Z7570 u83 83) u85 85),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R Z2866 u54 54),Z4869⟩,⟨⟨Z1167,(R Z6755 u68 68),Z1167,Z1167⟩,⟨Z2144,(R Z7666 u85 85),Z2144,Z2144⟩,Z3121,Z5528⟩,⟨⟨Z1477,(R Z6880 u68 68),Z1477,Z1477⟩,(R u112 Z2286 112),Z3420,Z5746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5751,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1502,(R Z6933 u83 83),Z1502,Z1502⟩,Z2312,Z3449⟩,⟨⟨Z379,Z6156,Z379,Z379⟩,⟨Z1723,Z7149,Z1723,Z1723⟩,(R u112 Z2474 112),Z3774⟩,⟨⟨Z719,Z6560,Z719,Z719⟩,⟨(R u118 Z1969 118),(R (R Z7576 u83 83) u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2891,Z4895⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6782 u68 68) u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2159,(R Z7684 u85 85),Z2159,Z2159⟩,Z3132,Z5537⟩⟩,⟨⟨⟨Z159,Z5859,Z159,Z159⟩,⟨(R u96 Z1547 96),(R Z6983 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2338,Z3540⟩,⟨⟨Z503,(R Z6308 u89 89),Z503,Z503⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7224 u83 83),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2648,Z3854⟩,⟨⟨Z774,Z6648,Z774,Z774⟩,⟨Z2016,(R Z7594 u83 83),Z2016,Z2016⟩,(R (R Z2971 u50 50) u57 57),Z5108⟩,⟨⟨(R u96 Z1245 96),(R (R Z6814 u68 68) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2182,Z7747,Z2182,Z2182⟩,Z3190,Z5570⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z5984 u68 68) u85 85),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1600 96),(R Z7098 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2363 48),Z3632⟩,⟨⟨Z591,(R Z6416 u83 83),Z591,Z591⟩,⟨Z1852,(R Z7421 u83 83),Z1852,Z1852⟩,(R u49 Z2700 49),Z3879⟩,⟨⟨Z941,(R (R Z6720 u68 68) u89 89),Z941,Z941⟩,⟨(R u48 Z2048 48),(R Z7612 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3037,Z5330⟩,⟨⟨(R u82 Z1353 82),(R (R Z6831 u68 68) u89 89),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2226,Z7813,Z2226,Z2226⟩,Z3260,Z5645⟩⟩,⟨⟨⟨Z309,(R Z6056 u85 85),Z309,Z309⟩,⟨(R u96 Z1646 96),(R Z7120 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2410 48),Z3704⟩,⟨⟨Z660,(R Z6484 u85 85),Z660,Z660⟩,⟨(R Z1918 u117 117),Z7454,(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z2807,Z4644⟩,⟨⟨Z1103,(R Z6741 u68 68),Z1103,Z1103⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7645 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3103,Z5414⟩,⟨⟨(R u96 Z1444 96),(R Z6854 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2259 48),Z3328,Z5703⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5767,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1515 u89 89),(R Z6961 u83 83),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2319,Z3456⟩,⟨⟨(R Z405 u68 68),Z6168,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7156,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2479 112),Z3820⟩,⟨⟨Z724,Z6580,Z724,Z724⟩,⟨Z1989,(R (R Z7580 u83 83) u89 89),Z1989,Z1989⟩,(R u113 Z2930 113),Z4902⟩,⟨⟨(R u32 Z1215 32),(R Z6786 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2166,(R Z7698 u89 89),Z2166,Z2166⟩,Z3147,Z5543⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5867,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1558 96),Z7021,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2342,Z3560⟩,⟨⟨(R Z509 u73 73),Z6336,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7231 u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2672,Z3861⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6672,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2020,(R Z7598 u83 83),Z2020,Z2020⟩,(R Z2994 u114 114),Z5147⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6818 u68 68) u85 85) u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2186,Z7770,Z2186,Z2186⟩,Z3211,Z5577⟩⟩,⟨⟨⟨Z283,(R Z6000 u68 68),Z283,Z283⟩,⟨(R u96 Z1604 96),(R Z7103 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2377 112),Z3641⟩,⟨⟨Z618,(R Z6428 u83 83),Z618,Z618⟩,⟨(R Z1866 u68 68),(R Z7425 u85 85),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4044⟩,⟨⟨Z999,(R Z6724 u68 68),Z999,Z999⟩,⟨(R u112 Z2064 112),(R Z7617 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3049 u115 115),Z5338⟩,⟨⟨Z1373,(R (R Z6838 u68 68) u89 89),Z1373,Z1373⟩,(R u75 Z2230 75),(R u48 (R u32 Z3274 32) 48),Z5662⟩⟩,⟨⟨⟨Z342,Z6100,Z342,Z342⟩,⟨(R u96 Z1651 96),Z7131,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2431 112),Z3735⟩,⟨⟨(R Z669 u73 73),(R Z6504 u89 89),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1924,Z7473,Z1924,Z1924⟩,(R (R Z2835 u115 115) u117 117),Z4761⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),(R Z6746 u68 68),(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨(R Z2131 u73 73),(R Z7656 u85 85),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3108,Z5505⟩,⟨⟨(R u96 Z1451 96),(R Z6859 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2273 112),Z3337,Z5716⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5831,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1520 32),(R Z6965 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2329,Z3501⟩,⟨⟨Z478,(R Z6184 u83 83),Z478,Z478⟩,⟨(R Z1759 u114 114),Z7169,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u112 Z2487 112),Z3828⟩,⟨⟨(R u75 Z761 75),Z6604,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1996,(R (R Z7585 u83 83) u89 89),Z1996,Z1996⟩,Z2946,Z5001⟩,⟨⟨(R u96 Z1229 96),(R Z6792 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2171,(R Z7708 u89 89),Z2171,Z2171⟩,(R Z3155 u117 117),Z5559⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5872,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1573 32),Z7072,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2346,Z3572⟩,⟨⟨(R u75 Z548 75),(R (R Z6402 u83 83) u85 85),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1822,(R (R Z7412 u83 83) u89 89),Z1822,Z1822⟩,(R (R Z2676 u114 114) u115 115),Z3870⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6704,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2025,(R Z7603 u83 83),Z2025,Z2025⟩,Z3006,Z5186⟩,⟨⟨Z1314,(R (R Z6822 u68 68) u85 85),Z1314,Z1314⟩,⟨Z2192,Z7781,Z2192,Z2192⟩,Z3248,Z5581⟩⟩,⟨⟨⟨Z292,(R Z6020 u68 68),Z292,Z292⟩,⟨(R u96 Z1608 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2387 112),Z3665⟩,⟨⟨Z634,(R (R Z6450 u85 85) u89 89),Z634,Z634⟩,⟨Z1873,(R Z7433 u85 85),Z1873,Z1873⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4168⟩,⟨⟨(R u82 Z1030 82),(R Z6731 u68 68),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u112 Z2071 112),(R Z7631 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3067,Z5371⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z6844 u68 68),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u75 Z2235 75),(R u112 (R u96 Z3300 96) 112),Z5683⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6120 u83 83),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1656 96),Z7136,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2436 112),Z3759⟩,⟨⟨Z694,(R Z6524 u89 89),Z694,Z694⟩,⟨Z1951,(R (R (R Z7567 u83 83) u85 85) u89 89),Z1951,Z1951⟩,Z2840,Z4848⟩,⟨⟨Z1160,(R (R Z6752 u68 68) u85 85),Z1160,Z1160⟩,⟨Z2136,(R Z7663 u85 85),Z2136,Z2136⟩,Z3115,Z5524⟩,⟨⟨(R u96 Z1458 96),(R Z6865 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2280 112),Z3380,Z5743⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5836,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1533 32),(R Z6970 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2333,Z3521⟩,⟨⟨Z497,Z6232,Z497,Z497⟩,⟨Z1765,(R Z7217 u83 83),Z1765,Z1765⟩,Z2628,Z3842⟩,⟨⟨Z765,Z6624,Z765,Z765⟩,⟨Z2009,(R Z7589 u83 83),Z2009,Z2009⟩,Z2965,Z5055⟩,⟨⟨(R u96 Z1238 96),(R (R Z6809 u68 68) u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2178,(R Z7714 u89 89),Z2178,Z2178⟩,Z3181,Z5565⟩⟩,⟨⟨⟨Z263,(R (R Z5977 u68 68) u83 83),Z263,Z263⟩,⟨(R u32 Z1578 32),Z7081,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2351 48),Z3617⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6412 u83 83),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1845,(R Z7416 u83 83),Z1845,Z1845⟩,(R u49 Z2693 49),Z3874⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z6714 u68 68),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u48 Z2038 48),(R Z7608 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3021 u51 51) u57 57),Z5254⟩,⟨⟨(R u82 Z1347 82),(R (R Z6827 u68 68) u85 85),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2218,Z7791,Z2218,Z2218⟩,Z3252,Z5597⟩⟩,⟨⟨⟨Z296,Z6044,Z296,Z296⟩,⟨(R u32 Z1642 32),(R Z7114 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2404 48),Z3697⟩,⟨⟨Z646,(R Z6464 u85 85),Z646,Z646⟩,⟨Z1899,Z7445,Z1899,Z1899⟩,Z2795,Z4348⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6737 u68 68) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2083,(R (R Z7639 u85 85) u89 89),Z2083,Z2083⟩,Z3081,Z5394⟩,⟨⟨(R u32 Z1430 32),(R Z6848 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2248 48),Z3318,Z5697⟩⟩,⟨⟨⟨Z356,Z6132,Z356,Z356⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2465 48),Z3767⟩,⟨⟨Z704,Z6540,Z704,Z704⟩,⟨(R u118 Z1958 118),(R (R Z7571 u83 83) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u118 Z2867 118),Z4873⟩,⟨⟨Z1173,(R Z6756 u68 68),Z1173,Z1173⟩,⟨Z2145,(R Z7670 u85 85),Z2145,Z2145⟩,Z3125,Z5529⟩,⟨⟨Z1483,(R Z6881 u68 68),Z1483,Z1483⟩,(R u112 Z2287 112),Z3433,Z5747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21077 ok21077)
