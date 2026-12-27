import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s41624 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 878294296783290396) (lf 1062957271447273508) (lf 1204363)) (node (lf 3288670225) (lf 7600896320263237877800) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1062924286098227208) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 108856349065236) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113810124972175) (lf 837765199141748782) (lf 9076689888258703278118) (lf 113810124972175)) (node (lf 3825639449) (lf 9371765743541136310324) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 6124994649384040972300) (lf 8120901657) (lf 8120901657)) (node (lf 3211543) (lf 1099005860212703252) (lf 3211543) (lf 3211543))) (node (node (lf 50029859676187) (lf 1117009266760155220) (lf 1044942872669356082) (lf 50029859676187)) (node (lf 8523341883) (lf 82465788272662) (lf 8523341883) (lf 8523341883)) (node (lf 136904835670185) (lf 9002893890470824935436) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506497) (lf 9002893895968383074326) (lf 3506497) (lf 3506497))) (node (node (lf 31338833174537) (lf 7895963154052764991516) (lf 9003056051943247773766) (lf 31338833174537)) (node (lf 110514274869385) (lf 675614712372822024) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880275) (lf 1107963581577854990) (lf 16577880275) (lf 16577880275)) (node (lf 3457393) (lf 7305793443383040573466) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9592613182896179609608) (lf 1116982328255512604) (lf 1126010965704917028) (lf 9592613182896179609608)) (node (lf 168229171806259) (lf 6862972516317008347180) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206034056095482002) (lf 9076680864566774104072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 1098969576328445972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 96766755176584) (lf 963877534721294388) (lf 9076897053841562697766) (lf 96766755176584)) (node (lf 33539064487979) (lf 9150539922645040398388) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846119115) (lf 9224065668171392303116) (lf 16846119115) (lf 16846119115)) (node (lf 3473693) (lf 9002704744784033169430) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1107996566926999602) (lf 1286173)) (node (lf 17114325151) (lf 108860308766756) (lf 17114325151) (lf 17114325151)) (node (lf 15906726091) (lf 8707809035685718540300) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 9076743922658138800150) (lf 3244363) (lf 3244363))) (node (node (lf 1044936280432255112) (lf 9371756723147742019612) (lf 9076861049233799479378) (lf 1044936280432255112)) (node (lf 120410282221707) (lf 6124994647185017716744) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905641074869) (lf 1098956382189010958) (lf 136905641074869) (lf 136905641074869)) (node (lf 3187075) (lf 8560235090792355086362) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 878300894658461736) (lf 91262820892710) (lf 10403029131)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 9224416946743304585224) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664527037) (lf 115454224252948) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30238650343447) (lf 1135007172595253302) (lf 1098986069003108394) (lf 30238650343447)) (node (lf 138001528610971) (lf 9371864826031473524794) (lf 138001528610971) (lf 138001528610971)) (node (lf 1679517) (lf 7305658327697637818380) (lf 1679517) (lf 1679517)) (node (lf 3162411) (lf 747680004871340054) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614550765582) (lf 9371864802941729341456) (lf 9002902928456405270596) (lf 86441664369572614550765582)) (node (lf 5167980613) (lf 108860308766762) (lf 5167980613) (lf 5167980613)) (node (lf 132507057627309) (lf 909805195020632078) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375445) (lf 1062934181702828058) (lf 3375445) (lf 3375445))) (node (node (lf 59926403915789) (lf 9371927859933582409756) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980293) (lf 8559982879317617229832) (lf 13758980293) (lf 13758980293)) (node (lf 140204444672215) (lf 9224434964440348983310) (lf 140204444672215) (lf 140204444672215)) (node (lf 3441023) (lf 882796790993436708) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112711552868493) (lf 837764099630121004) (lf 1098969576328544294) (lf 112711552868493)) (node (lf 135802102669479) (lf 9371873825534146887724) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 675616911396077580) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 1044943972181000212) (lf 3219847) (lf 3219847))) (node (node (lf 963857191877664914) (lf 981894683016511560) (lf 1062964968028782634) (lf 963857191877664914)) (node (lf 8389107741) (lf 9372026969911710318676) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 1107962482066276364) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 1062931982679621654) (lf 3309875) (lf 3309875))) (node (node (lf 1315079681447624741) (lf 6641602569237720039448) (lf 9076861041537218084932) (lf 1315079681447624741)) (node (lf 963883583378350274) (lf 630578717978099720) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 139653681889454) (lf 693632410356760590) (lf 139653681889454) (lf 139653681889454)) (node (lf 3539297) (lf 909811792090578970) (lf 3539297) (lf 3539297))) (node (node (lf 97318524477583) (lf 7822194198753371848744) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 747672307753074696) (lf 52232104534031) (lf 52232104534031)) (node (lf 113643749955258445950812216) (lf 747682203089190932) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 878294296514854936) (lf 134148203560996) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 1597587) (lf 810737553593761820) (lf 909835981346619428) (lf 1597587)) (node (lf 11879702673) (lf 7600977385056530694184) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 882780298319118344) (lf 50033618231379) (lf 50033618231379)) (node (lf 13946297033705294348346) (lf 129749620129812) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 927828394321764490) (lf 1135002774548742190) (lf 8707773021182350671910) (lf 927828394321764490)) (node (lf 8120639513) (lf 8043618184630142189620) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905947) (lf 693631310845132812) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375385) (lf 1108015258624950292) (lf 3375385) (lf 3375385))) (node (node (lf 1270064576834273307) (lf 1135024764781297750) (lf 1126007667169984562) (lf 1270064576834273307)) (node (lf 4228243487) (lf 882790193923629082) (lf 4228243487) (lf 4228243487)) (node (lf 136355079848104) (lf 7748524300655548481548) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162439) (lf 7748524306153106620438) (lf 3162439) (lf 3162439))) (node (node (lf 89464347826477860678582280) (lf 7527046286976412385308) (lf 8560235117180634153034) (lf 89464347826477860678582280)) (node (lf 110514207752328) (lf 74769609424904) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727597867093) (lf 8560036925811680657422) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 9002893898167406329882) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4899282953) (lf 810737553727979550) (lf 1108000964973576228) (lf 4899282953)) (node (lf 33538661834789) (lf 6715425585324827770924) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369429) (lf 8707754990291166740488) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727732084797) (lf 107756703268884) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 115459056910483) (lf 1116991674574110772) (lf 111055640870954) (lf 115459056910483)) (node (lf 34638576115755) (lf 9150422830154240180278) (lf 34638576115755) (lf 34638576115755)) (node (lf 120410684874907) (lf 882782497342259212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490079) (lf 82466190950422) (lf 3490079) (lf 3490079))) (node (node (lf 10478020867438799962124) (lf 7527028265980833103888) (lf 1108000964973576242) (lf 10478020867438799962124)) (node (lf 1564857) (lf 127550328438817) (lf 1564857) (lf 1564857)) (node (lf 1941613) (lf 9003074034455920082956) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 9076861016248450646038) (lf 3391821) (lf 3391821))) (node (node (lf 1342130966965354539) (lf 7600896313666168111132) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8634004080183119200394) (lf 7305586267904576503816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135041812513849524) (lf 7748515294555805351950) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3309947) (lf 9224317877447106904090) (lf 3309947) (lf 3309947)))) (node (node (node (lf 13624369291) (lf 900827139132686376) (lf 945847186716180518) (lf 13624369291)) (node (lf 65424767508519) (lf 7822257251347178405932) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 5682236762817187397644) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089087) (lf 135247849472020) (lf 2089087) (lf 2089087))) (node (node (lf 1252030385236410391) (lf 954865386523361338) (lf 945864778902454314) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 8043735281518988918842) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087631) (lf 8707610877302113878028) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 7748380190965030502422) (lf 3309867) (lf 3309867))) (node (node (lf 104464276209814) (lf 6641530511643681980440) (lf 8560199085085080240196) (lf 104464276209814)) (node (lf 117111747322053) (lf 108856349179937) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135037413930401964) (lf 1098956382188765198) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3424599) (lf 747682203357724698) (lf 3424599) (lf 3424599))) (node (node (lf 103365905588364) (lf 7600833264370896437278) (lf 103365905588364) (lf 103365905588364)) (node (lf 13758980237) (lf 747672307484622856) (lf 13758980237) (lf 13758980237)) (node (lf 135805995245751) (lf 82466190835732) (lf 135805995245751) (lf 135805995245751)) (node (lf 734172510832263184) (lf 1044926379994693668) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 918828892453707914) (lf 918841537910636588) (lf 7453367402570055188518) (lf 918828892453707914)) (node (lf 135801968320663) (lf 9371909854331165917228) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211594469526) (lf 76968632680460) (lf 118211594469526) (lf 118211594469526)) (node (lf 3375365) (lf 1126008766681628692) (lf 3375365) (lf 3375365))) (node (node (lf 1253401) (lf 954875282128011340) (lf 1099005860212703274) (lf 1253401)) (node (lf 16980091067) (lf 76974471282700) (lf 16980091067) (lf 16980091067)) (node (lf 133056612024482) (lf 909804095509250060) (lf 133056612024482) (lf 133056612024482)) (node (lf 3424565) (lf 882787994900512790) (lf 3424565) (lf 3424565))) (node (node (lf 161631833489447) (lf 6862999526919656341528) (lf 9224480030123436720196) (lf 161631833489447)) (node (lf 1646665) (lf 7748263089678137262088) (lf 1646665) (lf 1646665)) (node (lf 13577380161132188991568) (lf 9076491716680959082510) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3260771) (lf 1098962979258712090) (lf 3260771) (lf 3260771))) (node (node (lf 12819226791) (lf 8043564134837543878696) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720590862) (lf 7453232278088559411208) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905775456441) (lf 891797393312530452) (lf 136905775456441) (lf 136905775456441)) (node (lf 878301993096364056) (lf 108856349179940) (lf 878301993096364056) (lf 878301993096364056))))) (node (node (node (node (lf 303113) (lf 900809546141335580) (lf 1098987168514752548) (lf 303113)) (node (lf 16174686381) (lf 9371864816135868874792) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 1044909887320375304) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204713140411) (lf 91262283989012) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1187857) (lf 900818892459933748) (lf 8560235097389424853030) (lf 1187857)) (node (lf 16711622839) (lf 7822338320538517733428) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 7231817308207136849932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 693636808403271702) (lf 3522841) (lf 3522841))) (node (node (lf 120407194820755) (lf 1144034163059310682) (lf 1062958370958917682) (lf 120407194820755)) (node (lf 12819325103) (lf 91268122460196) (lf 12819325103) (lf 12819325103)) (node (lf 7315742795) (lf 9076689873965052117004) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 9076689879462610255894) (lf 3293511) (lf 3293511))) (node (node (lf 101716168335497) (lf 9371720694350722990108) (lf 9224317903835385970762) (lf 101716168335497)) (node (lf 50033081294923) (lf 909801896485748744) (lf 50033081294923) (lf 50033081294923)) (node (lf 1675407239156768852) (lf 909805195020812302) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3277175) (lf 8560181047596826542106) (lf 3277175) (lf 3277175)))) (node (node (node (lf 110511187435657) (lf 878304192522305566) (lf 1108013059601661988) (lf 110511187435657)) (node (lf 64324987412501) (lf 7822230229749414133804) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 8560199052099731406856) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025498824900668) (lf 127550328487956) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3556974613) (lf 900819991971561526) (lf 134148203626538) (lf 3556974613)) (node (lf 67624193450027) (lf 7896125297933001785398) (lf 67624193450027) (lf 67624193450027)) (node (lf 1794261) (lf 1044912086343516172) (lf 1794261) (lf 1794261)) (node (lf 3211559) (lf 909809593067274262) (lf 3211559) (lf 3211559))) (node (node (lf 12684861595) (lf 9371720687753653223440) (lf 1108015258624950322) (lf 12684861595)) (node (lf 1515697) (lf 135247849357345) (lf 1515697) (lf 1515697)) (node (lf 68726792233005) (lf 675618010907705358) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457359) (lf 747682203089272858) (lf 3457359) (lf 3457359))) (node (node (lf 59926672416811) (lf 7896125283639350624284) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921925) (lf 693629111821877256) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826975031351) (lf 7453376396575170412558) (lf 69826975031351) (lf 69826975031351)) (node (lf 3416479) (lf 9003074042152501477402) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42333143965709) (lf 954870334661230632) (lf 1107976775717437478) (lf 42333143965709)) (node (lf 30239992635415) (lf 7600977387255553949740) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 7231763265011608305676) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114816759) (lf 945863679390810132) (lf 17114816759) (lf 17114816759))) (node (node (lf 100615582834835) (lf 1080966176089964602) (lf 1107994367903711274) (lf 100615582834835)) (node (lf 4094124085) (lf 8043735291414593568844) (lf 4094124085) (lf 4094124085)) (node (lf 6376054815) (lf 76969169731596) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 9076545764274534137878) (lf 3506477) (lf 3506477))) (node (node (lf 270365) (lf 6198817661073102192664) (lf 9224281871739832057924) (lf 270365)) (node (lf 116561924366530) (lf 1098986069003108385) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114734767) (lf 6124994650483552600078) (lf 17114734767) (lf 17114734767)) (node (lf 3539291) (lf 7453232287984164061210) (lf 3539291) (lf 3539291))) (node (node (lf 1433647) (lf 9150422816960100646942) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 891787497707962376) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117028513516011702) (lf 909809593067159572) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 900809545336029200) (lf 1125991174495322148) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 43433863553039) (lf 963864889196724268) (lf 9002893904764476096550) (lf 43433863553039)) (node (lf 1107986675685179542) (lf 9371756733043346669614) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401685) (lf 909804095509004300) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 1098989367538040852) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107210760) (lf 1117004868713644108) (lf 1108015258624950314) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 78067741761550) (lf 12684992669) (lf 12684992669)) (node (lf 66527500509225) (lf 1098955282677383180) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 1062931982679687190) (lf 3391803) (lf 3391803))) (node (node (lf 100066833784994) (lf 7822239225953552613400) (lf 9002920943954426413126) (lf 100066833784994)) (node (lf 57729796874311) (lf 9224002615577585745928) (lf 57729796874311) (lf 57729796874311)) (node (lf 111225898279994892218925104) (lf 78068681310222) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3211625) (lf 891797393312727066) (lf 3211625) (lf 3211625))) (node (node (lf 1450033) (lf 7822230227550390878248) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 9076545756577952743432) (lf 13893165199) (lf 13893165199)) (node (lf 136905708437688) (lf 1062934181702746132) (lf 136905708437688) (lf 136905708437688)) (node (lf 900827138058944536) (lf 129749620244516) (lf 900827138058944536) (lf 900827138058944536))))) (node (node (node (node (lf 565261) (lf 963859940924637212) (lf 1044946171204288548) (lf 565261)) (node (lf 32439284441139) (lf 7896161319033439420456) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 7305793433487435923464) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372081034555501134042) (lf 909818389160312852) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 79724190736521) (lf 927840490224205876) (lf 9224317884044176670758) (lf 79724190736521)) (node (lf 12416524441) (lf 8043708256622689763380) (lf 12416524441) (lf 12416524441)) (node (lf 12765696389844702937114) (lf 8559982881516640485388) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326235) (lf 7231817313704694988822) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539944263826) (lf 1144052854756982908) (lf 945866977925742642) (lf 8043618172539944263826)) (node (lf 12819292319) (lf 8657453092) (lf 12819292319) (lf 12819292319)) (node (lf 7181262891) (lf 8707773006888699510796) (lf 7181262891) (lf 7181262891)) (node (lf 3424585) (lf 9002920917566147346454) (lf 3424585) (lf 3424585))) (node (node (lf 828759099802173576) (lf 7600869292068403839004) (lf 9224471026222716846154) (lf 828759099802173576)) (node (lf 1486246156383649867) (lf 1098953083653881864) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104933028083) (lf 882783596854001678) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408249) (lf 9224263834251578359834) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109961364504713) (lf 1134996726899245086) (lf 1126029657402867748) (lf 109961364504713)) (node (lf 12617973941) (lf 6863008545114027376684) (lf 12617973941) (lf 12617973941)) (node (lf 14295916741) (lf 9224281838754483224584) (lf 14295916741) (lf 14295916741)) (node (lf 16980599021) (lf 137447141097492) (lf 16980599021) (lf 16980599021))) (node (node (lf 5704491029) (lf 963870386754863158) (lf 909834881834975274) (lf 5704491029)) (node (lf 67623924883483) (lf 7896161326730020814902) (lf 67623924883483) (lf 67623924883483)) (node (lf 1745101) (lf 1125976880844144652) (lf 1745101) (lf 1745101)) (node (lf 3326247) (lf 1098960780235407382) (lf 3326247) (lf 3326247))) (node (node (lf 34636696870935) (lf 7600896307069098344464) (lf 7453376426261984362564) (lf 34636696870935)) (node (lf 1663171) (lf 882796790993436705) (lf 1663171) (lf 1663171)) (node (lf 13429788191944845393964) (lf 78068144308238) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3227987) (lf 891797393312612378) (lf 3227987) (lf 3227987))) (node (node (lf 59927477723179) (lf 9371873816738053865500) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710733) (lf 7231817306008113594376) (lf 59928551710733) (lf 59928551710733)) (node (lf 1684415537855774774) (lf 8707773007988211138574) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3539325) (lf 9224470999834437779482) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5167751181) (lf 1134999476013858856) (lf 909818389160411174) (lf 5167751181)) (node (lf 65424633159703) (lf 9371864818334892130348) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 8559928838321111941132) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056895) (lf 1107993268392067092) (lf 1056895) (lf 1056895))) (node (node (lf 118208171532435) (lf 918844286085726280) (lf 1062960569982205994) (lf 118208171532435)) (node (lf 4094074909) (lf 9371927886321861476428) (lf 4094074909) (lf 4094074909)) (node (lf 729169) (lf 945832893065019404) (lf 729169) (lf 729169)) (node (lf 3162419) (lf 891795194289405974) (lf 3162419) (lf 3162419))) (node (node (lf 29140078370853) (lf 7527028270378879615000) (lf 9224317900536851087428) (lf 29140078370853)) (node (lf 179225630408775) (lf 5534653800828964536328) (lf 179225630408775) (lf 179225630408775)) (node (lf 139654084772046) (lf 8559964868217642598414) (lf 139654084772046) (lf 139654084772046)) (node (lf 3440993) (lf 9224119719063502241818) (lf 3440993) (lf 3440993))) (node (node (lf 34637770743847) (lf 6715389554328785485864) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523139599) (lf 1062924286098178056) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528440295513) (lf 1098960780235292692) (lf 66528440295513) (lf 66528440295513)) (node (lf 981874338628845584) (lf 111055640805412) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 1216014783430656015) (lf 1116987276527599660) (lf 7748524314949199642662) (lf 1216014783430656015)) (node (lf 3825655849) (lf 9371900848231422787630) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 1098955282677137420) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 1062964968028782612) (lf 3293455) (lf 3293455))) (node (node (lf 12349284502) (lf 1135020366734786638) (lf 1126035154961088554) (lf 12349284502)) (node (lf 1564735) (lf 115454224113684) (lf 1564735) (lf 1564735)) (node (lf 1621361843598065704) (lf 7453367388276404027404) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375425) (lf 7305793441184017317910) (lf 3375425) (lf 3375425))) (node (node (lf 31338833174565) (lf 6641584557038233780252) (lf 9002956972751445442630) (lf 31338833174565)) (node (lf 57729259970569) (lf 7231763262812585050120) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 945833992576598030) (lf 16577896691) (lf 16577896691)) (node (lf 3178861) (lf 1062934181702942746) (lf 3178861) (lf 3178861))) (node (node (lf 7583703087) (lf 7527091329569755938856) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 891787497708011528) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 91262015537172) (lf 69827377979483) (lf 69827377979483)) (node (lf 1116982327987077144) (lf 891820483057057828) (lf 1116982327987077144) (lf 1116982327987077144)))))) (node (node (node (node (node (lf 1335435) (lf 774708756574732316) (lf 1098986069003108388) (lf 1335435)) (node (lf 7583703057) (lf 8043618178033072422952) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1098953083654062088) (lf 5436416017) (lf 5436416017)) (node (lf 13946306041455445885018) (lf 111055640756244) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 113811198713999) (lf 900827139535339566) (lf 9224263840848648126502) (lf 113811198713999)) (node (lf 8120639541) (lf 7527109350565335220276) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 7231799293808627335180) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 1108013059601661972) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 1135023665269669972) (lf 1062957271447273522) (lf 50031738724379)) (node (lf 4228309039) (lf 84664811528218) (lf 4228309039) (lf 4228309039)) (node (lf 136355549880520) (lf 9076680866765797359628) (lf 136355549880520) (lf 136355549880520)) (node (lf 3522881) (lf 9076680872263355498518) (lf 3522881) (lf 3522881))) (node (node (lf 57727112241161) (lf 8043537106642709839900) (lf 9076843028238220197958) (lf 57727112241161)) (node (lf 128106595147913) (lf 693629111150739464) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846315731) (lf 1125977980355772430) (lf 16846315731) (lf 16846315731)) (node (lf 3482023) (lf 7453367395972985421850) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 1134996726765027356) (lf 1044950569250865188) (lf 1122313)) (node (lf 1482805) (lf 7527055302971760164908) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9224254817156718952456) (lf 1744981) (lf 1744981)) (node (lf 9372076526007534436538) (lf 1107976775717404692) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10403111059) (lf 981883685752750132) (lf 9224480013630762303526) (lf 10403111059)) (node (lf 33539064487963) (lf 9371900851529957670964) (lf 33539064487963) (lf 33539064487963)) (node (lf 14698504347) (lf 747674506507878412) (lf 14698504347) (lf 14698504347)) (node (lf 3490077) (lf 9076491721079005593622) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 7526974222785304559632) (lf 1126010965704917042) (lf 15944730714125)) (node (lf 499761) (lf 111055640756257) (lf 499761) (lf 499761)) (node (lf 2056427) (lf 9002956940865608237068) (lf 2056427) (lf 2056427)) (node (lf 3260747) (lf 9224317875248083648534) (lf 3260747) (lf 3260747))) (node (node (lf 32438747504683) (lf 7527091322972686172188) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 675614713715015688) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135043461982863572) (lf 1107963581577969678) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3219847) (lf 8707809043382299934746) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 878301994170105896) (lf 882796790993469478) (lf 13624254603)) (node (lf 31339772796967) (lf 8043600165833586163756) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 9224470989938833129480) (lf 1761367) (lf 1761367)) (node (lf 16980549821) (lf 127550328553492) (lf 16980549821) (lf 16980549821))) (node (node (lf 47830836387863) (lf 900827140340645946) (lf 1107993268392067114) (lf 47830836387863)) (node (lf 104466222637210) (lf 7822347331036307374138) (lf 104466222637210) (lf 104466222637210)) (node (lf 2072733) (lf 7453232280287582666764) (lf 2072733) (lf 2072733)) (node (lf 3195179) (lf 7231871356900223533078) (lf 3195179) (lf 3195179))) (node (node (lf 87421577519247) (lf 8043708236831480463376) (lf 9076689904751377694788) (lf 87421577519247)) (node (lf 5704851525) (lf 137447141097505) (lf 5704851525) (lf 5704851525)) (node (lf 1135039063399416012) (lf 945833992576466958) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391829) (lf 1098962979258662938) (lf 3391829) (lf 3391829))) (node (node (lf 90673421238059478307602444) (lf 6715371534432717832222) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 9002704737087451774984) (lf 130305886871749) (lf 130305886871749)) (node (lf 140204444672183) (lf 693636807732150292) (lf 140204444672183) (lf 140204444672183)) (node (lf 3473791) (lf 891803990382395428) (lf 3473791) (lf 3473791)))) (node (node (node (lf 774704907479523466) (lf 900814494413422636) (lf 1107976775717503014) (lf 774704907479523466)) (node (lf 105015642742935) (lf 7896161321232462676012) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 693631310173995020) (lf 135804116164759) (lf 135804116164759)) (node (lf 3252619) (lf 1062958370958917652) (lf 3252619) (lf 3252619))) (node (node (lf 963870386017198226) (lf 1117002669690388552) (lf 1098993765584617514) (lf 963870386017198226)) (node (lf 12685107381) (lf 9372081028500401651824) (lf 12685107381) (lf 12685107381)) (node (lf 1925283) (lf 1125976880844193804) (lf 1925283) (lf 1925283)) (node (lf 3326259) (lf 1098960780235456534) (lf 3326259) (lf 3326259))) (node (node (lf 1368103) (lf 7822194189957278826520) (lf 9224434994127162933316) (lf 1368103)) (node (lf 113263121064130) (lf 7231754255613330292744) (lf 113263121064130) (lf 113263121064130)) (node (lf 1974385) (lf 693632411296284686) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 945840589646413850) (lf 3162467) (lf 3162467))) (node (node (lf 11879702695) (lf 7895981175048344272936) (lf 11879702695) (lf 11879702695)) (node (lf 52232104501263) (lf 747672308289945608) (lf 52232104501263) (lf 52232104501263)) (node (lf 113643749955257345633878072) (lf 84665214124052) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 774708756306296856) (lf 135247849406500) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 106663500726410) (lf 878300893853155356) (lf 945864778902454308) (lf 106663500726410)) (node (lf 16174686383) (lf 7822338313941447966760) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 891787497708077064) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13946306040904549089338) (lf 134148203511828) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 927837190414786698) (lf 819754099167117364) (lf 9002920926362240368678) (lf 927837190414786698)) (node (lf 12416639157) (lf 9150422829054728552500) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195851) (lf 6125012663782550487052) (lf 67626341195851) (lf 67626341195851)) (node (lf 3408153) (lf 1126029657402867732) (lf 3408153) (lf 3408153))) (node (node (lf 1270064576834289691) (lf 1117012565295038554) (lf 909835981346619442) (lf 1270064576834289691)) (node (lf 8523341871) (lf 1125984577425514522) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664621220008) (lf 8560181039900245147660) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211591) (lf 8560181045397803286550) (lf 3211591) (lf 3211591))) (node (node (lf 89464347826477860678565896) (lf 7822194192156302082076) (lf 8707809069770579001418) (lf 89464347826477860678565896)) (node (lf 127556839325832) (lf 74770146295816) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727597867061) (lf 9002758783581515202574) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309941) (lf 9224254827052323602458) (lf 3309941) (lf 3309941)))) (node (node (node (lf 22541666230281) (lf 878300893987373086) (lf 1126015363751493668) (lf 22541666230281)) (node (lf 64325524299827) (lf 6862999537914772619308) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9002902895471056437256) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227619436) (lf 108856349114388) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946361877) (lf 1135006073083625524) (lf 115454224252970) (lf 1946361877)) (node (lf 34638576115739) (lf 9371783759039157452854) (lf 34638576115739) (lf 34638576115739)) (node (lf 138003407855771) (lf 891789696731217932) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522847) (lf 82466727821334) (lf 3522847) (lf 3522847))) (node (node (lf 10478020867438799912972) (lf 8043537100045640073232) (lf 1126015363751493682) (lf 10478020867438799912972)) (node (lf 1564849) (lf 127552006717476) (lf 1564849) (lf 1564849)) (node (lf 68727060930637) (lf 9076861010750892507148) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457357) (lf 9224434968838395494422) (lf 3457357) (lf 3457357))) (node (node (lf 1342130966965370923) (lf 8043618171436002656284) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058123378647646346) (lf 7453160220494521352200) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 8560172033800502018062) (lf 2023543) (lf 2023543)) (node (lf 3342715) (lf 8707908122574102265882) (lf 3342715) (lf 3342715)))) (node (node (node (lf 909811796654784651) (lf 918826693899681832) (lf 1044926379994726438) (lf 909811796654784651)) (node (lf 34638307680295) (lf 7896044227642150830124) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 639588115316588556) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186634616894) (lf 137447141163028) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1252047977422454807) (lf 963872585778118714) (lf 1044943972181000234) (lf 1252047977422454807)) (node (lf 137451571470490) (lf 8043744288718243676218) (lf 137451571470490) (lf 137451571470490)) (node (lf 8523604059) (lf 9002758782482003574796) (lf 8523604059) (lf 8523604059)) (node (lf 3326251) (lf 8560036930209727168534) (lf 3326251) (lf 3326251))) (node (node (lf 104464276209806) (lf 7526974227183351070744) (lf 8707773037675025088580) (lf 104464276209806)) (node (lf 954875284611965122) (lf 137447141163041) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114734827) (lf 1107963581577723918) (lf 17114734827) (lf 17114734827)) (node (lf 3359067) (lf 747682203894595610) (lf 3359067) (lf 3359067))) (node (node (lf 129754989985965) (lf 6863008537417445982238) (lf 129754989985965) (lf 129754989985965)) (node (lf 130305886871693) (lf 74769609555976) (lf 130305886871693) (lf 130305886871693)) (node (lf 140204310192311) (lf 82466727706644) (lf 140204310192311) (lf 140204310192311)) (node (lf 774708755769425936) (lf 1062940778772611108) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 918828892453732493) (lf 927836092177694764) (lf 7748515307749944885286) (lf 918828892453732493)) (node (lf 855785096552431766) (lf 9371927868729675431980) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135254360342678) (lf 76969169551372) (lf 135254360342678) (lf 135254360342678)) (node (lf 3449251) (lf 945866977925742612) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 981896879892283468) (lf 1108013059601661994) (lf 13745439023113)) (node (lf 12685058221) (lf 882782497342234636) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 945832893065084940) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 891795194289471510) (lf 3424567) (lf 3424567))) (node (node (lf 161631833538599) (lf 7527082313574408159256) (lf 7748542346939895201862) (lf 161631833538599)) (node (lf 48933166964805) (lf 8707493781512778776584) (lf 48933166964805) (lf 48933166964805)) (node (lf 13577380161132188991536) (lf 9224065669270903930894) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3309923) (lf 1107970178647670810) (lf 3309923) (lf 3309923))) (node (node (lf 11745419407) (lf 9371729708147047514152) (lf 11745419407) (lf 11745419407)) (node (lf 13893198023) (lf 7748380183268449107976) (lf 13893198023) (lf 13893198023)) (node (lf 136905641238713) (lf 909811792090447892) (lf 136905641238713) (lf 136905641238713)) (node (lf 837759151089598488) (lf 111055640870948) (lf 837759151089598488) (lf 837759151089598488))))) (node (node (node (node (lf 565257) (lf 918823944650850332) (lf 1107994367903711268) (lf 565257)) (node (lf 11879653521) (lf 7896134297435675148328) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 1098953083654127624) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067229403) (lf 91262820859924) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 82208726765350394861289480) (lf 900827139937992756) (lf 8707809049979369701414) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 7896125296833490157620) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 7305604284502109274124) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244315) (lf 6125012669280108625942) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776331) (lf 1144034165206794330) (lf 1098987168514752562) (lf 102815008776331)) (node (lf 12819325087) (lf 2818867233) (lf 12819325087) (lf 12819325087)) (node (lf 7315742763) (lf 9224263826554996965388) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 9224263832052555104278) (lf 3342663) (lf 3342663))) (node (node (lf 128105521160359) (lf 9371729701549977747484) (lf 9076861044835752968266) (lf 128105521160359)) (node (lf 58829979639883) (lf 945830694041583624) (lf 58829979639883) (lf 58829979639883)) (node (lf 1675407239156768820) (lf 945833992576647182) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3309943) (lf 8707755000186771390490) (lf 3309943) (lf 3309943)))) (node (node (node (lf 110512261177481) (lf 918823944785068062) (lf 1126027458379579428) (lf 110512261177481)) (node (lf 64324987297813) (lf 7896017206044386557996) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544182333624451366932) (lf 8707773004689676255240) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139105067245805) (lf 129749620178964) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5704458261) (lf 900827140072210486) (lf 135247849472042) (lf 5704458261)) (node (lf 32439015923739) (lf 8043699250522946633782) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794253) (lf 1062926485121433612) (lf 1794253) (lf 1794253)) (node (lf 3227943) (lf 945838390623109142) (lf 3227943) (lf 3227943))) (node (node (lf 12684861581) (lf 7527082309176361648144) (lf 1126029657402867762) (lf 12684861581)) (node (lf 104466222612656) (lf 135248588226596) (lf 104466222612656) (lf 104466222612656)) (node (lf 13429788193594314408012) (lf 693632409685622798) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539279) (lf 84665214205978) (lf 3539279) (lf 3539279))) (node (node (lf 33538124898341) (lf 8043699236229295472668) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162635) (lf 6125012661583527231496) (lf 59928820162635) (lf 59928820162635)) (node (lf 1684415537923154006) (lf 8560181040999756775438) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3441021) (lf 9076861018447473901594) (lf 3441021) (lf 3441021)))) (node (node (node (lf 42334217707533) (lf 963877533915988008) (lf 1125991174495354918) (lf 42334217707533)) (node (lf 65424633258023) (lf 7822338316140471222316) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 7305550241306580729868) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114816703) (lf 1044942872669356052) (lf 17114816703) (lf 17114816703))) (node (node (lf 100615985504407) (lf 1116994973108994106) (lf 1126008766681628714) (lf 100615985504407)) (node (lf 4094124077) (lf 9371900864724097204300) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 882782497342308364) (lf 8523604047) (lf 8523604047)) (node (lf 3359023) (lf 9224119716864478986262) (lf 3359023) (lf 3359023))) (node (node (lf 270361) (lf 6346436649659320827928) (lf 8707809066472044118084) (lf 270361)) (node (lf 1630279) (lf 945866981079924810) (lf 1630279) (lf 1630279)) (node (lf 16174932143) (lf 675618012786769934) (lf 16174932143) (lf 16174932143)) (node (lf 3318163) (lf 7748380193164053757978) (lf 3318163) (lf 3318163))) (node (node (lf 26941189349415) (lf 9297996769550045495326) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480269) (lf 909801896485879816) (lf 15906480269) (lf 15906480269)) (node (lf 1144050111280234678) (lf 945838390622994452) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 900827137522073616) (lf 3355787300) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 43433863667727) (lf 981879287706239020) (lf 9076680881059448520742) (lf 43433863667727)) (node (lf 1107989974220062870) (lf 9371765740242601426990) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401673) (lf 945832893064839180) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 1107996566926999572) (lf 3383707) (lf 3383707))) (node (node (lf 84628054252200188107194376) (lf 1135019267223158860) (lf 1126029657402867754) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 91262015512596) (lf 16980091053) (lf 16980091053)) (node (lf 1621361844068098120) (lf 1107962482066341900) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506491) (lf 1098960780235522070) (lf 3506491) (lf 3506491))) (node (node (lf 100067236438178) (lf 9371900836136794882072) (lf 9076707920249398837318) (lf 100067236438178)) (node (lf 57730333745223) (lf 639585915219591176) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177961) (lf 882783596853886990) (lf 16175177961) (lf 16175177961)) (node (lf 3309929) (lf 909811792090644506) (lf 3309929) (lf 3309929))) (node (node (lf 3288719405) (lf 7896017203845363302440) (lf 3288719405) (lf 3288719405)) (node (lf 113813011087502) (lf 9224119709167897591816) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905708339384) (lf 1098962979258581012) (lf 136905708339384) (lf 136905708339384)) (node (lf 918823944382414872) (lf 134148203626532) (lf 918823944382414872) (lf 918823944382414872))))) (node (node (node (node (lf 303125) (lf 981874339434151964) (lf 1062960569982205988) (lf 303125)) (node (lf 1378133375436881971) (lf 8043735271623384268840) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8043744303020015894674) (lf 7453367386077380771848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034555501134010) (lf 945847186716147732) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 97316510998665) (lf 954862087988478004) (lf 9076843010646034153510) (lf 97316510998665)) (node (lf 16711622825) (lf 9371873829932193398836) (lf 16711622825) (lf 16711622825)) (node (lf 14698569931) (lf 8707556834106585333772) (lf 14698569931) (lf 14698569931)) (node (lf 3375389) (lf 7305604289999667413014) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539944263818) (lf 6198808649475800924176) (lf 1044946171204288562) (lf 8043618172539944263818)) (node (lf 17114325175) (lf 107756703219745) (lf 17114325175) (lf 17114325175)) (node (lf 13355992207901063725098) (lf 9002920912068589207564) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3457353) (lf 9076707893861119770646) (lf 3457353) (lf 3457353))) (node (node (lf 1044936280432255142) (lf 7822230220953321111580) (lf 9224480033421971603530) (lf 1044936280432255142)) (node (lf 1486246157188956235) (lf 1107960283042840584) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139104664576213) (lf 891790796242960398) (lf 139104664576213) (lf 139104664576213)) (node (lf 3424633) (lf 9002920919765170602010) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109962438246537) (lf 774711505823563816) (lf 1108019656671526948) (lf 109962438246537)) (node (lf 134153036562613) (lf 7527091331768779194412) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443416787) (lf 8707809033486695284744) (lf 16443416787) (lf 16443416787)) (node (lf 139105067180221) (lf 107756703334420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46732801187861) (lf 963877534855512118) (lf 945863679390810154) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 9371927874227233570870) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072789) (lf 747674506776330252) (lf 2072789) (lf 2072789)) (node (lf 3408169) (lf 1107967979624366102) (lf 3408169) (lf 3408169))) (node (node (lf 52228882915351) (lf 8043618164838932889616) (lf 7748524331441874059332) (lf 52228882915351)) (node (lf 1728707) (lf 945847186716147745) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 78068681179150) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277139) (lf 909811792090529818) (lf 3277139) (lf 3277139))) (node (node (lf 59926403964941) (lf 7896161312436369653788) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 7305604282303086018568) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204444672243) (lf 9076707889463073259534) (lf 140204444672243) (lf 140204444672243)) (node (lf 3359103) (lf 9224480007033692536858) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42334217805837) (lf 783720904101576748) (lf 945847186716246054) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 7822347323339725979692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 8707502790911056789516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056893) (lf 1126007667169984532) (lf 1056893) (lf 1056893))) (node (node (lf 118209782145171) (lf 954873083104755784) (lf 1098989367538040874) (lf 118209782145171)) (node (lf 8389107765) (lf 8043735292514105196622) (lf 8389107765) (lf 8389107765)) (node (lf 12987084340326780502048) (lf 1044912086343565324) (lf 12987084340326780502048) (lf 12987084340326780502048)) (node (lf 3195187) (lf 909809593067323414) (lf 3195187) (lf 3195187))) (node (node (lf 3020234789) (lf 7822176175558769311768) (lf 8707908145663846449220) (lf 3020234789)) (node (lf 179226167279687) (lf 630578717038575624) (lf 179226167279687) (lf 179226167279687)) (node (lf 139654084772014) (lf 9002686725987477143566) (lf 139654084772014) (lf 139654084772014)) (node (lf 3473761) (lf 84665751126042) (lf 3473761) (lf 3473761))) (node (node (lf 25841409253391) (lf 6862963506918730334248) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1098953083654012936) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528440295481) (lf 1107967979624251412) (lf 66528440295481) (lf 66528440295481)) (node (lf 1116982327450206224) (lf 115454224187428) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 1216014783430770703) (lf 1135001675037114412) (lf 8560181054193896308774) (lf 1216014783430770703)) (node (lf 3825655833) (lf 6863008549512073887796) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 1107962482066096140) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 1098993765584617492) (lf 3408145) (lf 3408145))) (node (node (lf 12349284488) (lf 981901277938794580) (lf 891820483057057842) (lf 12349284488)) (node (lf 4228341815) (lf 115457378631700) (lf 4228341815) (lf 4228341815)) (node (lf 136905372803273) (lf 7748515293456293724172) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408193) (lf 7748515298953851863062) (lf 3408193) (lf 3408193))) (node (node (lf 22542605918217) (lf 7527028272577902870556) (lf 9076743949046417866822) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 8559928836122088685576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846332147) (lf 1044913185855143950) (lf 16846332147) (lf 16846332147)) (node (lf 3244397) (lf 1098962979258777626) (lf 3244397) (lf 3244397))) (node (node (lf 3288703017) (lf 7822239234749645635624) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 909801896485928968) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 2818867220) (lf 69827377979451) (lf 69827377979451)) (node (lf 1134996726496591896) (lf 909834881834975268) (lf 1134996726496591896) (lf 1134996726496591896)))))) (node (node (node (node (node (lf 1597579) (lf 878296495806578716) (lf 1107993268392067108) (lf 1597579)) (node (lf 11879702701) (lf 9371783751342576058408) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1107960283043020808) (lf 7583965201) (lf 7583965201)) (node (lf 13946306041455445884986) (lf 115454224138260) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 113811198828687) (lf 918829992434565166) (lf 7748542329347709157414) (lf 113811198828687)) (node (lf 3825541145) (lf 7600896326860307644468) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905995) (lf 7305586270103599759372) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293463) (lf 1126027458379579412) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 981902377450422358) (lf 1098986069003108402) (lf 50031738740763)) (node (lf 4228309023) (lf 84671052677146) (lf 4228309023) (lf 4228309023)) (node (lf 136355549880488) (lf 9224254819355742208012) (lf 136355549880488) (lf 136355549880488)) (node (lf 3547567) (lf 9224254824853300346902) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 6641602571436743295004) (lf 9076861042636729712710) (lf 57727649128485)) (node (lf 128106595131529) (lf 74769206771720) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126035163149394130) (lf 7231871352502177021966) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3539313) (lf 7748515301152875118618) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2751602697) (lf 1144003926019784732) (lf 1062964968028782628) (lf 2751602697)) (node (lf 31339638579237) (lf 7600842279266732589100) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 7453376393276635529224) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 1125991174495322132) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 981891933230809140) (lf 107756703334442) (lf 14161207443)) (node (lf 67624059232307) (lf 9371909858729212428340) (lf 67624059232307) (lf 67624059232307)) (node (lf 16846119067) (lf 76968632811532) (lf 16846119067) (lf 16846119067)) (node (lf 3359007) (lf 9224065673668950442006) (lf 3359007) (lf 3359007))) (node (node (lf 85835946946058649289785356) (lf 9371648630159615164432) (lf 1062964968028782642) (lf 85835946946058649289785356)) (node (lf 96718788214909369626001440) (lf 115454224138273) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925323) (lf 9076743917160580661260) (lf 1925323) (lf 1925323)) (node (lf 3293515) (lf 9003056025554968707094) (lf 3293515) (lf 3293515))) (node (node (lf 1342104577880981547) (lf 7822239228152575868956) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058124478226456770) (lf 675614714251886600) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135043461982863540) (lf 7305793436785970806798) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3244411) (lf 9002956948562189631514) (lf 3244411) (lf 3244411)))) (node (node (node (lf 10403045515) (lf 837761900606865448) (lf 891803990382428198) (lf 10403045515)) (node (lf 31339772796951) (lf 9371765739143089799212) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 9224479997138087886856) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980484285) (lf 129749620244500) (lf 16980484285) (lf 16980484285))) (node (node (lf 47832447000599) (lf 918836589504331834) (lf 1126007667169984554) (lf 47832447000599)) (node (lf 137451705696443) (lf 8043708259921224646714) (lf 137451705696443) (lf 137451705696443)) (node (lf 1135026967093543068) (lf 7748380185467472363532) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3244331) (lf 7305658333195195957270) (lf 3244331) (lf 3244331))) (node (node (lf 105014032031887) (lf 6198808653873847435288) (lf 9224263857341322543172) (lf 105014032031887)) (node (lf 5704884293) (lf 107756703334433) (lf 5704884293) (lf 5704884293)) (node (lf 1135039063399415980) (lf 1044913185855012878) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3424597) (lf 1107970178647621658) (lf 3424597) (lf 3424597))) (node (node (lf 130304007577741) (lf 7895963155152276619294) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 9076491713382424199176) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775308983) (lf 82465788182548) (lf 136905775308983) (lf 136905775308983)) (node (lf 3506559) (lf 909818389160312868) (lf 3506559) (lf 3506559)))) (node (node (node (lf 918820095555379338) (lf 900827139401121836) (lf 1125991174495420454) (lf 918820095555379338)) (node (lf 135802505322663) (lf 9371900847131911159852) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 76968230027276) (lf 135804116066455) (lf 135804116066455)) (node (lf 3285391) (lf 1098987168514752532) (lf 3285391) (lf 3285391))) (node (node (lf 963870386419859607) (lf 1135017068199903304) (lf 1108000964973576234) (lf 963870386419859607)) (node (lf 12685107373) (lf 693631310643806220) (lf 12685107373) (lf 12685107373)) (node (lf 1990851) (lf 882782497342373900) (lf 1990851) (lf 1990851)) (node (lf 3375413) (lf 1107967979624415254) (lf 3375413) (lf 3375413))) (node (node (lf 30239724216359) (lf 7895981166252251250712) (lf 9076897070334237114436) (lf 30239724216359)) (node (lf 117661167575234) (lf 7305541231908302716936) (lf 117661167575234) (lf 117661167575234)) (node (lf 62129722695761) (lf 7231817309306648477710) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195235) (lf 1044919782924959770) (lf 3195235) (lf 3195235))) (node (node (lf 11879702671) (lf 8043555127638289121320) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720623686) (lf 7231871349203642138632) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 136905775554793) (lf 84665750994964) (lf 136905775554793) (lf 136905775554793)) (node (lf 810737553325326360) (lf 137447141097508) (lf 810737553325326360) (lf 810737553325326360))))) (node (node (node (node (lf 106505) (lf 819744752848519196) (lf 1044943972181000228) (lf 106505)) (node (lf 11879686313) (lf 7896125290236420390952) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 909801896485994504) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204713140467) (lf 135247849357332) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 927837191354318991) (lf 878301994975412276) (lf 9076707902657212792870) (lf 927837191354318991)) (node (lf 12416639145) (lf 9371783757939645825076) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 693631311247785996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 1126034055449444372) (lf 3424537) (lf 3424537))) (node (node (lf 120407060603027) (lf 1135026963804553306) (lf 945864778902454322) (lf 120407060603027)) (node (lf 8523341855) (lf 1125984577896005658) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 8707754992490189996044) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 8707754997987748134934) (lf 3227975) (lf 3227975))) (node (node (lf 97318121824393) (lf 7895981168451274506268) (lf 9002956974950468698186) (lf 97318121824393)) (node (lf 127556839309448) (lf 882780298318872584) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528305913909) (lf 78068681359374) (lf 66528305913909) (lf 66528305913909)) (node (lf 3211639) (lf 7453376403172240179226) (lf 3211639) (lf 3211639)))) (node (node (node (lf 40134926082057) (lf 819744752982736926) (lf 1062977062656868388) (lf 40134926082057)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 9076689871766028861448) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227619388) (lf 111055640805396) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 29139004497941) (lf 1144013272338382900) (lf 127550328553514) (lf 29139004497941)) (node (lf 67624193450035) (lf 7527172402059630149686) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003407790235) (lf 909804095509135372) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178789) (lf 882787994900398102) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186381) (lf 6862963493724590800912) (lf 1099005860212703282) (lf 103914386186381)) (node (lf 1548473) (lf 129749620129825) (lf 1548473) (lf 1548473)) (node (lf 68727060930605) (lf 9224434963340837355532) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490125) (lf 9076897045045469675542) (lf 3490125) (lf 3490125))) (node (node (lf 1417261) (lf 9297996768450533867548) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 8559964864919107715080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69827109511255) (lf 8707745986390446866446) (lf 69827109511255) (lf 69827109511255)) (node (lf 3375485) (lf 9003056027753991962650) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155085) (lf 918841537642201128) (lf 1062940778772643878) (lf 1155085)) (node (lf 34638307680279) (lf 8043618180232095678508) (lf 34638307680279) (lf 34638307680279)) (node (lf 65427317907539) (lf 639588115719241740) (lf 65427317907539) (lf 65427317907539)) (node (lf 14093889002893577273406) (lf 891820483057057812) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1252047979033067543) (lf 981886984287633466) (lf 1062958370958917674) (lf 1252047979033067543)) (node (lf 137451705688218) (lf 9298140900131284402234) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087583) (lf 9076545758776975998988) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 8707610882799672016918) (lf 3391789) (lf 3391789))) (node (node (lf 104464276177038) (lf 7822122132363240767512) (lf 9002920942854914785348) (lf 104464276177038)) (node (lf 112163609419970) (lf 891820483057057825) (lf 112163609419970) (lf 112163609419970)) (node (lf 16175161551) (lf 1125977980355641358) (lf 16175161551) (lf 16175161551)) (node (lf 3391835) (lf 7231871359099246788634) (lf 3391835) (lf 3391835))) (node (node (lf 129754184654988) (lf 7600896314765679738910) (lf 129754184654988) (lf 129754184654988)) (node (lf 15906480325) (lf 74770146426888) (lf 15906480325) (lf 15906480325)) (node (lf 1144050661371822294) (lf 882787994900283412) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 810737552788455440) (lf 1098969576328445988) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 1171471) (lf 954857689941966892) (lf 8560172046994641551398) (lf 1171471)) (node (lf 1107989974287311014) (lf 7527082325669036064814) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135254360244374) (lf 882782497342128140) (lf 135254360244374) (lf 135254360244374)) (node (lf 3482023) (lf 1044946171204288532) (lf 3482023) (lf 3482023))) (node (node (lf 84628054144109948558278664) (lf 981896882039767116) (lf 1126027458379579434) (lf 84628054144109948558278664)) (node (lf 12685058205) (lf 882782501436162060) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642313) (lf 1044912086343630860) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506487) (lf 909809593067388950) (lf 3506487) (lf 3506487))) (node (node (lf 819750800968704162) (lf 8043591147639215128600) (lf 8560199086184591867974) (lf 819750800968704162)) (node (lf 57729259987013) (lf 9002641686692668473352) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161132188794928) (lf 747675606019506190) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3342691) (lf 1125984577425588250) (lf 3342691) (lf 3342691))) (node (node (lf 12819226767) (lf 6715425583125804515368) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 8707610875103090622472) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905708437736) (lf 945840589646282772) (lf 136905708437736) (lf 136905708437736)) (node (lf 878304192119652376) (lf 115454224252964) (lf 878304192119652376) (lf 878304192119652376))))) (node (node (node (node (lf 172045) (lf 927831143905607708) (lf 1126008766681628708) (lf 172045)) (node (lf 16174686377) (lf 8043708250025619996712) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 1107960283043086344) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204578857179) (lf 882796790993436692) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 82209907429036952849072140) (lf 918833290969448500) (lf 9002956955159259398182) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 8043699249423435006004) (lf 12416622745) (lf 12416622745)) (node (lf 67626072629275) (lf 7453178237092054122508) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277083) (lf 693636808805924886) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 1135039058432458864) (lf 1107994367903711282) (lf 6862900449933387776138)) (node (lf 17114325179) (lf 8657387556) (lf 17114325179) (lf 17114325179)) (node (lf 8255266891) (lf 7748542315054057996300) (lf 8255266891) (lf 8255266891)) (node (lf 3375433) (lf 7748542320551616135190) (lf 3375433) (lf 3375433))) (node (node (lf 128104447402121) (lf 6715425576528734748700) (lf 9224434997425697816650) (lf 128104447402121)) (node (lf 12175328519692063703115) (lf 1044909887320129544) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1675405039931916340) (lf 1062927584633110542) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3342711) (lf 9002902905366661087258) (lf 3342711) (lf 3342711)))) (node (node (node (lf 110512261243017) (lf 981874339568369694) (lf 1099008059235991588) (lf 110512261243017)) (node (lf 93091568025198314593337364) (lf 8043591158634331406380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 9002920909869565952008) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980599029) (lf 134148203560980) (lf 16980599029) (lf 16980599029))) (node (node (lf 46732801155093) (lf 918834390481076278) (lf 137447141163050) (lf 46732801155093)) (node (lf 67623924949035) (lf 9371864823832450269238) (lf 67623924949035) (lf 67623924949035)) (node (lf 2072795) (lf 1098955282677268492) (lf 2072795) (lf 2072795)) (node (lf 3260711) (lf 1044917583901655062) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 8043591143241168617488) (lf 1126034055449444402) (lf 1302559)) (node (lf 1614019) (lf 137447141048353) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314407980) (lf 78067741655054) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162451) (lf 84665751076890) (lf 3162451) (lf 3162451))) (node (node (lf 24741897609229) (lf 9371864809538799108124) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 693629112224530440) (lf 59928551710789) (lf 59928551710789)) (node (lf 1684415537923153974) (lf 9002902898769591320590) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3473789) (lf 9224434971037418749978) (lf 3473789) (lf 3473789)))) (node (node (node (lf 3020136461) (lf 981877088682983464) (lf 882796790993535014) (lf 3020136461)) (node (lf 65424633258007) (lf 7896125292435443646508) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907527) (lf 7453124193896525578252) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783935) (lf 1062957271447273492) (lf 17114783935) (lf 17114783935))) (node (node (lf 118208171548823) (lf 1135009371618508858) (lf 945866977925742634) (lf 118208171548823)) (node (lf 4094124061) (lf 8043744298613848326220) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 891789696731267084) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 82466727870486) (lf 3457327) (lf 3457327))) (node (node (lf 270353) (lf 6641584554839210524696) (lf 9002956971651933814852) (lf 270353)) (node (lf 47834058006599) (lf 1098993765584617505) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114685647) (lf 7231799294908138962958) (lf 17114685647) (lf 17114685647)) (node (lf 3375457) (lf 8707610884998695272474) (lf 3375457) (lf 3375457))) (node (node (lf 26941189349391) (lf 9371783745845017919518) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 945830694041714696) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1044917583901540372) (lf 2039929) (lf 2039929)) (node (lf 918823943845543952) (lf 107756703268900) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 1215997190170869775) (lf 981891932693938220) (lf 9224254833649393369126) (lf 1215997190170869775)) (node (lf 1515577) (lf 8043618181331607306286) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 1044912086343385100) (lf 5973401625) (lf 5973401625)) (node (lf 3211535) (lf 1126010965704917012) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 1144026466477916236) (lf 1108019656671526954) (lf 101715094462601)) (node (lf 16980091037) (lf 2818842644) (lf 16980091037) (lf 16980091037)) (node (lf 1621361844068098088) (lf 1125976880844259340) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522875) (lf 1107967979624480790) (lf 3522875) (lf 3522875))) (node (node (lf 1384489) (lf 6862900449926877265948) (lf 9224281872839343685702) (lf 1384489)) (node (lf 57729259986953) (lf 639585916293333000) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177905) (lf 891790796242845710) (lf 16175177905) (lf 16175177905)) (node (lf 3342697) (lf 945840589646479386) (lf 3342697) (lf 3342697))) (node (node (lf 3288719401) (lf 9371756729744811786280) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 74770146476040) (lf 5436465229) (lf 5436465229)) (node (lf 136905574121656) (lf 1107970178647539732) (lf 136905574121656) (lf 136905574121656)) (node (lf 954852741401444376) (lf 135247849472036) (lf 954852741401444376) (lf 954852741401444376))))) (node (node (node (node (lf 565269) (lf 981891931620196380) (lf 1098989367538040868) (lf 565269)) (node (lf 168228903354419) (lf 9371900844932887904296) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929188018558074372242) (lf 7748515291257270468616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372081034555501002938) (lf 1044926379994693652) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 96766755192972) (lf 954870335466537012) (lf 9076861025044543668262) (lf 96766755192972)) (node (lf 16711622809) (lf 7896161325630509187124) (lf 16711622809) (lf 16711622809)) (node (lf 16846119123) (lf 9002704739286475030540) (lf 16846119123) (lf 16846119123)) (node (lf 3391773) (lf 7748326147769501958166) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 6346382602065745772560) (lf 1062960569982206002) (lf 8043618171440365453450)) (node (lf 12819226783) (lf 107760797122596) (lf 12819226783) (lf 12819226783)) (node (lf 1941739) (lf 9076707888363561631756) (lf 1941739) (lf 1941739)) (node (lf 3490121) (lf 9224281846451064619030) (lf 3490121) (lf 3490121))) (node (node (lf 1044931881915957384) (lf 7896017197248293535772) (lf 9076843034835289964626) (lf 1044931881915957384)) (node (lf 1486246157188972619) (lf 1125974681820758024) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104933028053) (lf 1044913185855258638) (lf 139104933028053) (lf 139104933028053)) (node (lf 3449251) (lf 9076707896060143026202) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109962438312073) (lf 878296496611885096) (lf 1126034055449444388) (lf 109962438312073)) (node (lf 16376070325) (lf 7600878308063751618604) (lf 16376070325) (lf 16376070325)) (node (lf 134704470319301) (lf 9076743914961557405704) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980598973) (lf 108856349179924) (lf 16980598973) (lf 16980598973))) (node (node (lf 5704687637) (lf 981884785264377910) (lf 1044942872669356074) (lf 5704687637)) (node (lf 94905178124558541550600218) (lf 7600977394952135344186) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1745053) (lf 747674507313201164) (lf 1745053) (lf 1745053)) (node (lf 3424553) (lf 1125982378402283542) (lf 3424553) (lf 3424553))) (node (node (lf 86441664369572614550798358) (lf 7822338300747308433424) (lf 8560181070686570725444) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1044926379994693665) (lf 1613893) (lf 1613893)) (node (lf 139104396091597) (lf 882783596853755918) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293523) (lf 945840589646364698) (lf 3293523) (lf 3293523))) (node (node (lf 26941055082509) (lf 9371900838335818137628) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 7453178234893030866952) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905775538391) (lf 9224281842053018107918) (lf 136905775538391) (lf 136905775538391)) (node (lf 3383707) (lf 91262283989028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112709673787531) (lf 810742501865848876) (lf 1044926379994791974) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 7896134299634698403884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 9002650696090946486284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056889) (lf 909835981346619412) (lf 1056889) (lf 1056889))) (node (node (lf 118209782210711) (lf 954873085252239432) (lf 1107996566926999594) (lf 118209782210711)) (node (lf 4094009373) (lf 9371900865823608832078) (lf 4094009373) (lf 4094009373)) (node (lf 2900074) (lf 1062926485121482764) (lf 2900074) (lf 2900074)) (node (lf 3227955) (lf 945838390623158294) (lf 3227955) (lf 3227955))) (node (node (lf 3557105701) (lf 7895963151853741735960) (lf 9076843027138708570180) (lf 3557105701)) (node (lf 179226167328839) (lf 6124949611188743929864) (lf 179226167328839) (lf 179226167328839)) (node (lf 131957100495022) (lf 9076473702282449567758) (lf 131957100495022) (lf 131957100495022)) (node (lf 3490145) (lf 882790193923702810) (lf 3490145) (lf 3490145))) (node (node (lf 11142112670088899674126) (lf 7527046293573482151976) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 52232104534087) (lf 1107960283042971656) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528306077785) (lf 1125982378402168852) (lf 66528306077785) (lf 66528306077785)) (node (lf 1134996725959720976) (lf 127550328487972) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 96216999387275) (lf 1144008874291871788) (lf 8707755006783841157158) (lf 96216999387275)) (node (lf 8120639543) (lf 7527091336166825705524) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 1125976880844013580) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 1108000964973576212) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 981901280086278228) (lf 909834881834975282) (lf 1269787)) (node (lf 4228341807) (lf 134148203487252) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803241) (lf 8560172032700990390284) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440961) (lf 8560172038198548529174) (lf 3440961) (lf 3440961))) (node (node (lf 57727112241189) (lf 7600815248872875294748) (lf 9224317901636362715206) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 9002650693891923230728) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443662547) (lf 1062927584633061390) (lf 16443662547) (lf 16443662547)) (node (lf 3285391) (lf 1107970178647736346) (lf 3285391) (lf 3285391))) (node (node (lf 3288702993) (lf 7896026211044618059816) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 945830694041763848) (lf 7583965261) (lf 7583965261)) (node (lf 68727732002875) (lf 3355738132) (lf 68727732002875) (lf 68727732002875)) (node (lf 734173611149213724) (lf 945863679390810148) (lf 734173611149213724) (lf 734173611149213724)))))) (node (node (node (node (node (lf 1335443) (lf 783715955829489692) (lf 1126007667169984548) (lf 1335443)) (node (lf 11879702697) (lf 7896107275837910876200) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 1125974681820938248) (lf 1728595) (lf 1728595)) (node (lf 13946306041455445753914) (lf 127550328438804) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 783713206245908618) (lf 954858789453594670) (lf 8560199068592405823526) (lf 783713206245908618)) (node (lf 8120639529) (lf 7822257255745224917044) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195859) (lf 9224047653772882788364) (lf 67626341195859) (lf 67626341195859)) (node (lf 3326231) (lf 1099008059235991572) (lf 3326231) (lf 3326231))) (node (node (lf 1270046982769180699) (lf 981902379597906006) (lf 1107993268392067122) (lf 1270046982769180699)) (node (lf 8523341879) (lf 84671052791834) (lf 8523341879) (lf 8523341879)) (node (lf 131957033337000) (lf 7453376395475658784780) (lf 131957033337000) (lf 131957033337000)) (node (lf 3178821) (lf 7453376400973216923670) (lf 3178821) (lf 3178821))) (node (node (lf 57727112224777) (lf 6862963500321660567580) (lf 9076897071433748742214) (lf 57727112224777)) (node (lf 127556839325892) (lf 747672307484491784) (lf 127556839325892) (lf 127556839325892)) (node (lf 2007157) (lf 7453232281387094294542) (lf 2007157) (lf 2007157)) (node (lf 3178869) (lf 8707745992987516633114) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4899151881) (lf 774708756708950046) (lf 1098993765584617508) (lf 4899151881)) (node (lf 64325255864371) (lf 9371729710346070769708) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 7748524298456525225992) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727732084845) (lf 3355787284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161240211) (lf 1080962877555081268) (lf 108856349179946) (lf 14161240211)) (node (lf 33539064422427) (lf 9371927873127721943092) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407855819) (lf 76969169682444) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408159) (lf 747680004066017302) (lf 3408159) (lf 3408159))) (node (node (lf 10478020867438799962132) (lf 6862900443329807499280) (lf 1098993765584617522) (lf 10478020867438799962132)) (node (lf 1564861) (lf 115457378631716) (lf 1564861) (lf 1564861)) (node (lf 16846250187) (lf 9003056020057410568204) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 9003074039953478221846) (lf 3342667) (lf 3342667))) (node (node (lf 1342130966160048171) (lf 7527109337371195686940) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8043708269824413548682) (lf 7231799291609604079624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117027414004367540) (lf 7453367389375915655182) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3277179) (lf 9076743924857162055706) (lf 3277179) (lf 3277179)))) (node (node (node (lf 13624270987) (lf 878304193193394216) (lf 909818389160345638) (lf 13624270987)) (node (lf 65424767508531) (lf 7600896322462261133356) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254355) (lf 639588114242846732) (lf 65426915254355) (lf 65426915254355)) (node (lf 1139548161054703804) (lf 134148203626516) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 47832447049751) (lf 927843788759089210) (lf 909835981346619434) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 9298086856935755857978) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087639) (lf 8560036924712169029644) (lf 6376087639) (lf 6376087639)) (node (lf 3260715) (lf 7453232285785140805654) (lf 3260715) (lf 3260715))) (node (node (lf 87421510402190) (lf 6346382606463792283672) (lf 7748542345840383574084) (lf 87421510402190)) (node (lf 1459212463857270853) (lf 107760797122610) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1080994218401956012) (lf 1062927584632930318) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3359063) (lf 1125984577425539098) (lf 3359063) (lf 3359063))) (node (node (lf 130304812884109) (lf 6420241643651337650206) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480331) (lf 9224065665972369047560) (lf 15906480331) (lf 15906480331)) (node (lf 140204310421719) (lf 747680004065902612) (lf 140204310421719) (lf 140204310421719)) (node (lf 3539327) (lf 945847186716147748) (lf 3539327) (lf 3539327)))) (node (node (node (lf 918828891648401546) (lf 918828892922937388) (lf 7305793449980110340134) (lf 918828891648401546)) (node (lf 135802505322647) (lf 8043744281021662281772) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254360342726) (lf 747674506507747340) (lf 135254360342726) (lf 135254360342726)) (node (lf 3350935) (lf 1107994367903711252) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 1144024269602144328) (lf 1126015363751493674) (lf 963870386419851410)) (node (lf 12685107357) (lf 76968230133772) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 891789696731332620) (lf 1990819) (lf 1990819)) (node (lf 3391797) (lf 1125982378402332694) (lf 3391797) (lf 3391797))) (node (node (lf 161631296618535) (lf 8043555118842196099096) (lf 9224471022924181962820) (lf 161631296618535)) (node (lf 117661570228418) (lf 7453115184498247565320) (lf 117661570228418) (lf 117661570228418)) (node (lf 62129722695729) (lf 8559982882616152113166) (lf 62129722695729) (lf 62129722695729)) (node (lf 3228003) (lf 1062934181702877210) (lf 3228003) (lf 3228003))) (node (node (lf 105015105872015) (lf 9371720700947792756776) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588720623630) (lf 7305658325498614562824) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136905775554745) (lf 882790193923571732) (lf 136905775554745) (lf 136905775554745)) (node (lf 878300893584719896) (lf 107756703334436) (lf 878300893584719896) (lf 878300893584719896))))) (node (node (node (node (lf 172041) (lf 837759151358033948) (lf 1062958370958917668) (lf 172041)) (node (lf 11879686289) (lf 8043699242826365239336) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 945830694041829384) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140443) (lf 137447141048340) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 927837191354310794) (lf 837768497676632116) (lf 9224281855247157641254) (lf 927837191354310794)) (node (lf 12416639129) (lf 7600977391653600460852) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694859) (lf 693631311784656908) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490073) (lf 1126035154961088532) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603019) (lf 1135026965952036954) (lf 1044943972181000242) (lf 120407060603019)) (node (lf 12819325111) (lf 91262015537185) (lf 12819325111) (lf 12819325111)) (node (lf 8255283307) (lf 9002902897670079692812) (lf 8255283307) (lf 8255283307)) (node (lf 3260743) (lf 9002902903167637831702) (lf 3260743) (lf 3260743))) (node (node (lf 128104984289447) (lf 8043555121041219354652) (lf 9076743951245441122378) (lf 128104984289447)) (node (lf 1663051) (lf 891787497707831304) (lf 1663051) (lf 1663051)) (node (lf 68727329169461) (lf 882783596853936142) (lf 68727329169461) (lf 68727329169461)) (node (lf 3252619) (lf 7748524308352129875994) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 837759151492251678) (lf 1099005860212703268) (lf 92919001391241)) (node (lf 64324987412517) (lf 7600869300864496861228) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 7748542312855034740744) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025499227553852) (lf 115454224187412) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 46731190542357) (lf 837769597188259894) (lf 129749620244522) (lf 46731190542357)) (node (lf 34638576050203) (lf 7822338321638029361206) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020317460381850) (lf 945832893064970252) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326245) (lf 891795194289356822) (lf 3326245) (lf 3326245))) (node (node (lf 10537361549) (lf 7895981161854204739600) (lf 1099008059235991602) (lf 10537361549)) (node (lf 1548465) (lf 134148203511841) (lf 1548465) (lf 1548465)) (node (lf 62129722466349) (lf 9224470992137856385036) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 9224480004834669281302) (lf 3359055) (lf 3359055))) (node (node (lf 26941055131685) (lf 7600977378459460927516) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 9224047651573859532808) (lf 1679437) (lf 1679437)) (node (lf 66528440148023) (lf 9002893891570336563214) (lf 66528440148023) (lf 66528440148023)) (node (lf 3391869) (lf 9224416956638909235226) (lf 3391869) (lf 3391869)))) (node (node (node (lf 24740957921293) (lf 954855490918711336) (lf 1098969576328478758) (lf 24740957921293)) (node (lf 65425170161715) (lf 9371783753541599313964) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426781003847) (lf 639588116256112652) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893308837950) (lf 909834881834975252) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1252047979033116695) (lf 981891933633462330) (lf 1098987168514752554) (lf 1252047979033116695)) (node (lf 1548349) (lf 7896161338824648720460) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 9224119711366920847372) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 9002758787979561713686) (lf 3457325) (lf 3457325))) (node (node (lf 270367) (lf 9371648634557661675544) (lf 9076707919149887209540) (lf 270367)) (node (lf 116561655931074) (lf 945863679390810145) (lf 116561655931074) (lf 116561655931074)) (node (lf 17114734799) (lf 675618011847245838) (lf 17114734799) (lf 17114734799)) (node (lf 3440987) (lf 7305658335394219212826) (lf 3440987) (lf 3440987))) (node (node (lf 129754989961356) (lf 8043618172535514284062) (lf 129754989961356) (lf 129754989961356)) (node (lf 13758931085) (lf 882780298319003656) (lf 13758931085) (lf 13758931085)) (node (lf 1144050661371822262) (lf 891795194289242132) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 837759150552727568) (lf 1107976775717404708) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 25840603766799) (lf 954870334929666092) (lf 8707745999584586399782) (lf 25840603766799)) (node (lf 1107989974287310998) (lf 8043591159733843034158) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1108003719927611542) (lf 891789696731086860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 1062960569982205972) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107210772) (lf 1080976071694614604) (lf 1099008059235991594) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 1062926485121409036) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642281) (lf 1062926485121548300) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 945838390623223830) (lf 3359035) (lf 3359035))) (node (node (lf 95668787273890) (lf 9371756720948718764056) (lf 8707773038774536716358) (lf 95668787273890)) (node (lf 40136939708425) (lf 9076428662987640897544) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161131920359472) (lf 78068144439310) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3178857) (lf 882790193923768346) (lf 3178857) (lf 3178857))) (node (node (lf 855780697969049742) (lf 7527082322370501181480) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893197967) (lf 9002758780282980319240) (lf 13893197967) (lf 13893197967)) (node (lf 1121531563521933496) (lf 1044919782924828692) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 900809545872900120) (lf 127550328553508) (lf 900809545872900120) (lf 900809545872900120))))) (node (node (node (node (lf 303117) (lf 954852741669879836) (lf 945866977925742628) (lf 303117)) (node (lf 16174686353) (lf 9371873823335123632168) (lf 16174686353) (lf 16174686353)) (node (lf 133605092909203) (lf 1125974681821003784) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204578857147) (lf 891803990382395412) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 82209907429036952849055752) (lf 918841538447507508) (lf 9076743931454231822374) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 9371864822732938641460) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844703002650) (lf 7748326142271943819276) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293467) (lf 693636809342795798) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 1135043456478969976) (lf 1126008766681628722) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 3355738145) (lf 12819292335) (lf 12819292335)) (node (lf 8255266859) (lf 8560199054298754662412) (lf 8255266859) (lf 8255266859)) (node (lf 3408201) (lf 8707773012386257649686) (lf 3408201) (lf 3408201))) (node (node (lf 128105521160329) (lf 7527082315773431414812) (lf 9076897073632771997770) (lf 128105521160329)) (node (lf 1486237360290627659) (lf 1062924286098046984) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1675407238955171892) (lf 1125977980355821582) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3375481) (lf 9076689881661633511450) (lf 3375481) (lf 3375481)))) (node (node (node (lf 92369178460297) (lf 981891931754414110) (lf 1108015258624950308) (lf 92369178460297)) (node (lf 93091568025198314593222676) (lf 9371756731943835041836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486509076) (lf 9076707886164538376200) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 139105067245757) (lf 135247849406484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3557007381) (lf 954863187500105782) (lf 891820483057057834) (lf 3557007381)) (node (lf 67623924949019) (lf 9371873831031705026614) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794205) (lf 1107962482066227212) (lf 1794205) (lf 1794205)) (node (lf 3309863) (lf 1062931982679572502) (lf 3309863) (lf 3309863))) (node (node (lf 17044242358287) (lf 7527109330774125920272) (lf 1126035154961088562) (lf 17044242358287)) (node (lf 1630403) (lf 137447611514916) (lf 1630403) (lf 1630403)) (node (lf 13429734148749316948012) (lf 747675606019375118) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3195219) (lf 882790193923653658) (lf 3195219) (lf 3195219))) (node (node (lf 59926403964965) (lf 8043708243428550230044) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 693629112761401352) (lf 42336231399437) (lf 42336231399437)) (node (lf 1684412239320891446) (lf 9224263827654508593166) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3506557) (lf 9076897047244492931098) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5167620109) (lf 981891932425502760) (lf 891803990382493734) (lf 5167620109)) (node (lf 65425170161703) (lf 8043699245025388494892) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907479) (lf 7748272099076415275020) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204511772862) (lf 1098986069003108372) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 100615985488019) (lf 1144016570873266234) (lf 1044946171204288554) (lf 100615985488019)) (node (lf 4094074925) (lf 9371909871923351961676) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 909804095509184524) (lf 8523603999) (lf 8523603999)) (node (lf 3522863) (lf 882787994900447254) (lf 3522863) (lf 3522863))) (node (node (lf 1368227) (lf 6715371531134182948888) (lf 9076743947946906239044) (lf 1368227)) (node (lf 1468220762757857351) (lf 630578715964833800) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114456239) (lf 7748308128972945932302) (lf 17114456239) (lf 17114456239)) (node (lf 3408225) (lf 9076545766473557393434) (lf 3408225) (lf 3408225))) (node (node (lf 26941189316623) (lf 6641602578033813061672) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139655) (lf 1044909887320260616) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440393833) (lf 1062931982679457812) (lf 66528440393833) (lf 66528440393833)) (node (lf 954852740864573456) (lf 108856349114404) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 1216014782356914191) (lf 1080958479508570156) (lf 7453376409769309945894) (lf 1216014782356914191)) (node (lf 3825655861) (lf 9371864819434403758126) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1062926485121302540) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 1044950569250865172) (lf 3244303) (lf 3244303))) (node (node (lf 10268885128) (lf 981897981551394894) (lf 1126034055449444394) (lf 10268885128)) (node (lf 9298010295745849426076) (lf 107756703195156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1621357445551554600) (lf 7305793435686459179020) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3350935) (lf 1125982378402398230) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 6346436651858344083484) (lf 8707809067571555745862) (lf 26940786663461)) (node (lf 57729796874309) (lf 639585917232857096) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506990739632) (lf 909805195020763150) (lf 132506990739632) (lf 132506990739632)) (node (lf 3506539) (lf 1044919782925025306) (lf 3506539) (lf 3506539))) (node (node (lf 3288719377) (lf 7379517376979811090472) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 882780298319052808) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 1125984577425457172) (lf 2056315) (lf 2056315)) (node (lf 981874339165716504) (lf 137447141163044) (lf 981874339165716504) (lf 981874339165716504))))) (node (node (node (node (lf 565285) (lf 1080953531236483100) (lf 1107996566926999588) (lf 565285)) (node (lf 168229171789875) (lf 9371927866530652176424) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206032956583854226) (lf 8560172030501967134728) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372081034554964132026) (lf 1062940778772611092) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 96766755192968) (lf 963869287243235380) (lf 9224434977634488516646) (lf 96766755192968)) (node (lf 1531963) (lf 8043735278220454035508) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 9076491715581447454732) (lf 14698569883) (lf 14698569883)) (node (lf 3440925) (lf 8559982887014198624278) (lf 3440925) (lf 3440925))) (node (node (lf 8043618172539877081226) (lf 6641530507245635469328) (lf 1098989367538040882) (lf 8043618172539877081226)) (node (lf 17114325167) (lf 108856349065249) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 9224281840953506480140) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 8707809041183276679190) (lf 3195211) (lf 3195211))) (node (node (lf 1044936279962468488) (lf 8043591149838238384156) (lf 9003074072938827055186) (lf 1044936279962468488)) (node (lf 113813212455051) (lf 675614713312362504) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104933028021) (lf 1062927584633176078) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506553) (lf 9224281848650087874586) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9597722763) (lf 810740302842593320) (lf 1126035154961088548) (lf 9597722763)) (node (lf 16376103093) (lf 7822239236948668891180) (lf 16376103093) (lf 16376103093)) (node (lf 16443416773) (lf 9003056017858387312648) (lf 16443416773) (lf 16443416773)) (node (lf 16980549869) (lf 111055640870932) (lf 16980549869) (lf 16980549869))) (node (node (lf 1237015) (lf 981891933365026870) (lf 1062957271447273514) (lf 1237015)) (node (lf 138001394393243) (lf 7822338323837052616762) (lf 138001394393243) (lf 138001394393243)) (node (lf 2072781) (lf 7231871351402665394188) (lf 2072781) (lf 2072781)) (node (lf 3506473) (lf 747680004334469142) (lf 3506473) (lf 3506473))) (node (node (lf 86441664369572614550798350) (lf 8043699229632225706000) (lf 8707755023276515573828) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 1044926381672955942) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091565) (lf 891790796242714638) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342675) (lf 1044919782924910618) (lf 3342675) (lf 3342675))) (node (node (lf 59926672416805) (lf 9371909845535072895004) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531337228) (lf 7748326140072920563720) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905775538359) (lf 8560235084195285319694) (lf 136905775538359) (lf 136905775538359)) (node (lf 3408255) (lf 91262820859940) (lf 3408255) (lf 3408255)))) (node (node (node (lf 95118293082253) (lf 878300894926897196) (lf 1062940778772709414) (lf 95118293082253)) (node (lf 101717107859607) (lf 8043708252224643252268) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 9076437672385918910476) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056881) (lf 945864778902454292) (lf 1056881) (lf 1056881))) (node (node (lf 819742003801809042) (lf 963880284506996808) (lf 1126010965704917034) (lf 819742003801809042)) (node (lf 8389107757) (lf 9371927890719907987540) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1098955282677317644) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 1044917583901704214) (lf 3277107) (lf 3277107))) (node (node (lf 3557138469) (lf 9371702677753190219800) (lf 9003074065242245660740) (lf 3557138469)) (node (lf 118211393167559) (lf 630578717441228808) (lf 118211393167559) (lf 118211393167559)) (node (lf 139654084542638) (lf 9224047654872394416142) (lf 139654084542638) (lf 139654084542638)) (node (lf 3514795) (lf 891797393312661530) (lf 3514795) (lf 3514795))) (node (node (lf 11142112670088899641358) (lf 7600833269868454576168) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 43435743043599) (lf 1125974681820889096) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077753) (lf 84664811470868) (lf 66528306077753) (lf 66528306077753)) (node (lf 734172511369134104) (lf 129749620178980) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 96217938927759) (lf 810743601377476654) (lf 9002902911963730853926) (lf 96217938927759)) (node (lf 3825639465) (lf 7896026217641687826484) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 675616912335618060) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 1126015363751493652) (lf 3457297) (lf 3457297))) (node (node (lf 32437673631771) (lf 1080980469741125716) (lf 945863679390810162) (lf 32437673631771)) (node (lf 4228341791) (lf 134149076582420) (lf 4228341791) (lf 4228341791)) (node (lf 132506789159081) (lf 8707745985290935238668) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473729) (lf 8707745990788493377558) (lf 3473729) (lf 3473729))) (node (node (lf 57727649128487) (lf 7822176177757792567324) (lf 8707908146763358076998) (lf 57727649128487)) (node (lf 128106595147973) (lf 9224011622776840503304) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846348531) (lf 1098956382188896270) (lf 16846348531) (lf 16846348531)) (node (lf 3408241) (lf 1125984577425653786) (lf 3408241) (lf 3408241))) (node (node (lf 7583703085) (lf 7527109343968265453608) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1044909887320309768) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 107756703219732) (lf 68727731871803) (lf 68727731871803)) (node (lf 756694358065217564) (lf 1044942872669356068) (lf 756694358065217564) (lf 756694358065217564)))))))
set_option maxRecDepth 524288 in
private def p41624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d9e12891e0a6cb050c047536387aa0e729b0d23b02d54d7e12992368edb1db426e535d88860d729adc51923514d6628c9352a6af144c8ee535583b646aa9a9c3af235146ee26e91bb06b14d460a880af050a03ca2cdc59b09d14d3e107809c8adf197c2b7534d83f215b29a5c2e10c5d4d2628e8560a68f0cfc1fd83be8cff053c1fa80730283136c33f8140a68b197423c84daa68711dc19f837aa683054416a8103024d1aae09e84970ce319c4355533f82aa0144095533d82a20b74027812aa677196c2c78630a67308bc1198e3ca66f010c1d353358d7205a2143c28703154cce0539316a663080c2028094a65f4bcc9948630a65b0cdc1c0834ca6570b84318812726531edc351c75f0d454c9e2bc84e881b303640055325866e13a292dd25b0ae14c8e1c0803aa6430ae40d44925a642249402d8930a64301440298990a63f0544079869d024d4c76170862d25e2178298dc28302a2120405680eea61b054c986531981464c5e020800a8d1b1e7434653158dfa0c9296ed2dd064919f60a980f3012e1a343ce867ca627054408084cd25874b0c094531185121784079879f8f3e1a3e3af868ea61f011c00552f385c204aa3a8c58b25e519fe35287548cdb19b433f46718ce21d42352c7bd0d494c36079869d02554c2e2dc93098db64c1e3d1878ca60b09042dc5303856e4782980c40d2406087297fc38506994bf68dd84dc8cc7137414f86628dd3054437452fb846e1b9c34552f98ec613728d4c4dd23520e6234ec69d0f621a2a3c0c66d0f011c6e3c1871aa5ef028c00552f58092002a979c2db0c614bc63cc87af8f621eba977c57d09d11a463388690a5db497c3cc52eb8f421d8a974c2b524094b9e022811ea46f481c0b546b98d7248dc1ad52e584a21982971c46125b54b8605380450015044e189811302954b7e27e85f4a5bb19ac37e52db866e0d9a96cd2c302554b1e66981db197d0e2600592c7066a0e2296bc04100cd4afe26d92bf086d4b5695c9264a5a71eec3de87aca5a30b9c1878332a59f15ec274411b864e08e208cc11b00020462966c335096212cc1a846fb8df60c928d5c4dd2356069a965c1db02cd0d3e19a834ea5734ae419252c982ae06620b9c15702e54b1e19b800a85db0bb411c52c59bf6480615a82208f3719c43b04681a4021a02335c66b0f354b0e26d869d0f621d5a092d29b02491b363d886cca583131c238840909b610cc95fc7570ebb1ec43a1466f8cde1d7426d52bd89b61d54339c6730f76498a396c2df0a62070c1df86d10ebe1cb295dc2770b620c9493192b98df24ade3de87baa56b1e8c34052b3a056124481046e78f621b9a958c10b255f1ce4349c78f0d254ab615b8cd0a5570adc85252a98a3e1522953c5010be91ba609582370d3e1e7437452a58afe13a2951c2b31bf54a8628f84e8a53f38ac94ec3df06b14a6e35183250cde1c0294cc6530ab54a5e289810b251e06a294ad0550566410a949c30f05854a462089227a44e1a02947c695251b1df4363528b8a32069a944c00f1c054a1e28c85111c654a1628c81a8a50714641cc91d5a3aa06a2940d01b24ff144c0d4527d8a26406a93dc33509d149e691386b0a4ef1c8439c52758216182434b92738ea61ea2938c6770e1948ae228922b06b549be19a833919f1498617092608cef1e3c33b464f8cb2133c327526d8ca2174a935c7bd0ddd49a629184e8a4cf0cdc1b052658cb2134c32752638cb2193a930c65b064a04ac37d925f8f621a7292ec65f0ade496e19287810f061bfa92cc65b0cbe14d2332c10b0d2a1994391839ca4af1ce492ac78f0f49494e19a837f06c1494600283668e8f1ef43a3524f8f7a1cba3bcc7a10ef147360ed91cd034d49369038166a4971d9426e52498dd219ac34f812aa48f1ad4341c77d0d0548ce249922ea36f48cc1ac47118ea61c42331c7670cc646da922c1db03551b2e1ea91d88ccf199c36552438a320e74920d1d5035548fe8e38358a47b199c35c523b8d7248e61ae92378cce1c4a33ac7a30ce948d623080e6a44b0f7c91246618cc205aa919c7110ea61ada918d22906b948be227922d86ba48ae20892298e16489e3d18736a44b14448ec47218f1e1c82911c42b241d1abe33386aea4430ce41e28350a43f1b143318739081d48760918108a437110c208521984a6113c90252178aca13ca90ac21f2427480c20752118ea61cf2906d20d09b9483e26e840f241b1da439dc77d0e75482e1bf8502a4130acc8f0520789ba1ac43d18764a40b104411092038e7a1d4c37052018f461b6a8ffc17d02d147f612991e189ba478411051fb82d2198635886610db608828fcc21b02d647de8d186daa3eb1b6c33086b102d147ce1298220a3e31da426e51ef8f421ab28f6d1e923d7478426e51e9845e087a8f3c511239d46a68d48720a3cb08c48f1c4dd043e47863b491df8efa1b7a8eed1ad0351476e1d791cea3b3472c1ce51d7a3a60e728eac6c923a71d4c39251d1876a0e6a8e7d1cb0735473636186610d62059a8e5d1b10e4147261ae91c7a3721c7a383c7a10e0d471601f91c38132022a8e0c25902d146fe01f800aa37b13741ae91bb8eca46e63d1870aa36f1b140d451b589ba46ac0d551b38f1e1b128d8c663235f1d9c26e51ad89ba46ae36291a98f1e1d9a8d3c16b234b1b0c8d1c7a30d61) (q (ReplayFast.packedGroup 6 0xacc3d187530f1e1df43c687250e7a1dec36f821d044a08bc11686e50df2110c226844f088e114c59f907b0d8a362496d81d50e5f0f543a083988df313743b3878f0ef61dac3a9873d0e4a1d943d1878d053e07440db85230dca110c226844f088e114c36286f909064efc32485b50cba1cbc0ea87410ec314dc1cc87438ac60f542ae474187662bcc381c32509b61e6c381472f8a46362c38bc57b0c6a188237cc4dd0ed61d4c39e87250eca1e8c3b881d107360e749d483b3076a0f543a187b10022057438b837b09ee1b4e2b1855c8d8b01b43a084830d8a4ee476246c5a5ce4ee47a7423596223f247e38b0f1f7e3f2c29184dd0eca1dac3b387a30ea61e3c3c687250e7a1b1436981ab034e0a7c15082a9056606c40dd8f3119461be42068411090612143978255048e3a9c19282350e0635b438287611bf210a481684da8e5f16e42db86490bae188c2bd8fcc8df30104221844f08a63f0c75392db01460f541ce84830e151b4e26e876b0ea61cf439287650f461e343b88b0f16221cbc12782471b3a06c40dc83250df21c0c3de87050f761b4c3b081df0ec6103420884850c9a16cc9a2902d87b20ecc1cc4d9d84aa3a9c123824f09ba1d9c3c7877b0d8a1dac3a9873d0eca1e8c3c68771161e2c440d4829f05420acc79882351ada075419286f90e061ef438287bb0ec21ee43b1840d0822121432685b30bae4d1431683b30a711d8e5878b110886113422784470b5e3f0c19b836506d2485c26d4235846a4dfc973472f83a213743b3878f0ef61dac3a9873d0e4a1d943d1878d23c20a7c15981a31e621b94221844f08a63f0c75392db01460f541ce839909060ee4651871580821c2e097811c846b110c22793b91f85008601082350deb3fac377c01b1c7d08d69af93c903b607441299017203635dc8fe84dd053e068c3b2876b0ece1e8c3a9878f0f1a1cf43bd82350dcb16e4208864909064efa11ac443089e4ee48044021804208d47f8801b1c8908d611a86b19fda1ab600d8e40846b08d435681b723551ab658b8b1909ba1dac3b387530f1e1c9439e86c5034e06ac0d881b9246e095c12483250df21c0c3de87050dde1d8415d849108220e6c22684470766136a11ac1d903b640b40db84dd0eca1dac3b387630f461d4c3c787a10e161ac43b8878d0e4a1cf436286ad03523674124816502c2007c00d80111c860b4438a8411090a124415d86f50dde1c143de87c70dca08d42eb84f50b66197c3264715889a113c22385af09f213d4200837b0e2a1ef439786ef07d20aec8ffc491073936760ed81d123fe05a46ce817502f64c8c60853d1864a0aec93586f8a647007c00b910119da00fc04c808b264600ec1ea910f279b0da41ac502d83b607640e981d11fde35c426e876b0ea61cf4816841109223cd49e6824104b23aac9b9936507e2119a9e6c4dd0ece1e3c36287650f461e342918b19162e16e42db85db0bae4f342bd8ff2a79f3cd49b28eaaa79b192424184850c46193414f87bb03521ef40dc93cb8df20c92816c443089e4ee47f44021804240b49e4c25327594f1e19287050e054f1612993b182fa4da2816c253205a40949d89236a78708840d5928da51a1b7a9d8c52303b635f40e8825309ba47f43b2876b053e0acc3d187531e821e34392873d2762120c9738eb708a616e42db86490bae188c2bd9034a76310441ce845307aa4d9475b402184a64eb49d884dd0eca1e8c358802123fa0acc79e816b053e13743b3878f0ef61dac3a987250eca1e8c3c686b103a2068c0ed8d792786120c97393bf1d6619242dc844308b24ee480553c383b635e402281d107360e741dc83d5195e05a40c191c317a9008626e87650f461ac412991fd00424f060d1816aa76b00fc04c8066804347f414f825309ba1da43be86df043a4eb426e87670f1e1b140d381db03a21dec3b287a30f1a1ac4291802109064efc32485b90b6a110c22785d702d213bc29a86250c4213942bd9011276a35fa9dfc5230c3e189429a93bd8ac6156a9ddd3b727730cdc9da53b79d5e3ce4973c0a302864b9a1b3c3671d5e19a69b28f388043076c26e876b0ea61cf439287650f461ac4208840f07360e74226844f07ea0ee41da83e90e5e1ef43348169030602f401053b587e20d9a9d8c253275a13748fe87650ed20a8415487a30efa1ac436f821d02d6074c9d88168a7670fc49b253b196522cac13f83250dfa1e7435e818b275f003c70353ad89ba1d943b487a30efa1ac436f81692757057410e4741873610441ce93a907ea113422783e9249e1d029d4c39b0822103c1da8447086d4e9e28a85170a1e43629b2c04526c94e8622793a0a74b0ed48f353a38f7a1b4a9d0c48f245946f622891bca73f0294137539d892247629cdc58309d14e6624191d8a72f035c13752738c1649cc39251c7a38e0e729cad1b90db54e4e11781608cf31d4c33c539188b20d729c7c49308214e362eb85b6a71712a41d653898db647ca9c3c35d270b16dc38787918efa1e423d3c77d0f4d4e0e8d69244a70346e436152eb89ba4bac356537f890610428dbd1b702d54df628a91d8a6f7145424a839ca363182c3d2d1b10f494de6249936ca47348e437153778e220d729bac60b24ae10429b9c0a30286039a9b8c24123c14dbe227936da41a10429b5c7530e7a10429b4d20702d1) (ReplayFast.packedGroup 6 0x496414f81d105fa05cc0b787b1048205d414686490ca616d427b85d70bb6159c9de8f431e4a3cda9dec157277a3f9c7928ff2a77b0a8413780a3269a2c6c381534d9e4a4c5c65a4aeb95d64c160db93d4a05f1ec40b98b098c924c12575d2f923de06dc8d791b30352069c17e81d10ede496426e91d324964c1c3b58443089e111c2268aeb1612148c0ab817302de09040ba801f1a4e175c5b691131e4a43ea5b6c2b316da3c947c04d278b6a13d432493bc96db0acc9c98f9496130044291815706ca4b6c0b7836907aa05d427c84f7073a0e640b085d70bb6159c2b28491076a0b445b68b090e052db6792838117852bae227852315d62cae0ab816f02ea058400f801b1c9a4ce47928e6495d711342238443053e496429181570b560d943d892db02e605bc1b486490ca60f541208175051a16d41cc84f7002e05842eb85db076a0ecc2b3801105a209bc59f8b2b15d61c0a595cf2507022db2594d34d09ba474c9088b291e7e1244277839d0886113c1ea92db20192ca69a68fef02ae148c9a684dd2422349c806844f08221214241840d23e2477c8d7876f23a6492c9838b2b16524f540d881b9205e3ffc1da842507320f541eb932f0cde093c1238324a05f3c94817842f1c0d4f5692584dd235e4c1c90891b30ede06a40d3829f03a21b9475ac24102e5349e9a68fef02ae148c9a684dd2422349c0dd8e071d6a1034216842f1ffe3c948174eb588a63ad2693c157269a46bc3b791b309ba474c925930706a606a40d3829f03a21ec40b98649048216e422184531a4e0ee475a534d836e46bc8d981a703a206a414f92f923de1dbc26e921124964c1c9a693d502e60904372844f221d4f5614f93d527cf090410c816d02ea05829ead3d5089e1b929a6c1b7235e46cc0d381d103520a7c3b784dd23a6492c98387b102e6192412085b908864d349e953e589de0e749f1c44327c30f5496d53df89220d8c1b283d508864f761ce927709dd4f6e24884ef27b349dc39e53d380364f4a9ebc1eb02dd4f5600d8e608e87069c1cc853703a21d0a9e9c01f1ca54ea6217823126014e2e24884ef05661ce490291b3048206ac9b1c1d102e54d7e1b483d506c51b4e0d3853703a21b4a9a8c01d1c0d4d361b28381003600445ca534b85661be2693c157066e4b6c1ea83990e46477c10e934b1a4e08bc1188e06a697006400f8eb49a4f148c0ab8d27002e4b3c817534580820cd40054eb59d6a2cfc6584d278a46055c693913d23023c9619a92ce9a4f148c0ab8337259e349c59f8f24a687175c99dd24b260e16da99bc42b08194cc633787c4a65f148c11085b9053e192430f85590c4a158c299532b8daa1bfa991c5b309e619242b18558a63b175c2178594a62306ec1dc8538846b175c2c8852b09e506260c484070bee08d297fc3d507314bde908840ca5e7483427752d9808a4bda95dc39924c30da4924c3af0699485e9738ecaa05b49dc1cd4d9d8b1e087a6c4c0bd01661a0610e868101992cfe19b9318967b15742b1853695e71244159839d0f7b088437187268f7719242d9418983121cba3d8c523277e1e8e2b087a189064d8a3a0c01b1c2d1cbe00d8e1289df12442084189831213ba362c3df06b913be00d8e1e86c316e420886490906188a0c4c1b723561b14123824f036e074492584dd235e4be43b5930723a648448d9876f23de06a492c829f04320a840b081f5003600440c483610822120c242872f09de16ca397c649277d13be92c84ef0bb21d0429b4361889e111c22685af1c2e110c39783608d8b06dc36291aa8f3b0c1c95d46ab829e1aaa3cdc15125b104960a881248f1f196c98e478d82a24cba374c2d90dd11e2632e93108f0f0544924478382a24caa3bec15124c11dee024938a8eef11ec9a8475f8cbe4d323a9c3fb26851d4632d934a8e3b19743a8470582a24bca2f1c65d0bc504a60a88128824f0544093412b82a204aa325c6590c95193632c864c8127055404945e18cba178204bc155012d02560aa80948ad7197c2b545698cbe15a22b8c65f0ae103ce0a980f281db054c07640ef82a603ba078c15301e118b632d862c8c63196c318462b8cb618aa317c65b0c5d15b632f856c8daf1c1436b46f78ebe1c72354c75f0d511b8e37b86e28d331bdc34c46878dee1a1a34bc7530d2d1a163a986848e631e0c398472b8f061caa36ac7830da91b3e3c186ce8e931e743a447458f3a1d1238cc79d0e311bae3ce86ea8e9b1ec43a647298f621ca2378c7b10de11d2e3de874a8ee31df43c446958efa1a523b7c78f0ef51dae3d187708eb71e843c347598f421dba28dc7770a3513763b584dc89b71d6c26d47578eb2136a3aac75709b51c063aa84da864b1c0419246ff8dfe0c923b4c335237d04f60a7813c827f053c09f476786724cda3b2c2db26751d8e0aa9330869b0cd41a643a986720ea21a8c33506a1107619d841c88370cec20d44198676106239ec51907350d2e19a834a86cb0cdc1b24363866e0d8a20fc33b083d108619d8420874b0ce41d243ad86720eb20b7c15702dd0e9e19c83a687570ce41d5417182ae05c20b6c15702d91c9619a92fe86c3148c19b855d06c2158c1b484f283132cf459f81890dfb0c9437e86bd8f3a1af237cc221251a06a236fc6250c411b160e881b709ba47843b2876b0ece1da414f82a10552))) (q (ReplayFast.packedGroup 6 0x49140d58d7503a20d9a58fd1a7034d284e227800f1c0106061d987a102d605a40ec81810e051e8612b82490e050fa658f8b210352069c3a1829f03b60ecc6ba8701249e0fa41ce848309224eea369c523036e492c26e91af25f246e498391d3242246cc3b791ef0352069c14f81d103b61d0c36983b509de1cc45098b49169a505c3d04b4d8f620d8c32483f10b72094c6cc4b4983a20da45a4835b0f433e046d28ef925ce1e849b24b4983a21ec41c186490b72094c0088c089427148c0db84dd23a646bc8d9876f0e860ebc90893ff036e492c98384dd242246bc3b791b303520a7c0d381d10e62148c8e98743076a4be48f791b906d20dfc50983d506ae50e2509c1d1080e16ac2b0855d0c92119c27f85b902ca511c509473184b21b92369c523036e1d0c1d981a703b606a414f92590886113c2238453089a007c3698b490e620d925a4cda5169a3be4380924f07d20e74241849125ce3e02398c44325b60e0c1f8801116f11b4e29181b70e860ebc1a69435036e069c0ed81d103520a7c92c8523070a50e436985610aba0ee41d985630a6a1894a2784e70af618545d4945116da1244159839d16920fa439884daa8a34b9c051934518a5513e9668620a8730e1414f81b70a460e3c1ea8399073a0ebc241849107e650e4273857b17524b9c5b6cbbb1ee205ec5b64ba99e1e2ea4775817b272550e631084bb06a150d61bf8364881750e4a1a840b1f86513c7e0924b09ba46e4908840d06860d6aa27d4352872102c7e1944da5fa164ca25c34f08465022a21c369287f4bf41ad440b8a4606dc205924b09ba46bc8dc921123661dbca25944906ba419a205d443036e148c26e91af242246cc3b7943f07aa1b4c1d7839108160d2aa25c3d50da6511e1c88410a887492c8dc836906b61d02a1ad4390312510ca1a836307aa5124a238fc0a8930ed48d45447a86a0d8ca22c3d5287e1372a1ac38306fe50d2a21c4dd2422007c00d840d0846510c1a78e14a8870e0c1bf9432a8830d3c25c834ca87f474c9088399075e4ffe9ff834aa87306242279439287b1d047e1543b802e3302a1cc44306ca0e0c1bf9437a86650d65e480131f8150ce00f801117c950c6117821ca85f1884261811c8313101c294838f0bee16ac0108188a85b0da4211834ea8573cdca14c01d1bbd509e2db84f102d150961ad942386d24ffc1a7542183760ee4a0fc6df283b120c1cd541b803637baa0cc5b70b664cc632c830726621932a0bc41107220d72205c423081550561ba835a8dbf06a429c829f0dbd504e2079411875e503e2118350a5ff16dc97f867f848205d40b8424f8566088408581ab049e19faa06c5d70b294fde59793f6a817003c6f95409a5ee13728e4c3df23920e62a03c34d06a20da4211835b280b48a4206540384aa4ea2a00c143010d4ffe211840ca7fb05cc0b7814527f70a3413753f98922473a597c2bf165d4fde2bd85230c46188432993f58c6e0cca9f9c3d523514fc610e80b5081940be118821c965f0b041994b298f321ebc3164aeb8b2a1d863ad86d88bb70f3c1a845d9869e164e1b4835a8acb0dbc1ad4377889e114c757424796522bac97c875b235e46cc26e921123a6492c983876b0cea46e429181570ec213bc12393f1036206e481781d103d606ac597824105f605c40ba92ff0bae17642ed85651e86358479c8f2506ee48922b2c5db0bb205c40ba81b9037606c42c9841106ef197424293f30aca13dc1b68377163e1c0a2b2c65d0ac94fce7fc8b1b1ae61c0c1ef837106ad4bfe2d984f50c92158c29792ff0ab1164e19a8592965f0a7c2dc85b70602175c2088485165d4fc63b093d4a7df0f542dc8ae18c921582123cb2909ba48443b084ef15d64be43ad91af0ede46cc8e9924b260e1dac33a852302ae2b840d881b9205e07440f581ab053e091c6b08b03160a4fbc2eb85d90bb63d0c2bd8f251e6e0ed41cc839b07c20f6424186230e06192417d85b8a7df16dc120817102ea13e427a83690a5e4bfc1b1424783760cdc2918593048e4fb67f393eb803a37f2123c29f037206c420682a9082212141238af1885610bc6ff42478822120c20681eb0a462cbc120824702e205d457886230af64d36801842d1c152bc60e886490aae16cc1b1865d0bb20da427b85658aca1c0c0a7815500ea2bc2597c5f70b7216dc1b086590c9a176c2bd87c7165e4f1a2c9c1571e4a164c051840d269a3fcc2178dfca69b4d342eb842f0b6e09546e2534d9d72382c12a8d888b27055c9a2934d0bae16dc1208171194e05d410c84f50a5a164a817c17302de09042dc86490ab62b8e10a857695c306a40d3829f03a240ba3b0caeb235e1dbc8d984dd23a6492c983876b02ae113c2298ae11d5e1d840dd8cab15c607440d593e91e720acc7f453e981464d149decff9003a3802571d24b0ed64c1c26e91d3235e46cc3b78aeb089e2b843b081b903622c7c59091f123be148c0ab817302de09040ba8fe91a4e08748f085d70bb60aa480886fb1e4a1b9c7fc801d046d1d862918157034e07440b9816f048205d469385d720223c947fc83b50ec12b86226844708862bac8d7876f236613748e9924b260e1dac1b292db06d20f541ce8399092210241dc83b507664ef4297853109e613dc2d6817502de155c2a98ae109762b8a9dec3370a46055c2d581a9034e) (q (ReplayFast.packedGroup 6 0x93e66581db18b9091e0098bd080eb093c1c4940327b6102c03a81570a5217dc12384eb289246bc26e8b090e421dbc90881b107361214206842508560d1c5818b051e86148c96783371e720f5c3aa84db0f5e1e042b78532868f500c12784dd235e1c841cd848300ea14a41238389242200742058347081a10ac70091c9281e382c69a93f703d61c1e0c9816e868f055c19b801d068e10ac9fc8e0a868f103439c87350e421c1c1cc935f068d4f669ec8410a7f3148c96753ef9bfe4f560078bce849f093c1c49403081601d429193d51ff247246b981eb02e609049f753d5849e102c03a838928064f6c79b8529048e16ac9fc93d519514dde1ef9376a82f064c12f8170a807102c12783b528063fe426e92110e220e24a0b540380ea102c12783b5077232a41c485290b56091c9fc8f3727163f9a9fcc4071bfe4fe400793c1179d4fe619b815726314fce111821c87130e24227824f081601d4294824727e60ddc9fc8ff900323ce465580410146503c7fc801317a206540b7817103d2097c1998b2f025a129408e53f38712110c9f992daa73b3f9c0098bcc871301d4205824f089e0ed47fc844306ca4b6c1ea84531d5a0ee46548529048e0e0c1c4939d1e6d0e260ab804101460e229eac1bb16114c160078bd696430e74223d277081d093e1278075081614a4123930503764f54a268446889b003c5ed444782ae507c6558fe92716500c79c424f80ea102c2948247260a06ec9ea833502ae113c2238453089a0ddc5908cab26323fa479c849123ce12441d783510846103c39c873f0d2646cc39086e3049e0e729eac37f286a0d8c22194449613492c26e91af260e474c8d9876f0736069c0d485390906074414f862502e62c2430e530580ea4c149ea5403866a4c6475794031c01507e80893e98a463c92982c0750a52091c20581570886113ca1a83770a463fa426e91af23a646cc3b781a90e860acc1dc8f3927d232aa5d3c01b00222e3a205c0750a52091c2058ba72609503e0f1818f831e05ba9ffc01f27654f760978116a7a310bc20653cf845a477c10f53c1870611ac1b253b789224f725d3c443089e114c26e91d3003e4ecc00b815725b60d941ea8383073a12440088ba716c62cfc5dc53b380363932509c6790d91102e509840aa50b0954a18440b836e148c2054b2b870a0d3a509c0750a52091c0db83af1426110ca1a844f0a4646bc97c91b323de069c0e88b2aa4d7108c207523784b2033a299c5370a6606e431651c3803638528d5c381069d187e1bf83628c3b187c26f861ca34f0dfc1b183d5169349241cc4b1f86d20d5a509d40f28111bce0db941e8da73f04334c01d1bf1102e26e91af23a646cc3b7874286cf09640b54189a56a033a03ac18908160d9c334807504b248da1f4c253278501d6509866907d206e40d886d30a4617dc26e91af23a648448d984ef03560a7c03a86f327a23fe46ba83b5283a4eda379c4dd242213bc92591a30e620d8c1c1816b04a6095c12482bb24d61bcc00e801317091bce58e8b1b279501d626e921109de492c98391a30cea2d240b583e104a6095c12482bb0de61bc435487bf027a193403a85b302aa197437d4a138cd20fa40dc86d3089e110c26e91af23a646cc0d5829f14264f047fc8d75076a0e6c2418491276d284e92591a3089e110c2fb816b04a6284c1ea92db1fd1284e26e91d3073a12445a4466987d206e40dd81b10da6076c0ec86691426096492584dd256a4c1c90880cd019e16e42db84ef02a60a2426b813f0cb21aa41924a138da60fa40dd8669037206c450985230bee4f42509c6d307d206ec33481db03a2492c26e9307242213bc5098ff91d5e35d479c944907aa4d92509c5230e62469a334c1db03a2110c22793c119563fe46ba803f2892284c1ea91c317a10fa61f48259163e096422981d10cd11b961ea8135011d19a692584dd235e4c1c90891b30ede1b9414f928487d31b4c1f491ab03b607442278523249613748dc930724220d7427783d5234d0fa6369852307d246ac0e881db27663fe47578d75076a51249ed83d50cd14ece0ed81d10a4613748d791d3242246cc3b784ef0e860ed47568d7327663cda1f4c443088e11341f4836525b64f041c183d503b651240d38bcf0d8619d48d18079004a059a1f4d1af23660fa29e0d2db0e630f541f894491ae50d9e0c4840b0da6148c1b38b4d0e624f3c12c93c127fe05ac35b8711242250929ffc25903a24fbe97b924aa78309649e053cf837206c42918b4d06ce1b4c2fb93cf27a3492c26e91af2372468c983921123660d7427783d507be469c0e8816b0356094c12b824916322c5c9e853cf9fd2094c9e0cfe92777492c8f091a327811cc60c4840b169a0d9c3698730a34f158432485b904a6469a97bd1b9260e4fbc1ae4ba9a5ee1e4a398c523249613748d7930723a648448d9876f09de06a40d38743053e07440ed83af0e62501c5d451a7a79e35c25d4cd7526fe4eda5a6c37f28812d2692584dd0cea468c8e9807b02d60e74182825304b2121415d813d0d521bca1b3c3350da6110c227844708a61134a1a8b49235a2d341a683af089e114c221924b09ba468c8e983990e7a0f54248836703463fa4129816a96db076c0b54b4da86a148c1f4c4dd235e474c3b783e89693110ca1a844f0da60e145098bd086cf) (ReplayFast.packedGroup 6 0x1c6c1a484e9000e107a581c18302d11ec60078e0a8da70ebc58191af0e42148c8d383af0da6492c983876b06d20e0459c92db08864c8c2eb87b10a5e13dc0c1824f17b51ec6291924b260e1dac8d7876f0e4246cc0d481a7053e07443d886490aba158c2dc816509ed2ce629183d506be0e742418cc68da72c0c1c093051c0d008603a8ffd0a520e3c2fb85ab235e1c84369839907aa0d8c1bf80208da70ebc2998529071e17dc2d580208b3708d42cd86d28e9f2f240078df88b3701d47e385830a4646bc39091b30ede5084651856f8872176a29ac5d7264508d600f823488670f7c912835d0906110c1a342a18b06148c93d423580ea08d4219859b0b560a8429a91af0e4206dc8d981a9034e005c0ed81d1053e00443a7856f090612ac1ce83d527c22ee22b7c5230b0615ba584c0ad01e51d3e0db91af2366069c0ed81d103520a7c92593070ede1c842c1874f090612ac1ce83d516121924329935f000202940a4808f1ac91d3e2c193bf0c924b1a379c29b0be114d629183b3893a4722150c075046a10cc2cd858309d606dc3a78b3920ce148c8d7924b23661c843b793070352069c3799421053e074417e83b3197e31646658347277e188422186490c4a16cc2dc853504fa07e492e82a120a9332e0db91af2366069c0e884831b0a50ca62cc0a718b12d261d783508e9f2cec8d6874e832f065c2f8474fa396160c29186f3075e1c6e21c83508b3713ac0db91af09ba46cc390876f0e22069c92c81d10b36102c5a7913b0a4600443a18c1d002e0ecc67d91c507aa0e741ae835908e6131c1be871b09b5166e29181b70b3600448d791b30e421dbc3a183af0e4a4f24607459b836e46bc8d987210ede1d0c1d787250b3510ce11a8b49199606dc8d791b3034e076c0e881a9053e492c98384dd0e221dbc39085830a465084219874f090612ac1ce83d527224f866b291c519220acc6724d659aca0acc6cc5391836e00440d48bb997720acc6044b098a462c2430d535fa6be10723a7d1af0ede46cc2c18523036e069c0e881a9053e492c98384dd0e224efc31086490c4a14d42b1874ea6bf110c2dc8253181233948e28d988e9f160c29181d1067615741ea874f088616e4129835d21f54b1e20f8419014a110c2dc825904a63ba2219c49d08654b0600d8b728867148c0e88583277e188431285350ac6192429181d10aba0f5421984430b72094c1ae9295803638f28e4c583198e11b40528dbf8872107a665c1b7046a46bc8d981a703a206a414f924b260e1374388876f0e422d242c185230de65084665906d20ce32fc0088be51b0a120c1c893bf0c424e4432486251d8614d40528347088616cc27683569b0b46bc390839d244a0f548e28d84999746bc39085232366160c3b786f3075e0d342918583235e1dbc8d98721036e06a40d381d1053e13743888ccb0aba158c29a8625093a1882665c3690a460f541ce8483198e110c1ab8740998f160c19d874e969301d4294838f0bee16ac0108388961318942af85630a690e2600d8e1a846b08d403a8389161246b40db81a9053e2d2262cd2951e992d262c18523066e13a424e80070c4212ec20f4b09a35a06dc0d481a7053e07448d7924b0e421dbc98387b10c9216cc2ea801116120d8c2a7850296130dfc1c18c1c8a670dfc1a64389a35a0e2411a853306c6148c0db81a9034e0a7c0e8855d0ac62c242c1849d0c42189429a8b3b8ef24be2584c0750a520e3c2fb85ab004241ac1c0859b80222faa299d1ad07e20d7c1ea8523036e06a40d3829f03a2166c2308b09235e492c390876f260e1ec432485b90b6614cc0ed82591aa914ce83685d70a652c268e58399075e2c0a582c25904a6354a581c4390695166e0db81a700ea102c8d7872116910e260db807525b60e24a1a859a87130d9496d823507aa46bc390839d090606dc8d981a703a206a414f924b260e1dbc19b8523277e19242d983890b061d3e1a38715800e13a21c4c3f10a460f541ce8483053e01d4294838f0e2a0e242eb8dbf03b6424238ac29f0bee16ac001800709ce008482d942f05663d4a11ac1b700ea110c11a943525b6166e8d681a9034e0a7c29183f10816160c24e84190adf12ec3104533a0e2127438b440ba0d6076c6d44235888646bc390823527c20e62127c43d06a108d61c78075088646bc39092db07aa0e742418365036e46cc0d492f90eb6492c3b5876f0a5217dc2d5824f046a001c1a380211ea60acc82d423587aa0e740db92590886102c1b483370a464e6c00d83b300ea14a41c785f70b5600848488b3b258208d2205c1b703520a7c0d3807507130f541ce8483066e148c1f8840b0022076c1c48daf07022df21c4c57b1e4a18841c48da88817102c84a90710867160c21c8418881715ec792862120d60e262cd8418868f160c210424f888646bc39092db07aa0e7424181b7236606a414f824f09c6000c00384e7285d093e2fb8075088646bc39092db07aa0e7426381b7236606a40d380fd092e1d3c3a2848306ca0da41dc81d1053e4be43ad924b0ed61dbc3d883f1049e194c00d8347071208d42388432871331640ed8cc6868f0e2459f814c849f110c8d7872125b60f541ce8483036e46cc0d381d103520a7c3b785230f620fc43298347029a0e241278f25258e31421c4c12f02310d1e05187170e2a)))) (q (q (ReplayFast.packedGroup 6 0x534628981a6a89f0f0ca2754cf842e02823bac18309f21dd40b454cd88ca4b6a34ec69d01dd532e4aa89f1015e25e2a64c4a70b060eac000841ea98f0f441a654c58ae61572a61c4b30972107aa60c06900ca083c04f54bf8ae6151aa5ec52500860f241d446758cea4ad403d93e3019d52ee0c982cd84c205c2165c2b50572379211fc2cb064e0b3211ec23f065a08f2a5cc44f06ad1e2e908878aa96f0ad48f154b587aa0d62a59c3c50e4952c6217920ea95f4adc32640218a220082a56c099007152ae22994088ec704a43b1866d0d4119fe3b5930709f219fc2db54a98306059a90dd1af0e4247c439d921b0729529e1ce921b87aa486c96d54a5a35e528e92a91b3035214c430454a1857206aa99ac45904b24cd2a4fc25104391e9631387a50c11527615a93c2a9370ad48da54998a2646baa4bc4950572490aa4ac491081d524e8ef821ca92304d40e8808ea91f012425483aa942706ac509807aa91b010c005548b80860f141d454898a2246a28ddc3df2375521e2279408a90b095499d52c3861a193259dc15105ba016c9614539967614e2a41c75b25f152061299360a8ff0ad40d55241a4820e62a3ec17d02cd51ee28c93c28eeb48f43ba547988465032a3bc51d09d151d6a02835ca8e7113c208547186da46ea2d9c5d70b6551be2159408a8db055c27440d781ae0522a35c3d523895176a2e85b8a3af475c3645469856a4782a33c44328cb123c9745463891e1042a30c48f26d9517e2da945d8f2247c2a2dd1eb0439516619e801f00e90e7e1cf800aa427484c10e5457a4961dac27c53d9891e4f6291fd23f07315156290804307960ea2a29c2b50df1514628e8558a89f14841d4544d852217caa23c31d0295511601a829901f512ae2c184ab014e107aa1cc5d709e950ce1b48506a85f082405054258baa16daa10c1d11d694dc60e881a326e1507e227835ca80700746e35395a72a08721f4c2b307d14f9e3d786faa7c3114c2064bad801e2eb29dfc1d104824f0a9ddc1bb23b94e5e1298168a6e34dc40b943478956029c1a3539184aa0882999c33b26654b8619d92e0a6bf052404752998a4607a494c532f97c6004c82a532384a6087297fc3b9076a339297bc42b1c414b1e8d784dd0e421c442ec52bb8f221ad295cc44f2899499e7a6801d1bc1496609a80cea46f06b40d451d187be0e628e5c49123a1164e9ed84ef075e1cdc1a691b90b2547262299236a34f113c1ad4d85a57219326b2d1af09ba1c849088399081a0f5422192669a4f12448d784dd0e4248449f24ccb98b2419a663c483081d316600e8e169773003c70b4b3986d2110c1b24b27888616e258ec2b327852c6e00d8e5e962f160c0ab8ae1867649a203ac0750026003c6ff4075979e00745c2402180ea160c19d802102ae49a23d0c01118311d0e0ca803c88670a442f841b9814a375203ac02100ea10cc03a81b90dbf3ff422ac01d1c0906e6291815700ea16ac19a8f25204e46bc26e91b30e421dbc3888c59195e115481191a7201606e41ea83df1af207ac3b4803f02de05cc2b0808f0326194c9cb44558bae492c983876b235e1c848d9867702ae11540e881eb0356069c6bc92ff08861b7c805845907be4894759807b2632041479e46dfa5b60d941ea8369073214bc27945d987be06e2219c4330b37007c224c01b1ca110ce0db91af25f247c48d991ef23be06a40d381d10866006c2248e4088ab05bc0b981750482349a224c22f27ce0872219c52302ae3c9400d8e7a87af006c73b43b3835209ce946821e84e3160c003824884af106422185d884930d44259841e846b09cc194827083734aec1ac4181856647ca010c59b0302512401083d70766160c8d78721076a0e6c24184c909ba1c443b791b3046a148c36f81b1037209249dd93ea849310cc129824904ae2c6458b870280430ecc2cd91af0e4206041da839b090651241ea8021046a331c9259307234611240538f3924123fa2224c523068e110c57043b38302166c8d7876f0e4246cc010823500ea402c2918c59195e1374388843328920f5c5928b27235e1c841da839b09921dbc8d9924b0e860ecc0d881b90f4110ce1b5844906b50ece1ef8d7907aa468c0b581d1238a0a9e0098bd48303166c010823516720ecc7fc8181014e029479b8ead19963f9a0c0c18104a63f9a0c0c4dd0e2210cc6b991af23661c843b78c591952148c58d8b1d2496468c0b58bb903a2074c221845508920d1c24184ab0e7a0e7479b83d5238a2f3c0c082a7037206a25dcd1a3177205aa665c25924110ece01085230765331e1298fe8876716ac1d94b39846a01d459c8ffc98b3148c0dd83b90e852ce611a859b004201d48058b39249646bc39083690a46468c1a68fed075e094c1cc816b06aa2ee60e892f696731374388807506b60d6422c83d507be3acc6bc8fed2496468c129816b03a24d949048f3c8da709548f04021846a166c01091af0ede1c841da94490736120c8f891df24964c1c1ea92db088600746fe8253265d00862cd823500410d2621e834e804300849259307234601d42fb852306921b4c97192db1d5a110c12c8ae182d616e4398c1d115c11b4e92591a3235e1c848d9867707aa1cc41ce81db248a05ac03d825704b20414355c4cd0d550d268d787210b06148c19b86d307320e6c1ea848306c6) (q (ReplayFast.packedGroup 6 0x26401b56698132018ab33c0bf015159961ea9230a4e349c403b56639b96028c6f25661856606a2b2fc171277e05bab2ecdc52cb7028c6ef565984a205a2b2bc26102e5595606580cf04f603ca389c7130e7e573ab27d64f1e69594e6f880a31bad37566ea80a31bdd59461b68bd6ac9f028c755564d88a24ba2b25c16f02e60a340d056499fde060c7df53cda79a0d2ab23c33d15e1591612a930aac8708b4a2d5641856e143c8f647ab8dc61eaab1fcc19003a2e3ab1ec01f227158ee700800f17a158e6008801f183158de00d8e5cac6b0044b145633803639aab18c01f1c9d58be00d8011172158b60078dc4ab1f0264ac7562b8862467ab14c01b1725589e0078bd4ac43004400f9620a76f14449db558fa95a563c01d562581f200dab11c0112c43006c5c656178002585ab0fc1d123895876228835cac3710ac2168e64a4631144918951aac3300747fe5617813258568e280892c270c740a45611803a3712b07c42f28115836228835aac13007cb04558dab1a35cab05d5ad1ae6582600d8d3cac0f018c260806686bf073c0ca816f02e2537c1af560588c20d92aebc4432b8d36f617581ca9b2f365c6de85171b2136e66dc85112bad580e3138608ac03113caffd3232bfb480c20655fba6124e32afcc2652bef07a40b953fb82e64fec0b755f58bae5212af9c2b323d957c6159821ea9ff097ca7f8170abdf0c440b955ed8ca21862af5c19102e12a2e2eb8a8aabd30a3c07c55e5863a05326d0c209013d142eaf28d49045a36821afc35f0aa6142a0e2c1c7038a0ccaaf3c6490b9d579611782331a751d863b08596abc712441599214abc312441cd55dfa44e0332adbc4652b6e5332aeec3eb2bb70eb425983a8abb312c425c83aaabab05f4aea55d78a3236526dccdb90a263642aeac25902d24aec9c655d3845e4c8aae8c7112422573e1ae937f87aa4dfc1d655cd87aa073aaccc36d2b31572eaa494e0ab93110ca045279a4f21032ae3c38306c9571695a80cca93f08bca4f55c388ca0d92ae0c4470735365e28a85191b2d559e2289566ab7f0904221926cab7b123c28a920eab77479469a55b98442182c12086490ba556de2ab85d2ab6b1144ad9c2b709264812ad8c22f2b5f0adc2499214ab5b007cac655ab87d6073aad4c121035a01a2ad3c01b1a7d528e28994a28f3b19643ce420382aa080a015c15500555696187826ea8931444a2453dd80824f72579c51915e5568e0219510a9b70b44a6d53118a224c423c6c2e10f191e260a98788ab0b148c95254d985be53623c1c65b0f0555862cf9584833f1484ab0419d833e0cc40ce553d8a4654f2a91c4812a45552e021954aa98b1474a6240d3851e034aa70c52729c153460dd94d0a993149ca64526d8afe49b2a72c57f29c90e6628c83988ef70cec3bd52df85364b7a06ec31901b956861908656ab3f0c840a6559d853a17d2acdc29d01f156662159597a34e56562279404ab27120c2218420ab23002c01c80a32b1f0a6407c558d803a34d2a36c33728d9562e2b98504ab1311641ad558784d205caac2c2970be9560e10281eeab030cc41978238aaff03cc21b875d0d15496e3db86308407080c202925aaafb1474993557b80860eaa33fc5d70cfd55e622794068c1b147c2b984e92aee18342a155778a3a15cc2ad55758b02117c210557387de5512ab8c53b09d155be290804307960eaaa4cd1b3293100ae142802aaadb179428155318bca1412a40c25328b54b0e24791ce8a73143c29c4b29889e520226bc4d72585080659485e2805700ac100953101e554461e29510aad7113c9e8534d89661c5a578caf1269955a60a9814f08a2032aab3c36d287d559600b801f077d037606e8148aac7083c050556187860eaaaafc2692a1155761758238aab704dc064555985e608140e455578afe147c3115555a71e124c95855538a3e15ec3198620aaa306ec1dc91d4aa9f0e041b2554d839a219aaa5c3c5074d55262c194c2aa8f10b420755458a4a0eb292bc515091e103c92b8608aa870dfc2835541a79a0d32a9fc501070d54f63288558aa77114c902553988a209449d4553788a20944902553586d205d428455338bca169229cc6270a71475639e851923a954c63469314aa5f1a74095552d89ae0c3409f552b85c218b2a94c293051605c20e7c38306c507360e6832f039d549e103820b0a09549619d833708cd548e14485e0aa43124c207551f808e0fb41d445cba5b615742af85230b95547629283ef0751098e1318172aa37114420655198642052aa8bc31b0cad54562ac85612a27082c2bb551186a212c41d5550f9d82028c7a54b21891e2c82a86c48f081d542e207878b8f16503234cc6990e4d54260f58172aa0f443c1b79100aa0b4bfc6745503805e03eaa80c5f50b9d53fe14c80de8ee7175c3b984f8a9fb123ca7a54fb889e4eda20ec41d29f312c421054f7832a05baa7ac39d24ee1042a79c31901ba0532a78c20d05ca0ccaa77c35f0b9953b6228922ca9d70db427b83590ee71c443b954e9819e0d743438712a9cf145ca3454e58ca21732a71c55b15c605baa70c4a70755537e2e28432a9bb0294231858108394a9e14d92a6a9b70bec13b86faa9b3016c29894d782524ca431740d381a603e2a6ac2830b161782a69c08d0116037418c80450291172e18d85cb0cad) (ReplayFast.packedGroup 6 0x8e293cc36708a649e236ac45304aa47c48f086830e76472408284108277114c8e4836704b24e3c2dc8139026e04ec0b4864d03ea1f0c36a81dc8d231a443e357df9e8a028c75d54ab95e252aaa60c4bd29815f762158ba8afb7149c1d657d98482579abebcb8101462e0aafec4532bfa4e42beac4072e5d5f4e00e8e18afa33f3c2bc8fccaf9f3ccc0518ea8af9b3af40518f46af9740641c18bd2af93149c952556d8bca169aa77c12f29814a8e0048007264e15342aa85792ada1794a77521ba4360e3c00e97b4a43700749518e03076a144490d848f1c1e002400395851c1a00846fd57c78bca1732be2c1db29395f0e0e78383032a05bc2a98506af835c6479e57bf892a0e6abdec44327715eee1e484a3074d105e20b84e8af730fc40e757b7856a3d62951d2a3003a5eccbba57b580025ebc7014cc580323312951d2a3003a3fb4b8f97191e7a5ed47e380e51fb55ed69b382b31fb54a8e00e971f254637e40538ddf1bfa03946fd52a3814e377c6fe92a326cd5ece00097ae8b970fc40f585cb2a115ec6b558220a6e316a42d182970be503963b6866726e102160729587010a511abd7c5252bb95eb615b91fcaf4f1894bd357ab84aa539abd4c2b3056e3f929cdc52727355e9e11185a8af4b006c79c57a384624042bd0c6d90eb65032042d4cd01ca0214ac3579f88ca4ee2bcec519056612449c5844325b60f5457994212485097e12f95eaaf37007cb8f40e584d21194ae18171288a0392bccc01d1bf55e5e00c8c68af2b08c4a2d5793836e069abc8c45f27715e3e2188e2eaed7144cbb5578d895a55babc5c5191bf51a6639e869902155e26b588220ab23564401d578783b651f2bc2d20716d95e0e9948750af0312b41d557758a225dd2bbfc09900c90d7e1af95c6ace71b5435054d3a7720fc40f5950927ae5df4b3994d2aefb4ee41f881eb2a124f5ca69803306c55dee24893a4aef3007c700577787e24712bbac5131c592ea6229825517524e323c9d2110f255d9e09b92b0a90b175c2299484a5634ac4207551faa3e0fb4bb35773895e408411f8493139d5dc615996a2aedf076c3305371856659849b881aaaedb0adc869576b836e5982bb4c01f1c055d9e25983aca05b144481657658a225022bb1c01b2e995d8677480a521fd5d7e00f8dccaebb007c87e575b803a5baa816c3b520593bce77980a5224d5d6600d8dc2aeaf03f4b335755852217d2ba9c31302915d461ea961f1ac55d3e00d8dccadfb5bf405380a51d2d5d3672080a51b95471e1ef91c70d895d2e00d8e4eae935d2405380a51d215d2679e80a31d655d1e7fe80a51d595d161d793b4ae8710bc72757419d5a028c79b573f9d62028c79d573d9b920294717573b9b9a029472857399b8e029470d41b9837239dab9bd6711c595cd66e480a31bc55b06b608dc6ae673b8c05290e2abe71464af957318cbe197427a572f81fa02a2abfc3930821089623d82252afd1b960e886e483130624110572d88a213bab95c2b32cc25ca694691e8ae4f033c0828220ae4b405c0538f3aae4737bc0538e76ae4339ac0538deaae3f37140528e04ae3b09446fc571b86da5832b8cc0a71c095c5e73c80a71be15bee81280a51d6d1d163a296fb014a370a3a2c0fd014e5bea21ac74508695c566f580a31ba15c4e00f8dfaa05b1244816971188565252a5ad4b523895c3e00e801918c55c3600e801918e15c2e00f96c4ae1300747015707837606a2b80c0192e015c160dd927ead3b04dcb4e5703802a3812b80c01d18e54e169c29588adff006c63956fd9dde028c7ba56fb9ba6028c6f656f998e60294630535d87aa4d72b7bcc8f014e33aab7ac01b18c15bce00a8dc4ade3194431156ef802a37f2b76c017003631aab71c0172dc55baeb6b8ca8add3006c63456e7803631d2b72c01719c95b5e00b96d6adc7006c6365611803e5842b70c233225d5b7e215951aadbb007400f8c648e971d2c3175229ac1a48a4a8d56db8a264eeab6ccca500323f52b6bc0151bfd5016228842b280a5832b6ac0151c51320e6418019002a3732641cc83003a3182b69d6d10032005472a56d199fe007463b56cdad9a0064b67c0151cb55b36682801d18f95b2e65280151bf55b26115932aad8f124c15b87a58a1e1e92b62c019003a3192b5bc42d2d6d5b0e216842b1d0d5b060518de0ad7f31840518c62ad7b08b463c56bb845e08b471a56b9a09a070465d474b8f5a1d2c24c56b7885638d2b5ac2b523c947dea4f91f72cb15ace79b801b1bcd5ac608586970dc15abe2eb845904aa4e1aaf8c2312be15ab600f8fecad570904a8456a988b20954a7456a7803a38d2b52c25116d95a8e0ed92e4ad435a247f3569f9cae006c80153eb803e4faab4ec459019d19a600f8668ad37007c00e8e0a889311247fe5699803e1152b4bc4ad07595a5600d8e54ad270a2c11c56918a26145c81c568f803e5a22b46c01f21fd5a2e1168e32ad13006c71d56879c523954b3f8de6ad0b143c9815683803e3aca938d61d026e49c2b40c5d509f1574622782532ba205a2b3fc513036e0acc8ee567da18a3e2c1599108acf7143c26e567980363f52b3bc1d106cd4f36925920f2372108c9e655d1aba21adab2cc17d2cb159d60b9828d02dd59ce109964aace3144caf9418983121b6ab37d247239159b615b9554acd7))) (q (ReplayFast.packedGroup 6 0x88437086970026042c09b8b7c9b170adca9095af2ece1cfc371822104a2362c1188d368273586c0b182b72ff210b42158139219d5fe615b95212ece1cfc3718221048254246ba97f91b69586e15b988504a2088437092112c365482c45c01f20216226216842b1ce1621e023951eb10b3f0cbfc907e8273145c09c84dcb107145c0d55767856e124cbb358818af255b4c2a82230c4a61fe10f87ab8f561822c3ec157261f0ce4987585182ae002ac23c01317dd60d624982b72a421cfc3718221018e4ac2c0bc013180d5de600c8cb8aed3006462555338af254ca954c63325512db61298b6cac8f3c440518f968c2b007430a45038ae6140a30ac6152c8e605a30ac01d306a007430a57138c661512b53c44f1fc51856b5386150a4e147cb89850d30815c4e7168e032cfe39ba30ac61530821464b8946158c2a5da2b32c36d2b2d51be1ea94748c2b5de4b32801f2d4e00240038dfb0c2a4b3c7054615889e5a9c0048007000210aca37840d0a261cdc70491b909d251d41ad83d506da18542b98e06a86746e48d183592866059a30ac3ad0c2a1562b32c01f2d4e002400395851c19591e00e801f2c8e6144c238dfb0a32380ab23c01f30a20074c238dfb0a265a9c29380190012001c9678e0918ca591cb329454ab8b03ccae257818a4e5e02b4bc5272d2d61ee228825506866184915960d0dc21c3c9c88683020a033ac3cc5a90b46088c2ea821d30ef4c242db56a7803a5a9c00f8e0ea5f74bec079587586d260de2ea8508ad4f5a9c00f801d2cba007400f983730ae145cc238e00b0e73ce40518eaeb0e33d7c0518ed8b0df09940f381728193053c0a980c8b0db0da4b06586b9bd2028c6e75869889e1032c33c01d1cd15a9eb539865803e618e00e8e0eb0c31c44908960d0686546ac2fc525264d5a9e9f596a730bb615cc2dc51701c9615e00e9712ad4f5a9c33457f38f5e18c2b53d6a70a2e5fcab53d85109260adc90c96a72fe6143c00e8009000e38dcabe8e32ad4f124cb53851724465a6ab53d8572d4e10acad79859846237eac2bd7f72ff238d209cc49324224e3c34b810b0212145c09b8139018e00649e186f903e60b74b39c1df2ce604aac2ac5790bca168ab01c50f2c055e9e8ef87a72f4e087ac29c0c7271d5e9ebd38608b0a30074bbcd8372ef154ee12a953ab09f47c4c26c5170a1e4332c25c5193081612628a9840b08f1144a04924b23720d0cb0658458922437ac21d84322ea146486958438a2e14548635841892260f6c1e920eb07f124c8ba520d889e4e3c28a920cb06f101cc1b583d868a473ac1dc01d1c5960e6109809eb06f02149f553e589221cfc39393e4b06b007c6fe58338a32145477345078ae6141ac18c7ab0c15021600e8084a86705d4a1957c187961522042d831017e5cbc04297c0b0635e6c042c01d01093e7678d80a31f39021600f8084b05f08e414b85a2b047145469357b58a2a38e2a55c01317b90216a5580851c1a60bc22982511bf6486c70494e71c1e608cb2394090a325ed2c17cdfb2cba3834129980b2f6960b6aec85a8b057084c0cd58298e6e1032a55c01d2955609e12a845326016066004800727f152aec0c8085003e52aac12d4d30ae6172aa55ce0d295637eac11c009000e6072a55c45304aa486c7048009000e147427497b50a325194707857b067a52aac0cc01d3031608675380a31e61607e75b80a31e816066bd99818b03b147c9675819b0323864b608e11303714646935819b02e5da4bce9712b02f007cb2e58158c32188418a82c2b0230accc0858138c6616a2c08c2532edd19d609b8674b01f03ac066580d9eae028c768580b89220acc57993e32409021600e8084afd715e4bf55809a02e1454815580784ba435428a90e684bb145c28c9190810b021405f972f04b9601609b810a84bb0974be0c01f2f81600ec0093a721e5600628b851923295ffe24884472bc1594e9ef979d07063f22ae4c2b721e51bb6600979d17d90976376825d000e0024274857f010a02fc05495c92ca6007c70785151c05572690d80011d161454bd7976884bb021405f80a9003e097437696530dda5ffc003800909d2007c2bf95c907aa383c5909768ab93572496d57ff803e001c00486ed09d215e4b23565380020f1c25183aa8ddb007c28e825da4363822042c01f003a5c7c12e94cd010a001c00484e90af2007c00e830507aa1bb41f5801d003e380c705971124ee4dea12ec3050032007c00e800700120214274857f0af2097437680012f5e007cbf985151d611bb6003800909d215fc7074305803e0074b2e425d8b565974705842b1c1e0adc24995af2a424ac411582270e721cfc34986e302120884182825d0dda1a8c0954085803a594cbfe80850a1a007400f8e0f2fe70adc249801d003e00648d791f123c2488c34991df04860424374821e810b5ff400e96532ffe533404283d507d65fcabffc01d2e5e594abfec009000e5612b29d21b0a3a594abfdc48f056a490a22ec74708b95fe621595b0afef08b421695ae810b028c04257f58922423abf9c01d0a1a389470c849323b136f61078dbca437007c90d57f185724912bf7c26901515fb61288255212d5fae2f2956d09761692bf4c22f28b55f9e73f80a71bed5f9673e80a71be95f8e73e80a51bb54d2e28981b726955f862d385a305de) (q (ReplayFast.packedGroup 6 0x2f4c2d38bca873f0dac1afc01f00320a8c0648451032a04ec120839f2e5a3f64159835f04410e7e39b873f256a1b8c06780cd044203a41598037194a026409b8d6e86d7185406484510546006400f818930fa0ce40ab97c90026007c064845106d604dcb368bde86d7004c00f8b74831361f419c81570276002c1208043194a312c159813703110d0ec3d834286bf618437042a389d6032409cc6690026007400f845104a2618435b86e102d605a4110821d03ea0a8c13f818b0d7e1aec34786e7046e5b7ca02873706d65712064c0bf0c2a101c09c80c902ae006400f801306be0cdc00593c117ba2d6c02185c90b8d0d7e009801d003e032409c901308a60954ad9901506be15ec1cf8b8e86bf40441af8fd68b93114c12a95b3066e055c2e4979d27f230e22e4c45304aa56cc9fc8c068b8f095422985c708564ea4afe82b31711171e601979d1869169e28c938a873f02fc0ca816f02760c5c13795290bd6169c21195fd003e181a143c33902ae0a1a1afc42b06870accafe42ab83a209049f942878a4e4b3a09dc19502e1032609c80bf046a032400f801d05560d7c22982552b6604ec1438fc530163ef2143c33701fa02fc712857b0a4e13a46c58147050e35b209dc25508a656cc19b8013003e006427586d50a1a04ec1cf92cf0b8e0acc28c95fd2f960d0c45845c79fb213bc39b92b52bcd0e7e00f85c7166e13ba09dc50d066e04ec92892ce8277095422995b3003a03f411f813b056638e209dc50d310e095422995b300261854afe813b0cc222bc1a2834303b60e7c5bf435f803a388c00f82512396007c00c902c855702fc11a840708de404c2298255117622e4ad993f91cd104ee9c886db0dc24ad48d19307242204ea143c1371059032609c84eb0b9210ac376801f003a004c1af845304aa57f420682ab05460acc39b873f256a468c98386e3019a032410e8281050e38421afc42b16fa484c39f86e306be08841598e36a42710acb88840d2bae30da8e5d01f30163f8a5bece2304a238dc15982210dc248445be502d996e1bf602197ae850f16e42db836702d219640fa86fd050d1bb62e4842b0272007c80986072bf9172609c988b003e004c2e486ed205a586c845502d8daa2ab680e85191fc11bb6850919721ea0944c0545c9802617221cfc337039e0e0c1cf8aac8b9356ac5ed435f84a23f3a09cc1390b92472c0ab835f00261bb419b93f88ddb124419e963f032a05bc0b8953129760904132820b27ea484a1afd1cb02ae058c2e4857f0272007c009947b066e4a841af8bdb205a1bb2a3dcbd1032a05bc0b881d104823f5c9f9c2b328f5472e2e48139003e0074009951f27e6472c7de851909d6594c5e451cb8afe09448e5849104a2484c319980b1fbd4fce9f982511c2d4fce2bf8491242618cc73191cb876a14448e597ff0e46108c8ef93f32ad9484ec2a95330846088c909551f8026007c09c951f2b5e1244b0d97110e721c847de8519073a57345e4561b97de413c1c1851927bd56be1288013003e0064ad797110e6e1cfc95a86e304420accaf3cca51796571c1c18443019e033409b80e9295a35baad7c251003e602c7f0551f803e3f0c128801f02724044b88873f0dc60884303c2b31fad172630385c90272007cbce8fe5309204e22e4c6070272007c00e80132b5e547c2e495e7166e3892af3c5c909de110cae38b9c966f094439b873f256a468c37180c90442087415582a302d209fc59b45c989221722ad7c139003e5c4439b873f256a468c37198491fa209440648221043a0aac1518227166f004c275816902d607d40c58b370df9547e00e8e8d09220adc28a951f068a5784391869523be1cec08598530441547ec1a95b304a23f32303c139003e612480a45c98a2a181c21182b7310104e609c85c92b5e547aaeec01317a556be19b95af02ae5612ad7c01f00263f647e295af084610ac80e863530a956be159825104421b84908840d0886571c5e9551f8272172400f90088b9317242938339254a494600197ae9b17000ca8f45c9817e101c2e485e508d253922e4c6510a4e0ce42bf92a50006055cc45842b0a4e007c7e18fd704a20acc11086e12422103c24183ab097e18622acd48d195504e609c85590b8f007473a4559867214942ac932700065774c3345598a4a619c1f581cf0ab2172421585c68b932df439f85c90566605a5bec3eb081e1034241844324a255122e4c6e3044209440098bf28b8f004c6214139856e124c07e8407027212bc2e385790b920cdc303842331021434274823f1199181e2f28579056e124ca9095af0e721cfc11192550dc654cc11086250482579c30345c9856e124c2e48b7d0846610cc404b7d856e5484bb3873f1b621b8cbd845c98bca15e415b80bf20ee0944ad9822108861b842e885cd24221954a90826b08460a2cab645c78b8e1724c4482b72a425d9c39c873f23661b8c11082412a1205cc6c881d1310517262e4842b21160944ad984432b8e004c61a45c9856e5484bb3873f0dc608841288d8707e2073c0098be88b8f45c421595af0462397209cc2b7092603f419c852502724c9c00195dd06721494993823f119a12c4c4098550c7e613209cc52502720fac5be8559a8da0d8c96d85c90b8e05c427f855896fb0fac0e78525310e362c2158b7d04a2611a5bec2b70926) (ReplayFast.packedGroup 6 0xc934580b808e010c62d580382860382c00c11705ce0b129f8c6db0e6e4fc2a11c44f0db61b848dc9211284551be910948b084651babfcc18d03220ccabfacc13179a2f6c1188b84977b2ef46198bfb17a630d4b388c0c98275fd4609823317155fd6117822d173130fe61f8bd7045e3042b78c57f0a465bc2beec63f0b515f2e2be97c9887a0922bddc33b0b064a829d3c48f23b115662ac93a73006144486f57b1a8924092bcbcfa9056a3dd2bc7c1db14255e2e1ef9474abd30f7ca7e55c188565702a48c013179547261e183508e874724a48836681a304ec3a180d12bd155ce0239572a62b19641839314aac70184ab15605870258123acc3350eb15e0628f8788aeef14641ce5773878614842a15771891e0e6abb3c42324515c9e19a9584a4831464920551d808e5472a7ec51529f95c760da972aae37145c26e56df8a421522b6bc6972439508ea1191a6ad3f108ca3a569b8a225ffab4bc3d50ef559b60be81608d731ae40b55655a34a06aab29c985128e02d44c5563f836a4772b0fc3c30699586e1bf834eac2b0ee40dd8538abfb076c92655ed890653d2af3c5d70ee9575e1d791d4a3af475c0d352718afe49c2a53d21123a6529aae6c047011d57160c681e102dd56be32384b52aad56ae1a88386ab13084c050556daafa15daab4c2b9273f0ad479a52f58632038c0a352f18ba2195a969c4cf0bf6192c969862c96ab2d547c6983f22d52d565aa917d092a3e3a5aac491091e3e62596c33925e91d561c887550e9a1262577c4e109821522573cae7165a06d457747eb8fd61fb4005410f85e20722086c10f021a002a573c1b703762b9a418c82f1062002a5a8c41b083216049cf4b4f8412157a57cd2f10bc52bde57b8b4f15f210c45aa4af7aad22bdc2178b50aad310ac2168afc95eb2bd400d8b12aaaf10ec99055338f021d7a09fc309027d09ce15982732cc154c62589552a84f4c1c8d191b9089e094ca1391a684c707a4131552984d205c27c1cf831f173e2c248849322a13e2e8ac8495228d3e0e7c58f85091e3e0aa8fd2b31e8e3cf42478f3aa5674acc24a8493202d0dde1bb845120253d467a890991ea612548424f51aa3e124c2478f50aa3f5fd47ac54a188a64a4694880cea8f73d043138f42a80b4bdc8359071085e385297bd40525ee386aa02c431085a42529fac149010d4e6e168827f27951b5e36b87c6a717085c04e53218afa107a972c21d0db646e4ac452b18ae612ec2a152718a4657b2928c42d10d948ae11f82c50626045a909c2e30471472e0ab902d9f7a362e00d8e1096ff007c8214b7d878a0d3259bc42b2f1d22e600e97969163144cbc2482d80825eea3cec4cf0f39080e32f82028f1b145ca29478982ae4a923acc157264d1c2619c939a8ddb5a6cb4f46bb8cb61e3233ec51726411566289980089e70064b6b442582ae4cca1edc51729410e7e024978083ef0124b4b4139813200ea064c3db073e1144064836d2e360074914940524561c24386870f084a61ec24484910eb219dc34191df00325c9c12082450ab2007c00981f72a1235da064c3db073e11440648139003e40642d38fdc87b70e7c2288615067215640ab867d06da5c6c00e9229280a48ac384870d0e1e1094c3d84890eb219dc34191df00325c9c009824530fa07dca468c4683ef55a4228813703ee032cb2a83db0f121a34279865f0ead19f62ac81570672032430a8019003a002c0218c7483ef114409b927100f6032c0fb87890cfa10142794559873e114409c836d2e360074915870f0d06477c00f971d2e4d04e609c839f8dda156435d839f2f3a0acc0ab8337003e032407e80bf0c2a5c348df8d77026e20b480d85130da6407c0a388b10a461944a7181d103c6284c2bb83d52a7922c607e84072ee520b600f86ed0ab21aec1cf979d2e1a0cdc0ab8615237e35dc09b851d116220b480e48b182ae0cdc1b5957d2042407c229966c905b1bb400f85590d760e7cbce970d066e055c30a91bf1aee032480c842b2fba5d9c80f92a520411bb62ac83370c2a1aec0ab800b008661f41cf82b3003e0064625813703121494221966d19721bb46598513254a1b4c65b46ed8032007c35d8559019232c40ab833706d632d4bee92a5196d0e7e37685590d76055c00f8019019218547ec8fdd194a124436a8d6f026e5decc118fdf1fca0dac7f0842b2fba4ac47f1829f073d1bb62ac83370c2a1aec0ab800b003e00640218ca48dab0cdc8df46bf803a384235dc5590026007c35d8bcb17920accbb8936716ea143428c988717a51aee00f855900321aec30a86bf0daa124400e978b30791b9e04c803f07e2585236acfc51fb20944bb882b30cc235dc0e897768d7f0cdc021925100151aee6528ca305665dc49b38c4b0a1a1464c438cac8d1f007463345598ab2007c804984b1fad171e15b851523c1156600f80190c2a15642e346078a4e055c19c92a48ab3055c19c85588b8f007c2e38fc28b930ce4be445c78032007c00985c71aea5dc47eb45c79fae32ac5e882b307de587c972439f8afe147c3289557096a186a1b5c57b0a3e51b21afc2e505850d0e3198618854708b4733418987d64b6a064c0c908a20a8c00f80130312171c1af818986d6004c00f801905460324228861503122f741a18bca86d7004c00f82a3019211441b5839f0b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x48aa0dfc8731006001c001829f020617fc08e80171e8d015e17682eb037e200c02b85a08ea7440c1db911c8b430bac2d781bf10f60bb440182e1305e2184055886d10ce138c2a4800300d213141a884e7047a168c14b85870b4217dc30d952b0f661edc38c86a3025204ac07f90d9015e209c29595810fc621dc2bb959b01f6035427d854f004621c4431886b06aa1d4a2d0c2e1306a168442580fd094604a435187b70c5a0ad4a82484b906633d41598ca090670ae415a8c8e8b43614c67141bfb05e138c17585af0a92000c1768069015613141a881bf104623cc46a805b0b421ff425184a10faa60f415c98528ffb1ff40db8cd3076a335a3fecca9076a32b23eac7f319111686c1a90d9094a5e0a0dfd82f09c60bac2d7854900060bb403488f5102623142d081bf00aa60d20dfc5a1305e23d446282ed1026088c05585af047a161c00182eb00d2138c2a484c509061ff416f865b09ce168c003852d11de06fc27881c103761f547e98fe5042e4e2c15b85771e66179408a81450cad06fe462983d30c22314c1e983f1026054400380032396329466881bf056e1fcc09481150d46568419285c3048622d22d0d82f11ea23141768813044602ac2d7823d0b0e000c175806909c6152426284830ffa0b7c1a884e70b4617dc24e84a1094a54ac3d687b727461a8cb58852d11de5b44094812b01fe1684419958101a654642bb88b500da13f42a882fb109622140fd81a303b95b460e081bb1fb63f54799977b1fb15ac6bc180ff1066546403690d909e21f5403f8885034607cc17e81dca1b333bc1598cdc91eb138c17585af0a92000c1768069015613141a8853111ea128486c96d091eb08f42c38531044602ac2d782ed00060bac03484e30a921314241982f0ffa19241a8987b11ea203c02d8cef19ba087c28b983091eb60d486c84a32f060adc15c90ae8ffb0b7c27384e30c361ff409a88f50a6218c43db86a330f65ac441288d700b660d2b58c53105be17ec407805b025233bcb58821eb0f73254696805b101d23d646288f50bf63254c1e81c103763f9264ad835192a40e215ec129057a06ec0da90388ffb001c00181150ffa204c46288f5106617ec07f8dbc8ffb0b7c29886310f5a1edc95b86a330f620943fe880f0bf6135ac3dc05b306a04ac05c88c8b05f0b8c2d780ab09ce60bc11e42ed89ce16bc055823d0b460a5c1765867864a1a8c0935861836e0ad4653585399a633441da82b719ae128c646583f85620ab4668583d997206dc671405780ae219ac1acd2d19de0ad466e57838fe63d02a91c103139210ac7cd5313920623249a085ff2f053e6ebcb8f629b7b3ed47a381b71ed9101600184e309060eb41f7854f013a052c46887cf105e101402793129393040c7dc8f69056a3dea40ccf9b1f4a123c7dc45af847a12d425f80ab09860bbc175863f0c6a16bc11c47f38fe607040da8f668fe7326c0db8c8c8eaf00d496445af800601a427183ab06a2139c003841f06520a54162811d0b5e21cc3fb88fb11d6206c057805b18e231dc3aac3b518d916be1a885af1f0518ae436805b11d116be00f951e8b4323a405787f289e3013c028886685d708f417584bf098618fc6de42eb85d602ac273982e886b138c27881cc8403131c2048471086a1d5a055c4e3097212ec055804d0402073417584f18a8608440e440ab939212c4c1e9835097a12ec25c84e300065764c1f823d0a92150c2c385a12aba0bac194827505260a5414580ab1036208c3ef87ff10422034c2384810c561ecc335868d2a46178c2d585af09d613c440c881108d60e3405f802301e102ae2c3984d30a6245c0558754b0a7161c05586bab09b001c00187f70ff60b8431887b70d4604a407e810305861faa4e4c4bd097214a44e48dbd9b7a0732c25c90b122e1c1435187b70ea217dc2ff82c511a51d560a884e709c61974240984b11e6243442c984d0bee186431082c301fa1d542a788f8b09b2434003815700060b1408e88d52a3e3d4416a817b2619612e003800305c21c14986869f0d461a343db80ef0ea202fc2fb82c5023a0524c2488bd018220d2c24c5f702ae17fca8f8f5102f621123aac4c907ea1d52c23c5f70bfe0b14407583f897a12e4c1f8dbd800601946de8068b07f60d4b68583d800e555c11e5835887e08f2100c4b90402219c25e80571005272625e8201097612e443384e3000601a425895d9047a16844e4843b09e660d443d852b10ee21cc27384e3076a0e4467d886b091e153c30c8d04b06b5c3467c4201840208f286cd2ed036a43641db90bea5db40041db901aa1e717dc1624c95836a43ca100c2010b42272427184bb0972152400184bd122b01a4b694201ab0216844e4858709c612ec25c8549000612f4034981705ba0804479891700b614bc48a857709d632541718239065209d414a82c30ff603f4240812925da178a64ac4b10976243425c88f3087612f427180032bb2001c38b811d11aa3e0c08183b51929080625c84bb097a605c16e9581087616842c384e30a92000c03484b12bb2001c298852d11d623c4477857709d608041718717023a2314a8f85ff02060704650420184720ca413a82950fe6120410085f70bfe0b144625817904614c440949c989ce10fc1a884bf0b45271e04f89c90102020c4e349c9939201fc5125269800a) (q (ReplayFast.packedGroup 6 0x101602b84e70b5203b40ab800315fa3a1c7238aff075a05dc0bc817b173210144048823102e0564114876510061ee49e382f903b20aa4403880f2b06081417281c907a65dfa202c05709ce16a40bd8b9902fa3a045958e5702f205dc57f8e471d0e2bf420288ab12060564114887b090e049c34f86a30d1a0c943bb82f90496076415487fb1182222446a828f040a0b940e281c8890f03f415988d505ca0b0c949831111820594444440580321aea1d6c8590ffe06f435d80fd056601340da884510760bb617282c306560722175c2e502390b7e0da8cc88473015c44a88ab05c217dc15f94d90ea221743db84350d46013409440ed803603b20dfc05709ce16a40ab8351098a127ca0240ed80ae055c076823905be06fc70942df89ce055c2d48e20837f08e40df81570006138c21195d9097215240d68e211c3210ec28c8e1b2cc2124490f423982ae387c0ab84e305da152470981ad00ae0acc1178239111e013405540ed80ae139c00381570006138c07682df05d60734176843505ca0eb42588621023a3d647a582b5045e223a1d6c58700ae055c1a884c51bc2384c70a849f045e4bdc44d42ed8b0e015c273800702ae12e4a6183cd280a384c117889a85d7015c0ab84e305d606d442e887b045e163c82f886d09721522175c15718cd0b7e0ab8e1f009a055c00183d300d206b4709823980ae08bc455880905c204ac35187b70ea20ad428b9729035103b600181bf01da0f4c03481ad00ae139c00381570006138c7108de10b5257642588e19023a146433141bf82ae387a076c05709ce001c0ab800309c638846f085a9097212c42a4811d01570b9421a405789ce138c05585af047a168c14b80570fc603b20dec8590f061ffa08dc51923d503b602b84b305da03b408d8239037a17fc40d81bf056e0ae40918e26837f015c25980ab023608e40de85ff11f60bb440d80ed0006001c2d0811d037e139ca61823d0b0e3e6c1428529079a1e0c2168f5d036a3cda142c04d075906f611c82ed00ae12cc0df85a101da046c0de82df009a000c003811d09ce530c466880f009e1f3c1758285078e0eb6bc187f303763cca142d51f036a0a12175c8cd000e000c27184950926048c08088312a3202041d68e6a84730bb402b84b3037e1684076811b037a0b7c0018007023a139ca6184e304720bac466880f009e048c08087cf1062546471c8081036a0eb4a8f42eb837e000c00382ed00ae12cc2d0811d01da08e420280171fc90b7e0018007023a209448888d7020617fc11c41bd82360bb402b84b30b4206f42fd85f9119906f60df811b05be196c0768003000e0bb402b84b30b42047427394c30b5e02ac11e85a3052e161c175862d0f5a1ee495b8239037a233440781231c7206ec0da951f078e40e20dec04d09ce168c0ab84e3060210148e58b43216a3f9487381bd0382121c9e38c95103605e42a2804f10aa1f6427e982a890f0c0427384cb0206192c40b8253081261e2202c1b505663fda08dc0ed0006001c17680570966168408e81bf0b5e208c46a890d0206046c48c860104733db40da8f46823716bc055890300ae12cc4868003000e0bb42d0811d09ce530c46a882302063e6c2048909047a168c14b85c10236195a076c003000e0bb402b84b30b4204740df84e7298616bc055823d0b4603b4411890311aa243416e810302523e6c11c869b090e102430086a5121224642e0846b0cae568405f82f9027a20e2076c2ed00ae12cc2d080ab080a03b446488fb020617fc11c44058006001c17680570966168408e81bf09ce530c407881b0bfe08e443183d30792547c202984521cd101615981b7226508e6001800705da015c25985a1023a06fc6de83d3194103b60df82df00ae12cc27385af015608f42d1829710e203b411c8327080a17fc2fd883512220bfc07f8657025217042e1869b120a22f435284d1018e04f2202c4e70b5e02ac11e85a3052e21c40768239064e06fc16f82ed00ae12cc2d088cd105e17e4266810111ae04a432b869b0b5617042e18747119622bc20480c708e2116a142cf61091e3d8a076c871037e0b7c001800705da015c25985a1023a139ca6185af015608f42d182970b0e0bac0ab958104720c9c0a58149017e101407683c9104e0664142868b24be04a409587eb11690a163ea85ff0fee0a1442a47eb82060adc15c87f7015e389a3eac007000623343f5884530921dda076c2df000e055c00188ef0d3e1a8c076868d0f6e008c31881990a521f5444287eb108a0a16057847b050a03ba477c007000604a40958885116b02bc3f540ed85be001c001869f0d461a343db86310a521f5444287eb015e11ec07644058006001c17680570966168408e84e70b5e02ac11e85a3052e08e41938149029606fc16f858705d603ec06a8827080a04a43ea86a30a52496a202c4e70b5e02ac11e85a3052e08e4193958110e206fc16f865b0006001c17680570966168408e94c3110a233446585f9092a124c23888d7080a3452442c833255921c60df82df047a161ca9587b70d4602e409548639096338a413c0032cd106fe02b84b305da08f42c385af05d621ec401887305c2209c0df85a110c2040c2ff8129265254aa2d0c00700061682413c5af00ae139c055823d0b460a5c27187e3a4264d320dfc007000606fc43085a185c6) (ReplayFast.packedGroup 6 0x18b408e80ed803e3e0a049c05709ce001c0ab800309c6024c25a84bb097e107c1d583510156202440b87ff1026206c325815904fe200c179862d023a203c7a882d102ee05f407683ad103e197c10181250f921e0410786ff039618fc57b43ad85e614fc157c211039504961fe857081db0aa415740ab897612fc1a88057000e139c25a841f00060eb444d88a301560cac1978331024a18d431c80ed0586184408b88ad0d1602bc3f280f901a60354445889f0ba616c420491a08d173954b618e7881db12d402b88a30976226c25f8351000e000c08e888f020603b2092c4b500ae228c25d889b097e0d4400384e300060eac273841f0c5a04744478f83020604921d6c4b50c960eb4174862c875b001c32584b5000604741d6464b8c6a18e42d7c5af045a5b822d7ce45045e3a1a1d6c4bb097e0d442718003096a0eac2738007083e0eb431f83e70ad60b2c2ab88c9119a20646f3842b1bd915ae725822f1d19155e16588cd092a124c73543e7845a08cc05d911f226a3dec24a88fa875b05e411680bb22663de4186c2b9119105e66f88e6f1d16125416588cc815712ec25f835100ae001c2718003096a0eac273841f1136228c055811d111e040c0768f83024b5e5ca91842d0c7e37c2076c6350c723ec47c384311be102ae02b84bb1136001c27384b5083e12fc00182e90c5a18d431c81cb00d221740da8c771a5210bc690409380ae001c00184e301da0c34aec84b90962049414f80ab1156202441f889511460b840a8817702f205ec0be83ad047e18b407e811705ca04d42a4806910ba15640da8d1902520e44350978f113219b40498c5b01021f321d6c0571156196c27384e30bee186431787b50f721e049e381d910fe15442b588a684730b0c07e82388157049418684b10972138c00195d901da02ac0bb817902fa05641d6854910f6200c433887302a20f9c439887b09ce138c43e86190bf208fc89980fd045a08bc3c143e785b6196c2ab88770aa2153c42d886b03b6076426483f507224f1c39983e68aaf0b6c1fe856b24ba1dfc0ec87af10b618c42ab822f10d60e4488e43ad89ce000c27182e5086a18b402680650bee1864107831503960b0c2a180fd075a08b411782290c9604a435d869b11e6243492785510a9e22242d788f88c97138c2a188231026206c31787ad249e15442a78807102a16be0ed85ae875b138c2a183ad1026206c2b9911b0a9e0e4440a43ad89c6150c16c81290d461edc3a888f3121a15cc2a7911b072223e2055c4e709c621643ff82db075a02ac2e082e50c5a17dc30c862f062a1edc16186a301fa04a2316c007000648aa2e0c00309c615240348cee815701340da80ab1075049618684b101da015c27380070006138c310811d024a20fc42c87ff108a215408185ff1efe0eb6116822f0759049600180070962047427184e70c4212e402b817702f204942a480690b82056443d880310c221cc32581030bfe08b47bf45c1911e21740da9834824b05e40bb84b100ae04940ae88ab1012223c170862d05521702325c003000e12c408e84e309ce188416885c105660ad46fb45c18006001c08e84e309ce188415785c10cb618b440d85ff0c5e2d2c9f3462d8cb6054437d87af24be1d4415c81268b83208c486815102064d04583929a824b12e4258817702f204940018007023a138c27386212bb2015c2e088ab10462354486822d0466040c7b98f7f1392123c21d8f748b8305e40bb8003000e12c408e84b900ae196c202815105c2170444788a3020617fc3a88f7f0f720aa49e345c18cb605f40bc817702ae08b411986310f5a1ed43dc924f0f024f1c0ec82af119a2314440958300da15ac4688553118e16be26483f507220f9a157c2af05623dfa202c003000e12c408e84e32bb2015c404880f103608b411985ff22463dfc89a8491087644aa092c4e309ce188402b82f9064e10d40268125080a196c2d78809101e206c16d822d046617fc5a593e70c6116be32d805702a20b8437d87af24be18c43a8812904660ae444744058006001c08e80571156208c46a890d05b208b40a88103160e4a6c09441258006001c08e84e309ce188402b84051156208c46a890d05b2040c0928b0d056a2c1a202c003000e047402b865b0efa2024407881b05b617fc31787b9278e2d2c1598b0a861b03b402b84e3080a006c1868903102e213c44d817702f205f40ac822f1c8621b472285af262623ec25984868b5f0544170865b05ca168407e81270d461edc192875105f243ca2d0d293058622dc1888165110d0c3600d840500ae001c273830d1c8a134471d842b1c82107c24f849d047e392c16588d50b1e223a268c3cd06a10c3600d840500ae139c2d480ed0006138c11788ab101220fc32d82e10b1205dc0bc817b1152134444594df0866170c44f88ad08e20c3407e82b3111e4a4c11f861909664b34172854912290c360a88057024e4c7c35187e5064a034c186882889a305e40bb824b002e1df2202c0ed00ae1014268883f0ffe02ec42744d180ae05dc0bc817d09a2168445580bb120516860a880570cb60b8431887b50f721e049e381d90b4208b412582a923f1168627385a9225e44b42b9856b114e02ec47f44d182fa05ec02b800709ce16a42718809102e08b4609912f225a2cac882842d224e530c243c5730a85))) (q (ReplayFast.packedGroup 6 0x1cac1de83bf0a3210b47238df32cc20acc078c6c90d2e0422055c09309ce12f402b84c30b5216bc04984c1096e139c25e8007083e0d4402b84c30b52226c055868b2d8658aa055d15322be10bc72a409380ae000c04980f1015603cc140829911360eb410681cd0396176c19682e525920a0c259889500ca101401987e5112202bc19f8e54875b015c07982991136001c27380f1015616a414088ab012621740da83ad29860ec48cf8d291d0e10b42ed915e8763226c2c488a9254e0d3c3458431085e454a1d6c00306a201a467f8d29086231da14cc28101e202ac02b80f311560b8400184e32bb212e4258889511460a0c11c885d00d206d40d78d190722226414c86a10d461e043db8751091e17e469088ad087233fc2a783b10ada229a14cc01b02550a0e45188ab09ce001c00184e3111e188408e81030bfe3ed2140c0f301e202ac049805709ce055c2718281097212c42a18549042a08e414185a5053613f40cd423989ce138c172862d0c320c5411c428380ae03cc07880ab09c60a0425c80930a9206b425888a300065764455817509ce001c4478621023a040c2ff89c91f3e3dfc28c92eb27250a0607880ab00ae03cc04984e702ae138c2d484d111360a0c106829903920a04196819b090e015c2738007298612cc1e381788533015c44d84e70b5222ac271804d07a6150c20292df05310a0e02b80f31136139c07880ab0b5222ac04984e30a8a217414192df036a0a663f288a9015e162435d4281841a0a02141c05701e6024ca228891053203ec01787cd0806008c44d84e701e202ac2d488ab05c2138c2a2885d25be06d40d788a9012e1624bf9867a85030b940e441799146139c003800309c6223c310811d2a463e0a079c0f10156024c02b84e7000e000c27180f302f2150c2a284b909660f4c1e3820d039216a417282830c4204741f34179800e015c07880ab0126000c27183ad0b5e576425c84b1087e0a04034820d03960b9438b811d003605e2140c281045a39547378c77036a0edcaa644058532000c0348065041a00bc964428389ce001c00184e30a86151425c94c309660f4c1e3820d03920b94310811d0ad60b2c2ab88d5119223342c78818850333bc0da87532a99080e00f910281e703c4055809300ae139c0ab8003042a03cc10182990eae4b240cd88e5005e13ac27e87dd122e169423e8281045a08cc05d8903097223cc032805119e10a0614187dd05b20a042f1879924be04ac99f933d009a23cc43d854103990a063ee8003045e163448184b911e601940288c6a840703c40558093042a015c27381570406066c27e85a50ae616ba101c0f101e602ac3fd80ad0502015c04984e702ae0cb4146829b1182245c2d284810b5e080c7238e2104a2094c98d879f0bc1080e24080ad05020b640ab84e30b1a240c25c8549086a0134986857300460672079c093042a03c4055805709ce055c27180f309d6066c2bb8329065a0a6c14c85a507fa10142c5858f120212e425885490406612a202c6bb0f06391c02681b501fa0acc0e482c310c10ff62718233015a02ec3fa84b909621524c268203809a10d2079c093042a03c4055805709ce055c079819b05361694092c125045a08cc89641259d0208bc72140f38cb6024c10a80f105b202ac02b84e709fa13fc2d280f311c6049410187b30f6a1edc346872b0d460ff447884b9075a24042a080bb10f206d409543fd8d460b640a883fb0cde0ff41de8129268e123448084b112150ff602680510fb65624011802f0ff20a04584420385b2000c27187650ea218c448085f7045e576425c84b1069a23c448585ff11a618b417285490ea61702092c0f105b202ac04984d908ee11fc48087f9096212e414c890b11e24b2401787db00a204943a886310bee17fc11788d30b820b9431641258f6a1cacab240f385b2000c38e858b07fa1edc23e848108f21a8c3f788db053212e496488d9005e01943e88051267e08b467840f18126015c4048203024a208c07884eb09fa13fc410881108fa0ff2078c0930406049407984b1103612e402b880910460b6c202821509ce055c00184e3033606742bb832904ea0a3414d829900461524c23880d104216943ef84350c5e162c240806501321ecc0f7850b0cd61a3440394d501e2076c12a906081e7208c10a80571012139c0ab85a9102e4b7c3b288210f660a0c23c868d07fa13ac0cd819d0532008c3ef80b501e5101610a80571012055c196819b09d613f427f8821102211f41fe88230c8a190c2d743fd85061c742c58af88407015c404809309ce001c00184e3024a208c10185430a8a12e4a6184b3078e0f4c10685a9102e206c0e4858f05ca188408e880f103217fc15991348407015c404812510460b6c40f809302ae000c27183ad2bb212e425888130406206c1fe832f065a4b240cd872509d615a43bf87af0c5e18c42ff822f101e1d4c17285c0875b139c2d485ae8407207c40983fd00ae2024092882305b6024c27384e30b5e161c2d485a50c6212c414d87b50406188430c83150666081ca998806840712c427180032bb2001c316811d080a05e2092c0571012139c003800309c612d425d84bf083e0eac40d881706a2192c09285af0c8618b408e8f8302f208b42169124824b12ec25f8351000e12d440d84e300060eac273841f0c8a) (q (ReplayFast.packedGroup 6 0x8b423f843f0876396c2ab8de688ff000c00384bd096204741c7830d045a08bc23f84391d1a155c141447fa2ce121c7c443e780be14a41dd81bd061a08b411784e70006138c1f384b1097a57640348065041e072c17286210502000c00384bd0962047427195d9087637ac2ab8e7487cf017c29483bb037a0c34116822f00ae139c27185a91ce255ec251967f05050eee02f81b7061a08b4117852900ae139c0e6954d08fe21ec29588770a160f9c1a885a918f20eec72b43e78a52073425e880309c6000caec954d18e213c43e58217299e15dc39283e68a17017c29481cd036e5534186822d08fe21ec2958877045208bc02b848d076a142c25884bd10e6200c1c8812b10d61a8c3db952b0bf2153c43e450b89ce0d442d48d0088ff017c00184e3096a12ec1d5835107ce12343aa43e798e20eec727430d80be14a400184e307ce11fc18684bf096a12ec26181bd075607348548e3f036e0ff223fc3e700be14a402b84e708fe12fc25c856d0b52226c0db885d039a0f241e790fd1c7e10c488f447f87ce017c29480570006138c23f84b5037a0eac0e690a9036e217223fc057112a0f9c02f852909ce22ac2958531114e217410881cd03960bc4172840309624b342d4889b003638fc71d8e4708fe126c313842b22550f9e02f852900ae0f9c2b4856d112a142c1dc885d19a214c40de88aa8adb015c2738007298612fc25c90ab0b52226c858842f1c4d15a61f3805f0a52015c27181b710ba142c1d784b3097e1304201829f05ca4a0c0e583d5040a08442ae450b8a52073402b84e7112a06f41da88ab0a56229c10881cb05e20b9420184b1259a16a444d8e3b220a10bc31390ff093a4422201c88f101222ac27380070006138c451811d0c42040c2ff8f7e87cf017c294840307ce123466881b72a9a4bfc1a8843f19e208cc635448d8a5207041dc954c87cf100c02f8529037a0f9a243c495090d06f600184c300d2019417981bc880712fc1f3c01b07cd0ff643680bb10050c361f3823300be14a402b84e7000e0c3425c94c30b52449c858911f036e0f041e49105039a4942186c3e70466017c294805709ce001c00184e307fa100c0328069041e072c172830d0b5210ecc1684b1223242a4310811d22463dcc249848785722332186c2330006138c858911f2bb2488423f83ab220a44d424d84a3224e0a0c216830c8807015c27384e3097a12dc2d4957b223d0ff61f3823300be14a402b84e70006138c1fe85a9087e60b485490fd19d206dc1dd954c87fb017c294800309c642c488f8cf1036e5764aa68351077644121f3c05709ce0f9c2d4805f0a52389c72381b707fa163c43681cd0bb6100a23fc00309c60f24202c4a107550ff602b84e70b52391c2948007120621ec0e685db1c7610ac72094c3083e23cc24d83b51c7d0f9e02f800309c6576425883e71c7e007c71d843907fa3904313848f12190f9e1f383fd0807007c71d43fd887e391a1f3c4b109c6017c27385871c4e06dc289856b0cc618821d8c065037b083c0e54177803e429202fc3b1096212f425d84b909c6000caec842300be025c8e5805709ce001c0bb85430a9208441f3822d045e5aec71685a5087e10ec7148e2f07fa10d402684030922123c6f18e39023a2cbc14d85eb037a05f4718440390361aec48643fd800e000c27182e5038e1c5c08e8c691c72378c1db85152ffd0f9e27183b1097612e402f809702ee152425880032bb2108c2738e27215208cc858843b215656f485a862105ca138c1d884b109ce12ec02f80032bb242a404b8233216210ec855842300ae56f485a86210c320c542d284b90a92150c10884bd23960ccc14d829d0bd60ff4856817d0ffd0ec602f809702ee0eb4b5d90b10466389a1d6c05709ce5f720bbd68b215d025e02b81771136139c00383ad012e16a431f8635097e190c71995af06a2438421690be875b015c0bb889b09ce001c1d6841f0492127424f823f111e0ec42188de31c720adc71343b1a14a431415b8f5c875b015c0bb889b05321344870842f1c650a6659b90bb085e38a20bbc0570006138c25c84bb097a12c444a8809015608e442e854900d2016c66e40ab9146202445584e7000e000c271888f0c42047408185ff1ed9025e273800721de025c87194c301e6107c25e80aa81e742c402b849d093e08fc87b8f69056e223a055c0571012139c003800309c612ec2588549114608e44478621023a272204bd0ef00ae139c00184e3012e576425c84bb097a12c486d85491012228c24782390c4243da04bc05711361344049d6b72181017e02b84e7000e000c2718093024212f426084b7098616a41a8841f075602ac2a18549042206b4087804d00be04bc079889b1146025c0bb8299085a39c42488df2853345342488f8882ef449c8c68fa50a3209ca04bc0930982015c09084bd096e130c27385a909c602ac2a481ad0a860844087804d00be04bc07988950f9a0ffc1a88157000e107c44d94051156162445492df107e05dc0bd817d012e19ec3949347077e2244215843109f639da079c4e300060eac2738007083e0d440798233045e390471d8e3f1bca124421588fa81e7138c00183ab09ce001c20f8281050603cc893822d1cf503ce24880f2850737cc1168f7a850339c4116911e81e7243447d88eb0fb20b6c31883ff0f6a) (ReplayFast.packedGroup 6 0xbe414284c5079203cc1e983e70b1624040a8865b0156138c2fb8619057e18bc03088ff25be213c13f82af10da06c4192855103b2221a030c04d0a5a21b403081cb0fae08143b181db110d100e02f83bb01a600c417c828505e213141e480f300ae139c2d485db06fa240c2c5890109c6547c30c831505860cb493885f085f3015c02f83bb09ce16a417885db06fa00c4055848305f2232420183b1094210c47f68feb1fce1464911443184620acc6ef440380be0eec02b84e70b520bc42ed837d05f2232425988e9015600c425284a3080610c411882b51c1d10c67f58ff1076a3f9a201c03100be0eec02b80d309ce16a417885db06fa240c16d8817009a03f409486a30f6e0be44648483015614a43a885fd056a3fb4a588dfc85f3000c1dd82f101a612cc034805707ce017c27385a90bb60df401889030b16240440b815105b6196c02680ab09c60b940bc854325be213c13f85a101fa129409482c50d460be4188832503a6221a1f3c03100be055c7df82311bf10eee055803100be139c003841f093e127411f83b111aa163c46442f180ae034c17884e70b5200c402f84e3077612cc966837d1206205c31583e70b1610d42a18901065a15cc2fa43bb8156015c06982f109ce16a426283bb07ce0f3427943e785e202ac018805f039a21b407c81bb04623fc21ddc03100be163c1be8823079a02ec0e680f910f50a16486858f11f5034e27380570b5200c402f84c106a2034c7f39003046237fa069c4e7000e12dc20f84c106a2015c2d4805f050a0df447488fb076e034c099c2f11969034e2718003096e13041d5805f09ce04cc09780d285e300c402f8c650462329a142c4e3000612dc26083ab09ce015c2d482718062017c11ccfeb203a08c470140ab89ce015c2d4803100be025e7e998591fc100c602f80570006138c1428031012e02ac26084b7097a22541a883ab1faa0ed47ec40ab850a00c404b80571156017c27380ab0b52226c7f08dfb0c4e10bc1788fe51fb609c47ea40ab850a00c402b84b1047202aa178c2850062017c02b84e7084610c42d48fe0850b017c02b84e7000e000c27184bf096a12ec26183510756228c20f889b06fa18d43218283aa3e18b408e403180be015c2738007050616a444d8031098212dc1a8841f06f9034ec0a951e8063015c141889b09ce16a402f82f1077600c4966849d06f900c614182f1077617dc02b80071012226c27385a91156017c00188a3083e13141be83cd079e0d3c0e6885d01f202bc3f28031022e20a40808285191100c602f805702ae034c018888b04ea0a74454858908f21e3c7e682531fe503e670481bb18c900c602f805701f203ec06a8031113e1f34204804f195d0eee02b80071136139c2d488ab00be000c11f83bb1146107c262862d022e0df4193832d079a0f9c707903d085e40aa1f3c0571012226c02f84e70bf222b41f387e5015e382c3138e0887cf03e407d80d301aa2cac2fa92f08777017c966849f06f90bc602b82831136139c2d4805f111e0bc4966837d093a127c1d8d56906190df65788ffd204e10c4702430d9fee5ea47a342f180ae223c40488ab00be139c003800309c6228c08e8621020617fc7a3428380be015c27380070006138c25884bd0472223c201811d0c420acc15a8f468473015c25e8809097212c445584e3050614a411c85488507015c25e88090972225402f800302f22174034853100b632ca0bcc003039a0b941d840f389ce001c00184e3023a1884a8f405f80ae139c003800309c6017c294830d05060eec07981b710ba07340bc84b1097212f4032820f03960b94447811d0c420acc15a81bf803637da0bcc05f0a520a0c02b83bb01e606dc42e81cd009a22ac273800702ae16a444d85db037e225425994c3098201841e4940510121f34170817905ca072c195820504220b0c43f88a701fa076c3b141bf80be14a41418057077603cc0db885d039a176c44d84e70b520134455830d02ae0ebc29588a7042215dc0e584eb059e0bc41728809111e0acc15a81290d3e1a8c38c87b72a56162445492df09f620fc448833f08ee0fec1be817b037e3d321ddc28300be14a402b800309c612fc25a84bb037a22541d58351039a21740e087fc81e7472c141805f0a52015c2738007115603cc44a94c3097216a444d83bb0b120a6445483cf069e4a9c0e6883f10ba05f40bd81c119b62cac5af43bb803638d2079c057050622ac02f852909ce14ac29888a710ba08442bb81cb05e20b9405584b1259a16a444d83bb2d6e0cfc44884fb1152162407990e2877743043138299093a4312141c3bb05060c34116805709ce5aec2d4843f003e38a21ddc3bb05060c34116805f0a5212fc0de848d18d10eee141830d045a000c27183bb097e12d41d58e2c87770a0c186822d00ae139c00184e31c5a57642d496ba85070c3427383bb097e015c25c85a9098212cc02f8513036e08bc00380032cfe0a0c08e91ad053e49fa1ddc05f036e0c34116822f0a52015c27383bb037a0f9c21d83510b52395c1da847f0906475415982b5050612942b5447f80be0c3411784e70a5206f402b85a906a208b472b83b5000e131420f88eb025e39ec248828288770f9c02f8529077606f4273800309c612c425e806900ca083c0e582e50c42007c0018007097a12c408e838f061a)))) (q (q (ReplayFast.packedGroup 6 0x1e561288b1c8f1f11940c4478384aa04dc3c0d38d019e1a1c3ca477f8caa0994a80477d8a32144460042ab82e20aac0b747658566490a3b1c49527491d5e1b687528eab04dc4e947538a3246ea34cc3b50d311d4628b94b68e970c3c18c8114863707a4a71831b02e51d2612a92e48e67145c15a83b28e5309a4936471d8bae116412a93848e3301ac26185488dff14648f046d7a6ca4d749b946cf8b062b8235ec6bd003a00640098b568d7b1af45c6800d18d91af600a800f16c51aeeb6a8cd28d530f7c9a983508bb31c448e985d880bb065402e46a784aa5282352c1350886039a34ec45f08390aee168821929b61bc415d468ba80a05ec1be427b84f6031407741278202049a33dcb2b09724cb22b8c0432b95034600d8e3280fb08c4bd0932280bb05bc19a83850e4a034401d985100fa01742b8466f87a21c92335c13708a25552041c0831b41198e966956e8cbf081c0cc832903dd196e2eb94568c970f0ca8e46438e921f02318cf8d0086324a316c387007918ae12995e68c33145487b461187aa53aa2ffd00b045e45e22fec3c1073d178e1ef94888bb7176c78d846122e5176e22f84631e0d107e253841e8b83552c1e283d52a8116be2b092db0c922c9a2d0c1a31fb9136626c952e86430c840a4458f842a0a34199458b815e1a7409342d5899619640a882d50b15156e10a92df09fa55b224ec6510a46156a202c527080904f609e86a70f5e11042c3952a88db0e04233846d014a12742c18dbe8b1718046c24589a4c61b5c0ef45718412027218fc31f0cad15b611682311e8515a664688331941151e2a195590a8d155e24a937c8a6349a4bd7452d861e53c2174c2e90665142e0048005022a0cec19c951f119e20dc40e80ff1e8e4e7c79943f789a60fdc33744fb88ee0cfc95f44f1842e2d3a273c59d0be9138e01189c689ab451415a90b6898b12344b080af1461123605d80ad12c5050626a8140890f0a742f840c1890e03044ae80c712ad030606080c313f9121e4e28951018a270a23fc47f08f243340e08cd488ff403c65581bb1fad11e60db81b51a1910ee8ef873b0f4e087c207858f0c1110d62b99450833f4b340cf4431a44212c4aa544038a4a54421fed2fd234d0f9e12c845901990ef6b2293908777182c0d5864903a24d221d8c7c50d5254b21d6c2531d550be617c8be2861b050c06f42f997de08bc5e442f39e323ac41178eec85e33bac2278eee85b709541288bf0858759240bd818720b90abe6fc81831c0d0a160be8bcc850705f45c3427197a259445e7423983fe3024605836d182107fea83837506f243ea0dec25104a6376a0d8cec51da2113c764418b85aa0b7416c8a2a82f30564374406180c23aea099c3d106a103ce00d8e3681a700445e240ab89220acc34c40979d76006c6ed4061803e3c0a02fc10b0d2e137202bd2f5029500c617482c48007025c2718057097612e403080ab0a92000c25e80692bb200c402f88131006605c7f88cb325da10fc0bc40978062017c079809701e6034c2718057097612e403080ab0a9200c402f81331fe205e681a82311c1104ce03080ab09c6000c02b95d9097200c402f81bb10ce0ee411c40f380ae034c21f84f281a7015c25c80610156000c25e80690062017c05b8c6480c3015c25d84b100be139c271862100c2034c0798133090e12547e997a9119904ce00380570962555c27180032bb209c2079c00700ae12c4030955709ce138c25d86210062017c7fb8e0f046240f2069c00700ae12c40309557000612f408e803100be3cd47a182311bbd02ae2718057097a12ec25c84b10062139c0bc82e50c5a14a42a184350bee18640268315058603f4055854f01a6205441188130722132416d874a81a702ac02b84bb097200c416c81290d421a8c39587b70ea223cc47c839107ea0ef2055c057097a12ec2588031121a206c16d94d680c3138c00180572bb212f425d84b100be139c003811d0c4203cc46683b1061a3f4c15b8f3280af017c27380070006138c02b84bf096a130c1a883ab083e01841be88fb015621b417980d30c7206f40e640d3800e000c14140ab80ae12fc02f8351000e130c27384b5083e01841be88e9102e000c0d6805b00d204ca030c4e7000e015c25a841f09c6000c25f83ab06a2130c02f8635075a190c0de862d039a0474a8f881b11d621cc466805b0ffa5e0c442987a80af00c402f805709ce16a406980611c16062c0d883fd01560df42ed84d1039902ae0188057000e034c27385a900be0184705818b017602ac20f849f093a08fc1d8880e8363062c0308057000e139c2d4805f09c606b40d890350a921344a61837c836300c402b800701a6139c2d4805f00c2382c0c580bb015606ecc0b8cb52986176c1be418b8062015c06984e70b52017c0308e0b016e205a030c05701a6139c2d4803100be0eec178804d0bb60df4481881705b60be42628285079203cc20180fd02521a8436780610c5a0b94436818b11fe14b40ff81c28317139c02b85a900be0eec06982f10bb60df401889030b16240417c8285098a0f2407980610c5a0cb42fa84eb05ca21b416d8817009a100c07e81290d3e1af496f84fb109e236c13f81fb0316008c01680fb0fe90186018805f0776015c06984e70b520bc42ed837d12060b6c40b804d080603f409486a30f6e) (q (ReplayFast.packedGroup 6 0x2b632c8d8481270a6c0cd40719f823f241b68fc280a705ec0be8bfe80a30a6404990e2809f013cac28598809f166402884df0af216042de85bb0b7e014c322804e80d70df4092817d02e25012027c06b00a614fc29e959d2ac216ac25a84bb09864b7c2fa832904ea013c0388129015a251c4b0896512c6259c26280ee815b054c0568a69131a28cc5318a671482196418382d9098a11ec2659263257a00ac3df87c10f8e0fd4497925f0d1a4f1c093877703ea138a056c475018a28dc4c28a290182131405640c5818a262c4c7965301df102405740c588ea0b6426280af018a28fc0778a64818b03142048a42818b11d4062827b0b161a2407e92b7058e03045358103149d04a64eb89e713b2278c4bb895313c2123423880ef818202b6348827a80e3014c29e853f096a12ec261804f04ea0ca42d58071015a27d44bc89f313da27c4a6589550cb20b7402d84cf08e203140aa40ad815a260c4c0897f128a102405a80af9c0a39ec1178e40815b0b5c294805b015a02ec095869b0d3e1a8495b868d0e564d1c057895712ba257c060c3070c9d02be23d80ef017e03040a693b92b56281c13d89f6815b054450d89fb143228744ad84cb060e031423a8659015a136495e407180a614f429f84b50976130c02782750a5207ec0388659015e0b5c0ac812902a2016c0e186d10d9a1a8c37d812b060e02ec05689708253056416b81fb06a20df44d2894d0b3e26ea057c5ab015e267c4ce899b12922654265847108120c1c06292630c86116a057c65904ea0ca42d5815105ba016c0b68129025603f416387c502f24f1c05787c7153e132c931417992da040c4b4416d8cb209d419486a3064a00c43e2407180e22a9c5518aa5134225bc54084710812131c16e805b015e031457d815589b21e6a038c1fb02b201c44e089bd137e253c20480b51c0901c616b805b03861b44351812b017602b44b9404f809e2b5c50889b5152e296456c8ad302b205e2027c275030a0554abd83a52a3a0fac2a9938b06a218b4b2b818b00e205b40f8804f03fa29b453e8a9102ca50120fec1592fea32c40c18ca283e324f4499815906f9062e0fd81fd12510616516898914a6295c4ee848d14aa28ec0a882d908121e7470281851ced05560aa816d0316265c4d8894b13460b5c2cf418b82a20b740c58a9314fa2a444b5931508e202bc346827a83170b740a8865902b2062c5588acf15aa0c1c05d92b330cd062e0a8879d15662abc0bcc0bb081238120b6ca0d13de27e44bd82d702a21e720aac32303f628344f789f9141e282c4bd8959018a02ec23884090b1639ac24a8e7e812b32d4b5e8cf080e3265c49189b113460b5c0aa879c80d70cc42fa405180a255c4029c577065e191a028d5610b3216ac2c3859d0bce55b42ad84e9065607c419782110416085c29d84bf098612d42a5985f0a9a01ac0b6865900a2014c5118a2d13122774528830b02a20b6413f92d480a716ac03882c500a60252038c9b3152a283c56887d1127d014e0388052812b2a0c4ff8abf134e1f4449b40718cb20c0430092650f7e4adc92f86f102f225ec0c5899680a728244d78a8f157a09fc18082d480a301ac2d582c500a201c40298391040224e45428ac31352025450042018722132c32c83010c02498c3df92b724be1bc40bc8201031626620bcc2d302060af2029c7cb00b6014c490891f123618040ac902080e305e40388301061629d2038c65924ca1efc038925f13562a24564893b01764cf20bcc943136e2a6450a8adb012b014c0bc40718f8619b495b83f5012a062c4c1892b00e227a204ac3f5133e24d4537807180b601c404a418b82b24e6c5738b1280a319642d58051131e293451a89e514be054418084d30ce64e6a028c5ab099601442e2825b0f9a062a12dc92d148e28e44ed8a2100e20c1c0b285888317132c180860124c61efc3e0874d0dd612641c88a2f13be289451e827f02ca086412d40518996196402883010c021f3493187bf0e9a126424b839114ba102452d4051949624b45158987149211c41ff818b00a202ec3cd47cd89961804081898512ee24740aa87c88403260c1c8897c82db01ac0b685c516a21f3416282008f9b28444da87d5152d080649287cd040228da3e6c7cf0f961f341c889c115be05e450f47cb8f96335a3e7ca8d154e29c454d81a30f9d1f564a08a5915a61f4613f81590176013c3744201926226445358a6914ca29840aa83ff017610241c88b5304011f364dc8add142e05e605d827f02f11f2e68c81b7195905b60b682c50f9601ac3e68aab156a2aec5228ab714e6068c49287cf8722335a3e6c06b0f9a28444f38a0513d6249410c81a319a11f3603587cd1582296453b8219034605647e947cd84ee24943e78165197a328c3e6821902b229323e7ca27132629e40ac80bb0dd11f366618ca30722056453047cb80d627d454b8aa7150229c454d892502ca0e4466145998be60cc42bb853b09d216642f647c98cb20c04a57939a8f8b0c041838a7a8b3f054c3ce423b852e167c11d409f8af6604a041c09f0106084c0b743438af6147c1a147b98f662f2a3dbd48328191d5631387548f6b189439d91df0a4615fc32892710c36120c14f8d9d081d1ece00d8b888f5f14549d344038086100a3cfc51507be4e9a3ccc44f270e0d74a3a858d2729) (ReplayFast.packedGroup 6 0xe462bc97c686f3160c20f436f8146600a19fc0090e290c8e146852c863b0fc41b143138566086a183c1930bd6141217cc0333071032e8dc80cb06b50bc623485d285df00040f5808e8197468c95a80cd005a05a2013c519211d001e008800f0e6e114439f86e30e7246cc0048007004e37f41778e0d2b0a383c06582412589032e0b98dfb03a200a628b947e804f1cdc228800f004e00446fc4027801e468c95a91b900020d6c1ae8029004e0f540b48167019609440e8813500e6023c69d42efa56a46e41ad8255004e03320b6c16d038206dc62d41c1836a07046ca42dd80365d6a16ac3b109ad0b3e00d8d38858f14648eb42c3803e415215ec21122264ce47f442bb9fea0abe00f9106853318dc03542978c76186a148c3ef03ed0a165ee800f1c1903e607c81b5036e31da141c02117b109ee17d82ba84eb4454228912884e3402c133c01f227509960e1901284c340a412dc01f22ad06c60d8825b2102114484b425b88a6116483c423b84a6096417842399e42094c7774211842208b41178e6484235e8c700420b9fa6080600d8e2683ff3aac00d8dca83e3006c71140ef88ba1c0204ec0ef013a0aba04fc6330af6168c04f82972aba07c20fec33b066e11a20f8d2a9096618cc2bd85a3013e0a5c90995528387007c8a1419b8af6062e28f8187800613a20c2c761043d05e61328261066505b662581bb1af905966498d0f19ce343466a96711955025604a8231045e31920acc0472f5d05462c0842081e319f415c80f08293500c761413d8cd204a68e18fc0824f00fc04c93f48207055c19b8085001503fe1e0835081db123c912408b8112584c04540c186761604a3b40bb80025f2a05ac1b7251502760bd81871c3901fe6e7807f1bb500ee75c8eab04623712015c2150aee00ac01d40938b62030201dc21505364b7c2f98579007501fe2278dd2809f133c0a9403ba8ee055c0cd402b853600ac272804f007501ae15f861a809f08542bb804f066a0cdc14d802b070e4b7c2f984bd096201ac03f8269025101feacd829b0342024c01c406b842a15dc027829b0be602d419d800909ca0cdc28e85d308d201aca8180df013a158418e807f038a4d3a04ec337067202041f9406b86760cdc14d85f309ca08542bb804f016a174c23480bf005612c49388541097a0014032809d000a002419d833506720854a78819b023a05cca84814b0aa6142c076833b066a243c467881d122623dc41b806b0bf6134c07f813c816b0a6c2e1855102e604a204ec3270391024e2c3829b0be60cdc19c851d033606840178093295a07141f9865503d21582049c29b033617cc93885ab0676002419a8337000a0ce404e986f2abe54240e494f108d2170c167811d0292142c076890f119e244c48392d300d7233c1808912809f139410a85770a3a00ac2a4804f097216a2027c29b0be900ee2d485f480630c3caf7402b805618d431c85f5066215da015c04f000a07c419a84bf098601a425d8151096a024c19b8387006200ac4248851109a20f40b288010176016c6364031800a01a419d83350672224c44e889710be202c452847707f60cfc02d8f8b15da49bc67d8485167500ae0278335067612ec26184b5066e0e1c19c84bf03e200ac4378865031621d440280bb1c9e39442478e5a805700ac26184b5009e0024002833b0672056419a84bf066e0e1c25d8625053e00ec035951f022e0c4c018406b824e238201dc33b066a0ce47fe8ffb200e37fc92b848f01762072015c04f06720cd425f815103e20cec0048337000a0e1c04984bb005601ac25a84c30c7e18d408e95130aee3e0c0b78217114a215c43a803b02b2040a035c04f066a12fc19d84bb0056024c19b838702a256742fa862d052201ac0b880b5113a21043458c1e8057024c015804f066e0cd41c3815103e205940e1816d0bea0614105821702de00ec092416d853a0a440b6412791da0cfc47e40938536085496f80930be6049c0f4817902e507c6108853f0aed070e0b2818b02b2227419f8896831721bc19f886882cb214419f884c816b059405a416d82e20cd419b862d024a05b44204165805605440278009000a12d42618165023a062c31a96f10bd9062e19d8335066e0ce47c1836d16a9059645288cf043222fa05ac04f00560cdc19a8387016a18b401d818b2b3902d619a8337047100ae0278337066a0e1c0a888c3112600ac4598219016a567496f862d109205c41618c3f050a0be205ac04f066e0cd41c381511126230c01588b3043202d414d8215024e57dc04940b5866e0cd41c388b3109205c416181851092082c10b8883007605945f1402b809e0cdc19a838702a2224c46182d1052251342fa84e70b86171446e88e711be0c042388179109200ac05a82110416085c432816f110600ec0ac81a30b423ef40c18bca816b0a4409382672b3500ae19b8335070e212447386590fe202d401587d30317085c0c2c63f0aed05e61488215024e0994049416d82e20cd419b812504e205b43f0406b807a0cd419b97f500d607fc0b687e904321fb2035c33b066a2374035884882db0cd419b81ff005a211c10c884282ab005c63141538cb24af20a8c2ef0475013e001804e825308540cd41278aee19041994125820609c41bc836f2019040e5e78fff03063f02077cb9505062e12062c3fb09f5))) (q (ReplayFast.packedGroup 6 0x32e2080c1010a4a5514021838f0256602c3138c5c825704dc00e897513a627344e782e1025617e4264869b13aa493c18f83e50aba0fe49c5892688d708fc00c820919de313c678875519e90ea61f592e30752010c23544b18a2606ecb30446b867a320a1d4c3eb09365512083c1070752104c40b849b07d64b8c292877b1d32073478297b302b20e949908147047e20341e38f011dfe189c26084bf0203274c4d6810115990ea60e683eb0a4a11ac1d483a50086012424184b10d8247248ac8cfb21763e1428b82b91ca2205490e46c187d6149423583a5039a0ea425884830092010c1a8915322b233ec85d8f8503760ae493f86c90d2e4874728446b820e11ac1e08efa88d711ac1d781cd07d61494bd7878f0dfa0f0402490bb22a6456467d8f850a2e06ec15c927f0d821de4006880f1839041e0838805103211ae1e183eb28aa11aa40cc107100a07341f5852502b20ea41d28049090612c48e48f851b52456485d81370a2e0ae408588158d2a1a5c36387a9077520161f58525078e2052209c3eb0a4a062420984b90749041e0838805102f10e407f480587d61494402881589360e92402c8050311204e4099514900b0f2422f80bf02b214941f5877b028e0734bd984b309724c8426084bf100a2036b3e880d05720ad47b7480da5563d72402c80d1a0a458c40290c4901b08fc4068dad1f0e458467f90bf220604dc12a851712ea015437c480d901a31444028d8e901b08fc4068815100b06ec4024815a1821d547ae480d99221d546804805a4fe1b1c8ef880d1009203e0e79515063e2cf2406c80d002a3392406c21f272208c48b248059cb24e4471d4107839a0fac0ac8805101a203caa2804300920f047c28da922b242ec67d8137057206ec93f86c90d2e041c0918e5090270c7c32b855d065615da3f1d1a30fc5204615a96a2901f12cc406c805039a0fac292815907520e940218049090620347c28da922b242ec67d8137057206ec94b480d87d61494403d2cd074920161f5852522a6522c6908805265a003461d48058782454a38bd4591841185e63080171b8914d66fc801718cd14c612c91c1257616e20e6c0030dfa073437885310a6a007c2798c648a6b000c37882dc8a63000c0e684cb0a4a1bf437884a10e2e0a7cb6986bb0a2620248d6927e88d713cc67d41cd87d61bf40e68805039e1af21c6d3070ed614d20e6c3eb0a4a12841d283c703990d8e16e84f318d10bde85d801f1fb507361f5852509420e941e086fd039a14c41f5852506c6545430b81f70ca61bf425f84c1071a08f400187090672561417b846b0f8a201a235c6fd07d612fc260823d0a621494a8a861705ee000c38483392b0a0624235815903ee546432997b3101a201e2798811100e5b746808c9119ca32fc6549671101d2046634801d19a5203e8ad8e5522be458403e9102901b078ca7f8332901742946cc81db20a9070665a842b195105b60b68c4d038235ba404c1bb036e32a2403cd231a4232bc6759671192d20161f5861e9007076ca544801a9a61ffe1bf831c8ffb196c59c93428ff7057c8f147f9aa3a12ccab947f7889e1b12057c587046202ba3facfeb1e76405c0648eb08fe714543b647f182fa57f23f7c01f19ed1fb60088b648fd7006c63747e9892a46c23f2c5170a2a335a3f1c51324951f8622793788fbf0f7c9d047dd8a2e4e0a3edc51704a65f123ecc049014e572a3ebc44f0e251f5622880ce8fa7000cac24311845e16ea171c2e325250ba618882e88fa3011404747cf9b2a0ad46cf47cda98a1f2c368c3d50da11f2e28e94be8f8f0f2ca8e47c5aff205ba3b3c3392919018e0318065035a575a218c5d728bd0e8e00083c524420e8c3b3932d07da53021d1d5a3074610c23e1c00d17a11f0600a8df88d431a84700479b996e00547064777802a329a3b0c015195d1d3600095108e6737e438ac01519451c0600e8e0c8df74fc406646f18a4e3c92375c00f17991b461d783988d9b0ae43d246a7801e2f4a351c01519691a8600a8caa8d3f481c58146918a220adc313849530fd1a360078bde8d17003c5d84689af2a380a339c3c52a3919b600d8e2e8cd3006c5c546598036392a327c011002e2d82326c01b1c31191e00d8e208c8b006c69d4643803639fa320c6412256125488c46418922124c891463f9c86005467646378036390a31ac1732cea592c195826e8c03175c229825530ee4a122fdc01b1ba117d600d8e7286970f3c1a545eb803637522f3ce7b014e37ca2e2c01b1bb1159e27c84f70cba17842b392dc8b8708bca4045bd878a0e7a2ddc1b70e65168e17281188a83094c2a045a1826e1a9a2cfc5170a3245422cec3d505dd16660078c188b1757cc8a04589802e31422b4c01b1ff1156e33393e48aa3003c5bc454d9d6a48022a5c25302fa15068fa94308a7f006c72c453d8022307229dc29f09065bc2296c5111a4d142e9d48dfe89f7006c72944e9817a1032273c01b1cb5138e00d8e2889b3108c04f80508997000c19b981c898b51342d240d78632035a25ac4cb0c990826425856919a20adc6714205840a0824b03449784d2039a246c38128810c2e185858888ef10acbc54475aa62027a03ec42f00f9117628a92c287ef19641fb4377817e0dda210c51d2561107e28a8b2087ff144cbc943b18672617a015c4fd0055) (q (ReplayFast.packedGroup 6 0xfe644b88930b6a225c44f886d1196223c436889f112e16d42a588cb113222442e1817d07f215043b98369002e531c64743f9889e3da428c83f89133227c43688970b6a232c246889102fa2264453851911a2132432d48999ef62f0c7b482530a322222448cf65023622622a5c5b5112e227c436889d0a962324447c891111e05f42a0846a911f3eac4478f7691233eb47d888911ef5235600d8df10042378a463c011177d152e2c18fa11f4a152c7ba489d80064fa444f45b5912e224c44f889710da231c2da88d711962354595842311b22274288885f23be574c95c8f70913b3e4c7bc844f113923667ca8fb1089e5d9246bc67b11ab235401088a691ab006c6f845b5866a066c2da8507870a51020cbc507032e140a2dac01117862edcae982530db6468c98385b491a7113c44148d18a321db437195d3119b005c64748c790da0a840088bbf118e3e8c4658fa510be477cae98f749197000c9f448c7870a531c00b8c968543000c1504897913e21b47a288c711963cf479f888b066a066c7a188971e69232e2c188c91e82232c7a2486f90de203a464c003066a4a82463cf4510da231c79e8f3504a6232479c844f119a3d04288887090e74c1c43948cd889e3cd419a819b1e864ea46ef48c99192222a465c0211e65232633d8bb106fe531c0068c88918f3d1400197bb1115227e44f96b2918b108cade48c38a2a22d2460d5172aed22f645b83649173571c45bc44328c522d6227946091670ed48e848af8a2a14447da48ad8a2a06fa454c8a91e8522ae12996431bd922a6bca8dde914f00445da45b582d605a40e881752aee562c32485d50b69229600d8dec9147145428c8f6c913f007ca144873a84a21ca1c9c39326d5227611795fe8b873d7c7ca8f710a32170a44dc6e32ba5223e129888f10bd1f2e1d787ca91333ddcae98fac912f01f46ef48959e8a224e00d8df49123094c28893b09117222c799488fa3be50c2445c0211e8122260bd936881bf511c06f488786ea0ff2442c45111070f44a0348818856521a3e5c1ad0f9521fe31286048acb1374388844f0ac921f6219958a8ee71dcc8d3487b889e0dd43b9941490f350b48d3487780064c9243ac01b2e4121ce8dc91a306b654d40b448718eda47c4925923d0f2246e40b485b706b605d4c3a480f901e12cc127486f88be1de621e877890db3cec00d8dea8d3b160434e486b88c24ee2434c26902751eee28184350baa1eea433c8670a2a3d1ca1480032e4e3cda433d1f10e76219c9e88dde90cf0e3c203844310ce377ca58926d2a3d219e8f891df04823cd4432d02f1bbd218e227934290c3000c987476780061d9a42fc51123e1217600a8dde90b7144c9aa48598ade377c20dc0151911063604d818d006d036623080a50835022e6328c7518d6319c8fb8c788113000c04480d90115215e00b8d1890ab094c1288f1a90a353cc427d59f0b990c3e18780e6909b600408f47dd856a1f72425c1b50f192126194832d0589211e00d8e38908b006c6f14843901a0064104484180222f1a41fd7a91e6520f612888389077007c76b4839a47605a241bc22d1bc520d600f880c9067094cbc2483185665eda417c1b7036a33ba235c01b1bc9015e02b80e082af055c2354829905220bcae48f66905f0ad41598fb4905342bc89982b91ef1209e717801b1fb515a62b48e4c8e87114c00091b9256a468c1ae83d50e85209621d91f0904749dca864691845e1a4230fd4350c3e110c1ea94fc8ba71734baa85d281ef03ec07b828f1039208615b821e903f08b472e42178e9a1da2050c08f011a00fc10b80a1039e15da40ec0a524690eae292849b07551b3e00186ce9037137c2ae4819814e12cc25c841a902b2054853976d1ebd205640a88050572445a40acf71056a3e62091c12301e1203e21e857d0831201615b82b321a51e3e1d18766874f011c24d83a70792530c05386ba8ef315f49b884bf049d0d2e21c834a8eab06dc8e646fd86fe0d22360c3c1049d1aee04580a1285e0cac9af469b80064b3a2fcc2b907b64a3cc024551abf640ba264c369298d11ae2be94768827108ca8643f9a81250b41fe43eb8036319a1f2c43d013d0ea61e6871a8743567c17841cdb01e489c9e84189856e38e2080c6fd020222e40c492cd0741062608083eb297a1aea080c6fd020105662a88d3c820f1044913980e820304040e683eb0a4a056408395450092062422183a107520b841fc43a9ad9e34121d0c3eb0a4a0f041d2410783120ea42418159020207341f585250886576c1d083e5265a0fe408396cc87f3324400a8de687cb4b3435e43c7802a005c0068b8482b305641d4c0492f5d0566b8783eb039a1494080818908860564170c493020d056619e96cc820f145c15c938f26ea1ce432491b30ac207441ed4101820e0404bd780432e0104ae27f8ae28203126c1d4841307d64b8c292877b039a5ecc0ac9545074a55d4990814700860f1c25f810102560b8400c8c9a85c308fc1f282e10032327a1f2c019191d0b8612a83e505c2006464643e580323282170c5130c4e0ad456389d327861be403981bb189104ae7dc8fb71f6232747bd8f6904aa143c0dd9452820305640e6852507d61dec1d484132f664c849718147074a0f1c25f84c12aea0d4c00c9545008611ac11f8209020234bc6968ce32ce2) (ReplayFast.packedGroup 6 0x3dd48f68fa481b321b497183d508724e6406c47739ec65814453456d90da03b444f80670dfa08fc79e8f331e6a3d1c7a184612ad250d42f6823d1bbe3cfc2b68a8a8dfb228c0e68f631f523dd48d791b310cd1a2e9bb84dc8a071dcc44f41e7a8162f0a0e6c6fd10dd019e44f80ed10da23e40e685031e8a3dac7cb8f7d00ce3ecc4658fb7045e14648d7945b236609049b180b480cf146419a819b1f6e08bc0088bc509ba516c2ec8241002e35a40b995eb193e026401f81e707a2071403345038a06211428c88c48a070cd4799888b1e6a14640cd8f431bbe15b421787b71e7e017434541cd839a2252069cf45091a034a0e6c86d11aa03b447c889f10da0dac2468503039a243c28c8b4d1209243e6f1800f176907362468e911e863cd45d8845304aa07346ef4503913e1234076836b11f221b448788a70a32140c482c89128362414119842f0f6d140e1b58502921f3ccc7a18f350a32377c2b6842f0a061edc79f4503a82e0dfc2f8850291f3227c436890f11f124561168748921f160c464889511ab2354445490b8176002a45bcea31d3e4d0c75042cb88a257a20f0c2cb2369063e0f0818e8b971ebc26e83d5242222dc96d412b863a172c09593d692131ebc9f1946291fb20343fdc76d0cce1fec0d4489d82764efca7b48678a2a51fca1094e690b33a6c40a93908b873ebc2eb8fb88b2f3d949a18f688acf0f541b487ba88e33dfc7dc92851d49119628a92732eed09ee13d920e87f3005c64540ed81da170a156c33511ad03b642c889f07f221b4076890b1212219a13ec48f2b7a09ee21191db06a1059e8d191b90ca2148c0b4816704820744936935d0ac103b642c886d07f216ac44f85970af211944658407095e0cd40c3850d0b0e03b444e817d249647c48d1876b0e76152c47e890f04f6123cade9463084611c41a797a706d220a415a82a5055a13e40b48af504fa159a13dcb0b161a3ed413d8f6c921f13748e9876d0cce3dfc7ad8f79091e005c3f880b52eee5d4464748fd82fa08fc0ce8841091e280c48182b5114d227619a81870a1a101c4368f351e8e547c79988fd056a152ca528f4081db3cfc7c88faf1eca3ddc24782b52a6e152c7d5801b2aa203b46ea87691931119644f83f910b2165c246819d091a0cd42bc81870a1a101c43688cb095e2274487817d2496468c3b584651206006cb2c8dc28aab123ca534465a99a1194ae1855506d25a042e6490f847e12bc5d88f472a3e3ccc0c195691405227611f8f3f17823ebc7b28f7702f6123c15a8a0281db3e447d78fab01da359a433c8671e85216647c8597113e0fe44858859283611ac4368581113a243c21c94dc922300445dd490f82fa4da412897588833160422f8439259a1062486c4390491242e44f88f307f116d624688c68b2f165c44f83f910da23cc2da8909915a06fa482c0111705240e0088bb68b6b165c43683f9113e23cc203951f1e663cd44798f470a2a55a42da88251e8516d679a857911fa0ebc39285b48b2f227c1fc8597114a165c479886d0b022274480889123e2477c00d8de5293e370c2c094dd08c60294a7c4417882e35aa2cbc8f310da3d1c79e85150b02377c79a89011e8615b42a58f4128f6217ca2d877104a2165c748842329b9240621e9855097e0d4247fc22f0856485247ec5152ad21cf4391873b24d65e9a47dc22d043923e64528f3c882f239c650427b82fa06dc97c91af249a4da48f791b303a659b413d927e8007000c20b42178006085a3c7c0030f1d23de00192ee8de3000c37840c1800603021d8c003076123d6001931691e7000cb93410d80060432478c00316591b5600186d491df000c952470980061c222e4c0030b911836001860c91db000cac848eb800655f2474c00324f5239e00191be91cb000c9fc48e380064cca470c00325c1237e001934491bb000c96c48db80063c9246cc003167d235e001932691a3000c98c476980061da2005c003001522f62ea8590916b14643288573086a55dc1ea81d128661b0c38f81ab0a760e7244bc01f2d650fe61fc85c39e62142600d8de087f322541fc889f0b86142443688b5112e22f428a88c5a57222aa45ecf7f1f323ebc129844f284e05f441c87372afe492a44bc86d091a00445e08bc7112e2eda45ac8b5037e231422788bc918b1454a3048bd802222a45dd48b58cf60dfc0df8011176e2e0c11693230dc2484445e48af870222f2456c45d282256f2454c8c51655224e00888a88a13170c1fc889f0a12224c43688ad24961db48d186e308d6094c0b4817d1bde40bc7d648ab803637a2454c01b170522762a588ae9127227c1fc85c30a1221b44498fa91f423dd444bc5152789224e1fc889f0b861de4284c89710da14241c288928a1306fc3f9923d112611ac129816902ea1424243803c913305d4c1b489790da225c7d48f750a2a22aa44bc003066a15f405d843d24f62cac2868897176e2e0c1299642912f000c444825304b25bf40054893908214544498bb717862e0c129979491271454444825308d5224600d8df2911f000ca3b45c387f2227c4368f470b8614543b988b51e711dce24685b48de7550c379920a8b870fe47a3886d0a2a227c2e18f3504a622a43bc8f3c8a97000c2a545c390da0fe47a38515113e3cd412988a91e7a10f459585b58d16377a2a5c51d24f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c08093b290bb20bc29395a3079250ac417892d0792225a417c82f0792245c42e85fd191124f62bf88e890bb245c2fe882f0792217249bc0191ff1245e417893891171854ba0482f905e0a4444548c58036372242dc2530f3120be48b8017111607dc1cf83d510de0f0cb74882f0a4e0ce4477885b18b6229c62f485b83b62ca4462482f989e20bc42d8cee926709442289360922f040443783c901da005c1cf83c31a1a11fc66a885b18a52336051800a91170f2407647ef802e339a1e4c3c9080e245c3f78047034a149c4458933119a24da49cd6c52dd5222e0d284070fde222c35049279ff2032475747ef924e24b40d287ef122e24ccc0881a5126f17243cd4935996600547044933834a5b2a493c927122e06942938933008624d44668936926b069449a493786721f4c48c9004926b24647ea4933922e069419c8933126a60443e9892e926b5da46b94933834a5b62498d001003232ca497d005003232da493c927122d24b629395a2924f06944938923034a6044494492b82023fe2494c33902022492493c1011ae924963e99012924704047eb4921a5723fd244fc3ef113d0f1e1e38b5b001e319248fc513123b13749088711089e573a48ac3391229246e3e99028922f245c0d28fed0a4e568c7f389198c2a1d9a48bc1a5107124563e99004921f1f4c65b490b80323292482d703195d22ae00c8ca690735bbc65347ef9896005469a41a5915606943bcc4a72ae5101612c845910710f2602183c9080906963bc81a50086007c00d87ef1ca1240e194814a91f3356c46b8d5c8ef3069402187ef034a010c3bc852706725a3c00f801b0a0e1f5cae8825311ab1b8c9d548cd8fae1b8c0c048ab834a010c3f788ab118e0ce400f801b1a7a604428348c7803e138a422c84529323bfa422ceff108a3552455c1a50a4e568cb47489f8672585c47345078fa639620d2c1a5002e22ac437804702c6141c00d8c732b961b0404596f88a0f006c283889e91571de40d280172dd2149c19c88ef003631ac63d95730566120c90c45478fa63a0a0d2c8790a8e22440ed80172dce51f435986b52366477c0ed801b18d60acc0d2815f043d21e600b801b188d21be00f96e28b1321e4c344547803e149c19c88ab10de16244778017189e317c129934b0a8e316a455c8911156005c293833911de00442838b6130222dba462c7731a5522ae448801f0a4e0ce400b8ce5302223bc68145478a4e0ce41e18546914f144c95c48a5a1564394ae990e28ef304043bc48a3802e006c44fc01116ad22560ad93549123005cb74488b8a4e621a433c01f10cd21be00b8c4c90cf005c67e48659c86351442cce3130223a0a422c1db07fd210620792af02111de600f801b0ef21b123f7c3c508091fae0be85130ea91de629395a31c991dce0db885a8dfb1bf488945478ae6151c30646fda30e433cc088db48d8b005c3f5461f802e33ea2dac011181d165e00b8cea8adb005cb7f4503802e3362280c01f002e334a238d67122ed11ae00b8cd4872b005c3f74349802e343a10dc36924920e520f0c44f037f5a7c04f4155a6b20d32076c01b02a9019e076806703c2086c43681bf1146036210dc46b01d9079e228946083c32114076cf331e6a019c7a3886d0a3203b40c9c2b529ce034ea1091b480cf227c479886d00ce228c0698f451ed63df47dd80d9856a1fea069c0d300ce21b4451889f01da03640c9821b03c2079c3b686e3257221620f3c90300ba079a0f0c06701a6036443680ed113e064c10d88a3069212340f0434980ba187c6fb800f178d086e2038f351e8e55a4a8f953b1d21064e7998f6d1eb63a54229825528c61cfc37188370439036603380d310da228c07680d90a0615b40c981e7069246bc3b691b30dc611c415a939104363a821a4c06710da228c06980d90a06064c2b680ed03ce165c1a485008b2f3a74bcb86d28693227c43680ed03ce15f421e834906d216d415a965f032217ccbf04501913e019c06980d90a06064c3bc88c683cf3ddc7b88e9708b21374a1f871106ea0d743628bb707aa358c0f591c51199064e2b6806710da228c06980d90a06227c076805d0b2e231c0c98841056a47b40f34193913e03b42be843d06920da42da82b52cbe14040c997e08b6b3e6475289151bed165e5db800f1bc915b6033886d1146034c06c8503113e03b45a6856d0b2e16d40f085cb887246aa0f0c63503a2006c0f081be8b6b3e94bcb91ec8b2f07342da456d88d6140e79a8f472f563a4206cc06701a621b4451889f01da3ccc7b18f5b1d2a095406c8f5f08b2140c2cb94430691140e02e88a681b3095479988a3039a5fa47b440d390da019c451889f01a63eec13e80d31ed6019c4368f45114603b47d385030b963eda069c0d300ce03b443688a301b215b48d7876d23661b8c0df86fd0436224237ecf7b0b9746bc3b681bf23661b8c235821b845e0ad4a3f9421043515b679a8f471e8655a43b691b50dc607440b9824110c903664228f3281a7019c069886d114603642b684dd242206fca31844f115515b606c88a50a07227c2be80a52f910366069806701da21b479c8f331e6a3d1c06c848f089e1f7c97496ab1ac1036644f80bf066a3cf4ba4890a81a7227c06980d900ce21b445185030b9606fa06cc06710da228c44f80ed0dfa15b43b980d92f2e) (q (ReplayFast.packedGroup 6 0x393c47287d31ce239cca1195d2842f085c00f801b00222dcc69f867b1a79085e008804b01da252c00f80090036085c5a683c9105e3074b9d95c7026e094422180cf11ca4ad48aa86db293d20be5a680092c4624ac286882e8793211487f42178036005c4a693b3042e0f246134217803600245c787251656085c1d78423116623ba4a6cc0b21f644346738725165619bc1d784232d3644424a5c01b12962d3472e494b9c9e18548b58085223125266988d3b2cb235124a3c01b1a8125166a48d4523ee34c24a1c1db0a320accb2a947c9283004460d493f9c6238a48fb88cb1c6924f671496051c55220e19d87d280a7116412c94e880971b3c00d80531a86014c02588829137113c07784ee91070044960404b9136014c0768883009524ce288827a922f351c4428d309107582400d8017110624564528d3891070cd462a8d9105661fec6dc88830fa6113c6dd48bd8cf61c945958217075e108c2bf88e911671434bff48a58a320acc3fd489b80a61912062d1cf23b2492c90783f507ba46e4062835b088a4afa025c0530036007c07e889b114a03b469f8d390096351c01088f31a9522966d2981b1b1d226e029801b01da35023f5c511258d102e09b96a8879319ec72f405380a6004400d8b930792014c00d801f01da3944735840b07be1fac0ed8519056606ac92086c3075e468c392947d1ced2256291833511d22394337857f21c2217c8ef88a4881703b400d80530792007c7288e6b066a209c0ed851930220acc0d586c3234651f43e9917b0cf646721e4c053079203b4b19882703b60b1c3f1851903b60f7c20547e38d6e1b243f192ca8fd7014c41347e382b64a2a205c67900f604148da43c980a6004407e80ed0816303c07687e30036209c72f85190cf6012c73b83c91cf11f8e8b590d50cf6012c8c487eb2315102e00f8163228e42ec20585190ecb2254926405380a61f8c24882c707be48bc0768765003623cc71b42c787be076c163489784a6006c7368dd12cb2491cb4e47e381da014c3b2801b10ca1f8cc0885231ce615fc15688c91ce259c47374865803603b471f47e380361f8a405c01b1c591f8e0768e2c8ecb006c00f87e30d360f7c2488e2903b61d923f1c01f02c643f4852880b07be1244163c2c72eee056c38f91a325951e561ef94ec8d37006cb184671802214ce00d8b9a8a5b12345c542178922005c3928b2b075e108cbff840f0a2203bc688866f230903be39f86e30e6e468c9cb815d2645014e3388011003603b410b80ef066e14b446587d30d36014c28c87f110c9014e02985331809014e29980530a82300a299c0fd0a651a6ec0d80fd17ea14ce02588968a5b03bc24885230036007c296857f0ca238ec71481db0a320acc9f992430fe21e5412083d51dfa56dc2b0452d803e1f8c29990c3217a05f42a0852d09964302299c01f0a32604445940ef8a46006c00f8e4d0d3616ac2bf82ad0a9614cc07785190fe24604b38917e81df124457a8b412196433c86691f710be14448f3873b241e47641fa84ef084e0f84077469b803614cc715851930221fc48c14533a21e22f485342178ce2148c0088217066e1a6c42288e90a6619ecb0d857f075e108c37997ff0ae61df2422c3370a4620be34d88ef0022007c3f1882f17ee6044610482f8922571c49584430a32104486090c311361cfa3f1c01f0dfb606c85242178a46004400d8017003e393447488cb0afe1bf43f1822f042e108c5958bf9302230b210bc4912bc6103c90182168fc7339c8538c0b222a19bc01091108ce303b442283370fa603b44178845003e006c72788cb01fa38b449f86713022465cb3891928ce344743f18670908b007c89c90c711e624ca417c5230022005c00f80fd01da20bc49e83370d36211448b867b17792116008801f21fa24548a6857f2ce2062c422493d8a4644e449e8932927f004400d8b9100970cd41c0800b298e012a499d1733022442a495c38327bd245e48b85330cf60f445b349179a0e19bc6124915a1fa60448a747b380221eca46ac01b1c5522f628c87f091671fc48ae4897a50e349a296d0b70a5a42fa42ec381298d21168b78c330cf6452a417d0c717f619ec85c43f3848205ac0e883f30ac11d5629188e88e2714444594671a2365e1c8544597917a5392266c3370015126600f90b8852315fc4644217a14e433cae990d081db1c2407641a580020f04a70413f906640a2076c13f01da069429395a30dbd069609f890501db03b414880ed0ef203b40d2813f0a4e007c7c28017042e325a076c49901da15c40d280a7008653841e28896893304fc0d280ed09320e7c1e2859a8933149c00f95a31f090f260be875481db04fc076839f0792126400b8c56893304fc00f80ed099a12641cf83c90a4e0ce40ed801719f60f0c69083ff0d86468c5b688ef1a4913361cf83c90a0512661cf83c90b2d03b60d280ec8793029caa4413f90ba0a4424c813f105e21741cf83c503ee0f541e48fd51ae63f9c0ed8b291229126609f882f10ba0e7c1e2892b07932464417413f905e21741e4891705220e7c1e281f707aa5e340218527071e17dc0b1893f003e1c4c46a884508a20944a76893329d213340ed813f0ce2126246acee91016440cb0e938107fd1c4e76b90a508a2094441e88d50e2524fe19c88d0922f20bc42e839f078a) (ReplayFast.packedGroup 6 0x22f636780390a5a150442288bd12c622f400f801122765ee460e48bd92d22d3400d8011117a2e3a4b4c6150022229485b97b917ed21162968039108a02944b4968e908b21143564969802e006c0088c6b12ca2e2a4b3cc73172625961c2958e92c72d3458d4961a21a029477548758e861cdcb96484592c221d42a0852d0402146400d92b9108921d643a89618f9614b24afc011185121d65a692948f971854b4445418a5a002407685410f9621d24a1c01b1ce121d636787d3231d1f2e2a088650a5a03b43e5887510160acc00b801b002231c44a191fc8f97150407686cf0f951506432895f0a5a002407686150a8225845a689632c6e1f4c8cb8f9d2a7239ca4b1c0090c2a258440587d3232e59c40088017232630dc3378d1c92c31f4c8a7454190ca257c296803901da15045a696372846141cae982808a83094c2d58615229a42e41178541002e0044a2d817519f2306c289966b2296121cac5495fb03214b23e5c01f228d14b6367852c8bc70cf45d18451280e005c5af85e307a21df42bf87cb1809257600d87ff171d22d602283e48fc70cd446e452d80721f8c02283e52d1e006c00f803901da39447278e29002e006c00f88850a321fec3e591af053e396445a91b30e4206dc94581d10a5922d672a88b51cb1256e88686d519d5256685386d519a1255ebdc8e4c910b2214726495598f257cc635494fabe6348a4a4c011185d251e00b8ce88bb74ee42ed8f152f3e463a3f1c0ed00ce251c3f18039114a006c00b801f0c3d251e00d8017003e22ce076885d00710bb623a82ed2e2521de2bd8876912f113c97948858daa31b2438ce4d0ed231ba42ece4f0ed231c23f1c0390cf7007c00b801b1c761da4635461f9c521da463445e38eaa2fda266d0c30ed2338201cc0ed0072019c26685e30c3e251c05182cf0a32006c90389488c3f178c076803900ce133405180a7003e005c00d8011188e350c6988d4116e634f433d8b2b08a2245c21197648bc703b401c8067099a029c30f85e3003e006c3f18e511c8222cc076803900ce133430f85e30fc6029c41347e381461f8c44b88710022006c00f804d110a21743b98e6e8fc7006c00f80a31c4e24fc6e445e38c3e03b401c8067099a029c00f801b00221f8c728972117262d34392866f1cbe0ebc2f18e788fc7028c3f18897169a21c4442c01b1cba1dcc44248978036007c44b47e38146007c00d80110fc638a45a6880b1c560f7c6e4825108a2587441e870f02ba524a3f1ce3b1c7e2e2c5a687250cde38f41d785e31c89187e076803900ce1334051861f002e006c30b8c6b18e231d4128817d26d21464634461f8c3e2d34076801700361f8c637461f81da00e403384cd014e253c00f861e929f1854b7144cd81da00e403384cd129e237cb0441a38a321fec92692f926d208640d191ef2cd9253e266887891670cd400d887111a239ac7368dd1095610f48fb8e70899b22cc076803900ce133407688df0036005c3f1cc690036005c3f18c70910b39bc4428dd0899b253c00d80ed0072019c4aa88710999255600d801710e231c24a9c1672495253e45980ed0072019c46f8890928b148c15644cd808213324a1c5130d9e30bc337918a8fc7076c28c85d90fc5233600b8cd69167006c00f80ed118e225e3b285191c9d21c628c876583b61d923e5c44f04a621c233dcb730cf634fa266c4cd1cb9062e2bf818a8f47433c04f90cc8a5b148c32887a32de111de19a88cc880b146403b439987be15cc0ed851928661b0c38f81a70f960e621f2c335001506e6227847680ef4bf43fb405380821332025c011181900e6076804b0012085c02984070b0602942968405003e006c44b8039129234f44a286b707ca093c21e871123a6351c1d782570a22507201cc011003600241ef81b912865cf412881370816596435b87110cf21a1494e80772ab60da404880e900721f4c5cd41b987be00240dc840b0a8d225e00d8947112e1f4c73944058012006c71f8d3b1c865d341ef817d080a20ba163ce531cc212345ca4053842e012c07688b30a5a014c163894b80362452163c0110036014c00483df058e252c4a1973d04a204dcb2c840b0d6e1c4433c8685253a01dcaad8369012203a401c87d3187925362ec86b692970f7c00481b908162532163c01b0922226c16388598012252a029c01f0036014c6a18e3b108a113c2c98d8c80a7006c00483df00a60f7c00d8491245e2112296c52d01da012c10b88b30096085c00f8011129e2164452817d12a121666d98dab091a2dea296c0ed0096085c459852d10b205f44a1895180121f4cc0c801b1c6e150471a4859803600243e988588a5b004400d801f1c7a14b471d494f9b3636642468b76929b1f4c8ce494b8fa638da459c01b1c7e217e00d80091cda1f4c0be8e7330321504738485d98e2393c42e8b90879359bc8e042178d9e012c0768217079222cc00d8d4300362454004885f0fa6368a42fc491089e48bc27783d50e6e1cec8dc930706b60da43dd885f1b3d22ce1e489468a0f508c99143c981fa006c1e485071166599c00488e51cf657ccb9e48b38a0e0f7c00d800900a75d3409b80530fa644a2283c3df0022006c00b801f0012124491785070fa648945cd8c7b0cde3a22283c0090a0d2116004882f8fa639221e4c01b1cd6006c00f80091c7e))) (q (ReplayFast.packedGroup 6 0x4deca4b872303a2477c2a6438d88c2206438d4289814e0a22180c22d0ad50a2624f9556844f12548ec417f871a492a09fc039027e3f6a056c25328b647849a1843126d208ac1138301099e05fc056413f851200e428c8fed07ce35e409f8481866e1f4a1f3c03905120cdc9dc8443123600e47f685190512094c9a18021204e132c812428980721b7c01c8fed201623cc81482891fb50f5e3f59024851300e428c82891af225345b6428984a603b4144920900cd0a2645a8037807203b401b901701da00e47f583d71c05068e0588e02833b03b401c8fea81671e4c2774037806e02cc042819d001200e43e99819034637fc7068e0b091a094c2eb8b850eea0da4a2041a3b03200243e98039001e068c2468bdd00fa2f6a0cec0370166021401c8e051ffa03be007848d17a902ce01b80b3001200e43e9819d01de380470682892cb903be01c8037016600243e9819d0c2a0f9c077888b05123fe2077c037016600e400487d3033a0f9c0779873284e141c39b80bd30d103be01b80b301de0a26a13844f051103be01c80ef1aea1036c088fd687cf00243e9861500725f7c802849104f60b5628c8fe285131cdc277419d8c2a02fc128837708de067401180b11c0238346ff94270e6e0944283942323e60b442c4870f0d061e441f3938d0b6e0a2424092fa81633624980840d0162577a0cec163017e08d41bb825109d606744fe8183013a2f445ee8d89284e60a2059c03901665d2401c803700121f4c81482d53022209a16ac037007200243e9902904a6148c702801d1ffa0054657800f17aa35e404c88270a320acc01086f9204a06b41e88718816700dc05f82510072381400e8ffd201600240b187d3205211bc11a84590aa23624813843f157100de01b80390a5a18546fe8fe7091a1baa01bc52d0bd600dc01c964f0c2a3f9c00487d31fea113c2c98fd2806f14b42f59757007237f422880bf001217dc0b187d31fea08d423780370fee0f7c38794750d0602cc1f3403784b237f400a8ca7001e2f3422880bf1ae20b543a1809902ea1cdcb12803730d20a5405e8a7e8bd700e47f4452d80723fb21ebc009007203b43e99819203e01f480e43c986a212f403241a38c2a002401c87d33032401403e900281df00240008039124a094c2a38fd681771c3c8dc86830df500e601c80ef0a5a0f5c00d8017003e394c2b78c74807303b40778039003e005c00d8e6b1c9e15bc63840398022006c00b801f0bd603bc01c80bb11c20f2407e817d0e8a028c8fb8b931ca231cc73d958f06d20e0472f9335128a39f205dc1a30dca03b4033801b002e007c01c833b086e187c1f288e7017625520d1c6e501da019c2f580ef003618fc0d1973c8c7f006c00b801f0c7e38a42b78c688c7f146431f46e58bd603bc00d81a31c5d18fe12896590d661ad48d991df2cc2057c18946378566019a2f5c0ef002e006cb478e410ade31aa298c8e719c911ee66c8769217510de4738c6c879331cc3b48e508727007c85d42c791ce339a0bdd1191dda21ac88540ef88f617ac1e4825101de11440bd817d072505ee23d85eb079203bc31f852d007217dc0bd843704a201b43a182d50db64eaa0bdc8a510ea14c2077c5eb079211ec31f852d007201b407782510c2a05ec0be801b26d2146449f417b8bee10dc30a82d502f6006c16340ef8bd60f2423d863f0a5a00e400082510a8e1244077853102fa47dcb2c93690d6e14443d1454789220acc9f98af30dca5e22298c009117903be22980ef082110de00d80090a8d0f262f5863f0c6e006c21b42d588a614c416a83c8886f185400485f7086e20ba31bc52d0c6d17ae2f5817d0f9611ec31f883d0346006cb9a483d914a25423d1d2110822103c221842327721e8a2f5c7cb08f618fc29685eb0036229471847cb88f618fc3e5801b1c4e598c3aec51909af124413d447b90ca18fc076852d10bd10de0be825908a6470429883c92baa1adc26b868524221efc066840d0eba11ec21b4393acb20e4c9b4463f907a0cf431f8039002e006c459885d0346187a42ec8b3002e20f419a863f0a5a00e4076885d114a22d403348b38036005c41e833d116522f63e990ea907b006c00f863f0a5a03b434d93d3034638a21c9c83d07261ada0d1c17d0345226e6639270912b239c68b485d91ce336a42cc337111d211604c96248c7f005c42c88950c7e05f4422968f0a3200e43b4885d12a633ca44ad68f007222163b48871802e334231fd68f0a5a00e43b4863e90bb146495c4859ad1e03b401c8017067a006c42e4845908a216401c86d50022006c00b803916ae0e0418e48598036005c00f88710071211601c801f002e006c44245e3a41e124403345419cbe0214728452d908a1504296803901da005c00d801112c6178c42c88a500ce029c051896690b3178c4b180110036005c2a08c690d9e22545fe45e392c6004400d8017108a1504296803901da178c28c88a500ce216412893ac90b3002400096bf2fae02641c288ec8bc7258c008801b002e22f442285410a5a00e4076885900ce028c2f1896518d1216600d889b10b1258e00d801f108a150429680ed12ba019c0518dcd1c52094428c93ac92bb006c00f88a51c51255e99581dc917b14b401c80ed117a019c0518957169a005c00d801112ba259463749578072007c00d89572c45) (q (ReplayFast.packedGroup 6 0x539c7ec4951820225424a9c01118692546476805f129b1234b1749458a2e526a49fc0171a3d24f628b80d8924b1d9c2794903aef2401a47bc0530f9523b602f88ed02021b92476c05f02021a6a471c01b1bb922f600d8e749167005c67a48a3845a2082445c581030d21d600d8d4c90cf007cb72482f8dc657c240ec5170325202600f84e68ffb004461c47cbae1a33e400b8ffa8eff361c01c8d768e2f3ac401c8ec68e0357747fd46e5ae123fea366cda7003e35da34fcddd00363af234ec4950d991a66c2b83648bf315445c580111bf9154600d86ea83ff07fc63343c791460f1a267c4cf003608c47e644cf9bf208bc710405f8d9e017a230d61108bd0f861f0801f0e01117eba78eac86cb138c7ea42ab9f82005c65f41598a22146485f405f866e017c22f858108321a7496d818707aa14340538581071e019c0ac96a10efe139c8034159803e00749f5877f1c1d052ea2c85f880eb588403a405f80be0564b02814b2c15056602f80f702b2052e02f838f06a6133cb02814b0aa213cc46c80670d3e146415593eb2d410aae0ed82b30cc2090440e813514260f54971414b80be1184b0280a5071e0d4c1b292db07aa1a6446c806702960384a22816f03a21a7ca4b82ab1fee007c884469fb0ae59e449e4699ac0a13ce16e970b09e631b22a8d6050279133e02f80f700be0e3c35e88d900ce133ca1b849f0aa217e4c089005002230822fcc6e517ed154600f801317ba60445e544cf871e017c35e88d900ce1184a2c880d08664b6c0a583d5103a133c1208550899f133c803405f8bf2123402f4629a3a6162202fc05f2b1a017cb0445f980be17be2f792c116e917be008800f1a69177e64080151b8d177676b80131745172e2e5800f002a2d622e5cb81001a31822d6d1070026305229fcbe3001e384a24fd459086730240078e3a8697003c71141ff801a2e1a0a3c0190d1d03ee38b800f0026396202fc05f03fe0e3c0a3834b1d7a3aec28a87db01f65eb403343d9ac5a2e7a1a5c01f0022005c1ec8515190e2ebc1a58f0487b3006c9e48dda828f051c7538ebd0a2a064c75441478036377428a801b028e0f641a5861687b300445d08193093d051e00d975e81f7238cb6540ada9564012045d863200d017e02f81cd169a03ec04580ad1fee3fd47f78ff30a2a09649a193690886060caa78bcc815b2d3400896ed0696305460b882f1821022e0e68b4d0116051c59a903f207a40cc40c80ac828f2d34128851510225b2c1a58fdd0d3e2f2a045c1cd169a0044045834b028e31048fb8c42828f094428a93ac8117006c00b8163011503ee02f81cd169a03ec1ec8fbf1fee3fd47f78ff30a2a1f2c7e981d1236a051cab443d98022006cb76834b171503ee02f81cd169a03ec40c83d91fa22cd47f2903f207a40cc12a87fd0f9646bcafa843123c2516c0e891b308ae1f240fd928a87b30e3c1ec8fcf1fc61e6c1a588e30c6a019c0e884950bf10f661c78255049a019c0a3c8e30b960f1a07dc05f039a004400b801b01f631f41a58c4504aa051a1a5c3810695051e6038c430a325fa207dc01b002e004402f838f01f631ec4718067047e051c09b82b7092a273c259871a81f70e3c12a824d00ce029c46f848d16ad017e02f80fb2d420f6480388111fa90f6642e84e3102220cc8b440fb80be007c00e8dfd003a007c40c80fb106637ea126c13703230adc43a405f871e06449f591091fce145400b8ce511c6019c4068137092a017a0c8c337032204f4126857d111e0f6412a83e18a7e40121ecc85d071e0f848038fd520020ad490086f90dc20f6440443e190ba0e3c00d83e111c6019c40681372f12125472d43e1802e0d8c67f8d05036e514a126c38f049a40148b490c322ca005c15a91e91a061b841ecc8e30d2e019c24a9804849b09541ec88e306c60934a73900687b309541c78067047e051c40681372722272c36d951708664ad44ea89d10b5a033a126c01710ba1af42808d052f860ad4126815b0df109361ec90071ffe093480143d9802e219c6828d01049b14543fe4191871e007c00c888b0a3204f40c88157049a109403381372f521b4c81f9037092a1a62126c19319710646a2c97c30a32007c1c788b300ce08fc0a382ab026e5ea40c885ef13a2197445e8b31207e40ec81883e7092a49d42ef85dd07b20f84bc485f90c5209340ea8702917b0954bc48495207a175c81948b3884a5c2a445c01f071e0d8c7de8fe51fc6109412a8067026e5ea443ac4952f11219612a87fc90bf0ad48fe46f38ae61bca17ed0af0afa223a168c1f505fa09fe168827f12ad1bee75d86fb1d6d217628c8515218920f628a90ec905f096428a93b09033146428a8fe4871b144428a903881f73aec81f88111fc503de05284612c0a0e3402b80f7120603ea3f5c33303c61f1233fc3690cfd052e131814a8f9705cc0b7824102ea1ff23dec5190a2a414a3d1d107004242923c9c0211af91dfe24a937b056e1c8c8ef87a72b711dd628c851521691d0e265906e8e330f549bd46fb80423aa2372c00f1c51134e269830a8c7f222cba44159a8b205622f5c3c32dbd055e19d815680070cec00145b7867623da2c9c51f2e25162628a97be8777145c1dd4141829e05022b5c3290efd15463de937a8a5b08b470a450784aa5a12267c0111845127e0088ba287cf) (ReplayFast.packedGroup 6 0x41b48398d270a221d0c838822f280a542a20bc25f0be65e740018417218208bc86190bd00a3175c0284417866e15ec4478d270a225a521e6c3cd074e000c1f69023027e3f1c4b78fda87db007c1e640518882014411e8aa0879b000c02f8ffd22ae43fc1f6836b07990fb60019153077b008485d413780064f041f6813727d6606c064801f1d5104de1f683bd00065ab40019683000617dc00f9027205235e45929023026e14647ed4137826e09543c0845724962194218945b23c219d40fac1f50f910fb61de800307da1bf487f43ed87da349c28c8ed70922105c21990051ffe35cc2298782886742f430090c2882f36bc2d0916487db000c7fe83cda2aa57cc85d43bd8a4621da1d3c0032d59017e83580391ff9000e02f886b00be5e440014367a042437c8cc971d1a3d05c60bc97f902e10c7e24a82b92aa10bfea248fca85fb00e47ea413182620472013c517004d09fe080859e8493005c679417b8eda48f412c91c111324cea0a5ce3f003a43f208dd4f70bf103ee00f8ebc8143006c6e3400380be000c07d80a10ffe5ee42d640a181f6000c02f80a10ffe5ee477480131749028607d80030236017c3ff97b9086623b400180fb12e209240a5805f0ffe5ee41f8817b02361564219805f2f7209fc02f93b908860fc412c87f326d24cec343923d02ea17541b3850503a24964050427f8026305a0a5c971000603ec0a54249829600e45a68fe728b25ee402f414b969a017cbdc932e81f7017c00187ff2f7203ec001811b00be1ffcbdc814b04920fc4367817b0bba156447091fd056a0acc75242498296017c00187ff07e2046c367817b0ab2092402f806d11c2105a124c11b0d9e156402f93b9088601b457a827e8297017c00197b90ffe25c44b9805f00065ee43ff897102963b0c0098ba082f7531418f84348297000c02f93b908865ee408d897104aa052c367817b211e2fa490086db256a603c70c417b80be5ee43ff83f111c2146412a883127224f0c37086dd03a2474ca62817b00262fcc5d985c717d905ee7a6907520de1254a5185888297017cbdc87ff0295046e02f83ed310e073c26f83a68007017c001811b1daa1b3c4708ef7080e017c1a9810102f614641f88e9704923ba415c8495236a4e948d881d1077a3bc208dc05f11c2046a0e6c5190a2e448a0bfd1012686441208dc0030202017c1f8811b0d9e09240bf8f7d220e448489b8519057212548f8876d274a1e9c33383bb226105fe4b8805f07e20404001811b0d9e09240e6817f2246145c046417f92e2017c1f881010006046c3678249039a1464046c2592772110c1f8817f23e21db428e86830f2248f406785b906ce04d432481d1011a157c2788576839b41547a5905920ca14648f8876d057212543d38667274a0eec82f417f84b247c43b68791247a59dc2d7411b8006017c9dc8443020225c419b9041215a42cc8548f5b04b21b3c85a82490eea12548529343274a0bf4858400380061b3c0e6811b02fe25ac02f93b9088604041f8840706a60bfc2ed8f2f1d463cb428c82b7092a25143d291b103a23ca41dec64926910bfe12982ff29ce3c7217fc5190a0d05fe02f88e10d9e000c080817f05fe146428b919a85ff05fc08d82510d9e17b4001417f8236000c02f93b9088604041f8817f0a1a146417f82b310d905fe001811b0d9e073402f93b9088605fa124c05f063a0fc41c084390ade1aec000824906a2137c1e6881282ff09448fe94e726760acc2e1411b80be238436781cd0006017c9dc8443063a0da408083f112e220c408d8e931d8e3b3c76984950f4a05fc28e8ecc8237017c08d90a109a23f3a08dc831020209549c8811b12ad0736144897100061b3c08083370afa223c2ac83bd039a017c20383530c3247c48ef86d30bb63c0c7978ea30ec63ca2369c2530302480475246198202156403684168bdb4784a7382b31f75105e128833723c2539c159880d1052006490d8416877b073402f88e1029217b4839801900260ef22f6c8310da5171e1da85888a0f094c8fe82b3116d05fe0808ed11d963b1c767851902fd1346080908d0a323d5cb8e8011077b33343738bf08007017c470800285ff09441de87310cc1000e02f93b9088604044b886cf05fe141c0018edb1dc63b9476f983304a64d0a001c9710202017c9dc8443046a1b3c17f85070bda0cdc12880030872171c7b590f909a24c0a2e3c05f15ea01b413f84d189a21562001c25100063dac87c85c721b9000e57a844300da09fc001883d21ad000e128823f15ea110c036827f0a1a000c30c85d71552239c421465d90323f6230cc61921b5141e823904f1d7e412c82887bd2be90bfe02f8af52772110c080806d066e15f444785590a0e0bfc74a8ee52f5a3b9a17fc25104fe3dac87c968521e109fe12891fd26764da426e945b2496197434291a3019e05ac17f81f504fd141e8298ebf1e924144283904c92eb0acc37f497397e2004c839497180be0fc4a84812b0d9e07aca8b934892df1464072496d84de051408f496b91c2017a4b4c29f01a5259e470806681a7034c8f0496582ee3f4a4b1c0191915255e82394e7211d2546bba8e6e8a9b07442a648ed8026303220cd7d320d103de9448bd280bf254407b810111da017c20c901e81ef23b440b895111da017c36780f720423fac758825512ab)))) (q (q (ReplayFast.packedGroup 6 0x170e000819e8b831f8479945af8ed25b2a2cacfeb0b2a3efa2d6d61f06a20da4211959506b516562ca80ed1fee145c7e943d387a63ffa2d4cdfb003a3f522cac5951fd116864738caa8b2b3fac2ca85a11fce18543b388aa8b4337f426e8711002a329c96685c08b2b3efc7f693ed235e46cc2ca8d710ce620e22cac0ed1fee14941e08f352fe23f4a1e0c3c1291d15de00a8c4a8abf383c2aac015197115365e5800f1bf5142ea488fd489a3003465543cfa4222422048c09125ad017e1c7805f09a2142c40083c700820f3ca77450b85fa0e3c28544bf897e16a2299c44324a50e6e5a4839a844b0044112838f00be14ca282c1b50765089600884d1044a146400d838f00be2e22112c01b067a0bf41c7805f249613748f892b52422477c282827b09225f5c12a8453250a4f84a2d82250199141600d838f00be14145c4450b9a4e019a282c38f00be229425bc4b700cd13ee0108e5889d70114973896c89a30e3c02f9620896f237c1e3438387062f52216c4b702290fb600b8b68874f239481342fd80060bf4702838f00be589a17ec011071e017c17e4383801e381217ec0032c5104aec12812a80a3123417e805102f60e0630a96a080a30144268806685fb05ec00190ff02f60e9a0a5c42f029505ee246817a839f005c00d8c7082f7014402f886d000605ec7fd808511ed05ee02f869a82e360ec85c41298a320e041a6834f08460ebc6b2405f891a0144216805e811b23d4033405f80be05c4094808d02f613cc1f6833711a223d417e8dff1ffe3ab4ae381cf04a2110c9d492a320050bf61f684fb2b8e073c22183d529fa139a0bdc05f10ba13cc0b8808d0006017c094833711a205ec0b18ffd1ca20934b21417ba3e2477c0bd8fff22ba394c116932282f747c439d95c7070622e4221916902f63c12046c05f02e204a442e83ed09e6137492591a3066e23440468555200d0236b2c974e80bf04a417e808d00720cdc7ff87d32b8e110c001816300be00e419b900504a60084800819b0a16400a046c2fd02e204a419b87d30a3200e480284eb066e20cc6b9808d11ba3ab217ec2fd025105c60288066825305c4094850500320cdc001808511ea1a3a282c05102e2499a094c171025112060da81a888af0ad48ee417180a205c4216c0670006021419b88f52e150f4e00c8cb084ff10b4ade41718a0a0144033827f02e20d9428c84810326401a1b5c54d005105c61b2848109e60104097836b07a60194034809b038e05c40bc95f686d7139c28c848f056a529c36481a9003606dc72a427f8a0a014403380032f860d9428c855f200a3ffc13f851908ae064c800836b200d157eb71851900060cdc468855f200a3ffc756827f08a60954a32900700420dac800455f866e23d446884fb0a32157cc0c801b0326396a2afc3e108c21804376427f84fe400a282c00307da0cdc0288067010a23d4b8044f1894a5bc2268c33711ea13ca22bcfd5200a064c010900684ff0df46ff814b84621eda09fc64d1f890146246813f00a2052a10bce03002a32b209fc457042e014413f84f10a0a157c28b813f2042134424086e1203e4844c0893372f7a1b32282c55f0a26145c028850510b2406a2afc0511fb113c609f805108ae085c13f8003010a03f401c8559047e2164c1d82b30a2e13c48cd8579060208f42209889150d13c628b80393022365c36a893e84ff42e413f80391ff5085e22b850d027e014427880c9003e3f6428b85131d62085c7e2450795d6087a10bc25f2042406c13187eb0c76085c3e54505a04215ec55644f18a1a41a485c8ffb28da09fc159857b0afe45348a797c3045e47a48a486d90bae1d6cba1859488af0144001833709e2141428380850eda199c22b450789e201447fd450589e201447ec80e51f8913c600f805101fa13c485c803911f913c600f805120d2039485c44d180a23f64af88e0288af3f643e582b3248a239c366413f891a04fa219d1fd056e46421f8c0171a2904fe0018051228e007c80b4051891a0142044c13f0072408a028c0510866022437e8d270c2a0d4c28c84568113014421980fd000643fc00c93b907e2000c19b835312b633ac00080990111115e00c8958889300fc25984b72efd10ce219805100065df422480850daa349c28c83628893349c28c885d05fa410a21ac5190a224382219c05100060fb404286d500065c021e6c015199d04de1da81db2481014609b8051079a608cc3243cd80065a62126d7ed04723b2210bc1c507a6152209bc051042e0fb41e683ed026e401c6b98fc10a2a0adc1268ead08664014a6693e507aa37fc371841f017a087a219c2b70a2a47cc37193e4882f005c68243ed80061122126c2510499085e00182171ffa3f9cbce8fd4842f014409bc217026d0f36c119108842f21746934137800643fc00191590a2a036485d405189020144ae38383039e110c1ea813712564edc286851910ee5f0c0cb904d042e3f7a09bc051039e0f541c18003066e0fb47fe88e5032e5ec2028c137079a10cc0288417066e5dec21a819b27d6349c28c8fe31f7a3f847ee807d1bf510d67e58ff11afa40dcc088fde80a3105c12f80032ef610d469385191fa617cc7f18fe11fba61640284435866e15ec4478ff12f3a3f7a219c137079a007c20bc6fd082e349c28c8fd4882f12440018039082e) (q (ReplayFast.packedGroup 6 0x7ac1378517056a0dbc24786f902be068a1b7d5090482480436d91b9256a1b84908836f00365c521b7d509048211443ea951b026a108c177834f07aa2c7a137c8bd0a32006c6ee8011173a46f4a3589328347087c90a86e10846474c1cd4107884661b41a740318b46002ca848241105a041c7f498431fae40242478030820f002c2d19509048220b40d1826f1fa6041cb5395b284df03f4ab485a309265424120800b2fde09bc1b7886b1fe9068ea84824103d6019c05181a31fb23aa424788b7026a1674a7641a380ce028c0b1883124021b8490884d303460f441a884232a1a546cb9f41a38eea1144a3281a28eeb019c0518c7f002a5972269c06d0eea134a418c51710623faa3bac001056a480436d86e10dba4ad48e9877508a21f54a3280cd026a380c0758743010d1dd6b9f981f091e528c39e44d389a63fac653877507723fc2269c517056a480437c93c30dc21b7441e81f323a6484492a848f073a182ca3984d2905b00047fb90211fca40542a38e0f2f9a02c622880b08b47035c005420f80020ae433e95a90211072e0db9356810348841e2864b000212f403480650946083c41681cb0102168a49fc2b50a2e58fa499c0170223006c63e40d783d65424ab983ef2b9a044406b43bba1560bf486a43098e320eea0d9c2b90a2e124c036816309ba5e2437c884b0d2e0c240d981af2ce60422240c2b304421b748d984810a3224fa240c2b30902229468f486b8a2e53ec22783d509de4f6c43585a705c214747f8426f84de4022421c8431fd923de7f2924320411dd67fb8fd31d563fac22893d8839b1dd40e690a88cf707ac0b9c1730286033a1f2c4b300c905ce0b993fb0632033e02280872b1205ba005c12b30fa002cc2180cf201645f48648e5f221a08b415a83b3036a0f92067d87d001619ec46a80ce8cf761f400580cf3086006c73481931c79033ec219015019e3f5a1f2cd090ed2099a164c8d51fad048e3b480171a0d03ce00d8e68819f4024247950904823fa4018c2b524021b8436e91d3236649541ce873d07aa528c1dd900e8017002c413987d0016601c0678067095e048ca8482410c860ae4b1984950036390400886f9172606d40188c728017033cc3e80f300ce002c08395092abe09044628451108e56cc10041079fca3f4ca84955f048256d4754400b81e6033cc3e8067047e002ca84955f0482041c16488a50cf50b26249801b1c7e59346e84107917a229432c400b80ce61bc257951f03d65424aaf824107ca145c15c8107119e002c01f82c9002a079c6e242c9994e0b2463f43e59fee408475e82c988a2169a079c0f3104e61f406780f300ce12bc09196332a1258d416482b9092a00c42b642c9848223dc895403191ce00fc04c88cf00c600c41644123b0fa033c257951f1c0a54241208f3d20560ae411f8fed119e480447386e12dae32ba079c0cf30fa048c1f28067101603cc906884691f7113c277873f0dc609049068e3911f642d244bc01118090f9609180cf1e663f8c7f29509089e0904ad98fd2824761f4067812307c9212600d801718f517d628c8896824712bc11f950900ce09042fa85190922229444b81228beb17d40e691210fc2448a2fac2b304421b8490885f5089e4e3c45e4123a26e392415c8123119e239c67943e5819e61f4a84824107c916be01f8932820f380c758810717a600540938cac87cb019c137881907ca0dbe2a3803f06dd0f967fa87e11fed0dbe2d3844f0f3509be7f59021203e113cad940cf808a033c1f28698819f0dbc02295090b5e0f94ae2826f2abe166c00f801b08c2396c71d8451019d09be2d781eb29ee09ba067c2b50482481490084830db64ad406781351156212408f45af808a24ca1b7c04506de38141f2961886df0dbc2d78698820f1144083436fb0fa255c137955f06de3fac7fb81cd1063079c755436faa12090445a94e7011509be0f5967527ae5424022863506de09bcad2831910610dbe0228143010e119c017836e8c6b4f5c0f580452c9618d4109940092af07ac02294f71267002c19a8074824706d4091492b88a247c48de873b26fd23f685b91450b7644fa47bc01b11db39fca738e2e8603516c8f08301056a5aea45cd3fd0fa122de22892909157047c96881169133008481447938f26360237dc6fb1d61221e1be95bc90ef12343a7486ba9461ce2432d0130042403a398c69724221cc4084485d9a6a35fc6bd814b1b0121664998fca90870bf480b483d9fb232b40dd901a88ff32ac23f8122906310b427546a7a012380c02886a6905301d41e3878f2c75204e230845907c12006a388e06854f53dc15347c9884610ac04f901c8f53005463f47a5891e24ca3c1c4df0dc21ea411097d90c151e0612a969c8ec7409cbca8e048e8702645e947318172548237ecfd50c2a3f6a373d4491fbd0b9e47386bc85930b9c16446d386762372366d4871fe91aee0c9902a8d4b064c75e46a38a324b1a231c6a31c1505462318150868f0d1c707468fa0421f6c80f468d84821a921e4c3d1007e02641e4468788761c8a341cbd3203e221c80c4675878610e4a64464d8aa605ba2d6c44f078616b230cd221084654822f9c2b31e8d17b6024847681770944b068451017517765be922106d25d9a2edc00f1c1d17563468e0e8b8f00546524489884e0dc43c884892831) (ReplayFast.packedGroup 6 0x1364207873f0dc650c487a90c12cca43a21abc8a503d654241208491067a13ac22780b30822192439b8739269246e439083d506ae49841cb44cdaaee53dc32480b3112d112e005802f0a3e112c2bf986f03d654249eb849d0ca259d414bc5750b1e2cbc14b42bf857e2cbc0bc95ea8897011400581eb2a124f5c040967507ef021c10984a51155068628f95770ae653dc30785452ac6150a070c00b005e016cc3e81eb27ae59d407083f70afe61bcaaf849d0a9615cc2ba81a1024e1f2a1fbc00b00ce4f5ca8482410a5217dc141844b21b62bd486e822f2862113ca2d86db2602146c8dc9307084e0d748d383f70b71112ea84824103d60acc11086db260e004419180170896007c8a69149021e453a225c3350ed2225468d810f1a390c8eabb94f70c92135461b42838a3e15ec23a863306460b8c2a28573098903869eb950903d6002c017851f01c215fcc37849d0ca2163c035c63b00d5038602d987d089500be02d987d001607ac291802f0afe1944a7194f711d201d2017d5090482148c0f5802f00ce038424888a5050653dca718649016643c428893a5239e0ee426640b3889e02cc2dc44eb802e1332141c28300221df2141c49126de225a070c02f00ce5424120852303d60384a7b94e30c920a0c24c84c3a6960acc8c98221089e4c2a141d50904821da4466934b10ad038601780672a12090414180cfa6960044619402fa7ae54240f596750a46011404080870fa2084c1ea88ab0906112c00d80cf29ee00bc18d93fb01c24a1c22194f4819f07ac2d780ce8897020400d81eb2cea0114a8493d7010e084c45584830fa20f549178e72850700445fd410d803e250202dd87d001607ac9eb8175050605cc02d8fdd021a15fc24e86510a96158c9a486111fa904360b9800b00b63f747ec950904823f8c227810d00ce124427792050e6e0a7c9838475271a3f82086c00b27ae07acb3a817300b63f8c08695c5089504367ee817503422f2c2ba820d10f6164c7f0405baa12090429193d703d6016c2bf986f2abe1274328854b0b1e15d49a4863b2c960f5430d82bf00ce049c57987ca80b7542412082ed021a019c02d8005066a151c7fd901f20321f24b32405b8566088437091d30d2e1b6c983819b11ce120424885a70a321cf4084844f00b61be2240d01f20324074087c44f27190436ae281eb2cea54240228b2f09d6020404381150132043408784c315dd02060f5808085db542412081eb2cea148c9eb81a10c6a15d410680670aba164c1ea8af3090105cea84824103d659d40058523031e55dca62857329ee194432983d5066618ec2a281c702e60bb4033848115e63f8c3cc8fe08903407c3cc901c85075424120800b0a4607acc3e82831fb23f7c288848129c6192432891f11fc61e4426ac44f0b7112067ec8fdf0a225424120800b27ae07aca7b8bcb09023f8c2bf955f093a194427e84690b9912061858fe1119615947ea430b889e521ca2d858d26750a0ec3e800b05060d84185848109a703940334481ab8a002c29181eb2cea538c328844baa122cbc25284ea861707ac29194e30ca25424120967527ae18d4185806680b7016c65b43618a3249f2185c1a1042a15741ea8af32036144c341428383d6002cc3e94f700ea07aca7b83350ed21f4c141800d195a32dc0108cb285072f4c1418bdc84bb113c1b0408182864ff2018d4bb0665002e040803105ee002c040803104ba0c2ca84824129ce5a3a185c0d7300e44ac00d80e52fcd097600580d704ba0c2c033439b85fa2522040c0310102168c033830b0d5a002c01880810b46019ca8482410736439c86a8191856e0644110439b8102168c0188067300e0392185c031001640ac7f68fdb202e5424120920103230644370813523a61c64177408180620974356803104ba02043219807032619b2040c25d001603f4018864b010224cc185866d056a072c00b8d208617005cb7b426f856a072a12ec00b01fa00c4702902b1fda3f6c0f5950901ae097415a82412e4a0884370800f002a1be48e98bd5195e06b48e286d12769086e0288074806304ac01841af891a17e206dc011182d00c62d1800b0c2a00c406d81af21f6185485b9139228a123c26a98431c9a08b41d9821f0a0a06b43708cf723a61e840d9d7450e7906be005861509c6002c30a81af01fa3e2c257823f101a07aca848a75048206cc87e80fd0c2a5fbc2fa9106836722948a8801b036506be00586152a12019c051968904825d2c273946508a2118206dc0310b46002c30a80011ff63f9c37e8ff9200e5424120854728ca114431f40318b46036cc2180312c6e09f407940db8062168c00580db035e086c0e6864104f642a210dc00b035e5424120821b092656cc15b844f08a2088437091d32422103c2118351075e162476d955f21b9086ea84800b21be03f4bf788fb21f106be03388472a1209044058515091e06bc22888b728c604d439b873905de46e439083d504360d5a0d7c0a31189036ea8480310b46002c13780fd095e08fc0d781cd0c820c2c15c827b01525fbc06d9121089e2b2a185c64104f6448a0d7d509048201b40b182b304421b748d992550736145c24995b30cfa0f6c305844f089606bc185439baa1209040008547269612048ca83c92c5d09be03380a304de07341b7c65904fa1bba137d5090482))) (q (ReplayFast.packedGroup 6 0x6ca2d973d086a007c00b87492176132466c411b805600cc087800b00121f4cc0c95090482035c08d81550566006c37f8e6a82ab043c00580090fa6606406b81eb00ce028c45c93fb07aa4a642b9801b0e8a5f942f396af2e45046e00d80cf2696462caf9919e819f033cbf2410f801600243e998192a12090406b81eb1fb6405c813851901ca40a479e974901465c6445c8459205e0f5491c40cfae420084b8b40338056002c0678033252a3fa2019c20b2a12090400487d33032035c0f58615021e00cc08d851902aa135c88381a102fd055630a875d0f46440a08dc0d70ddd00ce004861501ae60643e9810f27ae148c0f5800100ce028c04093fb1172021c94c83d5023615cc31a80330dde0554b44411b83d6046c18d410faa1209040f58feb1fe63fd47f385190506218c7f795770c1a53dc32483d1052d033e015800b019e0b249eb81752a12090400487d33032035c30a8001021e05cc03382b32696151c110916f227245c436c801723de341c9c9801107a206b49da8c2482e7035cc0c80090fa65424120810f05020d5c02d410f80024024808854730e638041bb93a8819f002c00487d33032542412080d7019e043c0b982af00ce006c7168e37089e13bc39f86e3286238d2157c0090fa607ac00080a301024fec04392990ae618d404c889082e7606400487d3021e006c7198e371c6a5dd4185410f9fc23f8c22793a91bf5033e00580090fa66064a84824101ae07ac0b980cf0502019c15988a504421b6c98380110646006c7368e71021e39ca140d3d72a12090400487d33032035c0f58001014602049fd88b9010e4a6416083d50ae618d404c80330726108c25e82810231033ea84824100121f4c29180d703d60abc03388a50986033c32494f729c50abe9eb80090fa6148c06b81eb0c2a028c9fd9299063613fc00d94411c9e13ec72a42818906103c39c873f0e421b8cbbb821d28620a020b9c00b00121f4cc0c95090482035c00082af02e60bb417182b30a8e0884984848085c7542412081eb2cea035c9eb800100ce028c04095a51172021c1ea809900660b8c1c9c34f09e50b8e21184bd0232120c20787370e724c1c390977709010abe30a836101ca019c1578af1290e4012157c0a30df6114495c903b27523832153c615276509268e99211042b57842489412820f114426e94090e22041a101c82f0e7d02aea5c848307aa5f6a017c01b002e31da015c02f005602ac7f6402b805e00ac7ed839304923f6a015c2a703d6002c291802f04061944479802b003e0aba015c00b00560852157d4e329ee14f2101c2a730fa00bc00f95090482002c1018519055e455c010915300565fa48aa42af8a325424120800b0ed2232c45a806705661be40da894e8407080c8a342a7a7ae05d4005852303d600bcc3e900b055e127432885630ac20f544798ffd29d60a9c81142afa02e1464a848241001640a4010902500561d8a124c7690a05084e00883ec84071da41f840ab802e33ac3b4968c805f61f4005802f04060b8c01582150156442c85391130a32092487d842b0426178a10ac1eb0afe557c24e86510ae611a42e940ab805602ac0bb81eb2eba54241208519042a019c0d082af02ff113cc20817e842b1464109c1eb2cea4f5ca8480450102021c047821301670f549cc88aa8157542412081eb116a019c05590a9216242cc248844f0166104432487372aee4c1c9c690ac81571da40558519128d02ae3b488b500ce02ac248801726de33ca0d0c4910d965312015c1eb2cea4f5ca84800b0a3e15ec44786330056001410a8081010e023c1098b2f27ee186c0d0854f098a55742c942e383d6080c017987d00163fa47e98feb0a320b8c7f383f71fe622047fa955f093a3aac2b995671fdd0fde0058feb1fa614640f593d72a12027c0158423042a1b32171cfeb2a1209040f583350ed2232c3e98ff31fea218c7f7957700ba192414bc67b0166019a124c7690fdd080e017987d0016048c1018fd3110a05da101d3d703d60b8c12482030ed2005c6774249a7ae148c0f5802104920a5c32894e3032a127a124c76911e60922171c523050615fc32894e30eaa06549ce429780420aba141cff100423fd2091cfeb003e43f4055c769128d00bec3e800b005e02ac14b806703d654249eb824102ea048c01582830896542412089748507147c7eb901105662bcc11083d50db64d24a62855d0ed6194480685632872404a015c57b08ea18cc14182e3093a00ac2d24297801602ac02281eb2a124f5cb3a821501020fda10ac1eb2cea4f5ca84851f0afe61bc24e8651052d02ae017987d042a019ca848241092e11ac055955f08f23b6426a80c9216d11ae00580672a12090424b80e108d611e628c82b30a8e1be401f8478892f4024863934b22dd11ae866846b0ed21362055c4911fae403c15985a72aa2110c6558769124e3fe424b83b5026a02aa26cd77b216d0856017987d001607ac9eb967509b2127410a8b2f09e1136602d80e106af006c1ab8e2a89ab1da42354123a012048cb1e444b803e112c85b44cda27e00848a1444b8ed21b121abce630042399a070c8651fad016eb1b9008805f61f4005805b005e03842258067114a0d5c2bf986f119207acaaf849d0ae615d4b2581270a010d5e0058067114a12440f5950927ae090414184cd06ae) (q (ReplayFast.packedGroup 6 0x46cc1ff887d227d059611786150bae180477c80a31c9a3e0421782b30a0d047604286c48067040c042803302ca0ce40cd900f0a26064479c89690239064628980e482cb1d9c655893702ca05ce655805d0f8505966558339201a61440248f3905660594b6d900e82cb40441e183511252108c2eb82110a0d00ce04280330ece1bc41ca4033810a00cc3b3816500ba0e520b2c767010a0e54042876702060e3c19c98510092059400b863082cb0124293833905660d2411791e90db21d6c00b8d0b02ca1e241e18d1128f20d42019c103010a00ca046d56f0796184c2a14033ac7202340b98033078a0e7c4884173ace205ca087c3c3073d0236019866312bd0216081808d020205ec0018085021e4fbc081808d0202043c5a698190006210c0bd8337032207acbce806701461f4c11387b1275e0f64a428284844f2f5c5ee8bdb290a2e7a0f5c337203240743e9901f290a0394b9f41918a321a9a087c101043660645a6810102f6000c19b839b021e017c3e98953002230c461b948500360394b8a410f820205ec00085190a26043c0088c3302470f44a608350821f1464087410d91e61e4a046c003024604040bd808d05fa0434421408d8206048c0c8808c839b0edc1da8cb2811b04040bd83370d7a1c04bce808c8323048c080817b2c410476256839f0092130408e41238006123409182fd0202252442141238206123408081232f3a12da091c1230d4d063e118931c824700442468123129904ae28c805e8207040c8538103025625920abc051093d04ae0818fd3091a04aa081c18f02063f5c00181910df9040e0c788d50002000c08184e3091a07340088156839b000429395d901fd068630a9140831f063c7eb81a11faa248c0bd94588343063c7eb8191891a15320c7c18f11aa05ec3d9418f91aa24943c7889082e70044615415797f6048e112805f05221df206ec0810016048c05280a701ba61bc0ab81eb031e05ccb76418f8016029c0f580a5010261bc6538173824e17e20abc04d01ba005c41c412382e6055c00580dd0676219c026812282e7055c06e93ec82af03743b48131adda20e206ec0810016220c06e4123803e006c21b40dd8102002c2c0986f01ba048c05380a5067e14340f5950901ae0304120806702ae04c4405884b2696004468c81271865055e423806730de0accb1f801b18fa049c0c441238246002c04080dd0676239c0ab83632a12090406b800b0b025f2c2a585590601055ea84824129cd048e09180dc82ab007c20b412380160cec473893281bb0204c37800b03d6035caaf80dd0246029c03381311c1e175409385548263542412081908247020406e88192a12090406b800b0676239c091836329ce240a091c8b502e50376a8482412abe035c0f5986f0016101c8108fd90a2e0ad411086dd2366037400080a72e4a380c9fa80c12cc2003c3a1883c81bb035c005833b01ba239c3e540dd81ae3f6400585810ed2152c41e9280816747c415993ce81030554091838f001602040538067014a000405981cd01ba04c40f5950927f60c64177808707aa02641138932826302cc2fc40dd801602040528001016637f40f59509002a4fec6538319010e02642a840818166002c001833b01023fa400b82c68103048c1c780b3039a002c19d80810262019c473887111660ae48f8876d09ba005c0e587a70cce474c0bf8cee81030204091838f01660734005833b1fee3fd47e98fef2a124f5c098824102ea019cab4849511ce329c9dd8ff102ae3fcc8ec934306aa196a040c123071e02cc0e6800b03d6542446094f70342020403380db092a193c01f91d907aa023cad080dd0ac2137c20e4081aa1207ac383818f02460e3c05981cd010106860598123071e3fc47fb8fd3179a004c7f38769116a329c0339569092a55420c4c011173902ce059950904820684091838f001604c4033818902ae006cbda83008313156400d818923c102ce09185190501020602280810166023a140c38f0262134a0d0c123071e2064a8482410262019cbd482210dc603943f98fe482ff1254184417380ce5ea48f0413191c2002a091c15501ae1bd409180d7001604c4a8481570482006c40583010a2e39d2098c00b02e6029409180d7203e3ac40ab8255026105ce00580d702e63fac4a3833b11cd05ce09180d7001654240ab8241026205cc0bf8499003e167a0bfc01b28b608bc73841738246035ca84800b02ae09040988769116a019c0b980170fca347a0b9d30306cd04c680e90211fb2145c344412380162c5c06b800b0246029c03395090ab2090437a81311016006c9a58e6e826303947ec41238262035ca84824102461564bf48955204104c609880d712864072098c13102ab2c5c00541318262007c06b81312a1207ac0058155014a4fec19396932e9615f421e84bf049d055606b800b02aa5f2c87e41558262035c00d8e2d01ae006c2ac80e510da22d472d826f229504c606b85592a1209047f5902128d23f6206bc0d730f904ae0088bf4823701442fc400b8256002a087c01700222d9a055c4a5165e04c2019c0170fd900ae22794092496137421191b924220d3c20883690155002e01986b1006600ac005950901ae6064120810f219245ac2ff851928b5043e015800b00121f4cc0c95090482035c019810f0236439486a90e3045e) (ReplayFast.packedGroup 6 0x149c00d96872ade0f2ca2a84830c260f54be08543038e154c3e2826305060184a769156850748bc7c2840b2e7509a629385f7002e05ec019805d04d20a5c3a68282852f01742fb87670507232c140c2810506039464f4283a3e2492c072873b0f2246e464b8c9915ca3274c3491a7283e113c2eb842706e20f8ca0c428195ea33646708c8d19b6337c9b79487089e47c41fe85d7091109a6293801b002e00cc14085c30e9a09a2140c01b002e1d9c1408c7b0b5a31ca140c01b002e09a6448851318ed099e28c8e26832b223c0ca813b02de16fcac5415982b242e4289914a8457587c1e184392b55084e05388f082f717bc2fc9621030a05ea0c6c515258d06162b783c682f758840c2817b0022006c019818d298e0da43a98b88831b0f7c19a8011002e084c0c687d316be10145b7418582f600cc115817b066a061401988d104ce004400d9635173a0b2c5c0426791e6004400d8b9717120084338422b87be004400b821316d6144403b8b6f11e606363d78b7082f706140bd82272c5d05ee0c28033031a58bc008801b002e00cc292822b02f61d6413383c52c6a55e4338426796e209bc5af422b98262e5c5c485bb17390636008818d0bfa30bc61988f30a264ae461b42278092067a0c6c18d17f5083e1e8842106a1068638887910341078e024891c835f0f7c345959323b10686227941f0ace469a0c8d40f02f106361cf83c5002e2d7a0c2c5f9112606143d98011003622945c841858f66004400d967f2c4205ee1e38663172d05ce28b87fa82cb0ce4091c525030d012e2d6844f28de31da019c04b0066048c7f490151fae145c15a80d31fad048e09181010235048e032804b0246059400188430d4e0f3c36486e106d615320b2c04b1051048e02580330ba9019608080508097012c032929481bf561c13480de80bf1a548ef805e80cb012c03295a681b71efc304925f0e09019606d804b00ca00ccc2180d90245055e90884132f4d048e02588d481b700cc02580f280cb036c032804b02464ffc095c43d2441048e032804b0ece006c20181038a82185472640db8066012c03280f30246036c0958521079655bca4784831ebe20547ca8517045e0ecc08181ad0c4a5f02095c0f3084a04ac7ca40db824600cc025806508061d9c06d81572ade120c25188151f0223fc7c74157845e23f430a8b1a82573d7c1888f92824700cc025806501e620140918767014a084441086e10dba477c34b91b3309e0f2cab78483300a083c76c4123809600cc402806501e6100c3b380db23d21b8436e86972366048c1e5956f0906083c85b86152191048e06d822f11fa185414090c8821714943a641038f5647a206dc1a122f1021628b949c80cb1b14025c04b0006040402885b5003e0044032804b0202014460688ad18110196019804b0202014406d404b809600cc080881d02f604ac3fe405f8e760adc249938f04421a34085404b820205ec019801117f6301c28a805e806700cc0258fe900ca04040ab4065809600cc0d78fe88097012c01992948097012c0198011071e0144334404b80660404028804a80670214032803301c3232c9de40b58af60a62019c065010a00cc58b900a8067021403281030066402405a8f3901c2048c7fc81650ae64a640b9857f0ca21274035803183c600c20b9d45902df065443e813a82cb404429485f7201a0594809857f032251620b2c42b0a321edc8f885d70456488c3b885910c5e1eb406992b70552086425a8430824740440b2900d00ba2f4409184d082cb0cd4bc090130a324be43ad818f1c01046621184090cfe0d3a070c065010a040c01990112012146480780e111e63fe421583b52b82120c93896f10c4a0a7c1088184816b25bc80440658066021408180b53032019408c80a71635046603382b302ca034a032cba702e6019c10896370a320a9c0518001031a1b14a6383d106a212f4252806900ca06b417c83b302de0a7caf28118831b00243e9835682e71854159817300ba227428c913882e718540b9851909ba474c90882150b1505ce159800922da45c4b3891e922de1b64bc0875b22e6063c72e40b582e6040c0198085016a089c0c68519113a0a7c23a813b048253dc0e893f300ce146444e829f00ba007c27884cc831b00cc042805a823b15cc94c8307038a164a05ac173023a040c0198085044e01740ca813b29ee09040e8963d27e6019c47a84e5031a02d443e865100d605e205ac01f228244fca18928d01690636a7b9527031a121c434959a844f02145d341238082048a0b9c11d006602140818173044e0a0c21288df04cd0a0e4b78066850311c48bc422782e604740818033010a45acb1e85832f9645c4464916f2ce208762128066832319442b5819083d757e40c8c06b2ff20b343f5406b8a3e01aa0b9c08527fe040c0428033023a06444528172832358f48b68335032245bcbc083d122e60d4421188cb22e208bc30085d71e0e141c46886368323232c8b8967102e7237c03341658a322c5c8b540338a4e0214081803302ca2c5c80586151ff21d340b986f1202105ce65583390a4e1e24809800102e6067c0d2900d201e402c28993bb290a0accc394165806660640198103010a047419c85270f121d340b2870904cd059630a9141228608bc0b2913d002230640ca813b29ee09040e8821d0dba))))) (q (q (q (ReplayFast.packedGroup 6 0xcc963815900de02e60c98fd880df4b1c8104035809600cc0158353006a02e402e84030456084c06c81c52d9500d6019802b009601bc07c81c92c3e0f0c11385c306a20da421181a72a5200d406f41a7834e0754815985b1e7907560ea92290d49075628b92291d790726019802b0a4a03e43ac804b080603640e485ed038a3f947ed8fdf1fc25b1c79941c981b25b2c35d8193020e1a7a0d3cfe51fb63ccc75482b70cd503e602580f90a960f0c1a8843f0b0905be2d6879a81f300ac02580330806036407c85ed02dd03e6015804b006601bc06c852500ba0c6c20193fb03a2072402481d50f361aec29287d70cce06ac0d382b50aaa03e20eac0d90a4a3f6c48e8fe2839300ac02580d9006605be0b781c581ca3d047a38c8902f755a49dd416f81b23f947ed85c11fc5012e05c805d066a00cc01588cb0a46012c3e986cf00ae05bc131825f0fd618ec0bd81c507a215220bdc0b9006600ac0258057042e1a8cb65416f82de0f7c3518fe31fc23f74b578ea882df405c80e9019203e3ac45d4942d0e39015e01983350fa6148c02e83530806587c1e1810f0b8656ac25084bb08da05bc02b83a52ee600d4326416f87860cd43e98523094212ec1d285eb2ee615d42a981c9064e4fea025cb17005602e402e8033119617dc0bd88f3010613749258711260e05bc9638b23203a4064025901e82df00ac0b78fda81070d840418fd882f717f405c805d006600ac3038403119617dc0bd8281002a5b2c0e3c0e51bbd05eeb658513126902e60198353078e02e41e894c706a210841c540b9805602e40bd81c700664b1c07b41c7871a4084287901a82f701bc29283c7078a126cabd417387861c6a0aac52507810366b488fe50a1e3f7a05ccb1700dd020e1b085111fbd01be015838301b20f1c0268335006600ac0b9815902aa234403384af047e547cbd4817b07be47fc3328ac50e46020c34a91df0e7624ec0848221043e103c03780b904ee23dc21d86e882f705cc01580f682ab00ac06c817302b200cc0aa800f031a0f7c0bd8ebd16023aa4a7e848f056a5fecbbb846503aa1c8c39391df0cce088410f81a905ae1e720c6c02b1c0505ee1ef845129fa17520b9c403078d036601580d9070505be0159017204a23cc44c40d9806600ac1e3892d11e603641e894c72af20da480f87531fc5036601983c7125a0cd40b788d100ce00ac479817b02e6003c06c417b9fb20d84072416f80660f1c4968335005605bc1e887d306a255e4211901f1d760f7c918416f806600ac46583c7125a23cc0b78033005623cc0b9800f250e4ae4142417397b22f740108bca82df3f6480e901f1d620d8412a830a82b3206432e8517204105565ef8bd305962e7a015c155005619120aac02b2c1605541c7816f02b21094033802b129505be0aa802b003600cc0ac838f1a862454033804108ee34c448b8511020d0566015887882ab00ac00d887908063502015c01b003e00ac71d8033003600ac0aa8267258d0556015801b002e31ac2018e3e8097113c1fe8863283e16cc1b9837107c64cc2015c02b0096055434d8159084a05ba0acc4f302ab00cc0aa804b00560564212806702e60f7c00d88a50aae38e20b9c01b0b06148c2a5833f250e06ba0acc155009600cc58b818d12650556015801b02aa012c015801b0b06232c2a581cf084a019c73897371cdd012e0158033009605642cd869b07be1ebc4044159809600ac019815902e6601c9634173a322601c0c990d482b3012c00d803302b20f7c3d792c70a3238e20acc04b0056006c0aac1551cea145c71641559cea064c716404b82aa05ec015804b02b21a6c0b2816f92ba019a0b2c6510afe07aa0acc033009605642cd8699019f1464067411d823a05ba0acc02b00961a6a0aac0330056012c34d8155003e05641ef801b0d3239548ec853b0395055634d801f02aa454c1de915682ab007c0ac80cf80ee0f82025c02b003600cc19a804b019e0f44bc08155258e146471795791c6d05561e883352f0239ccabc8e6a819f00cc015804b003623cc06780d9a50e4b1a067c01b0066036471680e500ce237c06781072e29036600d895080970cd401580170066012cbc080d9039e1464448404b91e6005c0158033009603669638d1509ba176495c8d1c8097006c00b81cf0a2231da015c01b003e05ec019802b080e084c58b804b101a03643b3973b1c525acc72d971b0d0a05943c0858107c103660aa817306c5012e109835300ba08ac20180170412005c0e387fb112100ae00d801f0056012c72d80d90a2e0d9206cc01f01b20d92025c403006605ec015804b06a609a444880d9126509a602e80170a1a071c3ac961f0786089cad5842304d2145c499426999b2338c66f95b11919012e015801f0066012c43782690036007c34c87fb056a396a134c2692ade515424183d506ca145c8ac922f22d109a613485170a26458a134d0bf0a1e4312025c02b0066100c00d8017009609a407e88f12d7e041c639426984121fec66c8ce119c61f84646404b802e006c28681c70a5221240258c72838f071c66e850f19c5071e28b85131a5900ae19c85270f12149c00d8017003e00cc0e380490056166c34c8e5918da5e3448f8e54805701241cf801b002e089c1e28c77112231ec63985130055071e0bd803304d2007c279876702ca) (q (ReplayFast.packedGroup 6 0x3f0c80980c7202a039607690090a3220cc7f440c780063f0c3ed8fe880f701ec0728523023203b41b0811d018e3faa08ec0ed06c2160c291833f035d04662c18fc11f9e3f2c0108fc5067e15c40a340e580f60cec06c80e503b604147fa8ff71fe222c49aa91b504b206ecab48eab11a2329a082c0d901a503e67f394491fe1039603d80d91fa23efc7e08fcf1f960ad48d7876d23661c8437197070e264e446518fc51d4e02943b3407b867601ec06fc583111d031e419901e80f7147403d80c70b6e037c28b8fd1207e3fdc81e825316da1ad48ef902f1c1d037e2b9851d235e492c8d980df03b6034c92294331fee3facb4b956881bf46bc92a91b30ae614747e88fbf056a25140d481d1035a55dc2a2864910fd031e03d851d00061654063851702b23f44803903f2066076c129981106da3d1cb4b91b6818f01ec0018595018e034e0ed8833128a40fa063c4dd0e22000c7e080711f8a0d641ea9455028d01ee28c807b07323f447df82b509ba46d48d791d303a246cc91b87cc80f714641ef8003080e1a2c8d491af0eda13748ec84c70cee46cc91e8711253a01c41fd847303b649349aa924502d601ec13c81fb05a60bec0a78105018e1c0c3558b330fb62c62067c2ff1f8102e600193bc816b3acc0018eae811b01dc1fe8ffb06da4062042c51503cd01ae700901100af123ca58404b857205fa019c4dd034247c2018ce330a1e38e2015c03127d600ac01880571fd6012c7fb8515006635c49638fe680972c5c0254057805600c47f3804b162e3fdc7e9851700ae3fc4201821302f6329a02bc173009700c401593ed005600c46b88fd31fda00cc0258feb07be146402b93a71fed015e019802b006235c40258feb1fa614647f6807711e63fd2025c031005600d629295a3107100c601895ad006200ac6b780351aee012c6c185150325012e58b802b006200d46bb8d6f0a32015c01580311af235bc6b9806b00ba012c6bd406b806217ba02bc1931b05012e0158031006a35dc28c8033119623cc6bf8d81290e492c08c936e806b00c4b058031005635bc01a8b17009500d601580311ade00d4025c81d1b0500d601580311af235bc4658035125a0f1a01ac05d00ae181c6be851310b900c6015803100d60564025803500660214a2c80b501720ad444e808d07be1d5c1f3821d07a502e605a8033005600d4018804b00d602140ac90211206109403397a928b222743ab9032816b00ac01a803100d6615c042c159200e064c7ea406b80960cec03580a701c901ae0158031006a50ac045985d30b63f52025c031005600cc025945900d60564042902b202e3f6c3ab82b5113a408a042c02b006201ac025801d28b200cc05a813b29ee09040e880b910d2033c70795e9010a114475440cfa04202147ec40b982b2007470183df00ee3f8cbfd903e816b056400e808d07be2002057d471206102360ac80b9204101ae025801d0056381401580350096037c00c80310c2a23c43b382091206145c069404b805600c401a8033200e3ff40258ffb07be57a43ef848f0a2a1144802839d1d5a561c39381d10cce00a47ea404b806600ac01a8031200e149419c8fd50a2e012c07e804912565d04c28404b8a2e012a020d233089e0f541704031962e00ac01a86df006600ac01a80af011a148c05a861528b2007400c813b29ee503c0f480f9019e15fc328803100d621a40bc82bf0c46186c041848305ea053408a80410f9632d40e695c0819f02bc019802b006a023405a801d1c0600cc01583df019e51641b1811d0dcd03e609d8241006600ac03380c901f221a43fa8ea907be2bca07cce0307be1244579922f1fc502d6019802b006a02bc0468ffb07be3f5428c80f900ea2274434829f1d5a5bc422895ec80d719442bf85230bca02d40c885ce806319442bf85732aee01ac94c803081f302347fd80ad9faa146403b9004811b023422a83390c2a02b4072c04930a102b630a82870672516400e80190ece037c0ca8ddf19660acc289889c811b0a1c7fe808d1e6e07dc1ea85c9200a113c1be9474811b0a1c19c8523015a06544478573011a1af2056cfd505660ce429190010a26227435e8043123a23bc05640af806a00cc01580af01f24d44019802b006a02bc0c680f901ca069c0b2875730ad059680b87c902ca599480f41a7806600ac07c801d010651c41ef8e0281f33ff47fd8fd50a320f7c8de807701f21a2a0c6c0af006a00cc0158067034e00747038033005600d40578067034e063480b87571fb50636019836d003a019c0c683df09224a74386870f0e421cec1cb83452929069e7fe8ffb07be12443ca922d245e03e675684430e524012072c0af006600ac01a94591ffe2f3c7fd8fd506ea1d4a057c035015e0394bc684f281cb00cc0158339015e066c01a80e5003a03e481190272e020db43b386072e3e1c7481440f980320ce430a876707a60704b32890e81cb00cc0158339015e066c01a8ffd01ca1f4c802941f07aa515427940e58e1e477c01a802b1e6e3f5480195f11bfd02be19c8035006600ac1a980e501fa07dc1ea892509e6234431f98190c0e11041be823d0dda11bc4098a9d246202ba072c0e5006a00ac06f804b003a071a072c02b006a037c2899001204a18543b3893081bf1bf47ea87671215012e0728f36806b00ac025803502b2) (ReplayFast.packedGroup 6 0xda43158fdc8083009402080ed00a701441e34041804a03b4028804111b2135c03340418eda48f42fc854d2d4a0f62012c041006600940298035110d014e80a903d200e18541c788190032137465c92112e22014c0334025808201ac40c806f1fca04a45ef81db0eda48f492684dd0cf2200c012903300f20dfc1ea8533289501be020881904f901ae0208033202a1454035404180823fac080804100561652024c1011ff218543b38938808300cc09d810112461f7480a4033806a00ac01980411f8e01242bd80ed202e0f7c3aa809080933f1c7f686df2056012480b98090bb21b247ed81db005101261d890290fb63f6a020c06f07be012402080330056232c7e080711f9e512422781bf1f9501c6015804100660124037865111963f041ef835328923f2c04f83430846120ca3a840f08861cdc1c891b900e24a72037c033009201040158fc506722392024c041006600ac7e8804907be123c28a839d0e461cec0378fc12a8e37e2037cfd10fbe161cbe8848f0a9648947e540498056010401980491f9e3f1409e802b0b5a3f2c28792b880933f1429282ad027901060198041009201bc1ef80ad258e01dc04f842328ea113c1ef90051fc651c41cc903080ef0f7c03b808c815b0e3c28c808303c23f8a046d005289240da037c033008201241ef808d015a05fc03740ad8a460ab4328848306865bc414f8fd31fce04dc7f8408d806601040248523055a069c03784832de20a7c34595bf23c101be328852307be0e3c1a9839d238e1c7c22191a307e649b2024c049071e033a024c79f0115010602080ed1fd6010407680331fb215ec2918049203e094c5b6976f0d6e1ad414f92110f220972024c041006603b429182ad0dc901061a9802b008201bc2ca814d00920234ab7945509060f54917817a811b240c49787db06c5012629280d9020a3f8c48e804902c901be019804107621b92020c03300de02347f585251fee3f4c7fa85170082078c79a408d806601bc0a6808d0cc605ba046c0d9257203640698fe280df0ec409d8fea806700d4015806f011a00cc7e380ed202e0f7c048cffd2f6203b480b8119011100ce019802b011a04f2019c08d00de00ac0768191012202bc05680330a322ab40dc8fe2806700cc1ef8083034201dca249004815f0f7c07c80af07323f4a057c17f024902460c883df00de03b4046817903260244a248195006700cc05783991fc505e60c8806f01da0234015817903520e6434c41a9824a069e28c869882f30f7c04191d909ba1a2c8d484090e2205e494e83412005068681b9001037240d20cad03710b640d20c9d00310b64012057c3df00ee02bc802412586a61374925868b0e22059c221929d02ea53941b481252b3a00f20c8c06f01da02347fd818d81da5c220bcd1f128121dc43da84430b2d02360378035005602347e380ed202e02241eb811987323f6a046c02b011a3ef408c8fcf02f210147e241798b5a229c7e5408d82f201bc076808d1fd6046496385190106234c7f1417f8a323f4a0bcc06f01da02347f581190f36113c3fb870f0e763fcc9e88dfc823323cc037408d811a0f7c03780ed11e60244963408d811a01bc0768fd903b623cc80f844f04a620cc35c84c906c1024628c8aad10b63f8a046c33500de02341ef87d3023200540484119996a216c65b40919c16216c706408d80de03b410b406f806a00ac046811900de00ac09e806f011a00d40bf81790122240a0bfc08d00de00d40bf818d1232401a0c6c7dd0dfa1d9a0bfc9030fba0d8a037c08d006a00ac03781199f8e40ac3ee8fda80df0234015811902b201bc7de8fd11f9a3f1415a83df091e1a1cbbb409182b213740bc867923a63f9481081db26aa0f7c8ec91d100f206b4a8f83af012101be0ac806f02f31f743cf8fd8823300ac08c87c1029e328a08cc119029f14941e28663291655ec06c83d509064f3208cc08d2d961f742af408d806a00ac04640e587be4762046c3531fda16543cf8ff680f73ef428b8fd0806700cc046403580560cec001807b006a3f0c072843d023212ac3e98f39202610347f44119800610f47e18407202a0464a6e8fd7016a20447f4411980063f0c0a78003202a404c3ed8fd681cb000c01580351f8601ec08c8fd701ca0546479901281cb000c0724119800600d4808802b1f86101c80a814f1fae145c3ed8811056a404c05a9245018202940a886c70232403a0a7c0031fd104663d384832c0500d603d802b023200d40a7867501da17f47de8fcb1bf23cc43608513056647947e6414f8232149419d85b71116053c06c802b006a05e47de8fd11f9a5ad46fc4179806a05e40bdcfe30fba40fa0bcc07b023200d40a7815501b20596419883f23f9053e08c817300f50476001822a806b046401a807a823301ec0158119023a23cc08e85810a96020c9638fc502773f643ee9020823b04741508159027605363478fd8827704ec0698fe31fc237ec129902f0bb21b8209dc43d0d5104767de86a31f89046603d8feb0d463f4a067c159258d01ee03d8698818f0cec44740b98a2a06ba03dc0b90056031c441807a818f00ac03d85810676031c06781db02322514091902082330cec0918fea819f031c03d85810676048c7e240c7818e0f7c06781db023225148039449207104661ef80f8818f030403dc00300f6))) (q (ReplayFast.packedGroup 6 0x236c0c58fe11bf63f8c21781b283bb615c0b081d700723f542a58dfb0afe099a0ebc039071e020a0c4c6572aed058628a838f1fca006c09240e5820201442ea409380360622027c01b009e024c01985150311024e17e80330036137490889090311013e049817d04f249349d8801b003e004400b804f0311024e0be8279249a4ec4128801b004609dc00f8017009f1db437180e503ee492c3b584dd24221abc121824b04a205f402781d703f207cc27a84f702c24e4c23e82190bc238ac3cb92b70126518c6c9973d08f5024e04983550fd21ebcb9a847b1b2503961528229043d013e57a924b0ed65cc426e91d30e224f2c19293c727461d1c37b878503ba09f4027828109ee0fec23e837b0f3e1a2c072848b08b50a06276929e809f2bd48f887a724961dac3b686af09ea13e4200875f0a5e14ac0b082191c5618143458373009d09f60d091d1219109de0be924d2762090400f81d109ba474c388838f007239fc6ee827d04ee019c8ff83d5002e471463e427d8072396c6a692c71cd109e600d838f0072146409241898072062213bc6d71cd109a6a13938884cf3f8c131c44f284e1b6c39b84e9264509268f9953b0dc20924c3941e9885e07a212fcecf085e371a12ed80d116908f625c8806846732ec115c0151c2108765ae8015170d07fe00781fe842f3fe401c914483d7145c42f81ea8373007c0dc42138a32145c80480ed2029083601c80ed1fba146480c42099fae00e486941fb803e00920fbc93d03d7145c03141e984661e2cab541e78462141a0f1c92d0bbd078600b8c808143028475341dbacfe14220eac0132085073e1068844839b006c71241c9892a0adc2c491d30f05071e02881c580222f8a0e0c01b0a69054613f8e2a81a7006c0a840638382007c069403f813200fc24a82b900c5034e0e28035038e00cc06941c7893e071601a81c50f1e046a0e2d6ed038300d46fe810100a21baa0dfc8e71a7d06e601280190b4100d69f580348367113cc34959728ea1cdc1b483d5260e1eea090c8e72e1500d60d98035024106ce01a81a98c8a0092021c3c500860eaa098c7652c1504863b2802481e300e443a40c58036009201ac0c5006a5a2433996ec806b031409880f1006a43ea078c0f1018a00e41b740f1818a04c435640c5818a04c47f38dfd01e219cc3bb40f19fd23fb400480f10fa62482078cfeb04fa3fda031c063024204240788695035a1c8c0d940c5826206a40dc90fb006a0ce400b8530806b43f401c9109168e2d1487f84dd2422123c00b94630036111401a80c483730cd40dc41a99fce0cd40d48dfc8273492c9b491b9234605d40b5813903a20da4a5a41658022006cb178165170104c609896a081ff55cc20a80fe826315bc09841238afa0cec09141b991ce5bb20d4c8e70eed02b612080ac834f24cc2af41a589261cc20d0c5152ee106566e8800f1755064e01f96688323145c2898e8a82f70da4acb4179971e0034637416f8a720ebca8e4035891e146426e91f108ba1ebc90887a707ea0f74a3184db089e1cac01a83be82db30940078e5c82cb02145ce4157802a003c5b24153a8b21664726415184fa38e20a7cdcf002a3212058c251016105360d2843906f104eeb0f8639071615ccbb940ab904602aa09bc1011c55049671c85151c59047e29281198676222a086c0031e220304786410584a247ea07cc42d023d03be28c845681c3239c6d940dd8be2562a069c10121f9033e28c876d0cce5c1414f94d103a2148c8d7876f03760ee48e7935b262214dc24183d50c4a158c40d8620815f0b5480f40ad83a21b5a055c48f0e7902461288eba811b0cb4055408b80060eea040d28712a101e60e7821680ef00fcbbf4071828e0aaa037c8912d9501ae36286a080af00ac32f405380163f1a024c0dd00550106040802a80670e3c028400b801600aa012c049004a00cc6bc833b01be0102024c02b004a35b402080ed0efe35bc0198d79067635f401087d31b0101060128d6f004a582c0128d830a2e01040198d79005635b421e8d71056a47f49b38048808300940208d6e8093353ca6e8d80808300946c180251afe145c6b882b52b7500d6b3d91d30c4e145cb0197770c060ac41ee815280670094b058025006a0cd40198d751a6a01043e98d81002a0122020c0251ade00ac6b6803501da04343bf4035805600946b680331aea35bc6c18035008235dc29283b11b0235c422785ad04a651bc0b6878c808300946b78d830a2e0102024c8d318950106012827d1b0500d60128d83006635d46bf8d35006a35dc0a78576806b00946b7851700ad00ce012960b004a12342f74025804a00d401986df201603bc7024025805600940198fc310ee04f2012c033004a010407090151fae014c80485251fd21f6c02482ad2025014e7eb851703b6123c7f482b50fb600a480986c90d8e15e40ab40418202009402088cb04350106019804102021a9a020c1010082019c0ac806b091a1a64029808a80d717542a680538ab65fc2020c10100a20f1c08080510bf217542a688d910220f62012c03300823fa47eb81db004a03b48049011277a380435082bd066a10bcaf18f3911a23abc93c81508083010401280ed0435010601280ed008200cc3534041804a03b402980410a22146401280ed1fbe2ab40288fd30522531c5e586f31fc6) (q (ReplayFast.packedGroup 6 0x5ee3678dc0818b114c06241598026492a09dc013290d049600992b8823b004c97c40db8026137206cc1a90026036415b849500560094057801723fa46bcb4291d92362006c349925504960f7493180db0211036636788750049032600996710069031612a8680815f031469b40818072009203dc4070015011e15982b721bd009e76d90a92172032486a40138092011c0098027015e01ea013c125004e004c08e40478026009c00780d88027009c00880270046009400980810f8e011c1f7944f0d790206040813b02b1059e8428039202d05361049044828f008c03a413b8072380c28c808b1bf9049600980270046040409d411d804650da06cce190a32384206bc02303fd020600780268027035c08e85130102009c0088013001a0364092906e81b3020407680d8824b100c664411d804e047400880d881af035c040411d824a02040a68b1701da0472092c08101da009c00880d2823b075401340af8022009a040c027001e0202041c01f1cb500c600f8d04804f009c0188039010605fc0418027033a00c2041c027006203b401c8083023a046428c8bd30d9e405c0578423013e2ab4595842b1ff502be01c80ed0232146404186cf202e01441098573036602bca9e849d07aa0744a1986390e6e226a08ec027006200e4076811d024a046428c821300a22f4a092c027006203b401c8feb004e0494018411d804e00c408e803902c60d4c2ca81258a3200e47e9411d804e00c401c820d01da020c08c8519023a3fec19a87d31c06407c13183a9202d047608c85190072063208cc03901da022c7ec411390e61b6a018c03102265e6400f8031822600c408c81248063044c1b2811d01b2006c018411d8cc601ba08cc01b02b1044e08981590a32145c45e41138226145c08c811d200e192c012411d8a2e046408e86631265047628b84e68233145cc32411381b2006c0c840d781ae00aa06fc01f2189009e01380410a1a04640054027831614642898113004e2fa484480df023a14642899089004e15fc2a58418823b143408e88db08310476846908521160474843814720d2123482c907702ce55ac70c4167a11a421439a875b031e38620a3d08b2b32014483b411da1164234842805103ae41dc834842b02f6065a06fc5190a26422406f80268227062c28985170a1a059c089814703c604745f587d9176504760cf81e71e9a04747a941e78fb2043c83541e3a1261f647aa419f833e3d4c253956f12c5067e3ec978d1989051e5f99099213e3d6408e877b20ea0fbc0fd411382ce062c2898517028e044c83a909f044e3d62089c18b02ce051c289811317ca2fb40878bb28227062c289810102ce051c0f1819f022641bc2de8f548227144c08081e32f1a044a0f1d07d20ce043c7a7419f8316059c0a3819f03c6044e0898f4c83c7043c038419f8a2641bc2fe8f54828f18543b3814682cf079c0b386150451059e0f3818b0a26059c83785130a2e427c0cf85c92139067e289810120fa113c286946f03370864664416783ce040419c818b0a2e059c0cd83b120ea420c2d690a282cf079c0c5816720e20404833851720ea0ce43e9907320aa3854101956a82cf04040c5816703ea41fa0b3c3c303ce03f419c818b0a2e044c5f9957902cd044e1e186630a2e14341a6835106d2108c91481f9078654741a68351033e170c19c87d303c6128431c846d047a17acbb9854f0c3a0d7c089830e83eb0f0c08083390a2e2f9c84187250fa60d4483d908120ae108c2eb82b30a0e08c470b41e78316144c28b81f503ce095c384909e84af1c240b9907483cf144c28b906b21322fac849854b11960f0c2bf909506a21c9482d90970846424415985d703ce386a0fac1f5045321840fd4219802a387a0fac18b0a2e07d45f986cf17d507d628b81fb03ea55cc07e80bf113e331425381f9879a38920fac01d2e71062e5f0818b0d7e410a0eec14308924f720c5c18b209207748238511075241320eec18b20920474826850f029a414a08ec3c30e4a04720c5c48d208a062c82987bd0a1e411c82686630465062e465904f0316411c288904d0a9615fc82081d7209641440ee956b1c21077682887350eb6063c70841d7870a065a0c5c2330a1a568a0b3c7d317e1034e0058fbc80fb01bc0b087b301a601f4963804d080e0cf40b0801b1a72187c09c82512e79034e413808b02c201f40694161811601f47f281611fb6123c13d91f10e763f54aa38dfa82c31a640458fe500fa47c48ef8025071e37ec0b08fe1046220844b34161a49646e48f88025071e10f42be825709065e9c15b8966811701f4045803903163f6c58a8af50a46009403685f7071e492c8f891b90e76075c7f1857f0ca2059c19f81610482094493685cf1d52110c1ae84ef08220f5403384830ac20c34b78927103ca0a741744161a496468c8f0816128b5075e8f891df2496468c129936f089e47f49cb932302d612140fa945c831700e403e8b1515ea009403688831fc6094c8fe945b26d2492c8d1816185a205aa045c039004a17dc03e838f0412022c29193b9088616a446d8dfb2c1e3f8203ec38f0a2a058401c818b0412022c04180510a1600e42658fe1004a0a443ff8dfb1fc601f47ee418b82c200e41c780830316058401c8fdb01bf0cec06f418b82c200e428681d730ae07747ea820d066a) (ReplayFast.packedGroup 6 0x52a01ac013006904e600981388167004c05941ed802647720f5c013258d079e009963e83cb004c34541af802606ba0f1c0130a09068e00981a283bb004c9b741d5802608520e7c01309ad070e00993b08367004c3b241ad80261fea0d5c0130fe106a600988248343004c431419f802622220cec0132be9065e00982728327004c9b3419180265e9a0c6c0132f29062e009923e82ff004cb30414580265caa0a1c013296104c6009945a825f004c8f6412d80265022093c01323e1045e00991ae822b004c93a41078026479207ac01323c1039e00981aa81c7004c8fe40d5891e111c0d0409b8c8e3f3204cd6b9036e0b7a046c013020d021e00997e8800b0014468407f802647aa026c0130ed9011e00288e6804f004c9b6400582fe004c0ce800500fe009c19d8009066a0ce422481dd00ce08fc02681a9008e0752026c02700fe001400481dd0672019c043801f0676002419a8339009a451c23d803f22b1021e004802700fe0774002833b20560ce480b8067007e3f6a002c00500fe009c00481dc800b004c00282410672019c03f811905661be40d6809a800b023403f8099004e001493680e301ea035404381ed040a1124199863d24e1038eb3594ad066a139419b86512a7e173a046c07f0132009c19d800b066e0ce404680f5022a038c0a1846701ce045c01c81672012407c22782531175045e009833b0672019c08b8433231d045e08b833900ce049c739919b2fee407a093c339067612bc19b8253117622fc2278b54822f0cec19a833706723fec89c9147229e00e422784af1f06241a073c33b02860ce4033833501ce045cad084af1f06241c48988bf0b620f8208bc33b066a0cdc2fb80390116085c8028ffd0566124490c40e78672019c19d80e70072063422a40e780260ce4033833b095e007ca8f88bf04a6610481440e38676002419b846701cd023604c833b00160024b35952501c6023408ac18b04d903e600993c8811b002407a828d01c501fe046807e8187004ca1f4091856a39a2046c013004a0cd4098407f866a1a62034c013060101860099368804f009c19a8460804f009c03080910676139419b807f06760cdc2348027051e0a340308069012203e4145808d0186009419d8335022a11442cd411582ba214a07cc4e510a102360138061012201a427281fd109e0234147828d007a0a2c19a8337070e07f4bf582bd0187228441580c30fcd02360468091866a0cdc14d829d0bd218b2046c33b09ca0cdc03f40698676139419b8069032e01fe23485d080d30a6c14e966a80c30cec005833708de08d4030808d00c20cec005823500d23acc01c8f2303d63b72034c01306760cdc23780691dd63abc12988bb28b608b403f4069889e045445d8039075901860308ebb0072045a030c33b001608d419b846f004e018409391152026094401c88bb01220644151888c80c30cec19a8260804f004c19d800b066e01a42378235004e018407c8117025a45ec8948251027104b619a833704ca049e19a84511176094415d411786760cd419c8f2f1e063c8478d827f1bb503e619d8069004e002c11a833708de0cd419c808d01f204547758f131df23c1c129827f00fe22ea08ac339089e22ec1298eed11863bda07cc01300c20cec03483371e1208e409c408d86760cd419b825911761164229827080c30cec0348027001608d419b846f004a018445d8115011a03e422c8453221903e619d83370672354c77680f91ddd045600993c901230cec19a809104b60cd419b84510385024619d833706723c446ae8f2f1e421e7c78d406186760cdc19c80610122094c42a8251049a3c446ae95e91e5d024619d83370672024412c8b0504723bb407cceeb0fbe3bda048c33b066e0ce48949115226e368c3cf912080c30cec19a8337047602341288060811b0cec19b82751de9009e00980690672020401c808d00ce03e409381d1004e067c15993c307d2024207cc08d01020264272800509c207b432980872ea61124311408d81020264002808d028a07b4043408d81f20024002832f011903e6040809b039e0cca04dd3b50982064a034c33b0016139419b800503c606cc03480250132021c0a2826b05e2194404c8009000a026a034c1b303c60024002803900d202640438145013704540f38099022a002400282c50e1501a60d9833b00160024002806904d604bc3a54069807206cc19d800909ca0cdc00283a101f201a4199809b109a0456002812f07c901a60048005025a045408b82e5096601a207cc33b09ca0cdc1d081b30012001407c831505e106ce0f181e5004a02040d941e58676139419b80050132049c043818b06420bc20d9c339067612bc033823f03ca06cc46741e5866a20d20d9c33b066a0ce40d941e383c60cec00581e503de026c103962483cb0cec2728337062e195417841e383a2078c004800503ca07b4224833303cf04b4175819283c7004c19c8067033e009c15981ab0d86078c8d1833b09ca0cdc0b582410ca20bc20f1c33900ce0cec19a84af047e075646792b30367007c7c540278672019c0cf833b066a046401382f7035308fc19c833b095e0cd424888cf031a20320cfc013033b0cd4031896482ff0cec005817e832f0a3c146966a83230a54149966a831700140c5418d802661020c5c3170632021a0bfc3350279)))) (q (q (ReplayFast.packedGroup 6 0x1040ce409780ee029c0498407008203ec0b181f100ce025c78b96fb1dc257cc793409780ee03ec053806702c607c40498003012e0acc0548dc5020e3ae2054c1b70192065c1168dd8812f01dc07d80a700ce058c0f88093080e3b6cb9981191d521a44773407780ee23147544077816a025c03b80a901fa058c0f880fb00120304ba48eb10fa61e9475e40c181f606dc2fd803901de238a05ac07702c607c402080fb1e2e3c7c7708eb71bae00e41168f2b091e0ad40d1409780ee058c0f88041012e06f4794409780ee02a407e816303e203ec05a809701823b6c76e8ee71d52123c0ee81fe818301dc0b181f104a602a407e80fb01825d2475e8eb103de113ca3240c180ee058c0f8801b29ce377205ac163023200e438b80211d7501de07d80770143002c09f4077808201dc0058ecc80ef01dc0058ebe80ef01dc05a802100163b4203bc04101f601dc020800b01423b3205ac0412ffa002c7668ec101433b4c75f82b503963a9a03bceed1de23bbc3d28ef680af03640bd404580fe2082020c07700820204022818b0141010603b802500821474294800903e207f402b80a1016a5cbc0c385850b56030402780dd021a3c2a06ec057169a083c0a740c181f6071a02bc077004a03ec2fd80fb00ee010401281fd00ae03042d581f101ba07a402781b31ab2357c6ab88a902c903767698d511d920f7c12f841e80af01040fe8077004a070c08781d701ba066402b832b031107f6049972f0a3a0ab402081f100ee009407d81fd0142071c11280f92c8d07fe07d9871044a3b6a0f8c1f11d8107f628e858700ee010400481ff015e07f447c41ff80ee0104012851d055a024c0e180fb03fe3b1c7698ec90fbe3b420ffc51d055a03ec0fe81e907323e720fec07701f200920e1c0fb03fa07ac0578d591aba2c140e141fd838e04fa0c5cb17015101de03b8041014207bc0c581f180c63b520f7c0fb1d5e01441ec418b8a5201dc02080a1016a02a402280fd01f6062c5a6810d038f3c740fb8eda821b03ec02882250b56013c5d68dd4816b101c0018093021a258405a8f0f0267094c043404180820304005407786a6071c09994c707a2083c25e8077071507a603e8eda838f071cb7a8c7e838f005cb7941bd81f23ada0d0c22d026106760248ecc81f703ec0ce80251b8a19cc3d4419d81f614943a6801b0c2d03ee07d845e823f094c09840fb860a03ec024814881f703ecb478eaa81f703b4bea819d01da013437180fb056e47cc00f8eb3023e3aea0ced7472e763c140c8c07f1145063e3a6856c824b049471141678572042434986950e721c8c0ea414b803a41aa013c491004d04ee24881dc8247040409f411d806650da087c329066207bc0c4409f814e16044864089a0b6185482a404591e6027c19a8191021e022409f811d044a01143a0411d813e0cd40c8810f011201140e39056813f022402288f30d9e0cd40c88fbf00a63f0c7e78df911961bcc04d814b1f91022601c81ff119600e4040804511e6043c0448e0b1c1a3804028831d0de62e141b4862b1c0d022636788f3119600e40408045011240a481d9013085e07f49dc4089821e0114465803901124044028844c8113094c0c6404591e61b3c19a8191021e011401c88cb013e02240b38e03203a407c21782312c010226022808100721b3c465809f11e6022419a88dd023a06f47058e0d0342234c70381d7078d047605880151d76234c63f4089919600e404481d70705027e1a98035806a3f4a022c8f3066a064408e80450136027c2118123027607c2091c33503221b3c1c4811c808b047419a8191021e04fc47986cf008a416c84b812723be4a1476487e303f5011619a819111e6011483180db242255ac7094045866a0644087813f03f6047436783350322161c479810f027e0114091819d0696063a0cec255010d063e0eb8bf0824703f40ce842f0276097208ec33503221b3c479810f027e011446581d70e9d0116465809b023a01143ad8fbf004a014c7e48fcf031e048c0ce40459196191c022909120ba426c0fd812f010e077414f82550906485a022c8cb0c8e049c0f591df015e0114101808d03d1080e82d9097250a11dc76441e981fa06740f4825c833b03f4b6088b483235e040204179800601aa06bc0d70439055e0ab8178830b09540c6412d88a204b2091c4590339024e024809303f23efc00d82088127093c1d78123101e024c2be843d030a2cacbe5834f014a029c1b480670322080c024813e8407110c00182030db646e48d1835b1e0e45b4b2c9008840715f441082230405064624a858903221c8a104c0491c2507e6031820a8317006c6e7412b827e018c86340938092024c367856f03f1024e3678003012603cc80a40938256024c00d8e4b01f23a3a095c12b1202062a095c12b117a024a095c12b034d062e21e94dd0126238c0c580632169062e049818b00363a120c5c093080e006cb2c86b32f9603048d997e71d165dac03e4093812610f45ef80251c1e5f2c470824f069e3fdc05280ff1e8e0ebc1b48ebd204209440c583d52f52198400a81d1238a32e2049c5db0046024a103ce2500363f420c8c2b70321078e15981e2840b018c82b4203897212fa0ffc0631fa507f6221812c83f707ac05741c9856607b2009c0130391018e009806283eb004c124414b8026) (q (ReplayFast.packedGroup 6 0x39a2043cb4d002602fc02b801b2c7601acac78024810700cc004822d057a239480a4057806600fc0588012806700fc009803300ae020c03190ad169a02348534083806600fc203808300164172041c013007e01ec8208057169a02341024057870200fa019c033007e18540418fe680ab004c046803e806700fc02b8055006601ec82b813f074632f4246800d17c501ee03d803e806700fc203800b00aa415c02a80330a7d020e02a803f080e002c820808320ae00fc20380550016048c01f84070016022409481c48107015401f84070016022402bc08d0025015601f86150026018c02a808d2149015601f8407006e185402a8057222e43ec456910a80af046c02ac03f00c618547e990a7214a0e8c438403f807e015403180570006080401a405580ae01540418025010e03fc34c40878106015401f805700063f5c0b08fd8810700fc00982510342015c0438093007e00e400980a500fa020a043c0a5007e00e40098251010e064c15b8e8c814b00fc02a801304a2015c05388370261015601f80570006029402a8039015224f473440a980360156052803f00ae000c70080552779029603f8057014e00fc05280a91bbe004c12880090302480470687d31c1d02a601f801304a202a405983130db61b748d191b302d2056c0bf40b384a2057c0ae817f234a05a2054c03f0072029402b80a70026019cbf38811003e34cc07f8de6814b006c01f805700aa0094009825105ba04e403a4097812638d201fc049012e37e402b8097014e003c5e4803f0d9e3f4201fc0251e62004c05f803f027e227c38a403f804a0054651803f1f7901de0498076814701247df40978092015c0e0856f027901f615b819280af1ac402b807d00260944004809711d9015e009807d04a20684004801300fa094402b8097807238140c683a680fb014c005838880ef041c04d4057a056064c15a8fda80ab0104118800f00060094049821100260944bfa813908c5013e12881a0808b08b4020c01304a204c2009c01300aa010405180a5008a01dc7c24045809e004c02a8041014a015cbb0973b2e8e00e4116804522b1015e02a801d2f35013e009805500ae0104052814b2e71004e02780130082029402a8525031d013e02080a50026015470280250ce61d82009c0550082028c05280090026019c7029017004a3f6c0278015195e0f2401f96fb2056008448d404f8082029402a83828027004c02a805700365ce2009c0552ec6013c01c80550082028c0528067001201f400d8e7f01f20adcbf1812f1cf6235c2f28013075e1c94b1a407d8072015402080a3014a019c8c881911cd5013e02a8041014a01f4b1980550082029400d8e7701f2013a03ec0552ec5014600d8011074601445c3405580fa015404b83a3091a0f1a04bc05500a2025cb1780f6812f01040518067039e01f602a821b0202015604b807d00aa015c6c540978082029402a80d300fb025c02a80b3016a080402a8097016602d401c80a900fa38b40c890de80fb015404b80b3016a1854271805500fa025a05acfd902c23f4a059c0550c2a02cc7ea8dfb004a19cc2e340b380aa03b40548615016638a48528191218902ce0768017024e1cec00d8e390c3231a2054c0550082028c6f1801b2f9d015604b861500ae01040518055015202cc7a6950f016a170c0ed8f54816b01040518066816702a404b805500ae02cc09f80b501921b2405e40c980ae474c90881d5027902f6159849100aa015c0bf813d02be068a05ac09700aa015c39780a8816702cc02b809700aa042c09e40b38152025c02a8057027a015402b85c3013202cc82f8e1f045a065a059c05700aa59fc0598e128153025c02a861500ae02a4c108fbf1bf200947e082b30ce6192cab98ca31f96120c258928f243902ce00a8cbc8153025c02a8057027e1854c108fbf1bf23f0415984910346133c46580bc80ab0104052800900c602a405982b3016a015406480d930321f4c06e903b203e08c424881a281bb508c8f940d9a56602f606c80b7017a210206cc21f03461b840d29020819302d4060c7f90049015605980b5004a030405480b3019202d401280630566002400084910a8e48641218e0d0fa6383c0b381a905b203bc11b80550f0d032605a802500c60acc10f86e123a648440ea80c18ff2380a05ac063056606b2059c041014602ccb2d803903ee37da059c0a90082028c00d8067004a19cc20d40a98c2a010405196b300c6185415980a9035a37fa054c6150036009405487f91ff502a603182b30036009430a80090922005490c8ca9200a1f4c803803f00e9025e30a8569016a02a4164809700ae081405981cf1cb902ce059900909220094159800903ea068c80982bd0fa623ac80a900f001e0c7c5e8803f195502d605482c900ae081430a8097056641dc8338e170922068c1168fc28153015ca1e82c9012e015c1028041014a02a40818e010b8659fc73140a98c2a15a407685c30166009480a8673092611fa04bc04101465e94c354077803a37b202bc041014a002a020c46101f601dc2038093015201047768ed503e25bf4779869d162e3bda020c09700ee029c0498003080e010407d80b51d7e3b6cb998dc91db23a54083818d03d60adc120950900ad02d6054809700ee029c04980fb00ce02d4b3885c4816b012475340a9812e) (ReplayFast.packedGroup 6 0x3401483a90d9e030403d8127009a036c8ef87a70cce1c448e9808f1ff60074803402b8052000c01a80a2805300a40158063075205da015c029075200ac00f80c70afa16048608133218500ae01481f707521b3c4044029805201241d482c30d9e081c00f852d0ea100a602483a916fd0076012804b240200a40568066801f009400383c6801b012401b800d001e00b40768061003a064c2f9802a805b12a4030808a80573f9400ec25100fa539c799400f801a003c00e817300e1007606082330132007410387d907f2051404d809300e100760428232801f00fc006c00f001a000c01580371c2e007483380930136027c0c29080801f0034001802b001e3d3c1598e17003a01dc833402b801e003401b802b007600e4001833b003601b40168e68807700ac0068003006700cc012402b801a05e2007c00d000641140018fd7006e09440d08e2a801b00ac01b800f007600345f08041027e02bc032858120a211640f24065808202bc02bc057027d00ee007802b1976003c115802b801e003401b80b5023200ac049807f0076037c05a8251034200ac2be80651712010469c403b806e003c01580930a0202d2015c251016a0464034400f806e003c030802504a203d41598966801f00ac01b809b027a04fc0f580af12ce049c8ef811723660acc452817f01ce03d410f8b11161e07cc18181df048a5b22006c037001a0044128803b016a003c0ac819301960acc221834700cd00eea73819f016900de04e803b006e065204ec037007e172a01bc037012602a401d8049013a1c5c17987511e390276054803700921fe4021802503c2006c04e40378092052405480ab004a020400f8f05006e3552055c03b00821fe43e540a980763b6c754883b008601ba052c13f0ef2081a01dc03b00920e3c462807a80770e3c052801b005600ec3678ebc807700ec3a840a58092371c6e2809d807224f46ee402b851200aa03fc09302e1013e00f808e8057024c033804f0056029404e8025012601fc00f81b3114a369a03fc02b00fd0296027802b00ce0094049801f014901ce03990b6809f012402740a780060cec039407b8006029a027c07b009d029e7de80b51fad013e0338093009e3f9c7e08ffb1faa3ab41598251014e038c80240a781263f54159833b11d6400444190070442125437086dd294618a2027c09300ce029404380630566079c049833b0036013a052d043214a3b5c01c807d21890276031813c80c30944098815d00c1023e012807b867601ea046c041048d00ce0208032811301042794087a86e0104038400d804600440069437004a001c65140838082333203fc0930279000600080e080f700040904073800206e2036c001037d019600080b880bf000402f4057800206ba02ac0011169014600082e6809f000421b4047800215c2022c0010da901060008046807f00043b3403d8102353201bc7dd00c500ce5d3963a805b2044031401380da0092003c7690003001c03d80010246000403d8007023a004c016807b000e0702016c07b000e0144000401380f6001c43b8001800e000401f84070013002ca1e4007805a004c019800700360004004803f080e00dc80a825129ce3f5a003c033005a00040038009008a4032004c02d003600f4004802d000e4c1201ec009005a00cc0098251007e101c00d8037004a00f40c18bdf02024ee45e5946717a500f60098033007e0414016801b080e00dc00480e5001e0ad45e5402d805a00cc009825100c100262468008805b00240b18001000e0274016817d091a3982016c00100ca3802004c02d006600fc30a803d045a00249ea403d808200ca004c001007e18540328ff88003012400480550001002602a813c800f00240278b4d007a01ec019803f080e004c05f80570136001c0d880732752003c16d4073800e01cc03d803d007e04940274007affa001a039c013007a01ec004804f169a2f9c70b80eb000e17dc01f80332102020c0624009809e00fc009808d009e2cac2118007169a00f403d8033007e004c0048fc300ae026c11798270fa6420202bd819000f013c5a6803d00f6015c5dc803f0026013c02b802300e600f403d8451000e518c09f85dd01ad015e02b804f007a01ec00980bf004a2f241c2958f0e6501ce02b803d00f63f4202bc057007a01ec6c54057809e2d3401e807b0e82015c01e807b00e604fc03f8033010b0ad40f383ea80ff013c01f85dd002501ce01f8013010a015e03d803d0399013e03d813d007b013c02b802d800200cc01f8615080e37fc08180652c410006019801304a201fc0b5816901b605d40e88013007e114401982510c2a0004388868506b658743ea80cd06d20f5409a807301d200b4047803d16f101fe8d1815880af015c0278033002609440d0803f0c2a3fe403293d4809f021c0198013009e01fa043c033007e021c009807f01762d3405f802501122f441c2958f00d50226007807f810e2d34044807f1c01022601f801308a2030a03fc07f08462cac0098b4d006609440cf8b8e80ff2d3403f8013014e02240198251240238aa043c369069e108c0538b4d010e2df4035408baae60092043c34f0846029c5a6805b007e0d3c21180a7069a0ebc5a68033010e029404580d51cd1029e009812d007d02961a683af069e108c01f8013015604b4044ce010072))) (q (q (ReplayFast.packedGroup 5 0xcc01c80f2801b003400e8ff8801b0024006801f005a01043d0400d8006000400590c9029a054485b400980060022000c00102da00341c780010806055a006c38f02a60006006801500b60b24076833900c6008480681b30002009a010c0ed004207dc060402182c6405400b8029035601046db401580060284001800b18b2419c70b801508063302006c00d00420124665402180420094006802b003e00b601281b31b4900ae00690c7067201ca010c04900421fe40954021809200b4020800d004214047eb402180821fe40104027804e344c637822d0ea1009e0da81ed00360242010cd07201200e449f9174801b008c02e80210ff2003402a812b218e019c804881f03c50086012805d004200aca59802680571b140124027a18e04fc6d8877322dd008639283c30cde01e200ec08d004900660018019001600745f38fc3008250ea00ec00300161fe400c801d0042000c005813f089e00ec02a802700cd00867e780170055007600c80030016416a00cc063003201043dc401980c601ba006cd0700823092002c045078d000e010802f040200840068031000a0084001801d00320204017801b0d3238e46f19641012d00c601087b3005d0016002806e8043000c00e802f0032008401880f0803b006400e8003010200bc01b8d9f1b8236543e781ac806f00bc00e80d10063000c0d9802e800700bc00c8049009e005c0018043006e410c65d81fb0061010e017801b0092007470f4037805e000c00b8049003202bc01b820703960ae402381eb027e05540218c8a808f012409e40378b06000c0248019015e00dc038804700ad00de0018049003207ec40b813e800700bc00d8049000500c6021813e8007000c70b402f804a006601b801900dd0086137806280330134010802f0032012c01c8063006e09bc018404d8042012c00c803900c600bc01b8093012a16ec0884021802e006600c8051009a00dc0478ca88033012c0178037003232e40768cad0042220c65b4019809601340178019200e03b40678ffa80a3012c03182b52db600ba026c04b00c600bc01b8093009a0ad4b6d8cb5020e3192026c04b00c6024c01b804d19720254441811f196d013601781bb0096018c0068037034e03b436981c900cd00be01b801d126a007401b802e809700dc024801d033601248168049007600dc025804d00a2081c01088831f9d01460248ca30126585404d404d806e01240258ca3037600ec049809b027e05bc052404b806e01240e0403b8092021a01bc33b000e0104028403580820d8a016c7f9027d00ae0418bf0805333040fb8d12803b00741d480030ad2029c00ec0490056) (ReplayFast.packedGroup 4 0x94002833511ba1fe43e9800b000600440128007000201e40318067056602fc009833d034e547c00687230d8e16249bd83db0cfa0fd40e981d900b21cb46578c6515d2495c08a84290281003600580030002018c159869523be017c0848821016e3812000c025009237e400080450e2900060018011009237e4029800d013610bc0128335000204b40a18ea711ba1fe47988491027d00360018011009200141d8813f00a6232c7e8848f066a23ac42c4005802200340008025091a0012006c003004a003c020890500160d4c012800f0046006400887f9002a003402a80670566010424892190f350056001802500221fe402a80670092014c7e7813b027d0036001800b0022405c80f8e03089e094c9d4901d1196408415a920104d20032007c00f00230044012807500825c2a008c147179e0224012400d82264062005c011001a0cf4005803500490046a2c800d86ca002c012800700dd002e0378003104e231c0058001001a07ac00d84031c5900361678007118d002e00188c70016002401c8353003638e4093873b026e38b445787b2801304f400d80110012005409f8d8b001a00040948b86802b00340808000801b070400380af03d600fc09f400980060e22000c06b0006003400490c90002002c456814c8013002401981f70012)) (q (ReplayFast.packedGroup 2 0x7c0d6801b056a06cc0018009007a001c72d400d800a002c006875100020024499400d800200140058009001a08b400782b518f9003e002800b035a0002006c017000100260018039000100160fc800380920024000c011004a1fe402a800b0002018c03382b30326000c01283d91b8a01043d440038022) (ReplayFast.packedGroup 0 0x1a0014001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41624 : (runProg 6 (evenMask 217) (s41624,get4 s41624 0) p41624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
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
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s41624 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R Z7526 u82 82),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),Z5365,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z6824 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,(R (R Z7206 u74 74) u82 82),Z3121,Z3121⟩⟩,⟨⟨Z335,Z4378,Z7603,Z335⟩,⟨(R u32 Z1425 32),Z5597,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z6919,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3424,(R Z7280 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z622,Z4662,(R Z7691 u89 89),Z622⟩,⟨(R u32 Z1576 32),(R Z6237 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2674,Z6998,Z2674,Z2674⟩,⟨Z3618,Z7359,Z3618,Z3618⟩⟩,⟨⟨Z997,Z5082,Z7784,Z997⟩,⟨Z1848,(R Z6748 u74 74),Z1848,Z1848⟩,⟨(R u113 Z2933 113),(R Z7093 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3829,Z7444,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u2 Z61 2),Z4178,(R Z7545 u82 82),(R u2 Z61 2)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5420,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2135,Z6846,Z2135,Z2135⟩,⟨Z3156,(R Z7224 u74 74),Z3156,Z3156⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4448,Z7630,(R (R Z405 u80 80) u104 104)⟩,⟨Z1471,Z5635,Z1471,Z1471⟩,⟨(R u110 Z2329 110),Z6945,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3455,Z7304,Z3455,Z3455⟩⟩,⟨⟨Z671,Z4757,(R Z7710 u89 89),Z671⟩,⟨(R u96 Z1608 96),(R Z6367 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2713 113),Z7017,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3665,Z7381,Z3665,Z3665⟩⟩,⟨⟨(R Z1041 u82 82),Z5126,Z7825,(R Z1041 u82 82)⟩,⟨Z1906,Z6766,Z1906,Z1906⟩,⟨Z2988,(R Z7125 u89 89),Z2988,Z2988⟩,⟨Z3866,Z7468,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4264,(R (R Z7567 u85 85) u89 89),(R u65 Z225 65)⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨(R (R Z2186 u74 74) u108 108),Z6873,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3202,(R (R Z7241 u74 74) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z518,Z4506,(R Z7649 u85 85),Z518⟩,⟨Z1508,Z5724,Z1508,Z1508⟩,⟨(R u112 (R u110 Z2389 110) 112),Z6962,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨Z3517,(R Z7321 u89 89),Z3517,Z3517⟩⟩,⟨⟨Z749,Z4875,Z7738,Z749⟩,⟨(R u2 Z1725 2),(R Z6459 u85 85),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2776,(R Z7045 u74 74),Z2776,Z2776⟩,⟨Z3707,(R Z7406 u82 82),Z3707,Z3707⟩⟩,⟨⟨Z1114,Z5186,Z1114,Z1114⟩,⟨(R u110 Z1955 110),Z6787,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3031,Z7166,Z3031,Z3031⟩,⟨Z3883,(R Z7491 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z289,Z4326,(R Z7585 u89 89),Z289⟩,⟨Z1395,Z5487,Z1395,Z1395⟩,⟨Z2230,(R Z6901 u74 74),Z2230,Z2230⟩,⟨Z3320,(R Z7259 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z560 u67 67),Z4572,(R Z7668 u85 85),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),Z5849,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2516 113),(R Z6980 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3560,(R Z7338 u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4953,Z7761,(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),(R Z6720 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7068 u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3764,(R Z7426 u85 85),Z3764,Z3764⟩⟩,⟨⟨Z1180,Z5320,Z1180,Z1180⟩,⟨Z1992,(R Z6806 u85 85),Z1992,Z1992⟩,⟨Z3075,(R Z7189 u74 74),Z3075,Z3075⟩,⟨Z4060,(R (R Z7509 u82 82) u85 85),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R Z7531 u82 82),(R u65 Z32 65)⟩,⟨(R u96 Z1235 96),Z5382,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R Z6829 u89 89),Z2084,Z2084⟩,⟨(R Z3130 u57 57),(R (R Z7210 u74 74) u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4414,Z7607,(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5603,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2308,(R Z6932 u82 82),Z2308,Z2308⟩,⟨Z3432,(R Z7285 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4686,(R Z7696 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z6309,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7002,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3642,Z7363,Z3642,Z3642⟩⟩,⟨⟨Z1014,Z5093,Z7797,Z1014⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6752 u74 74) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2958,Z7101,Z2958,Z2958⟩,⟨Z3847,Z7450,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4202,(R Z7550 u82 82),(R u2 Z157 2)⟩,⟨Z1312,Z5431,Z1312,Z1312⟩,⟨Z2140,Z6851,Z2140,Z2140⟩,⟨Z3165,(R (R Z7228 u74 74) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4458,(R (R Z7635 u85 85) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1477,Z5660,Z1477,Z1477⟩,⟨Z2339,(R Z6949 u82 82),Z2339,Z2339⟩,⟨Z3465,(R (R Z7308 u82 82) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R Z695 u46 46),Z4790,(R Z7716 u89 89),(R Z695 u46 46)⟩,⟨(R u96 Z1644 96),(R Z6377 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2734,Z7028,Z2734,Z2734⟩,⟨Z3672,Z7390,Z3672,Z3672⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5140,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1920,Z6770,Z1920,Z1920⟩,⟨(R Z2997 u114 114),Z7130,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3871,Z7473,Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4276,(R Z7571 u85 85),(R u65 Z238 65)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2197,Z6886,Z2197,Z2197⟩,⟨Z3211,(R (R Z7246 u74 74) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4526,(R Z7653 u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5733,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2403 48),Z6966,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3524,Z7325,Z3524,Z3524⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4908,Z7742,(R (R Z773 u80 80) u111 111)⟩,⟨Z1749,(R Z6497 u89 89),Z1749,Z1749⟩,⟨(R Z2785 u114 114),(R Z7050 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3719,(R Z7411 u85 85),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5214,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u110 Z1959 110),(R Z6793 u82 82),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3041,(R (R Z7176 u74 74) u85 85),Z3041,Z3041⟩,⟨Z3978,(R Z7495 u82 82),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4336,Z7589,(R Z298 u66 66)⟩,⟨Z1406,Z5498,Z1406,Z1406⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6905 u74 74) u85 85),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3329,(R Z7264 u74 74),Z3329,Z3329⟩⟩,⟨⟨Z565,Z4594,(R Z7675 u85 85),Z565⟩,⟨(R u96 Z1549 96),(R Z6047 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6984 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3566,(R Z7343 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4980,Z7768,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6724,Z1818,Z1818⟩,⟨(R Z2861 u55 55),Z7080,(R Z2861 u55 55),(R Z2861 u55 55)⟩,⟨Z3771,(R Z7431 u85 85),Z3771,Z3771⟩⟩,⟨⟨(R u119 Z1192 119),Z5335,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2002 u55 55),Z6810,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3087,(R Z7193 u74 74),Z3087,Z3087⟩,⟨Z4076,(R (R Z7513 u82 82) u89 89),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4150,(R Z7536 u82 82),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1242 96),Z5389,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6833 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3135,(R (R Z7215 u74 74) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z353,Z4430,Z7612,Z353⟩,⟨(R u96 Z1446 96),Z5618,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2313,Z6936,Z2313,Z2313⟩,⟨Z3439,(R Z7293 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z657,Z4706,(R Z7700 u89 89),Z657⟩,⟨(R u96 Z1600 96),(R Z6351 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2687 49),Z7007,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3649,Z7368,Z3649,Z3649⟩⟩,⟨⟨Z1023,Z5101,Z7802,Z1023⟩,⟨Z1873,(R Z6756 u74 74),Z1873,Z1873⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7110 u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3855,Z7455,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z185,Z4212,(R Z7555 u82 82),Z185⟩,⟨Z1317,Z5436,Z1317,Z1317⟩,⟨Z2156,Z6857,Z2156,Z2156⟩,⟨(R Z3184 u46 46),(R (R Z7232 u74 74) u85 85),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R u2 Z473 2),Z4474,(R (R Z7640 u85 85) u89 89),(R u2 Z473 2)⟩,⟨Z1481,Z5674,Z1481,Z1481⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z6953 u82 82),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3500,(R Z7312 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u110 Z707 110),Z4812,(R Z7725 u89 89),(R u110 Z707 110)⟩,⟨(R u96 Z1652 96),(R Z6393 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2754,(R Z7037 u74 74),Z2754,Z2754⟩,⟨Z3684,(R Z7398 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z1099,Z5159,Z1099,Z1099⟩,⟨Z1925,(R Z6779 u82 82),Z1925,Z1925⟩,⟨Z3018,Z7137,Z3018,Z3018⟩,⟨Z3875,Z7480,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z262,Z4288,(R Z7576 u85 85),Z262⟩,⟨Z1374,Z5473,Z1374,Z1374⟩,⟨Z2204,Z6891,Z2204,Z2204⟩,⟨(R u119 Z3248 119),(R Z7250 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z541,Z4538,(R Z7658 u85 85),Z541⟩,⟨(R u32 Z1520 32),Z5797,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2408 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3533,Z7330,Z3533,Z3533⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4921,Z7747,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6557,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u119 Z2822 119),Z7055,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3741,Z7415,Z3741,Z3741⟩⟩,⟨⟨Z1148,Z5265,Z1148,Z1148⟩,⟨Z1969,(R Z6797 u82 82),Z1969,Z1969⟩,⟨(R Z3049 u115 115),(R Z7180 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4010,(R Z7500 u82 82),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z310,Z4346,Z7594,Z310⟩,⟨(R Z1410 u89 89),Z5520,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2243 48),(R Z6909 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,(R Z7269 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z590,Z4610,(R Z7680 u85 85),Z590⟩,⟨(R u96 Z1559 96),(R Z6113 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2648,(R Z6989 u89 89),Z2648,Z2648⟩,⟨Z3591,(R Z7348 u89 89),Z3591,Z3591⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4995,Z7773,(R (R Z986 u67 67) u115 115)⟩,⟨Z1824,Z6730,Z1824,Z1824⟩,⟨Z2866,(R (R Z7084 u82 82) u89 89),Z2866,Z2866⟩,⟨Z3794,(R Z7435 u89 89),Z3794,Z3794⟩⟩,⟨⟨Z1201,Z5345,Z1201,Z1201⟩,⟨(R u119 Z2022 119),Z6816,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7197 u74 74),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,⟨Z4084,(R (R Z7517 u82 82) u89 89),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4166,(R Z7540 u82 82),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1255,Z5397,Z1255,Z1255⟩,⟨Z2130,Z6839,Z2130,Z2130⟩,⟨Z3152,(R Z7219 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z380,Z4438,Z7617,Z380⟩,⟨(R u96 Z1456 96),Z5627,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2319 u46 46),Z6940,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3449,Z7297,Z3449,Z3449⟩⟩,⟨⟨Z667,Z4730,(R Z7705 u89 89),Z667⟩,⟨(R u96 Z1604 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2700 49),Z7011,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3654,Z7374,Z3654,Z3654⟩⟩,⟨⟨(R Z1036 u82 82),Z5119,Z7816,(R Z1036 u82 82)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6761 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2973,(R Z7118 u89 89),Z2973,Z2973⟩,⟨Z3859,Z7460,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4246,(R Z7560 u82 82),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5443,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u110 Z2167 110),Z6862,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u110 Z3192 110),(R (R Z7237 u74 74) u85 85),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u2 Z477 2),Z4490,(R Z7644 u85 85),(R u2 Z477 2)⟩,⟨Z1486,Z5687,Z1486,Z1486⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z6958 u82 82),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3506,(R Z7317 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z736,Z4851,Z7733,Z736⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6409,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2759 u50 50),(R (R Z7041 u74 74) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3701,(R Z7402 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z1104,Z5171,Z1104,Z1104⟩,⟨Z1934,Z6783,Z1934,Z1934⟩,⟨(R (R Z3025 u51 51) u57 57),Z7147,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3879,Z7487,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z4306,(R Z7580 u89 89),(R u2 Z266 2)⟩,⟨Z1380,Z5480,Z1380,Z1380⟩,⟨Z2209,Z6895,Z2209,Z2209⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7255 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z551,Z4554,(R Z7662 u85 85),Z551⟩,⟨(R u32 Z1531 32),Z5810,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2465 48),(R Z6975 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3553,(R Z7334 u85 85),Z3553,Z3553⟩⟩,⟨⟨Z894,Z4943,Z7753,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6715,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7062,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3760,Z7422,Z3760,Z3760⟩⟩,⟨⟨Z1159,Z5315,Z1159,Z1159⟩,⟨Z1981,(R Z6801 u82 82),Z1981,Z1981⟩,⟨Z3060,(R Z7185 u74 74),Z3060,Z3060⟩,⟨Z4030,(R (R Z7504 u82 82) u85 85),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4358,Z7598,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1418 32),Z5571,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),(R Z6914 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3388,(R Z7273 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4642,(R Z7687 u85 85),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1572,(R Z6205 u74 74),Z1572,Z1572⟩,⟨(R (R Z2652 u50 50) u51 51),Z6993,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3614,Z7353,Z3614,Z3614⟩⟩,⟨⟨Z991,Z5075,Z7779,Z991⟩,⟨Z1834,Z6738,Z1834,Z1834⟩,⟨(R u113 Z2921 113),(R Z7088 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3810,(R Z7439 u89 89),Z3810,Z3810⟩⟩,⟨⟨(R u32 Z1210 32),Z5354,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z6820 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,(R (R Z7202 u74 74) u82 82),Z3108,Z3108⟩,⟨Z4110,(R Z7522 u82 82),Z4110,Z4110⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4130,(R Z7528 u82 82),(R u65 Z29 65)⟩,⟨(R u32 Z1221 32),Z5368,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R Z6826 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3126 u57 57),(R (R Z7207 u74 74) u82 82),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z336,Z4384,Z7604,Z336⟩,⟨(R u32 Z1426 32),Z5599,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,Z6922,Z2295,Z2295⟩,⟨Z3427,(R Z7281 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z628,Z4666,(R Z7692 u89 89),Z628⟩,⟨(R u32 Z1577 32),(R Z6293 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6999,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3619,Z7360,Z3619,Z3619⟩⟩,⟨⟨Z999,Z5083,Z7785,Z999⟩,⟨Z1854,(R Z6749 u74 74),Z1854,Z1854⟩,⟨(R u113 Z2936 113),(R Z7094 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3830,Z7445,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4182,(R Z7546 u82 82),Z141⟩,⟨Z1307,Z5422,Z1307,Z1307⟩,⟨Z2136,Z6847,Z2136,Z2136⟩,⟨Z3157,(R Z7225 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R u65 Z443 65),Z4450,Z7632,(R u65 Z443 65)⟩,⟨Z1472,Z5637,Z1472,Z1472⟩,⟨(R u110 Z2330 110),(R Z6946 u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3456,Z7305,Z3456,Z3456⟩⟩,⟨⟨Z676,Z4759,(R Z7711 u89 89),Z676⟩,⟨(R u32 Z1633 32),(R Z6369 u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7019,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3666,Z7382,Z3666,Z3666⟩⟩,⟨⟨Z1044,Z5129,Z1044,Z1044⟩,⟨Z1911,(R Z6767 u85 85),Z1911,Z1911⟩,⟨(R Z2993 u114 114),(R Z7126 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3868,Z7469,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4268,(R Z7568 u85 85),(R u65 Z227 65)⟩,⟨Z1362,Z5449,Z1362,Z1362⟩,⟨Z2189,Z6882,Z2189,Z2189⟩,⟨(R u110 Z3203 110),(R (R Z7242 u74 74) u89 89),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z519,Z4516,(R Z7650 u85 85),Z519⟩,⟨(R (R Z1513 u85 85) u89 89),Z5725,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6963,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3519,Z7322,Z3519,Z3519⟩⟩,⟨⟨Z761,Z4878,Z7739,Z761⟩,⟨(R u2 Z1727 2),(R Z6489 u85 85),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R Z2781 u114 114),(R Z7046 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3708,(R Z7408 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z1121,Z5196,Z1121,Z1121⟩,⟨Z1956,Z6790,Z1956,Z1956⟩,⟨Z3032,(R Z7173 u74 74),Z3032,Z3032⟩,⟨Z3884,(R Z7492 u82 82),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4330,(R Z7586 u89 89),(R Z294 u66 66)⟩,⟨Z1403,Z5488,Z1403,Z1403⟩,⟨Z2231,(R Z6902 u74 74),Z2231,Z2231⟩,⟨Z3322,(R Z7260 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z562 u67 67),Z4578,(R Z7670 u85 85),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),Z5871,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2517 113),(R Z6981 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3561,(R Z7340 u85 85),Z3561,Z3561⟩⟩,⟨⟨Z936,Z4959,Z7762,Z936⟩,⟨(R (R Z1814 u67 67) u115 115),Z6721,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2840,(R Z7071 u89 89),Z2840,Z2840⟩,⟨Z3765,(R Z7427 u85 85),Z3765,Z3765⟩⟩,⟨⟨(R u119 Z1181 119),Z5321,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1995,(R Z6807 u89 89),Z1995,Z1995⟩,⟨Z3078,(R (R Z7190 u74 74) u85 85),Z3078,Z3078⟩,⟨Z4062,(R (R Z7510 u82 82) u85 85),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4140,(R Z7532 u82 82),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5383,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6830 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3131 u57 57),(R (R Z7212 u74 74) u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4422,Z7609,(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5605,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2309,Z6933,Z2309,Z2309⟩,⟨Z3433,(R Z7286 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4698,(R Z7697 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z6345,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2680 u114 114),Z7003,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3644,Z7364,Z3644,Z3644⟩⟩,⟨⟨Z1015,Z5095,Z7798,Z1015⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6753 u74 74) u89 89),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2959,Z7104,Z2959,Z2959⟩,⟨Z3848,Z7452,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z158,Z4204,(R Z7551 u82 82),Z158⟩,⟨Z1314,Z5432,Z1314,Z1314⟩,⟨Z2144,Z6853,Z2144,Z2144⟩,⟨(R Z3179 u46 46),(R (R Z7229 u74 74) u85 85),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u2 Z470 2),Z4462,(R (R Z7636 u85 85) u89 89),(R u2 Z470 2)⟩,⟨Z1478,Z5662,Z1478,Z1478⟩,⟨Z2340,(R Z6950 u82 82),Z2340,Z2340⟩,⟨Z3467,(R (R Z7309 u82 82) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R Z697 u46 46),Z4794,(R Z7717 u89 89),(R Z697 u46 46)⟩,⟨(R u96 Z1645 96),(R Z6379 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2748,Z7029,Z2748,Z2748⟩,⟨Z3675,Z7391,Z3675,Z3675⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5143,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1922,Z6771,Z1922,Z1922⟩,⟨Z2999,Z7131,Z2999,Z2999⟩,⟨Z3872,Z7474,Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4278,(R Z7572 u85 85),(R Z244 u85 85)⟩,⟨Z1371,Z5458,Z1371,Z1371⟩,⟨Z2200,(R Z6887 u82 82),Z2200,Z2200⟩,⟨Z3234,(R (R Z7247 u74 74) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4530,(R Z7654 u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5738,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2404 48),Z6968,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3525,Z7326,Z3525,Z3525⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4912,Z7743,(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1759 u114 114),(R Z6529 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u119 Z2815 119),(R Z7051 u74 74),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3733,(R Z7412 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5247,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1960,(R (R Z6794 u82 82) u85 85),Z1960,Z1960⟩,⟨Z3044,(R (R Z7177 u74 74) u89 89),Z3044,Z3044⟩,⟨Z3990,(R Z7496 u82 82),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4338,Z7590,(R Z299 u66 66)⟩,⟨(R Z1407 u89 89),Z5502,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6906 u74 74) u89 89),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3333,(R Z7265 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z567,Z4602,(R Z7676 u85 85),Z567⟩,⟨(R u96 Z1556 96),Z6061,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2628,(R Z6985 u89 89),Z2628,Z2628⟩,⟨Z3575,(R Z7344 u89 89),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4982,Z7769,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z6726,Z1820,Z1820⟩,⟨(R Z2862 u55 55),Z7081,(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3773,(R Z7432 u85 85),Z3773,Z3773⟩⟩,⟨⟨(R u119 Z1193 119),Z5339,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2015 119),Z6811,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3093,(R Z7194 u74 74),Z3093,Z3093⟩,⟨Z4078,(R (R Z7514 u82 82) u89 89),Z4078,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4154,(R Z7537 u82 82),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1244 96),Z5391,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z6836 u89 89),Z2110,Z2110⟩,⟨Z3137,(R (R Z7216 u74 74) u89 89),Z3137,Z3137⟩⟩,⟨⟨Z374,Z4432,Z7613,Z374⟩,⟨(R u96 Z1450 96),Z5619,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,Z6937,Z2314,Z2314⟩,⟨Z3445,Z7294,Z3445,Z3445⟩⟩,⟨⟨Z658,Z4708,(R Z7702 u89 89),Z658⟩,⟨(R u96 Z1601 96),(R (R Z6353 u82 82) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2688 49),Z7008,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3651,Z7369,Z3651,Z3651⟩⟩,⟨⟨Z1024,Z5114,Z7810,Z1024⟩,⟨Z1885,(R Z6757 u74 74),Z1885,Z1885⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7111 u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3856,Z7456,Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z186,Z4218,(R Z7556 u82 82),Z186⟩,⟨Z1327,Z5437,Z1327,Z1327⟩,⟨(R Z2158 u46 46),Z6858,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3189,(R (R Z7233 u74 74) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R u2 Z474 2),Z4476,(R (R Z7641 u85 85) u89 89),(R u2 Z474 2)⟩,⟨Z1483,Z5675,Z1483,Z1483⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z6954 u82 82),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3501,(R Z7313 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u110 Z717 110),Z4829,(R Z7726 u89 89),(R u110 Z717 110)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6395 u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2755 u50 50),(R Z7038 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3688,(R (R Z7399 u82 82) u85 85),Z3688,Z3688⟩⟩,⟨⟨Z1100,Z5160,Z1100,Z1100⟩,⟨Z1927,Z6780,Z1927,Z1927⟩,⟨(R (R Z3020 u51 51) u57 57),Z7139,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3876,Z7481,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z263,Z4292,(R Z7577 u85 85),Z263⟩,⟨Z1375,Z5474,Z1375,Z1375⟩,⟨Z2205,Z6892,Z2205,Z2205⟩,⟨(R u119 Z3252 119),(R Z7251 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z544,Z4542,(R Z7659 u85 85),Z544⟩,⟨(R u32 Z1521 32),Z5801,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2409 48),(R Z6972 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3536,Z7331,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4937,Z7749,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z6603,Z1765,Z1765⟩,⟨(R u119 Z2823 119),(R Z7057 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3756,Z7416,Z3756,Z3756⟩⟩,⟨⟨Z1149,Z5266,Z1149,Z1149⟩,⟨(R u110 Z1970 110),(R Z6798 u82 82),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z3051 u115 115),(R Z7181 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4012,(R (R (R Z7501 u82 82) u85 85) u89 89),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z320,Z4350,Z7595,Z320⟩,⟨(R Z1412 u89 89),Z5531,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2247 48),(R Z6910 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3341,(R Z7270 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z591,Z4614,(R Z7681 u85 85),Z591⟩,⟨(R u96 Z1560 96),(R Z6181 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6990 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3595,(R Z7350 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5041,Z7774,(R (R Z988 u67 67) u115 115)⟩,⟨Z1826,(R Z6731 u74 74),Z1826,Z1826⟩,⟨(R u119 Z2867 119),(R Z7085 u82 82),(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3799,(R Z7436 u89 89),Z3799,Z3799⟩⟩,⟨⟨(R u32 Z1203 32),Z5346,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6817,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7199 u74 74),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,⟨Z4086,(R (R Z7519 u82 82) u89 89),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4170,(R Z7541 u82 82),(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5398,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2131,Z6840,Z2131,Z2131⟩,⟨Z3153,(R Z7220 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z391,Z4442,Z7621,Z391⟩,⟨(R u96 Z1457 96),Z5631,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u110 Z2326 110),Z6941,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3451,Z7298,Z3451,Z3451⟩⟩,⟨⟨Z668,Z4752,(R Z7706 u89 89),Z668⟩,⟨(R u96 Z1605 96),(R Z6361 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2705 u55 55),Z7013,(R Z2705 u55 55),(R Z2705 u55 55)⟩,⟨Z3656,Z7375,Z3656,Z3656⟩⟩,⟨⟨(R Z1037 u82 82),Z5120,Z7817,(R Z1037 u82 82)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6762 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2978,(R Z7119 u89 89),Z2978,Z2978⟩,⟨Z3860,Z7465,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4254,(R Z7564 u82 82),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5445,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u110 Z2168 110),Z6864,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3193,(R (R Z7238 u74 74) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z478,Z4492,(R Z7645 u85 85),Z478⟩,⟨Z1489,Z5701,Z1489,Z1489⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z6959 u85 85),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3509,(R Z7318 u82 82),Z3509,Z3509⟩⟩,⟨⟨Z737,Z4854,Z7734,Z737⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6421,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2762,(R (R Z7042 u74 74) u89 89),Z2762,Z2762⟩,⟨Z3703,(R Z7403 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z1105,Z5172,Z1105,Z1105⟩,⟨Z1943,Z6784,Z1943,Z1943⟩,⟨Z3026,Z7150,Z3026,Z3026⟩,⟨Z3880,Z7488,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z267,Z4314,(R Z7581 u89 89),Z267⟩,⟨Z1382,Z5481,Z1382,Z1382⟩,⟨Z2212,Z6896,Z2212,Z2212⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7256 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z554,Z4562,(R Z7664 u85 85),Z554⟩,⟨(R u32 Z1532 32),Z5818,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 (R Z2471 u46 46) 48),(R Z6976 u85 85),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,⟨Z3555,(R Z7335 u85 85),Z3555,Z3555⟩⟩,⟨⟨(R u2 Z895 2),Z4945,Z7754,(R u2 Z895 2)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6717 u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7065,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3761,(R (R Z7423 u85 85) u89 89),Z3761,Z3761⟩⟩,⟨⟨Z1160,Z5316,Z1160,Z1160⟩,⟨Z1984,(R Z6803 u82 82),Z1984,Z1984⟩,⟨Z3061,(R Z7186 u74 74),Z3061,Z3061⟩,⟨Z4038,(R (R Z7505 u82 82) u85 85),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4362,Z7599,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z5587,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),(R Z6915 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3393,(R Z7275 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4654,(R Z7688 u89 89),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1573 32),(R Z6207 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2671,Z6994,Z2671,Z2671⟩,⟨Z3615,Z7355,Z3615,Z3615⟩⟩,⟨⟨Z992,Z5079,Z7780,Z992⟩,⟨Z1840,Z6742,Z1840,Z1840⟩,⟨(R u113 Z2924 113),(R Z7089 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3813,(R Z7441 u89 89),Z3813,Z3813⟩⟩,⟨⟨(R u32 Z1212 32),Z5356,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),(R Z6821 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,(R (R (R Z7203 u74 74) u82 82) u85 85),Z3109,Z3109⟩,⟨Z4114,(R Z7523 u82 82),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4132,(R Z7529 u82 82),(R u65 Z30 65)⟩,⟨(R u96 Z1229 96),Z5372,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R Z6827 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3127 u57 57),(R (R Z7208 u74 74) u82 82),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z346,Z4386,Z7605,Z346⟩,⟨(R u32 Z1430 32),Z5600,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2306,Z6923,Z2306,Z2306⟩,⟨Z3428,(R Z7282 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z634,Z4674,(R Z7694 u89 89),Z634⟩,⟨(R u32 Z1578 32),(R Z6295 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7000,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3620,Z7361,Z3620,Z3620⟩⟩,⟨⟨Z1002,Z5089,Z7789,Z1002⟩,⟨Z1860,(R (R Z6750 u74 74) u82 82),Z1860,Z1860⟩,⟨(R Z2942 u89 89),Z7097,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3832,Z7446,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4186,(R Z7547 u82 82),(R u2 Z153 2)⟩,⟨Z1309,Z5423,Z1309,Z1309⟩,⟨Z2138,Z6848,Z2138,Z2138⟩,⟨Z3158,(R Z7226 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z447 65),Z4452,(R (R Z7633 u85 85) u89 89),(R u65 Z447 65)⟩,⟨Z1473,Z5642,Z1473,Z1473⟩,⟨(R u110 Z2331 110),(R (R Z6947 u82 82) u85 85),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3460,Z7306,Z3460,Z3460⟩⟩,⟨⟨Z692,Z4767,(R Z7713 u89 89),Z692⟩,⟨(R u32 Z1642 32),(R Z6373 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7020,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3668,Z7385,Z3668,Z3668⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5131,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1918,(R Z6768 u89 89),Z1918,Z1918⟩,⟨(R Z2994 u114 114),Z7128,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3869,Z7471,Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4270,(R Z7569 u85 85),(R u65 Z231 65)⟩,⟨Z1363,Z5453,Z1363,Z1363⟩,⟨Z2191,Z6883,Z2191,Z2191⟩,⟨(R u110 Z3204 110),(R (R Z7243 u74 74) u89 89),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z522,Z4518,(R Z7651 u85 85),Z522⟩,⟨(R (R Z1514 u85 85) u89 89),Z5727,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u110 Z2399 110),Z6964,(R u110 Z2399 110),(R u110 Z2399 110)⟩,⟨Z3521,Z7323,Z3521,Z3521⟩⟩,⟨⟨Z764,Z4905,Z7740,Z764⟩,⟨(R u2 Z1730 2),(R Z6493 u89 89),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R Z2782 u114 114),(R Z7047 u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3710,(R Z7409 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z1137,Z5202,Z1137,Z1137⟩,⟨Z1957,Z6791,Z1957,Z1957⟩,⟨Z3035,(R (R Z7174 u74 74) u82 82),Z3035,Z3035⟩,⟨Z3885,(R Z7493 u82 82),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4332,(R Z7587 u89 89),(R Z295 u66 66)⟩,⟨Z1404,Z5493,Z1404,Z1404⟩,⟨Z2235,(R (R Z6903 u74 74) u82 82),Z2235,Z2235⟩,⟨Z3324,(R Z7262 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z563 u67 67),Z4582,(R Z7671 u85 85),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z6041,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2518 113),(R Z6982 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3563,(R Z7341 u85 85),Z3563,Z3563⟩⟩,⟨⟨Z941,Z4960,Z7766,Z941⟩,⟨(R (R Z1815 u67 67) u115 115),Z6722,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2852,Z7072,Z2852,Z2852⟩,⟨Z3767,(R Z7428 u85 85),Z3767,Z3767⟩⟩,⟨⟨(R u119 Z1184 119),Z5322,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1998 u55 55),Z6808,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3080,(R (R Z7191 u74 74) u89 89),Z3080,Z3080⟩,⟨Z4070,(R (R Z7511 u82 82) u85 85),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4142,(R Z7533 u82 82),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1238 96),Z5384,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6831 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3132,(R (R Z7213 u74 74) u82 82),Z3132,Z3132⟩⟩,⟨⟨(R Z351 u67 67),Z4424,Z7610,(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z5607,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,(R Z6934 u85 85),Z2310,Z2310⟩,⟨Z3434,(R Z7291 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z651,Z4702,(R Z7698 u89 89),Z651⟩,⟨(R u32 Z1582 32),Z6347,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2681,Z7004,Z2681,Z2681⟩,⟨Z3645,Z7365,Z3645,Z3645⟩⟩,⟨⟨Z1021,Z5096,Z7800,Z1021⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6754 u74 74),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2962,(R (R Z7107 u85 85) u89 89),Z2962,Z2962⟩,⟨Z3852,Z7453,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z161,Z4206,(R Z7552 u82 82),Z161⟩,⟨Z1315,Z5434,Z1315,Z1315⟩,⟨Z2145,Z6854,Z2145,Z2145⟩,⟨(R Z3181 u46 46),(R (R Z7230 u74 74) u85 85),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z471,Z4466,(R (R Z7637 u85 85) u89 89),Z471⟩,⟨Z1479,Z5663,Z1479,Z1479⟩,⟨Z2341,(R Z6951 u82 82),Z2341,Z2341⟩,⟨Z3488,(R Z7310 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z705,Z4802,(R Z7720 u89 89),Z705⟩,⟨(R u96 Z1648 96),(R Z6381 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2749,Z7030,Z2749,Z2749⟩,⟨Z3677,Z7395,Z3677,Z3677⟩⟩,⟨⟨Z1095,Z5146,Z1095,Z1095⟩,⟨Z1923,Z6773,Z1923,Z1923⟩,⟨Z3005,Z7132,Z3005,Z3005⟩,⟨Z3873,Z7476,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z247,Z4280,(R Z7573 u85 85),Z247⟩,⟨Z1372,Z5459,Z1372,Z1372⟩,⟨Z2201,(R Z6889 u85 85),Z2201,Z2201⟩,⟨(R Z3235 u55 55),(R Z7248 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4534,(R Z7655 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5745,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),Z6969,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,Z7327,Z3528,Z3528⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4914,Z7745,(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6533,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u119 Z2816 119),(R Z7052 u74 74),(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3735,Z7413,Z3735,Z3735⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5260,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u110 Z1967 110),(R (R Z6795 u82 82) u89 89),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z3046 u115 115),(R Z7178 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3998,(R Z7498 u82 82),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z300,Z4342,Z7591,Z300⟩,⟨(R Z1408 u89 89),Z5512,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6907 u74 74),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3335,(R Z7266 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z587,Z4604,(R Z7677 u85 85),Z587⟩,⟨(R u96 Z1557 96),Z6063,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2645,(R Z6986 u89 89),Z2645,Z2645⟩,⟨Z3578,(R Z7345 u89 89),Z3578,Z3578⟩⟩,⟨⟨(R Z984 u115 115),Z4986,Z7770,(R Z984 u115 115)⟩,⟨Z1821,Z6728,Z1821,Z1821⟩,⟨(R Z2864 u55 55),(R Z7082 u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3774,(R Z7433 u85 85),Z3774,Z3774⟩⟩,⟨⟨(R u119 Z1194 119),Z5340,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2016,Z6813,Z2016,Z2016⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7195 u74 74),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,⟨Z4080,(R (R Z7515 u82 82) u89 89),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4158,(R Z7538 u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1245 96),Z5392,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,(R Z6837 u89 89),Z2116,Z2116⟩,⟨Z3143,(R Z7217 u74 74),Z3143,Z3143⟩⟩,⟨⟨Z377,Z4434,Z7615,Z377⟩,⟨(R u96 Z1451 96),Z5620,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2315,Z6938,Z2315,Z2315⟩,⟨Z3446,(R Z7295 u85 85),Z3446,Z3446⟩⟩,⟨⟨Z665,Z4714,(R Z7703 u89 89),Z665⟩,⟨(R u96 Z1602 96),(R (R Z6355 u82 82) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2698 49),Z7009,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3652,Z7370,Z3652,Z3652⟩⟩,⟨⟨Z1025,Z5115,Z7811,Z1025⟩,⟨(R Z1892 u33 33),(R Z6758 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7113 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3857,Z7458,Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z187,Z4234,(R Z7558 u82 82),Z187⟩,⟨Z1330,Z5438,Z1330,Z1330⟩,⟨(R Z2159 u46 46),Z6860,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u110 Z3190 110),(R (R Z7235 u74 74) u85 85),(R u110 Z3190 110),(R u110 Z3190 110)⟩⟩,⟨⟨Z475,Z4478,(R (R Z7642 u85 85) u89 89),Z475⟩,⟨Z1484,Z5679,Z1484,Z1484⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z6956 u82 82),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3503,(R Z7314 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z724,Z4833,(R Z7731 u89 89),Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6397 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2756 u50 50),(R (R Z7039 u74 74) u82 82),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3697,(R (R Z7400 u82 82) u89 89),Z3697,Z3697⟩⟩,⟨⟨Z1101,Z5164,Z1101,Z1101⟩,⟨Z1930,(R Z6781 u85 85),Z1930,Z1930⟩,⟨(R (R Z3021 u51 51) u57 57),Z7142,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3877,Z7482,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z4294,(R Z7578 u89 89),(R u2 Z264 2)⟩,⟨Z1376,Z5475,Z1376,Z1376⟩,⟨Z2206,Z6893,Z2206,Z2206⟩,⟨(R u119 Z3255 119),(R Z7252 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z545,Z4546,(R Z7660 u85 85),Z545⟩,⟨(R u32 Z1522 32),Z5802,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),(R Z6973 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3540,(R (R Z7332 u85 85) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4939,Z7751,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z6641,Z1770,Z1770⟩,⟨(R u119 Z2827 119),Z7058,(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z3758,Z7418,Z3758,Z3758⟩⟩,⟨⟨Z1151,Z5267,Z1151,Z1151⟩,⟨Z1977,(R Z6799 u82 82),Z1977,Z1977⟩,⟨Z3052,(R Z7182 u74 74),Z3052,Z3052⟩,⟨Z4014,(R (R Z7502 u82 82) u85 85),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4352,Z7596,(R (R Z321 u3 3) u5 5)⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R u48 Z2249 48),(R Z6911 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3384,(R Z7271 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4618,(R Z7685 u85 85),Z599⟩,⟨(R u96 Z1561 96),(R (R Z6185 u74 74) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6991 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3596,(R Z7351 u89 89),Z3596,Z3596⟩⟩,⟨⟨Z989,Z5062,Z7775,Z989⟩,⟨Z1828,(R Z6734 u82 82),Z1828,Z1828⟩,⟨(R u119 Z2870 119),(R Z7086 u82 82),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3800,(R Z7437 u89 89),Z3800,Z3800⟩⟩,⟨⟨(R u32 Z1206 32),Z5351,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7200 u74 74),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,⟨Z4094,(R (R Z7520 u82 82) u89 89),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4172,(R Z7543 u82 82),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5402,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2133,Z6841,Z2133,Z2133⟩,⟨Z3154,(R Z7221 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4444,Z7625,(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1458 96),Z5632,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u110 Z2327 110),Z6943,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3452,Z7300,Z3452,Z3452⟩⟩,⟨⟨Z669,Z4753,(R Z7707 u89 89),Z669⟩,⟨(R u96 Z1606 96),(R Z6363 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7014,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3658,Z7376,Z3658,Z3658⟩⟩,⟨⟨(R Z1038 u82 82),Z5121,Z7821,(R Z1038 u82 82)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6763 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2984,(R Z7122 u89 89),Z2984,Z2984⟩,⟨Z3861,Z7466,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4256,(R Z7565 u82 82),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5446,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2170,Z6867,Z2170,Z2170⟩,⟨(R u110 Z3194 110),(R (R Z7239 u74 74) u89 89),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u2 Z479 2),Z4494,(R Z7646 u85 85),(R u2 Z479 2)⟩,⟨Z1490,Z5717,Z1490,Z1490⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z6960 u89 89),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨Z3510,(R Z7319 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z747,Z4869,Z7735,Z747⟩,⟨Z1712,Z6425,Z1712,Z1712⟩,⟨Z2774,(R Z7043 u74 74),Z2774,Z2774⟩,⟨Z3704,(R Z7404 u82 82),Z3704,Z3704⟩⟩,⟨⟨Z1107,Z5177,Z1107,Z1107⟩,⟨(R Z1948 u46 46),Z6785,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3028,Z7151,Z3028,Z3028⟩,⟨Z3881,(R (R Z7489 u82 82) u85 85),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z277,Z4318,(R Z7582 u89 89),Z277⟩,⟨Z1385,Z5482,Z1385,Z1385⟩,⟨Z2214,Z6898,Z2214,Z2214⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7257 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z557,Z4564,(R Z7665 u85 85),Z557⟩,⟨(R u32 Z1533 32),Z5822,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6977 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3557,(R Z7336 u85 85),Z3557,Z3557⟩⟩,⟨⟨(R u2 Z897 2),Z4946,Z7757,(R u2 Z897 2)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6718,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7066,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3762,(R Z7424 u85 85),Z3762,Z3762⟩⟩,⟨⟨(R Z1172 u55 55),Z5318,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1988,(R Z6804 u82 82),Z1988,Z1988⟩,⟨Z3066,(R Z7187 u74 74),Z3066,Z3066⟩,⟨Z4042,(R (R Z7506 u82 82) u85 85),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z329,Z4366,Z7600,Z329⟩,⟨(R u32 Z1420 32),Z5589,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z6916 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,(R Z7276 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z618,Z4656,(R Z7689 u89 89),Z618⟩,⟨(R u32 Z1574 32),(R Z6221 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2672,Z6995,Z2672,Z2672⟩,⟨Z3616,Z7356,Z3616,Z3616⟩⟩,⟨⟨Z993,Z5080,Z7781,Z993⟩,⟨Z1844,Z6745,Z1844,Z1844⟩,⟨(R u113 Z2927 113),(R Z7090 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3823,(R Z7442 u89 89),Z3823,Z3823⟩⟩,⟨⟨(R u32 Z1215 32),Z5357,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R Z6822 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3114,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3114,Z3114⟩,⟨Z4122,(R Z7524 u82 82),Z4122,Z4122⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R Z7530 u82 82),(R u65 Z31 65)⟩,⟨(R u96 Z1232 96),Z5376,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R Z6828 u85 85),Z2083,Z2083⟩,⟨(R Z3128 u57 57),(R (R Z7209 u74 74) u82 82),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4394,Z7606,(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z5601,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2307,Z6931,Z2307,Z2307⟩,⟨Z3430,(R Z7284 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4676,(R Z7695 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6307 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7001,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3632,Z7362,Z3632,Z3632⟩⟩,⟨⟨Z1005,Z5091,Z7794,Z1005⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6751 u74 74),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2946,Z7099,Z2946,Z2946⟩,⟨Z3842,Z7448,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4194,(R Z7549 u82 82),(R u2 Z156 2)⟩,⟨Z1311,Z5430,Z1311,Z1311⟩,⟨Z2139,Z6849,Z2139,Z2139⟩,⟨Z3163,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u65 Z450 65),Z4454,(R (R Z7634 u85 85) u89 89),(R u65 Z450 65)⟩,⟨Z1474,Z5646,Z1474,Z1474⟩,⟨Z2338,(R (R Z6948 u82 82) u89 89),Z2338,Z2338⟩,⟨Z3462,(R Z7307 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R Z694 u46 46),Z4773,(R Z7715 u89 89),(R Z694 u46 46)⟩,⟨(R u96 Z1643 96),(R Z6375 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2724 113),Z7024,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3670,Z7389,Z3670,Z3670⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5139,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1919,Z6769,Z1919,Z1919⟩,⟨(R Z2996 u114 114),Z7129,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3870,Z7472,Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4272,(R Z7570 u85 85),(R u65 Z233 65)⟩,⟨Z1364,Z5456,Z1364,Z1364⟩,⟨Z2192,(R Z6884 u74 74),Z2192,Z2192⟩,⟨(R Z3206 u128 128),(R (R Z7245 u74 74) u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z531,Z4522,(R Z7652 u85 85),Z531⟩,⟨(R Z1515 u89 89),Z5730,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2402 48),Z6965,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3522,Z7324,Z3522,Z3522⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4906,Z7741,(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6495 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2783 u114 114),(R Z7048 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3716,(R Z7410 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z1141,Z5208,Z1141,Z1141⟩,⟨(R u110 Z1958 110),Z6792,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z3037,(R Z7175 u74 74),Z3037,Z3037⟩,⟨Z3886,(R Z7494 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4334,Z7588,(R Z296 u66 66)⟩,⟨Z1405,Z5494,Z1405,Z1405⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6904 u74 74),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3328,(R Z7263 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z564 u67 67),Z4588,(R Z7672 u85 85),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),(R Z6045 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2519 113),(R Z6983 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3564,(R Z7342 u85 85),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4961,Z7767,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6723,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2853,Z7076,Z2853,Z2853⟩,⟨Z3769,(R Z7429 u85 85),Z3769,Z3769⟩⟩,⟨⟨Z1191,Z5326,Z1191,Z1191⟩,⟨(R Z2001 u55 55),Z6809,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3082,(R Z7192 u74 74),Z3082,Z3082⟩,⟨Z4072,(R (R Z7512 u82 82) u89 89),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4146,(R Z7534 u82 82),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u96 Z1241 96),Z5385,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6832 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3134,(R (R Z7214 u74 74) u82 82),Z3134,Z3134⟩⟩,⟨⟨(R Z352 u67 67),Z4426,Z7611,(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z5617,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2312,(R Z6935 u89 89),Z2312,Z2312⟩,⟨Z3437,(R Z7292 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z653,Z4704,(R Z7699 u89 89),Z653⟩,⟨(R u96 Z1599 96),(R Z6349 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2686 49),Z7006,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3647,Z7367,Z3647,Z3647⟩⟩,⟨⟨Z1022,Z5097,Z7801,Z1022⟩,⟨Z1871,(R Z6755 u74 74),Z1871,Z1871⟩,⟨Z2965,(R Z7108 u85 85),Z2965,Z2965⟩,⟨Z3854,Z7454,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z184,Z4210,(R Z7554 u82 82),Z184⟩,⟨Z1316,Z5435,Z1316,Z1316⟩,⟨Z2146,Z6856,Z2146,Z2146⟩,⟨(R Z3182 u46 46),(R (R Z7231 u74 74) u85 85),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z472,Z4470,(R (R Z7638 u85 85) u89 89),Z472⟩,⟨Z1480,Z5673,Z1480,Z1480⟩,⟨(R Z2347 u111 111),(R Z6952 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3496,(R Z7311 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u110 Z706 110),Z4807,(R Z7724 u89 89),(R u110 Z706 110)⟩,⟨(R u96 Z1649 96),(R Z6389 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2750,Z7035,Z2750,Z2750⟩,⟨Z3680,Z7397,Z3680,Z3680⟩⟩,⟨⟨Z1096,Z5157,Z1096,Z1096⟩,⟨Z1924,Z6778,Z1924,Z1924⟩,⟨Z3009,Z7134,Z3009,Z3009⟩,⟨Z3874,Z7478,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z261,Z4286,(R Z7575 u85 85),Z261⟩,⟨Z1373,Z5463,Z1373,Z1373⟩,⟨Z2203,(R Z6890 u89 89),Z2203,Z2203⟩,⟨(R Z3236 u55 55),(R Z7249 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4536,(R Z7657 u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,Z5796,Z1519,Z1519⟩,⟨(R u48 Z2407 48),Z6970,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3531,Z7329,Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4920,Z7746,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6541,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u119 Z2821 119),(R Z7054 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3737,Z7414,Z3737,Z3737⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5263,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u110 Z1968 110),(R Z6796 u82 82),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z3047 u115 115),(R Z7179 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4006,(R Z7499 u82 82),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z308,Z4344,Z7592,Z308⟩,⟨(R Z1409 u89 89),Z5516,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2241 u111 111),(R Z6908 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3337,(R Z7267 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z588,Z4606,(R Z7679 u85 85),Z588⟩,⟨(R u96 Z1558 96),Z6081,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2646,(R Z6987 u89 89),Z2646,Z2646⟩,⟨Z3589,(R Z7346 u89 89),Z3589,Z3589⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4990,Z7771,(R (R Z985 u67 67) u115 115)⟩,⟨Z1822,Z6729,Z1822,Z1822⟩,⟨(R Z2865 u55 55),(R (R Z7083 u82 82) u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3793,(R Z7434 u89 89),Z3793,Z3793⟩⟩,⟨⟨(R Z1195 u85 85),Z5343,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2019 119),Z6815,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3100 u128 128),(R Z7196 u74 74),(R Z3100 u128 128),(R Z3100 u128 128)⟩,⟨Z4082,(R (R Z7516 u82 82) u89 89),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4162,(R Z7539 u82 82),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1247 96),Z5396,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2125,(R Z6838 u89 89),Z2125,Z2125⟩,⟨Z3144,(R Z7218 u74 74),Z3144,Z3144⟩⟩,⟨⟨Z379,Z4436,Z7616,Z379⟩,⟨(R u96 Z1452 96),Z5624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2318 u46 46),Z6939,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3447,(R Z7296 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z666,Z4722,(R Z7704 u89 89),Z666⟩,⟨(R u96 Z1603 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2699 49),Z7010,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3653,Z7372,Z3653,Z3653⟩⟩,⟨⟨Z1035,Z5118,Z7815,Z1035⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6759 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7117 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3858,Z7459,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4236,(R Z7559 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨Z1333,Z5442,Z1333,Z1333⟩,⟨(R Z2162 u46 46),Z6861,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3191,(R (R Z7236 u74 74) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R u2 Z476 2),Z4486,(R Z7643 u85 85),(R u2 Z476 2)⟩,⟨Z1485,Z5686,Z1485,Z1485⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z6957 u82 82),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3505,(R Z7315 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z735,Z4850,(R Z7732 u89 89),Z735⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6399 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2757 u50 50),(R Z7040 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3699,(R Z7401 u82 82),Z3699,Z3699⟩⟩,⟨⟨Z1102,Z5167,Z1102,Z1102⟩,⟨Z1931,(R Z6782 u89 89),Z1931,Z1931⟩,⟨(R (R Z3023 u51 51) u57 57),Z7144,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3878,Z7486,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4296,(R Z7579 u89 89),(R u2 Z265 2)⟩,⟨Z1378,Z5476,Z1378,Z1378⟩,⟨Z2208,Z6894,Z2208,Z2208⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7254 u74 74),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z550,Z4550,(R Z7661 u85 85),Z550⟩,⟨(R u32 Z1530 32),Z5806,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R Z6974 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3543,(R Z7333 u85 85),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4940,Z7752,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6714 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u119 Z2833 119),Z7061,(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3759,Z7421,Z3759,Z3759⟩⟩,⟨⟨Z1154,Z5314,Z1154,Z1154⟩,⟨Z1978,(R Z6800 u82 82),Z1978,Z1978⟩,⟨Z3054,(R Z7183 u74 74),Z3054,Z3054⟩,⟨Z4022,(R (R Z7503 u82 82) u85 85),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4354,Z7597,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z5558,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),(R Z6912 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,(R Z7272 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4632,(R Z7686 u85 85),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1570,(R Z6193 u74 74),Z1570,Z1570⟩,⟨(R (R Z2651 u50 50) u51 51),Z6992,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3613,(R Z7352 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z990,Z5073,Z7777,Z990⟩,⟨Z1830,(R Z6737 u89 89),Z1830,Z1830⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7087 u82 82),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,⟨Z3808,(R Z7438 u89 89),Z3808,Z3808⟩⟩,⟨⟨(R u32 Z1209 32),Z5353,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R Z6819 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3105,(R Z7201 u74 74),Z3105,Z3105⟩,⟨Z4102,(R (R Z7521 u82 82) u89 89),Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4174,(R Z7544 u82 82),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5411,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2134,Z6842,Z2134,Z2134⟩,⟨Z3155,(R Z7222 u74 74),Z3155,Z3155⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4446,Z7626,(R (R Z404 u80 80) u104 104)⟩,⟨Z1466,Z5633,Z1466,Z1466⟩,⟨(R u110 Z2328 110),Z6944,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3454,Z7301,Z3454,Z3454⟩⟩,⟨⟨Z670,Z4755,(R Z7709 u89 89),Z670⟩,⟨(R u96 Z1607 96),(R Z6365 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2712 113),Z7015,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3663,Z7378,Z3663,Z3663⟩⟩,⟨⟨(R Z1039 u82 82),Z5122,Z7824,(R Z1039 u82 82)⟩,⟨Z1901,(R Z6765 u82 82),Z1901,Z1901⟩,⟨Z2985,(R Z7123 u89 89),Z2985,Z2985⟩,⟨Z3863,Z7467,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4262,(R Z7566 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5447,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u110 Z2179 110),Z6871,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u110 Z3201 110),(R (R Z7240 u74 74) u89 89),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z512,Z4496,(R Z7647 u85 85),Z512⟩,⟨Z1502,Z5718,Z1502,Z1502⟩,⟨(R u112 (R u110 Z2388 110) 112),Z6961,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3514,(R Z7320 u85 85),Z3514,Z3514⟩⟩,⟨⟨Z748,Z4871,Z7736,Z748⟩,⟨Z1723,Z6427,Z1723,Z1723⟩,⟨Z2775,(R Z7044 u74 74),Z2775,Z2775⟩,⟨Z3706,(R Z7405 u82 82),Z3706,Z3706⟩⟩,⟨⟨Z1108,Z5182,Z1108,Z1108⟩,⟨(R Z1950 u46 46),Z6786,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3029,Z7152,Z3029,Z3029⟩,⟨Z3882,(R (R Z7490 u82 82) u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z287,Z4320,(R Z7583 u89 89),Z287⟩,⟨Z1394,Z5483,Z1394,Z1394⟩,⟨Z2229,Z6899,Z2229,Z2229⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7258 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z559 u67 67),Z4568,(R Z7666 u85 85),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),Z5846,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2515 113),(R Z6979 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,(R Z7337 u85 85),Z3559,Z3559⟩⟩,⟨⟨(R u2 Z900 2),Z4951,Z7760,(R u2 Z900 2)⟩,⟨Z1796,(R Z6719 u85 85),Z1796,Z1796⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7067,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3763,(R Z7425 u85 85),Z3763,Z3763⟩⟩,⟨⟨(R Z1173 u55 55),Z5319,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1990,(R Z6805 u82 82),Z1990,Z1990⟩,⟨Z3067,(R (R Z7188 u74 74) u82 82),Z3067,Z3067⟩,⟨Z4050,(R (R Z7507 u82 82) u85 85),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z334,Z4370,Z7602,Z334⟩,⟨(R u32 Z1424 32),Z5592,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),(R Z6918 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R Z7277 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z621,Z4658,(R Z7690 u89 89),Z621⟩,⟨(R u32 Z1575 32),(R Z6223 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2673,Z6996,Z2673,Z2673⟩,⟨Z3617,Z7357,Z3617,Z3617⟩⟩,⟨⟨Z996,Z5081,Z7782,Z996⟩,⟨Z1847,Z6747,Z1847,Z1847⟩,⟨(R u113 Z2930 113),(R Z7092 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3827,(R Z7443 u89 89),Z3827,Z3827⟩⟩,⟨⟨(R u32 Z1216 32),Z5364,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),(R Z6823 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,(R (R Z7205 u74 74) u82 82),Z3115,Z3115⟩,⟨Z4126,(R Z7525 u82 82),Z4126,Z4126⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41624 ok41624)
