import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s21981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298239971626505338924) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 891800691847462924) (lf 101716168319113) (lf 101716168319113)) (node (lf 1108007568553853078) (lf 103361341423676) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023743041)) (node (node (lf 3154370575) (lf 9298276031209849946212) (lf 3154370575) (lf 3154370575)) (node (lf 434227) (lf 7248510988) (lf 434227) (lf 434227)) (lf 70925010313297) (lf 3424553)) (node (node (lf 48929945329673) (lf 16576774158) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026805) (lf 1071953475719790606) (lf 35738222026805) (lf 35738222026805)) (lf 68726792429613) (lf 3178861)) (node (node (lf 122606218076311) (lf 999873890375286792) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 1153006175592775706) (lf 1630279) (lf 1630279)) (lf 16980549813) (lf 7379454319987958022172))) (node (node (node (lf 1335431) (lf 9298276004821570879540) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 90167201529868) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526963769369) (lf 7248511056) (lf 66526963769369) (lf 66526963769369)) (lf 9482770506747171700928)) (node (node (lf 3288604685) (lf 135799618306060) (lf 3288604685) (lf 3288604685)) (node (lf 6936804533563976614036) (lf 1071938082556772366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852630117) (lf 3440955)) (node (node (lf 50031738724379) (lf 98418102501424) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472877) (lf 5906235406) (lf 139101174472877) (lf 139101174472877)) (lf 131957436235950) (lf 3252619)) (node (node (lf 11208532131) (lf 74772965359624) (lf 11208532131) (lf 11208532131)) (node (lf 4899528713) (lf 792723697592254500) (lf 4899528713) (lf 4899528713)) (lf 113643749955258445950812216) (lf 8855337961075482624028))) (node (node (node (lf 1105927) (lf 9298167929425630068808) (lf 1105927) (lf 1105927)) (node (lf 103365905588388) (lf 96762929217548) (lf 103365905588388) (lf 103365905588388)) (lf 68725718605853) (lf 3178765)) (node (node (lf 1220629) (lf 12013207564) (lf 1220629) (lf 1220629)) (node (lf 2023615) (lf 87966299193358) (lf 2023615) (lf 2023615)) (lf 7584145509) (lf 3244363)) (node (node (lf 15944730714125) (lf 16576774224) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 1071978764487606286) (lf 17114325179) (lf 17114325179)) (lf 62129722499121) (lf 774704902311346204)) (node (node (lf 125906229469349) (lf 122052099031052) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 90167201890340) (lf 7449747535) (lf 7449747535)) (lf 70926889492541) (lf 9150593953745941037086))) (node (node (node (lf 110512261111943) (lf 8855446079352376918102) (lf 110512261111943) (lf 110512261111943)) (node (lf 130854635831471) (lf 108857825738764) (lf 130854635831471) (lf 130854635831471)) (lf 123160269340830) (lf 3326229)) (node (node (lf 7822230218758660702340) (lf 135801497583630) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405299277976) (lf 103358119886862) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8121098313) (lf 3195229)) (node (node (lf 103914654638235) (lf 74772964802568) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557171377) (lf 81371108868116) (lf 106115557171377) (lf 106115557171377)) (lf 2056371) (lf 7084252369413516525592)) (node (node (lf 15503515811) (lf 1153002877057400844) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 846773492338098224) (lf 1744981) (lf 1744981)) (lf 115457138711704186634747966) (lf 6862999537914772619308)))) (node (node (node (node (lf 90119) (lf 9372080991117006307372) (lf 90119) (lf 90119)) (node (lf 58826892337187) (lf 999887084514967564) (lf 58826892337187) (lf 58826892337187)) (node (lf 53332287348809) (lf 108857825820742) (lf 53332287348809) (lf 53332287348809)) (lf 70926084087873)) (node (node (lf 2214715405) (lf 98415417589768) (lf 2214715405) (lf 2214715405)) (node (lf 1532083) (lf 1071978764487606284) (lf 1532083) (lf 1532083)) (lf 53332287299617) (lf 3260715)) (node (node (lf 84628054252200188107210772) (lf 98416223453204) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064504349) (lf 103359999082510) (lf 33539064504349) (lf 33539064504349)) (lf 13429788191944845590572) (lf 3309933)) (node (node (lf 123705863954585) (lf 666607517010395144) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217785703672605851654) (lf 87966299275296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 991351) (lf 6641602571436743295004))) (node (node (node (lf 872488965) (lf 8855401031261475225664) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 103358119886860) (lf 59926672416805) (lf 59926672416805)) (node (lf 103972048137830297584173080) (lf 1071978764487606352) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 9482761497348356702400)) (node (node (lf 5436219401) (lf 16576233484) (lf 5436219401) (lf 5436219401)) (node (lf 466967) (lf 846761396367736846) (lf 466967) (lf 466967)) (lf 134155788370084) (lf 3375425)) (node (node (lf 85232590957989897477251082) (lf 103366106153020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9298023808194401697964) (lf 130849266335758) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1974385) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 1152996279988125704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286921) (lf 90167201579044) (lf 5973286921) (lf 5973286921)) (lf 140754200477880) (lf 8486466129995403804700))) (node (node (node (lf 4764917767) (lf 8855473093253559795784) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060943) (lf 1071953475719790604) (lf 61026184060943) (lf 61026184060943)) (lf 12839492374438441861148) (lf 3293453)) (node (node (lf 83417800140907063963435012) (lf 16576774156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 1071944679626637326) (lf 3825639465) (lf 3825639465)) (lf 8121098343) (lf 3178833)) (node (node (lf 51129237069837) (lf 140754065293392) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 693635711844433940) (lf 1581121) (lf 1581121)) (lf 16175186096) (lf 1080949679992627228)) (node (node (lf 6641602578041397330052) (lf 693635708220506124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181903) (lf 96762392346666) (lf 5302181903) (lf 5302181903)) (lf 141304224768189) (lf 8486403086197690269736))) (node (node (node (lf 756688309476966532) (lf 9150666042126304673878) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416622125) (lf 5906235404) (lf 35737416622125) (lf 35737416622125)) (lf 1843297) (lf 3162395)) (node (node (lf 2080579607) (lf 5369126926) (lf 2080579607) (lf 2080579607)) (node (lf 67623924883483) (lf 6174359566) (lf 67623924883483) (lf 67623924883483)) (lf 13282196226605658701896) (lf 3342685)) (node (node (lf 103364831715476) (lf 1152996279987568648) (lf 103364831715476) (lf 103364831715476)) (node (lf 141300197728417) (lf 720660608143589402) (lf 141300197728417) (lf 141300197728417)) (lf 9224480056518695862450) (lf 8855211858086892765208)) (node (node (lf 8486285992611741450374) (lf 792718200033984524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916693) (lf 891809489417191472) (lf 14295916693) (lf 14295916693)) (lf 141304358887615) (lf 7084387488397454164012)))) (node (node (node (node (lf 286739) (lf 8855392014166615818286) (lf 286739) (lf 286739)) (node (lf 90068884532266470469812234) (lf 90162772344844) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106505241) (lf 1153030364848586822) (lf 48934106505241) (lf 48934106505241)) (lf 141304359002337)) (node (node (lf 3288457225) (lf 135798812950536) (lf 3288457225) (lf 3288457225)) (node (lf 31339638464533) (lf 738671705165299726) (lf 31339638464533) (lf 31339638464533)) (lf 15101313184) (lf 3440943)) (node (node (lf 84122774184073) (lf 135800424103968) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 1071960072789655566) (lf 35738221977629) (lf 35738221977629)) (lf 69826572574827) (lf 3244399)) (node (node (lf 864779649745649816) (lf 74772159741960) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 126457260597382) (lf 846764696245076000) (lf 126457260597382) (lf 126457260597382)) (lf 2040055) (lf 9297933718055750565916))) (node (node (node (lf 2483134469) (lf 9150666030031676768320) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 6174359564) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376104027) (lf 1153052355081388112) (lf 6376104027) (lf 6376104027)) (lf 3318163)) (node (node (lf 1812111379) (lf 103366105989132) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 84668569567246) (lf 1564857) (lf 1564857)) (lf 7449927751) (lf 3162439)) (node (node (lf 86871888846994) (lf 135802974240838) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362592287) (lf 7248478222) (lf 4362592287) (lf 4362592287)) (lf 62129856946225) (lf 3383707)) (node (node (lf 88255274414894044227608580) (lf 90162369511436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 876623) (lf 846766896073637924) (lf 876623) (lf 876623)) (lf 8255135803) (lf 9298167905236374257692))) (node (node (node (lf 13355786375) (lf 9298276015816687157320) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585067) (lf 103359999082508) (lf 61027123585067) (lf 61027123585067)) (lf 69825498701911) (lf 3244303)) (node (node (lf 83418980840616371454885892) (lf 98416222961678) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639513) (lf 891802890870751246) (lf 8120639513) (lf 8120639513)) (lf 8121016361) (lf 3293521)) (node (node (lf 33537319477261) (lf 720650709317550088) (lf 33537319477261) (lf 33537319477261)) (node (lf 96718788228421268288241696) (lf 81369229508628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2056437) (lf 1080958476085649452)) (node (node (lf 8412526040113556504708) (lf 792714901499052044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6510223439) (lf 103361341259818) (lf 6510223439) (lf 6510223439)) (lf 140754468946108) (lf 9150593959243499175976))) (node (node (node (lf 900812294652502150) (lf 9298240000213807661152) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030849709) (lf 130849266335756) (lf 132503030849709) (lf 132503030849709)) (lf 53332690051105) (lf 3293467)) (node (node (lf 10671546515) (lf 12013207566) (lf 10671546515) (lf 10671546515)) (node (lf 138001528627387) (lf 140746078633998) (lf 138001528627387) (lf 138001528627387)) (lf 8255283307) (lf 3277151)) (node (node (lf 17044242358287) (lf 738665108095483912) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445602264933595480224) (lf 846761397710192666) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7852564533) (lf 9150539907251877609496)) (node (node (lf 2751766537) (lf 84668301131788) (lf 2751766537) (lf 2751766537)) (node (lf 52232775721043) (lf 96764271657008) (lf 52232775721043) (lf 52232775721043)) (lf 9445881521099733975230) (lf 8855337969871575646252)))) (node (node (node (node (lf 1106053) (lf 7084387492795500675124) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 90165322481676) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287332377) (lf 7248478288) (lf 53332287332377) (lf 53332287332377)) (lf 141304224686305)) (node (node (lf 5436219407) (lf 74774777298952) (lf 5436219407) (lf 5436219407)) (node (lf 103916265447589) (lf 891794094777597966) (lf 103916265447589) (lf 103916265447589)) (lf 15369789603) (lf 3522869)) (node (node (lf 101715094446217) (lf 98418102239274) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661785629) (lf 108857825738766) (lf 33538661785629) (lf 33538661785629)) (lf 110620845065368920025317422) (lf 3391859)) (node (node (lf 1008911880453079192) (lf 891787498379329544) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 48933703852103) (lf 999887084515360800) (lf 48933703852103) (lf 48933703852103)) (lf 2039929) (lf 7896017197248293535772))) (node (node (node (lf 1122437) (lf 8855392028460266979400) (lf 1122437) (lf 1122437)) (node (lf 103915728511141) (lf 140746078633996) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376087579) (lf 1153043558988234844) (lf 6376087579) (lf 6376087579)) (lf 3211529)) (node (node (lf 14161191059) (lf 5369126924) (lf 14161191059) (lf 14161191059)) (node (lf 1466535) (lf 87963749056526) (lf 1466535) (lf 1466535)) (lf 1108016365720846534) (lf 3293511)) (node (node (lf 1286173) (lf 12013240400) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 7248510990) (lf 8523341871) (lf 8523341871)) (lf 7584194641) (lf 3211649)) (node (node (lf 125905692565667) (lf 108856348885004) (lf 125905692565667) (lf 125905692565667)) (node (lf 876635) (lf 891802893421166628) (lf 876635) (lf 876635)) (lf 2072701) (lf 9372062967922403770396))) (node (node (node (lf 1122313) (lf 9150593983432754987092) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 1071960072789655564) (lf 131403519221927) (lf 131403519221927)) (lf 105785658228184424664121374) (lf 3195157)) (node (node (lf 117108257235077) (lf 98417296834574) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711688377) (lf 999889283538255886) (lf 16711688377) (lf 16711688377)) (lf 7584129065) (lf 3227993)) (node (node (lf 51129237020685) (lf 846751500762972168) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691421857) (lf 891794095449096212) (lf 106115691421857) (lf 106115691421857)) (lf 2056439) (lf 1080981565829988363)) (node (node (lf 11745435815) (lf 81369766199308) (lf 11745435815) (lf 11745435815)) (node (lf 14430150867) (lf 122052099571754) (lf 14430150867) (lf 14430150867)) (lf 70927023726687) (lf 8855473075661373751336))) (node (node (node (lf 221195) (lf 8855473108646722584676) (lf 221195) (lf 221195)) (node (lf 8855301943827497320616) (lf 7248478220) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 70925010329681) (lf 3227941)) (node (node (lf 14429642887) (lf 7986708494) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065261234) (lf 96762929217550) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 62129722712109) (lf 3195235)) (node (node (lf 105014166282395) (lf 891787497707782152) (lf 105014166282395) (lf 105014166282395)) (node (lf 811075) (lf 84668570009626) (lf 811075) (lf 811075)) (lf 16712114389) (lf 9150593950447406153752)) (node (node (lf 92919941079177) (lf 738678302235164684) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609976533143) (lf 891816085681651772) (lf 122609976533143) (lf 122609976533143)) (lf 70927023841345) (lf 9150593961442522431532))))) (node (node (node (node (node (lf 155653) (lf 9372026947921477763116) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 87966299193356) (lf 101716705222793) (lf 101716705222793)) (node (lf 53332287348821) (lf 1071960072789819452) (lf 53332287348821) (lf 53332287348821)) (lf 70926889590849)) (node (node (lf 5301854223) (lf 9150666050922397696102) (lf 5301854223) (lf 5301854223)) (node (lf 483379) (lf 130849266434060) (lf 483379) (lf 483379)) (lf 53332555735073) (lf 3162411)) (node (node (lf 48932092846101) (lf 130853897093134) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222026797) (lf 1153018270220419086) (lf 35738222026797) (lf 35738222026797)) (lf 13429788193594314408036) (lf 3195245)) (node (node (lf 999903581552459926) (lf 74774038560776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687899719) (lf 738678302637850656) (lf 56630687899719) (lf 56630687899719)) (lf 16443547861) (lf 8855193845887406506012))) (node (node (node (lf 1335443) (lf 8855301948771138011194) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 1071946878649925644) (lf 59927477723179) (lf 59927477723179)) (node (lf 66526426767385) (lf 130849266434128) (lf 66526426767385) (lf 66526426767385)) (lf 9482770506747171569856)) (node (node (lf 5436088333) (lf 98417028366348) (lf 5436088333) (lf 5436088333)) (node (lf 9002857885867424759972) (lf 720660604922314766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315693605) (lf 3522875)) (node (node (lf 50031738707987) (lf 135801497845808) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100905971885) (lf 6174670862) (lf 139100905971885) (lf 139100905971885)) (lf 139654084812974) (lf 3449251)) (node (node (lf 15235063971) (lf 999873890375827464) (lf 15235063971) (lf 15235063971)) (node (lf 5973352521) (lf 846766893926006820) (lf 5973352521) (lf 5973352521)) (lf 140754200477940) (lf 9150485866255372320796))) (node (node (node (lf 1006706695) (lf 8486529204579442917448) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 96763197653004) (lf 1433647) (lf 1433647)) (lf 68725718556701) (lf 3195149)) (node (node (lf 46731190542357) (lf 16576610316) (lf 46731190542357) (lf 46731190542357)) (node (lf 1368215) (lf 87966836064270) (lf 1368215) (lf 1368215)) (lf 8121016421) (lf 3260747)) (node (node (lf 33537051025429) (lf 130853897093200) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 130849266565134) (lf 12819226783) (lf 12819226783)) (lf 8657969233) (lf 783712101566103580)) (node (node (lf 125905424130181) (lf 7247872012) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465167) (lf 1071946878650286116) (lf 5436465167) (lf 5436465167)) (lf 70926889361469) (lf 9298275992726942973982))) (node (node (node (lf 92919001325701) (lf 9150593984532266614870) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731410598) (lf 999907975236206604) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 139653010940062) (lf 3408153)) (node (node (lf 7822230220957683957892) (lf 103358119960590) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 108856349114382) (lf 1531963) (lf 1531963)) (lf 8121098281) (lf 3244381)) (node (node (lf 103914386186389) (lf 999873890375270408) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 1071938082557263892) (lf 106115557171361) (lf 106115557171361)) (lf 1859795) (lf 8264852997332330070040)) (node (node (lf 11745419399) (lf 720660604922314764) (lf 11745419399) (lf 11745419399)) (node (lf 51133264076883) (lf 846773494217146416) (lf 51133264076883) (lf 51133264076883)) (lf 115457138711704186634616894) (lf 7084360466799689891884)))) (node (node (node (node (lf 155655) (lf 8855301942174068244526) (lf 155655) (lf 155655)) (node (lf 90067113590792198824411146) (lf 87968178241548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769431) (lf 999907975236288582) (lf 66526963769431) (lf 66526963769431)) (lf 116061638510497148659695712)) (node (node (lf 3288457229) (lf 74774776741896) (lf 3288457229) (lf 3288457229)) (node (lf 1466531) (lf 130849266565132) (lf 1466531) (lf 1466531)) (lf 70925010280481) (lf 3309867)) (node (node (lf 84628054252196339615170568) (lf 98416626106394) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570860085) (lf 103360267517966) (lf 68723570860085) (lf 68723570860085)) (lf 13429788193594314358828) (lf 3342701)) (node (node (lf 123705863938201) (lf 693629114774667272) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 87968178323488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1040503) (lf 6862963500321660567580))) (node (node (node (lf 1409359877) (lf 8855446067257749012544) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350157) (lf 108856349114380) (lf 33538393350157) (lf 33538393350157)) (node (lf 103972048106303450790821912) (lf 1153043558988234832) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162371)) (node (node (lf 5436219425) (lf 96760446189580) (lf 5436219425) (lf 5436219425)) (node (lf 516119) (lf 891797393312530446) (lf 516119) (lf 516119)) (lf 1892455) (lf 3408193)) (node (node (lf 85232590957988797898440714) (lf 103362079621180) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9298023808194401697948) (lf 140746078945294) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7584211053) (lf 3219847)) (node (node (lf 88255274414894044227608610) (lf 81365202747404) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512009) (lf 792723699739787300) (lf 13490512009) (lf 13490512009)) (lf 8523849851) (lf 9150548916650155622428))) (node (node (node (lf 4765048839) (lf 9150620998433449492552) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 1153018270220419084) (lf 25841409253391) (lf 25841409253391)) (lf 12839492372788973043740) (lf 3326221)) (node (node (lf 83418980732527781374738436) (lf 130853897093132) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 90162772344846) (lf 3825639449) (lf 3825639449)) (lf 7584145481) (lf 3211601)) (node (node (lf 51131384569883) (lf 74767730311176) (lf 51131384569883) (lf 51131384569883)) (node (lf 70922862567473) (lf 693635712649740308) (lf 70922862567473) (lf 70922862567473)) (lf 17181843632) (lf 1134992876326379548)) (node (node (lf 8412526040113757855906) (lf 720657306387382284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449862223) (lf 96764271394858) (lf 7449862223) (lf 7449862223)) (lf 141304224719037) (lf 8855337967672552390696))) (node (node (node (lf 900803497552822404) (lf 9298239994716249522262) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477615) (lf 6174670860) (lf 4362477615) (lf 4362477615)) (lf 53332690051161) (lf 3195163)) (node (node (lf 5838675991) (lf 12013142030) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 122052099260430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 13282196226605524254760) (lf 3162463)) (node (node (lf 1302559) (lf 666607512983814152) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 738675006653104154) (lf 106115288670369) (lf 106115288670369)) (lf 8121131093) (lf 7896161310237346398232)) (node (node (lf 1384489) (lf 846761396367736844) (lf 1384489) (lf 1384489)) (node (lf 16443416725) (lf 96762929479728) (lf 16443416725) (lf 16443416725)) (lf 141304358756543) (lf 9150449846254446313516)))) (node (node (node (node (lf 548883) (lf 8855446057362144362542) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 792723697592205324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526426882073) (lf 1071965570348056646) (lf 66526426882073) (lf 66526426882073)) (lf 141304358904033)) (node (node (lf 5435940873) (lf 98415417835528) (lf 5435940873) (lf 5435940873)) (node (lf 33538661720085) (lf 81366679191566) (lf 33538661720085) (lf 33538661720085)) (lf 17181712544) (lf 3522863)) (node (node (lf 88520954929289) (lf 98417296883748) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311925) (lf 1153024867290284046) (lf 68723839311925) (lf 68723839311925)) (lf 69826572574823) (lf 3285391)) (node (node (lf 1008894837821505688) (lf 792708306576998408) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1035945575462789254) (lf 891800692518862880) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2089207) (lf 8855220867485170778140))) (node (node (node (lf 2483200005) (lf 9298239982621621616704) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 122052099260428) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241869907) (lf 122052099670104) (lf 6241869907) (lf 6241869907)) (lf 3326211)) (node (node (lf 5570207763) (lf 108856349188108) (lf 5570207763) (lf 5570207763)) (node (lf 1515687) (lf 84669643309070) (lf 1515687) (lf 1515687)) (lf 7449927719) (lf 3211591)) (node (node (lf 102265185861787) (lf 108863664357446) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523358271) (lf 130849266401294) (lf 8523358271) (lf 8523358271)) (lf 7584211025) (lf 3408255)) (node (node (lf 95119098552483) (lf 2818686988) (lf 95119098552483) (lf 95119098552483)) (node (lf 647179) (lf 846766897147379748) (lf 647179) (lf 647179)) (lf 17114833147) (lf 9150666010240467468316))) (node (node (node (lf 13355901063) (lf 8265105231896812109908) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810447) (lf 103360267517964) (lf 61026049810447) (lf 61026049810447)) (lf 69825364418591) (lf 3293455)) (node (node (lf 83418980840616371656237060) (lf 135799618306062) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622761) (lf 90165322481678) (lf 12416622761) (lf 12416622761)) (lf 6912811049) (lf 3342673)) (node (node (lf 51129505521677) (lf 738665108095467528) (lf 51129505521677) (lf 51129505521677)) (node (lf 96718788228421268288176160) (lf 792714903646765076) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 2007267) (lf 1080959575597277230)) (node (node (lf 8412526040113757855876) (lf 846758097832804364) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6510223433) (lf 108857020432426) (lf 6510223433) (lf 6510223433)) (lf 139105000128700) (lf 8486529186987256873000))) (node (node (node (lf 900812294652502148) (lf 9372026976508780085344) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132503030833321) (lf 140746078945292) (lf 132503030833321) (lf 132503030833321)) (lf 53332690018385) (lf 3326235)) (node (node (lf 14429642899) (lf 16576610318) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 846773490995822606) (lf 138001394393243) (lf 138001394393243)) (lf 7315742763) (lf 3318163)) (node (node (lf 52228882915343) (lf 74769609375752) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602263833815416992) (lf 846761398515499034) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7852433461) (lf 8265105198911463276568)) (node (node (lf 3825541129) (lf 84668569567244) (lf 3825541129) (lf 3825541129)) (node (lf 48934106587207) (lf 1071953475720052784) (lf 48934106587207) (lf 48934106587207)) (lf 9408965512754617893054) (lf 8855392013067104190508)))) (node (node (node (node (lf 1204357) (lf 8855274923874838855732) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 90165859352588) (lf 33538124898341) (lf 33538124898341)) (node (lf 66526426865689) (lf 130849266401360) (lf 66526426865689) (lf 66526426865689)) (lf 141304224686273)) (node (node (lf 2214699017) (lf 135798813491208) (lf 2214699017) (lf 2214699017)) (node (lf 103916265447573) (lf 81369229328398) (lf 103916265447573) (lf 103916265447573)) (lf 15504007331) (lf 3408183)) (node (node (lf 101715631349897) (lf 12013142058) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570810909) (lf 999907975236206606) (lf 68723570810909) (lf 68723570810909)) (lf 110621361578709332567638062) (lf 3424627)) (node (node (lf 1008911880453062808) (lf 891787498916200456) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436416071) (lf 87968178634784) (lf 5436416071) (lf 5436416071)) (lf 8121131097) (lf 7084387479601361141788))) (node (node (node (lf 11074183301) (lf 8855401035659521736776) (lf 11074183301) (lf 11074183301)) (node (lf 11812577444) (lf 846773490995822604) (lf 11812577444) (lf 11812577444)) (lf 104576584825608357357961242) (lf 3227913)) (node (node (lf 10403111059) (lf 12013142028) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 792721498568917006) (lf 1466519) (lf 1466519)) (lf 1108016365720846502) (lf 3342663)) (node (node (lf 18143888236565) (lf 16576643152) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341855) (lf 130849266434062) (lf 8523341855) (lf 8523341855)) (lf 7584194609) (lf 3277185)) (node (node (lf 125906229436579) (lf 5368823820) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175328519692063621130) (lf 90165859713060) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 68727732019293) (lf 8855211861385427648542))) (node (node (node (lf 79791760605869319544422404) (lf 8855473099850629562452) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131404458762415) (lf 1153024867290284044) (lf 131404458762415) (lf 131404458762415)) (lf 105785658223678075989245982) (lf 3227925)) (node (node (lf 6641530511650192507012) (lf 12012830734) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416524441) (lf 90167201529870) (lf 12416524441) (lf 12416524441)) (lf 8121000009) (lf 3277145)) (node (node (lf 51131384569877) (lf 891787497707765768) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115691323553) (lf 81369766690836) (lf 106115691323553) (lf 106115691323553)) (lf 2023635) (lf 1117015860944044099)) (node (node (lf 11342766215) (lf 81370034634764) (lf 11342766215) (lf 11342766215)) (node (lf 14295916691) (lf 7248412714) (lf 14295916691) (lf 14295916691)) (lf 69827243663455) (lf 9150620980841263448104))) (node (node (node (lf 352267) (lf 9150621013826612281444) (lf 352267) (lf 352267)) (node (lf 1080969475564880044) (lf 130849266401292) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 53332555800657) (lf 3260709)) (node (node (lf 1253401) (lf 16576643086) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 96763197653006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 59930565189677) (lf 3211625)) (node (node (lf 122606352326811) (lf 74772159512584) (lf 122606352326811) (lf 122606352326811)) (node (lf 1876169) (lf 999883785980477466) (lf 1876169) (lf 1876169)) (lf 16712114357) (lf 9298275989428408090648)) (node (node (lf 97318121824393) (lf 87963749056524) (lf 97318121824393) (lf 97318121824393)) (node (lf 1108007568553951430) (lf 103359999246396) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70927023808625) (lf 8855464070661142249516))))) (node (node (node (node (node (lf 286725) (lf 9298276000423524368428) (lf 286725) (lf 286725)) (node (lf 828759099802173604) (lf 87966836064268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 66526426882133) (lf 1153024867290447932) (lf 66526426882133) (lf 66526426882133)) (lf 70926621089889)) (node (node (lf 81605370723245044522893318) (lf 9298276037806919712880) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 417811) (lf 140746079043596) (lf 417811) (lf 417811)) (lf 70925010313249) (lf 3195179)) (node (node (lf 48932092846089) (lf 140749501890574) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026781) (lf 891816085010481166) (lf 35738222026781) (lf 35738222026781)) (lf 13429734148749317144620) (lf 3244397)) (node (node (lf 1318945) (lf 1071931485486956552) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 738678305187987488) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443547829) (lf 9150341751067296202780))) (node (node (node (lf 89070240841860) (lf 9298276008120105762874) (lf 89070240841860) (lf 89070240841860)) (node (lf 59926403964941) (lf 1153011673150554124) (lf 59926403964941) (lf 59926403964941)) (node (lf 103972048137830297584173128) (lf 140746079043664) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 9482770506746634698944)) (node (node (lf 5436219405) (lf 98417296834572) (lf 5436219405) (lf 5436219405)) (node (lf 9002839869819446395028) (lf 738675003700232206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15369789605) (lf 3277117)) (node (node (lf 85231410240267290920763402) (lf 98418102730800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100905906333) (lf 122052099571726) (lf 139100905906333) (lf 139100905906333)) (lf 1144046262788341934) (lf 3506553)) (node (node (lf 1017911383462019235) (lf 74774039101448) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 48933703852041) (lf 90165322530852) (lf 48933703852041) (lf 48933703852041)) (lf 1153058410315284664) (lf 8265096193911231774748))) (node (node (node (lf 4764803079) (lf 8855464086054305038408) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349391) (lf 999895880608120844) (lf 26941189349391) (lf 26941189349391)) (lf 12839492374438441861204) (lf 3244301)) (node (node (lf 46732801155093) (lf 16576643084) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 87967104499726) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6913040457) (lf 3293515)) (node (node (lf 51129237069845) (lf 135805658841168) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 140746079174670) (lf 17114325167) (lf 17114325167)) (lf 141303419363505) (lf 864776894858919964)) (node (node (lf 125906229502117) (lf 130849265795084) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989319) (lf 90167201955876) (lf 6375989319) (lf 6375989319)) (lf 68727329366109) (lf 8855211866882985787432))) (node (node (node (lf 110511187370117) (lf 8855464093750886432854) (lf 110511187370117) (lf 110511187370117)) (node (lf 130854635823270) (lf 108858899480588) (lf 130854635823270) (lf 130854635823270)) (lf 1144037465621446814) (lf 3490073)) (node (node (lf 7822230220957885309060) (lf 103366105989134) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064422427) (lf 5369053198) (lf 33539064422427) (lf 33539064422427)) (lf 7583899689) (lf 3277149)) (node (node (lf 103914654638229) (lf 74774038544392) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557105825) (lf 1153002877057892372) (lf 106115557105825) (lf 106115557105825)) (lf 1859763) (lf 8264898033328603856920)) (node (node (lf 15503581351) (lf 738675003700232204) (lf 15503581351) (lf 15503581351)) (node (lf 64327672078421) (lf 891809488611885104) (lf 64327672078421) (lf 64327672078421)) (lf 115457101795695841518534718) (lf 8855247897879028072492)))) (node (node (node (node (lf 286727) (lf 8855337970971087274030) (lf 286727) (lf 286727)) (node (lf 90068884478223274941366282) (lf 1071944679626637324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287348761) (lf 108858899562566) (lf 53332287348761) (lf 53332287348761)) (lf 116061638510494949099438144)) (node (node (lf 5435940877) (lf 135798812934152) (lf 5435940877) (lf 5435940877)) (node (lf 1466515) (lf 140746079174668) (lf 1466515) (lf 1466515)) (lf 141302345490593) (lf 3326251)) (node (node (lf 84628054252200188107210760) (lf 135800021450778) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064438813) (lf 999902477677985806) (lf 33539064438813) (lf 33539064438813)) (lf 1957999) (lf 3162479)) (node (node (lf 123708011454621) (lf 720650712538939400) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023044231) (lf 792721500716531744) (lf 127008023044231) (lf 127008023044231)) (lf 974951) (lf 7084324429206577840156))) (node (node (node (lf 2483101701) (lf 9150593972437638709312) (lf 2483101701) (lf 2483101701)) (node (lf 59927477755949) (lf 5369053196) (lf 59927477755949) (lf 59927477755949)) (node (lf 103972048137830297584074776) (lf 130849266565200) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227907)) (node (node (lf 1204243) (lf 98418102239244) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 84667764260878) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 7449927779) (lf 3522881)) (node (node (lf 85232590957989897410068490) (lf 135802303152188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9298023808194401632412) (lf 6174736398) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 70926084202605) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 84664140283916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490503816) (lf 792723701618835492) (lf 13490503816) (lf 13490503816)) (lf 8389615675) (lf 9371909845535072895004))) (node (node (node (lf 10134560903) (lf 9150666034429723279432) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 891816085010481164) (lf 61026049810471) (lf 61026049810471)) (lf 12839492374438441811996) (lf 3162383)) (node (node (lf 83418980840616371656237074) (lf 140749501890572) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543129) (lf 792723697592205326) (lf 4362543129) (lf 4362543129)) (lf 7584145449) (lf 3244369)) (node (node (lf 18143888187405) (lf 666607512983797768) (lf 18143888187405) (lf 18143888187405)) (node (lf 70922862567457) (lf 720657309608706068) (lf 70922862567457) (lf 70922862567457)) (lf 111830139851395718072385586) (lf 783713201077731358)) (node (node (lf 8412490009117514285188) (lf 738671705165299724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989263) (lf 103359462211626) (lf 6375989263) (lf 6375989263)) (lf 140754468946164) (lf 9150485872852442087464))) (node (node (node (lf 900812293645844612) (lf 9150612004428334268512) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446957) (lf 122052099571724) (lf 62126769446957) (lf 62126769446957)) (lf 53332690051153) (lf 3244315)) (node (node (lf 10268893331) (lf 7986610190) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 7248101390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449976939) (lf 3211615)) (node (node (lf 18144022454287) (lf 693629111150690312) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197695649) (lf 84667764391962) (lf 141300197695649) (lf 141300197695649)) (lf 8121131061) (lf 8265096191712208519192)) (node (node (lf 2751782949) (lf 891797393312530444) (lf 2751782949) (lf 2751782949)) (node (lf 134154714497172) (lf 96763197915184) (lf 134154714497172) (lf 134154714497172)) (lf 140203773386943) (lf 9298023798844391161900)))) (node (node (node (node (lf 548899) (lf 9150666020136072118318) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 846766893925957644) (lf 1417261) (lf 1417261)) (node (lf 53332287332425) (lf 6174736464) (lf 53332287332425) (lf 53332287332425)) (lf 141304224751857)) (node (node (lf 3288604687) (lf 74772159815688) (lf 3288604687) (lf 3288604687)) (node (lf 93091568025198314593337364) (lf 792714901499052046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 106993846205060452603936802) (lf 3391797)) (node (node (lf 88520954912905) (lf 98417297195044) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221912093) (lf 108857020432398) (lf 35738221912093) (lf 35738221912093)) (lf 69826438324327) (lf 3309935)) (node (node (lf 8265006124671624773784) (lf 792708307113869320) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 126458200121478) (lf 87966836457504) (lf 126458200121478) (lf 126458200121478)) (lf 2023655) (lf 6862999529118679597084))) (node (node (node (lf 10000343173) (lf 9298276011418640646208) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 7248101388) (lf 59926403915789) (lf 59926403915789)) (node (lf 8255152219) (lf 140746079043672) (lf 8255152219) (lf 8255152219)) (lf 3514795)) (node (node (lf 10134659219) (lf 108863664209932) (lf 10134659219) (lf 10134659219)) (node (lf 1515671) (lf 1071941381091704846) (lf 1515671) (lf 1515671)) (lf 131407143526599) (lf 3227975)) (node (node (lf 102265051635858) (lf 12013207632) (lf 102265051635858) (lf 102265051635858)) (node (lf 4228341807) (lf 140746079010830) (lf 4228341807) (lf 4228341807)) (lf 70926084202577) (lf 3441023)) (node (node (lf 99517145063587) (lf 96760244584460) (lf 99517145063587) (lf 99517145063587)) (node (lf 745539) (lf 891802891542118436) (lf 745539) (lf 745539)) (lf 16980598971) (lf 9298239962830412316700))) (node (node (node (lf 13356032135) (lf 8855401042256591503444) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585039) (lf 999902477677985804) (lf 61027123585039) (lf 61027123585039)) (lf 105785658228184424664186958) (lf 3326223)) (node (node (lf 117108257235091) (lf 98416625664014) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 90165859352590) (lf 12416622745) (lf 12416622745)) (lf 8121098341) (lf 3178841)) (node (node (lf 51131384602653) (lf 74769609359368) (lf 51131384602653) (lf 51131384602653)) (node (lf 96718788228420168508112928) (lf 846758099175309332) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 2007251) (lf 1080969471201927232)) (node (node (lf 3154452519) (lf 891794094777597964) (lf 3154452519) (lf 3154452519)) (node (lf 7584096337) (lf 5906235434) (lf 7584096337) (lf 7584096337)) (lf 140754468896956) (lf 8855464068462118993960))) (node (node (node (lf 106507) (lf 9298276029010826690656) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 6174736396) (lf 132504104607917) (lf 132504104607917)) (lf 70925010329689) (lf 3178789)) (node (node (lf 10671546503) (lf 6174433294) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610971) (lf 891809487940616206) (lf 138001528610971) (lf 138001528610971)) (lf 7449960491) (lf 3342687)) (node (node (lf 52231030431759) (lf 792708304429236232) (lf 52231030431759) (lf 52231030431759)) (node (lf 581699) (lf 891797393983979546) (lf 581699) (lf 581699)) (lf 16980582645) (lf 8855401009271242670104)) (node (node (lf 89462576903014139050622984) (lf 84669643309068) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 52232775721031) (lf 1153018270220681264) (lf 52232775721031) (lf 52232775721031)) (lf 2105473) (lf 8855401020266358947884)))) (node (node (node (node (lf 1335429) (lf 9298023803242437673012) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 90166127788044) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 140746079010896) (lf 66526963769417) (lf 66526963769417)) (lf 141303956250849)) (node (node (lf 3288440841) (lf 12012601356) (lf 3288440841) (lf 3288440841)) (node (lf 101716973625493) (lf 81370034634766) (lf 101716973625493) (lf 101716973625493)) (lf 1876069) (lf 3522871)) (node (node (lf 828750302635278484) (lf 16576544810) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570745373) (lf 108858899480590) (lf 68723570745373) (lf 68723570745373)) (lf 140203907735783) (lf 3506547)) (node (node (lf 1335331) (lf 8781541966586139164680) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 1071944679627030560) (lf 5973286983) (lf 5973286983)) (lf 8658034777) (lf 7896071240443822080028))) (node (node (node (lf 1220741) (lf 8855446071655795523656) (lf 1220741) (lf 1220741)) (node (lf 12617908397) (lf 891809487940616204) (lf 12617908397) (lf 12617908397)) (lf 68725987057755) (lf 3260681)) (node (node (lf 14161240211) (lf 7986610188) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 846764694902669326) (lf 1564839) (lf 1564839)) (lf 1108012517094375590) (lf 3162443)) (node (node (lf 33537319477275) (lf 135804584968272) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325103) (lf 140746079043598) (lf 12819325103) (lf 12819325103)) (lf 70926084186193) (lf 3309953)) (node (node (lf 95119098552453) (lf 5905694732) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465223) (lf 90166128148516) (lf 5436465223) (lf 5436465223)) (lf 68727732019261) (lf 8265042151815214858270))) (node (node (node (lf 92919001325703) (lf 9150666041026793046100) (lf 92919001325703) (lf 92919001325703)) (node (lf 104465417232550) (lf 108857020432396) (lf 104465417232550) (lf 104465417232550)) (lf 140202833862871) (lf 3277077)) (node (node (lf 7822122132367603810436) (lf 16576233486) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622825) (lf 1071946878649925646) (lf 16711622825) (lf 16711622825)) (lf 8120999977) (lf 3490139)) (node (node (lf 51131384569869) (lf 74772159496200) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197744817) (lf 81370035126292) (lf 141300197744817) (lf 141300197744817)) (lf 2056419) (lf 1135030259721961539)) (node (node (lf 15503532199) (lf 81371108376588) (lf 15503532199) (lf 15503532199)) (node (lf 14430134419) (lf 130849266335786) (lf 14430134419) (lf 14430134419)) (lf 69826438225983) (lf 9150666016837537234984))) (node (node (node (lf 3020136461) (lf 9150666049822886068324) (lf 3020136461) (lf 3020136461)) (node (lf 1080969475564880040) (lf 140746079010828) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 70925010313305) (lf 3309861)) (node (node (lf 48929945346057) (lf 122057803939854) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004372998078618) (lf 999895880608120846) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 68727060930661) (lf 3228009)) (node (node (lf 122606352326807) (lf 74772696383496) (lf 122606352326807) (lf 122606352326807)) (node (lf 15369674953) (lf 84669643751450) (lf 15369674953) (lf 15369674953)) (lf 16980549861) (lf 9372062965723380514840)) (node (node (lf 101716705222821) (lf 792721498568917004) (lf 101716705222821) (lf 101716705222821)) (node (lf 1108007568553951382) (lf 103360267681852) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023808577) (lf 8855473077860397006892))))) (node (node (node (node (node (lf 548869) (lf 9372062976718496792620) (lf 548869) (lf 548869)) (node (lf 828755251310133384) (lf 87967104499724) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48934106603545) (lf 108857557385286) (lf 48934106603545) (lf 48934106603545)) (lf 70926621089857)) (node (node (lf 1006739465) (lf 74770213339144) (lf 1006739465) (lf 1006739465)) (node (lf 1482931) (lf 122053039210508) (lf 1482931) (lf 1482931)) (lf 70925010280529) (lf 3244331)) (node (node (lf 84626873552489231146975240) (lf 140754065293326) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064504365) (lf 103359462211598) (lf 33539064504365) (lf 33539064504365)) (lf 13429788193594314407980) (lf 3260781)) (node (node (lf 2214846489) (lf 1152996279987585032) (lf 2214846489) (lf 2214846489)) (node (lf 98530627489893313900199942) (lf 738678307067035680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443416757) (lf 6420241642551826022428))) (node (node (node (lf 1089541) (lf 8486403099391829803072) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 96760244813836) (lf 26941055082509) (lf 26941055082509)) (node (lf 103971162662587912732344344) (lf 122053039210576) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9482770504547611443392)) (node (node (lf 5436088329) (lf 12012830732) (lf 5436088329) (lf 5436088329)) (node (lf 516153) (lf 792718200033984526) (lf 516153) (lf 516153)) (lf 16443547813) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 103359462211635) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084401006900703232156) (lf 7248412686) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 139654017630382) (lf 3539321)) (node (node (lf 1351717) (lf 1071931485487497224) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 90166127837220) (lf 5436416009) (lf 5436416009)) (lf 136905708437688) (lf 8855392004271011168284))) (node (node (node (lf 4764852231) (lf 9150611991234194735176) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060971) (lf 96764271394828) (lf 61026184060971) (lf 61026184060971)) (lf 12839366271999406669852) (lf 3260685)) (node (node (lf 46732801187861) (lf 12013371404) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 87968178241550) (lf 4362543157) (lf 4362543157)) (lf 6913040425) (lf 3342667)) (node (node (lf 33537051025421) (lf 140749501890640) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 6936669407425293664276) (lf 17114325151) (lf 17114325151)) (lf 17181843694) (lf 1008892084880957468)) (node (node (lf 125906229436549) (lf 140746078404620) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 846773490995822634) (lf 7449731143) (lf 7449731143)) (lf 68726792364093) (lf 8412616109902717845544))) (node (node (node (lf 110512261243017) (lf 8855473100950141190230) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 1071965570347876364) (lf 1450033) (lf 1450033)) (lf 139652943757470) (lf 3522841)) (node (node (lf 1237015) (lf 108863664209934) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 5905924110) (lf 34638576050203) (lf 34638576050203)) (lf 8120770601) (lf 3293533)) (node (node (lf 103364630364308) (lf 1071931485486940168) (lf 103364630364308) (lf 103364630364308)) (node (lf 141300197728433) (lf 1153002877057990676) (lf 141300197728433) (lf 141300197728433)) (lf 1728691) (lf 6862963498122637312024)) (node (node (lf 15503515783) (lf 84665214124044) (lf 15503515783) (lf 15503515783)) (node (lf 51133264076821) (lf 891809489148756016) (lf 51133264076821) (lf 51133264076821)) (lf 141304358887647) (lf 9297969755648862617644)))) (node (node (node (node (lf 548871) (lf 9150485876150976970798) (lf 548871) (lf 548871)) (node (lf 90068884532267570048622602) (lf 1153009474127265804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526426882121) (lf 1071965570347958342) (lf 66526426882121) (lf 66526426882121)) (lf 116061638501487749844697152)) (node (node (lf 2214715401) (lf 98415417606152) (lf 2214715401) (lf 2214715401)) (node (lf 1482805) (lf 720657306387382286) (lf 1482805) (lf 1482805)) (lf 17181712606) (lf 3408175)) (node (node (lf 88520954929301) (lf 98417028759584) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221977645) (lf 103361341259790) (lf 35738221977645) (lf 35738221977645)) (lf 62129856929895) (lf 3211631)) (node (node (lf 123708011454617) (lf 738665111048454152) (lf 123708011454617) (lf 123708011454617)) (node (lf 117661167575174) (lf 792721501253402656) (lf 117661167575174) (lf 117661167575174)) (lf 974935) (lf 8855211860285916020764))) (node (node (node (lf 1409392645) (lf 9371954901322555981888) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 5905924108) (lf 59926672416781) (lf 59926672416781)) (node (lf 103972048137830297449857048) (lf 140746079174736) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293443)) (node (node (lf 1543675923) (lf 135801497583628) (lf 1543675923) (lf 1543675923)) (node (lf 1515699) (lf 84668301131790) (lf 1515699) (lf 1515699)) (lf 6913024071) (lf 3547567)) (node (node (lf 837756402579759250) (lf 108863664291910) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9298023808193998979228) (lf 122052099637262) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129856946257) (lf 3359103)) (node (node (lf 88255274414894044026257412) (lf 87963077820428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745551) (lf 846766895268331556) (lf 745551) (lf 745551)) (lf 8523833403) (lf 8855446047466539712540))) (node (node (node (lf 11208302727) (lf 9298239987019668127816) (lf 11208302727) (lf 11208302727)) (node (lf 34637770743823) (lf 103359462211596) (lf 34637770743823) (lf 34637770743823)) (lf 1826911) (lf 3211535)) (node (node (lf 83418980840614172431630340) (lf 140754065293324) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825541145) (lf 846766893925957646) (lf 3825541145) (lf 3825541145)) (lf 8121016393) (lf 3260753)) (node (node (lf 51129505521685) (lf 693629111150673928) (lf 51129505521685) (lf 51129505521685)) (node (lf 70922862534689) (lf 738671708118220820) (lf 70922862534689) (lf 70922862534689)) (lf 2023669) (lf 1080950779504255006)) (node (node (lf 8412526037914533249156) (lf 81366679191564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731087) (lf 103360267517994) (lf 7449731087) (lf 7449731087)) (lf 1153060609606975676) (lf 8855401018067335692328))) (node (node (node (lf 7379454317793297612932) (lf 9150666047623862812768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362477609) (lf 7248412684) (lf 4362477609) (lf 4362477609)) (lf 70925010329693) (lf 3277083)) (node (node (lf 14429659287) (lf 16576544782) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 130849266024462) (lf 105016045559963) (lf 105016045559963)) (lf 7315742819) (lf 3244383)) (node (node (lf 52229017165839) (lf 720650709317566472) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197630113) (lf 792718202181648410) (lf 141300197630113) (lf 141300197630113)) (lf 8389566565) (lf 8855392002071987912728)) (node (node (lf 3288670245) (lf 84667764260876) (lf 3288670245) (lf 3288670245)) (node (lf 1761367) (lf 999895880608383024) (lf 1761367) (lf 1761367)) (lf 9445881521099734106302) (lf 9371810775139363586092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298276001523035996206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 891802890870751244) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 122052099637328) (lf 66526963769429) (lf 66526963769429)) (lf 141304224751841)) (node (node (lf 5436088335) (lf 98415418146824) (lf 5436088335) (lf 5436088335)) (node (lf 93091568007182266614972436) (lf 846758097832804366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 15504023779) (lf 3506485)) (node (node (lf 101715631349909) (lf 135800692539428) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311901) (lf 108857557303310) (lf 68723839311901) (lf 68723839311901)) (lf 110621361578709332567834702) (lf 3342703)) (node (node (lf 1008911880453079196) (lf 846751502105542664) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 87967104892960) (lf 1646665) (lf 1646665)) (lf 2023639) (lf 7084360458003596869660))) (node (node (node (lf 11074084997) (lf 9372062987713613070400) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 130849266024460) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869851) (lf 1153043558988234840) (lf 6241869851) (lf 6241869851)) (lf 3547567)) (node (node (lf 10403094675) (lf 108859637678092) (lf 10403094675) (lf 10403094675)) (node (lf 1564851) (lf 738678302235164686) (lf 1564851) (lf 1564851)) (lf 131407143297191) (lf 3260743)) (node (node (lf 102265185853586) (lf 16576610384) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341883) (lf 122052099670030) (lf 8523341883) (lf 8523341883)) (lf 8657969261) (lf 3539327)) (node (node (lf 125905424130211) (lf 103358119657484) (lf 125905424130211) (lf 125905424130211)) (node (lf 876611) (lf 891802892078989348) (lf 876611) (lf 876611)) (lf 17114816699) (lf 9298275991627431346204))) (node (node (node (lf 891803995751907463) (lf 9150548947436481200212) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 91277957943850287122137102) (lf 103361341259788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 105784551419033653416149022) (lf 3178773)) (node (node (lf 117110136283283) (lf 98417028366350) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 90166127788046) (lf 16711622837) (lf 16711622837)) (lf 7584129097) (lf 3211609)) (node (node (lf 33537050976269) (lf 792708304429219848) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691421873) (lf 846758099980615700) (lf 106115691421873) (lf 106115691421873)) (lf 2007219) (lf 1080973869248479299)) (node (node (lf 11342766243) (lf 81369229328396) (lf 11342766243) (lf 11342766243)) (node (lf 12396716473473078771784) (lf 6174670890) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2089087) (lf 9150611973642008690728))) (node (node (node (lf 122891) (lf 9372063005305799114848) (lf 122891) (lf 122891)) (node (lf 864788446912544936) (lf 122052099637260) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332690018337) (lf 3195173)) (node (node (lf 14429708439) (lf 12013240334) (lf 14429708439) (lf 14429708439)) (node (lf 855787295844221082) (lf 96762392346638) (lf 855787295844221082) (lf 855787295844221082)) (lf 8255266859) (lf 3514795)) (node (node (lf 88521357615255) (lf 846751500762988552) (lf 88521357615255) (lf 88521357615255)) (node (lf 680003) (lf 84668301574170) (lf 680003) (lf 680003)) (lf 16712114405) (lf 9150548914451132366872)) (node (node (lf 97318121824421) (lf 1071941381091704844) (lf 97318121824421) (lf 97318121824421)) (node (lf 122609976631495) (lf 96763197980720) (lf 122609976631495) (lf 122609976631495)) (lf 70927023841401) (lf 8855446056262632734764)))) (node (node (node (node (lf 1204359) (lf 8855401024664405458996) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 999889283538255884) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287234073) (lf 122052099670096) (lf 53332287234073) (lf 53332287234073)) (lf 141303956119745)) (node (node (lf 5435924489) (lf 16576004108) (lf 5435924489) (lf 5435924489)) (node (lf 103915996881045) (lf 81371108376590) (lf 103915996881045) (lf 103915996881045)) (lf 7315693667) (lf 3391803)) (node (node (lf 828746454143238280) (lf 12013371434) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 95509714830349899919622172) (lf 1071965570347876366) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 139654084813030) (lf 3539315)) (node (node (lf 2885984291) (lf 74772696924168) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 1153009474127659040) (lf 48933166964745) (lf 48933166964745)) (lf 8120901689) (lf 9150449837458353291292))) (node (node (node (lf 1351813) (lf 9150593976835685220424) (lf 1351813) (lf 1351813)) (node (lf 12617883812) (lf 96762392346636) (lf 12617883812) (lf 12617883812)) (lf 53332555816989) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 16576544780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564823) (lf 891800691847462926) (lf 1564823) (lf 1564823)) (lf 1108016365720617126) (lf 3195211)) (node (node (lf 51129505521691) (lf 12013371472) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325087) (lf 122053039210510) (lf 12819325087) (lf 12819325087)) (lf 70926084186161) (lf 711654507528044572)) (node (node (lf 125905692598437) (lf 6174130188) (lf 125905692598437) (lf 125905692598437)) (node (lf 6376005711) (lf 999889283538616356) (lf 6376005711) (lf 6376005711)) (lf 70926889492573) (lf 9150485867354883948574))) (node (node (node (lf 110511187370119) (lf 9298276022413756923988) (lf 110511187370119) (lf 110511187370119)) (node (lf 130853696299174) (lf 108857557303308) (lf 130853696299174) (lf 130853696299174)) (lf 139653010940118) (lf 3293461)) (node (node (lf 7822230220957885309074) (lf 98418102239246) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 96760244813838) (lf 16711622809) (lf 16711622809)) (lf 6778593321) (lf 3178845)) (node (node (lf 88521223397525) (lf 74772696367112) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744801) (lf 999880487445594132) (lf 141300197744801) (lf 141300197744801)) (lf 2056403) (lf 6346382606463792283672)) (node (node (lf 11745419427) (lf 1071938082556772364) (lf 11745419427) (lf 11745419427)) (node (lf 117661972979858) (lf 140746078945322) (lf 117661972979858) (lf 117661972979858)) (lf 115457138711704186634747998) (lf 9298275998224501112872))) (node (node (node (lf 9887652997285959254020) (lf 9298240002412830916708) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1080969475564863656) (lf 122052099670028) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 53332555800609) (lf 3326245)) (node (node (lf 48930482233365) (lf 12013371406) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548349) (lf 96764271394830) (lf 1548349) (lf 1548349)) (lf 68727060930605) (lf 3309929)) (node (node (lf 122608365609119) (lf 74772964818952) (lf 122608365609119) (lf 122608365609119)) (node (lf 125358554284164) (lf 1071941381092147226) (lf 125358554284164) (lf 125358554284164)) (lf 16980549845) (lf 9372080980121890029592)) (node (node (lf 97318121808009) (lf 846764694902669324) (lf 97318121808009) (lf 97318121808009)) (node (lf 1108003719927611542) (lf 999902477678149692) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70927023743073) (lf 9150666019036560490540))))))
set_option maxRecDepth 524288 in
private def p21981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a317c62f002d18b631680168c5718ac00b4c7f8b2a31fa64bc3dd192d31de2ca8c7698bb164462e47718b221dc2631c59518c50bf614482fc8be7164c2f945ef8b2617ba2d1c5910b4502fe14680be897b165425e44b98b2a12e2136c59504d912ee2ca84ba897f165425f41a585160692134c59704d10fee2cb83fa87fb165c1fe44018b2e1002378c7130de1322603a81410162322403f4cfd80a200dc0ff8cfb875601b267cc2c5022e0a7406d4cf7840607ec0bc8177058933d60288115006a33ce1d5806a99e3046c101806899df0fd41dd83870d7e1cac35947158de61c52676c07509e6089464f4ceb86d6339e0268ce699d30d6c12d827c99cf013c1624ce589da146a671c4b109d1337e1128bcc99bb13cc5e64073811a021c4cb407180e200640394c4f875e1a262e3844887670ab42a68c4f0d35074e1d983af0d11072e0e9801d03951a7615686af0d3919ae395866a827b04f40a5815516d104f65cb813d16f1331601180e08e7308bc39c46438e56190a660c22f042e2f4239cc21914511c2620c844a8dcb171c28346a587ce032a334c03500d10d2639c860e85f70a2419f82fa863f0ec41d785c719890be614482f8813b33041e483bd160e337c66083c9078a0ef45928b27013a05ec556831f028e26ea18fc3bd07920f14592817b155a05ac11683b307620ebc59185c70a0e1c04394866919ba04a204eccc107920ef404e89bb02ba2c8a04eccc107920ef45938cdf137608b41d983b1075e2c8c2e3809d0a0e25ec38387090e261bcc35286e50c92112403f8469005e2a6c08a81930332057c1a48aad19ba0c7a1ffc59707fd337e66083bd0792337c5834cc5998a141a38cc7190a99337e66083bd19be0f245934cdf99820f241de83b1075e08b466f8b230b8e055428387070e261b94224847f1641338601081cc99bf337c660479d88261e7266fc3c9077a2b0266ec2e515c9336e24e8504814326ec0508ac099b3111c66bc6e10d951c0e381872b0d9519663958658998703ec0cc465b8e42196a642c59719091a2666182e50d1219bc0944cc19982335652e8cd381162c5265ac48d196933462f68462999f00dc08d820100e533362f38522999711bc2244cc387660ec46614cc98d061c02663c11500d5192e353864a8dc31cac3704cc58e0e315c2244cc385ca083a660c3c3014a26e265fc155089132f605b81309977165c2c984669973165c2c9845e8cdf1c4c3374cb78a8a148a65ac5e708c532ce4de847b137d32c601c806e995f17242e58568995b01441d58390995708e413b4ca9993a1b9a1afc35f06da0b12653c28d05160092652cc410a0d29de53f847b14ed328e59b847b165d30e66518ca508e611ec61c4ca5994630942358c2a994711d4243847d183d328661f8390823b01b403582db0239327e017807f1882141264ec6f30e11326e01f837e9933305c597808d14ed325e07983fc8be3164c2f84c9587d215a22d3c5910b4d324e102806899230ad415881828d8f1b1c1dd4c758c961a9c369463b8e4218ea16cc59105b11cc639587028e5f31d414a45a985be16a2176c28305d916a62c885a88d531aa4398872e991f26d40518af68b4b164416e85a4991b15e42d14371887205cc093418d831a0dc2645c6b10e0132260938c87988a1902642c3d907fd320e37587290d913206062829486870d0c12e4a95952a2d4c04689d098ff077425e4b578b2216924f9c57d0b990d161a285208d33056c4f946378c6e1a6214ac28105291c9604989be8217042c31a87248ccb028c3324b47968e05245ab46ad8c6e1ab263ec08d131131ee2c8857b05ae169263cc6950cc531de24b84bc98eb1aac34ac72d0d291a06391868098e7225c45d8c71810e23aa332c08d12dd18d631a866485470a1c15142a5850e0a925e3cbc7179608d45134bc7843a087c5234bad846e2f1a175c28305d52e865d68a13044a2e82637c08d12ad02a605480870126024451f4c6792ba022c4c9465d844a13cc283426198ce021c0498a1884bf097c15e826081db03b408f45d58e261972150c287054117462ea85510ba131b62cb80ef07b20ff2635c5910aee1dc22aec55d09510bde14482f690e716444394c698afe174a053cc690136029c4dd4c69935e027c5604c679362027c5694c5f8b22317a630c59503c2126c25d43738aa2157c1f6437186e60ac41b8487385ba15e42d347d1905e21cc30388768dff05fc16246318c621bfa054c7d10152027c4da47d195ee02744dd42d985b216a23b2c7d10b221d9463087d098cb164416e85a88df71c0c39586fa98c7077425f477185ba169a3b6c76d0ee21ddc201877898c30b7c2d44c5f85be169a3b6c76b0ee610143b6476b8816105c3b54c5d8aee168a106c07b04191a0e394868298b7112462cc64718af1c4c372468b8c621a2a62ac11501b519f6379867c8d0b1cac3424c4398861a12629c06d00d6314616d8204989f1cb438c46b18e521ac2626c6770e5618e2625c1ff00d9312634187290c811936394864c988f044c1624c458e5219a2621c72b0c9d310638486f30c9119e632282ab8e4219e2154c2a905560d4261fc59503ba0b120e1c1b70386009261ecc3b110613643ed4c3b8982131c3ee44c589821314426426d83ba12ea134c0ef07f906f61368269102906ce0d981bd0049) (ReplayFast.packedGroup 6 0x45401a8929125a01fc045803117c22ebc0ff8ce900d201c414ec01f0042339c14e81cf0e7f0df407044fd9802337427e471d86de066227ec64718ae192464e8b070e3230045fe8cdf0e3a2fe439f84fd0a122fec1f0833108952fee24e84a3175e326c1d5807289fb300403a864117fa1c643238c57160e1c745fc873f0c66001c00a86490cfa009c66f84fd00e601441d580390a762f8403681eb03fe06b45d7473f886e1cfc5b88c050eaa16fc5aa815917f611f464f471d80ea30045fe87190c82009c1ba86330e7e1c723aac15f19791c6638c80268e8b094c1064027960e2ff4600802707620f3c1e483cd18062fe45ff871319be0684283870b0c9633ac0438b5519ea265a39dc05119e506862df8755091a3012013c0270e2505d60d08024804f30040ba8cdf004e1a8c043899717fa33ac5aa8115006a24a4496873b027205245b8817b02f205dc05b8bff0e360374034804f00a2339c5e68bf9190a0dac0cd8bfb091e0fd42a2823f0fe91cee043899719d62d5408a803502d601d4494892d00fe000c0038031175e07fc034801f01ea013c39d8b7102f2057c5e6473b886e33e409346a39802190435187128e5310dc09446a380e62ff403a86a302922dc466e87288d4701cc03a8cdd0e8915be1b7854504f9009e60081750ade1c4c66f8bfd0a1a33ec6028027066304e439d40278b7e33ac5aa807500fe009c001800702be2dc421b8bfb0b3a11f422486e70dbe1bcc62286330c1e182c1b88127025613cc27883310bca0bac351873699f7337c043899719d62d5408a80750e7e0dbc0cc8191091a04e40af8bff00fe2dc4001800706e233e63378cdd077533ae0ac802f00fd15be2b7871292570a74673492787721122390c15f0e4115a625284a70ad115be0ba8bfd180201d466f8cdd0add1d562dc85bf180a0dbc2a2874f8bce1892356c1130e3515be1338649193a192c0c2892712561414283856f0b7e16ec602836f0a8a1cfc363837906ee1d3c3aa854d06621ab41a9473f886232d45ff417597fa300460181750e2613b403a8929125a1cfc09c814902b22dc45aa817902ee02dc03e8087132e1ca408a80350e361c040348505009e2f342518bae979b00ec67c473f8e7e13b40398cdf00fe0004017803116aa2ebc08a81ff00e20e5c1d58bf909620e245e686b904a61dae38a85188e8b05ac1c5872916e11cfe0b584ed00ea19040458be100e61ca45b8814907151ca6494892d02f605e40bb8bff0e3610c4319837517f21c3601c805119f50e2e622843719d6049a0bac7131802300c5fe8929125a0e2c3868175004e05240ac8b7116aa02dc0438997022a00d40c880dd01b60d6c1b585870e5207fc1514027925224b40398cdf00fe009c017803116aa2ebc08a81ff03220d6c394417584ce13b403a8185124e24ac3248641193a1a2c66f85050a0e15bc2df85bb180a0dbc2468bff086218cc00a837906ee15343568175029205645b88b55016e1dac09741758e7e1d140ba835299ff311421b812b19d7004c3194c9f87ce1132386cc01180613b45fe80750272062c386807319be01fc0008007004e00bc0188b55175e057c0ff8b7100d201c421b8051072e1af45fc86b3191b12c41c44c898712146461dc7150d711c3609c84691802300c2768bfd00ea19243208647193a311462b870d0a0e16fc602848d17f62ffc2188633088e004c1f3837116aa057c5b847b1806e30ea39ec1ff04fd0e2e5fe8c010e7a300c1c58bf9180204e43d8807300a2337c03f8027005e00c45aa8baf022a30ee0ff80688f6304e46018c0109da2ff43248645193a1a2c32d870d0a0e16fc602836f00e6066407d811516aa059c5fd802f07ce032c0568011026e1dae171821117990e2e6008bfd07161cf604389970326065c08a836f16aa2fec60285d102b216fc23e87b08e7705240ac8b71197a2d521c5c929125a04e41c5807319be01fc013802f00622d545d7811503fe0664034872d86b633aa1c5c04706ea13b403a86490c821c54358863308622ffc25885170716175c395c3ef08c919a608a86688e331c646004729832233ac0344723821e045c1624721816e037238fc4ed0492146a38ec53718091c6e0fd820305891c662958c028e27022c5f0470d99be300237bc075193d1b062c88c8c8d5f00bc64445a1845a1ce21b8c07906e11086210876a841701ec105421180f60842109c07b0425083e03d820e8b1316242d045e38b16178a2efc58b0bbd17962c585e48bc3162c2f0438b86ea0e2a096c0790259049603c8124825701e4095412980f204a21c2c37507090e261ba8388898b130c61d429789861312093c079024d0a061408296810b01dc042438786ea0e1a03fc07500fd1a8e35786a28d271abc34946678d5e199a353c7230d81005e35380168d1b1a9c346467f8d4e19fa339c6a70ce5198635386608cab1a9c32a44958e56125235ec72b0d7919de395867688771bdc21d46fd8e5a1c6234fc72d0d3d1bce379873c8df31c4c39d46db8e261b6a316c7210c591bae39086fc8db31c8436c46b58e421ad2319c7290c6518ae394862a8dbb1ca438646c58e521baa2a6c71f0a991b0e38e854c8d831c6c2a644958df2125221dc6dd08750eee36183ba8d7f1b041dd46bd8d7e0eea34dc6c5077518ce35e83ba855b1a6c15640178c66)) (q (ReplayFast.packedGroup 6 0x361601c837e9b07171c2768ca486430c842e8466f80f213cc11182e507761a6c337868b025600446af4d8182aa11c46bfc4310d1135f638185049a1703bc08e436186c207f413f410985960422029c0531a15331601d8cc503a135ae00c8d0c990f008c0e74c679a1a01a242cc3ef10330f246b547e9883615ac2c4457f8afe173206cc39107fd035606c80d500490c3618a8319061a20623c5caad010e262a184c78b060a1e24180878c860b1e2c18283090fc51f3611b8c668f9321643e684c90f911f86058802f0256321c03f478b8f161f8418887e8979708841158b0f1795349e6be8a3c974708d41128ba298cf08841188ba8975b01ec6934b0f844a2eb257fcaff113e026445f4aff811602944774a5783de1f524cdc86311bd25d604c89b09243295c0468b0e91bf248446f808d1159218e431808b014a23aa431c8bb013222723bcc0f300491dde05489751336319a3b9c9ab0132275a208c40f148e270c04c8a6e881f103c5f8808d15fd103e052808b164d1026204840f0ee610743bb440f8846107c43144098812103c20887788c6f18dc2a64c6f808e0f24042499b813231ba499c0a912b91f1e1df847307ad137e26f87c690b3138c266884a8fb7132c27084e50fb5215e1e18af490a7214c1cd839d1269214e49783a312651db601d80da884302d406d43a188421db41ce83a1133d1db62108c0707522662210c39b074e0e8c4cd440d8eda1084429840d080e2162429c8570832218a210c41b0842104c42944df9afe137c27284d70fad137e6bf87dd09be21f26bfc4e109ce136c3ea47c78f8e35fc42284dd109935fe26c84e3108d1f1e3e587cd09aa1f1a6beca4507ea29026bdc4ed078218ca65bc5e7196d35e611785310a0d35de62c84469aeb10c41df86bc9a4301ec6904d73808e0e226b8c06b00da07646284d6f844a32922ecc5d908b13296652807e82fb05fc0be871a9adb0fd46b5c047070d35a60bd846081eb10dc07a4d6787ce2d52041c08303a50dae320807e822f045c1b5819a9803045401a835b06ca0dac6798ce7016a30026b2c2b3023d358e08c8d618536036a6afc4f30421077e0128ca703be0b122f0c3390bc125d6054894b12ea02944bd4d5d803200840e84d5b88621a6a3b8cc6b10e60dfa308c6270c4a15d43b845b38b6618442e64d598b5617821a8c33306a117c62a8855508ba0ff415f85f0821303140844d578b6617c2665c431199534e61ba8d389aab11b41eb4d538bce14926a8c6330e02141a583cb07197932561f58c9497f70fbc5fd4d4f8776353662b84449a8f057c0bd8cbc80e7351c4ac807312ed18b603a821d033e01fc31686449a970e1c20a8d49881a032a6a3c0270126027c4db4d4596aa10c468a4d438202032a6a0c36f04fd34fe32a86d29a7b18cc3644017816210dc00b4d3b843e14e427984a30a0a34cc33fc67f0e1534e652784ed0d7d34de32486410cfa1ac41c484cd1a6b13040d64d33833e06b2698c3d71a5f1ad43664d2d886e1af2695c43d07ad34a610081f9036602d4162476b8ed61a6a68ec07909e61b1c339868d1a3a049a693c4f30432141464e869a9a4b13cc31946bf8d6a1afa691c4230f81348627986bc9a3f13cc1064d1d80220832242c5bf090a113268dc16b024d2c1e19f81348cf7128c383867b0d6e2c1a68cc52b0a09345e1298bf89a2b315c1dd4415882a100c1c34b07871206b426685048cdb1ad43364027804e2c1a689c64b00fd1a8e62286a28afb15f42544d11879618ca330c6610dd1032601180ad039e0a3c0644c8d87ba0ffa1efc0b907ee0f7a0ddc1bb00492e4627a820c949f0f1c6464027949e009c0448b908b6f0d042db82f89a1f04646734d0d8042073a683c3e71a0d342e02a82c49a1302c40654d0781fe032a682c46f08890b9e17382e90765340e32d866c9a030fd467c4cfb81b6161c06e42fb8b6a0bea67cc3c709620e12679c0db01ba161c1514cdf816205041b84cdd843a1d1264fc6b50dc5326e1fa83868e8b13d40cf8744988f1af437640e58046073206fc0e50036037a621c06b00da046c0898ca1057a081239dc0390e75300e006838898031c6c03444bb892e12ea5ffc11b188d2d562188b5497fb115c37886b6804f009c5274bfb8bce117a317cc9d0c5d03d60588145024d03c607880f500492fe60428c4304192f862df853f0a152ebe00f806a96e3067c1064b5588d6111a2c1c5830951265e0288024925b16fc29f8506925331b41c747198d0a01dc27982450d7a0054106401789e6067c00b86c68e271b643714199833203ec065433186620832351c6df088d13f6673806886631a3436341a18d4e1cd2013cc0117fa009c27e8331160e1a8c6018cdf02d60ec41d7852907920f345fc8bff02f62dc40a486af16aa2ebc0d08712866313f4013852917fa30043518c0319be0cc464d8b068663300401384fd17fa2c1c3518c0307620ebc1e483cd17f22ffc29d8be1066206863238c570c92327466f81a10a12112c1f08bfa8d470f3c58344fd960e30045fe871919be1a8c6758b5509fa009c2948929125a021c5d78997027205245b8817902ee02dc3898115006a1c6c034804f19ce2f341b5823f04fd1a8e27e86a3160d13f638c8c0117fa009c66f8529160e13f464dcceb16aa0cc45d74c8586de06425d7c087132e) (q (ReplayFast.packedGroup 6 0x121c6ea47cd8f9a2f4410e8bb283fb11f46ea401983fe00640e587b1051e398a0fbc1fd03ee0b12159cd471565078e04680891699077e0ef81e305890ac615982b098fb021c63e4e8d81462b1a637c16b18dd0ac615882649d170ebc1d8812b825600441084e8982a6057455e4e8782ca0d940cd4c018b86332a396c1150e5a3002742c0b71717057c06d4b8797162e1a741c08d010e2692740c21d15d917661e7843902e61762736c4cd1a65343e01a806d1a1e01c229ace6d0e0614d273fc0a3011a2af273cc2591cf138de1468e36829b053403f4cbd82c632f273ec36704fd0726143828b039139ee04480a315c939e612d82c49cef02345c44e7583e234ca13cc36704f139ce7388e72930f02344c34665813e1992739c97b01122632738c087014d174e2a785590b26174a737c15d028e2de25e6c15f179939b62e0852c9ba708e46e94cab86ca32aa735c3cd0c6539a62df852c9ccf021c58a4e0d9c1a1922732cc570895157e2af85cc98df090c63749a7811a269a731c0fb01a51cb639687b09cc3020422c4e5f8862111272ec235046e2b3a70fc29f1c3d0076011801d01c52d9e0ab815d16cd396e1dc8444979b02dc5e64e1f9c3e362272cc225046e2b8272bc5c102ae329270ac4870a7a0f5a63acc7507ad14b62968e149cab0234043898e9ca7055c03f49a7810e269a6c6c2391b1939161b28e44930f027c4c34e51994e2ffa6f1c2391bc536b611a8dac930b027c4c24e4f87ea371a726c4ed0a5e141a725c4ed0a5e1412724c16b18dd391e5ff84fc9c8b08e413f4cff82ba33fa721cd471549149612d85e90a49361e172814704160daa2c5c58b0b1a145a0e3c29f038d0a8e1128bc881bb0fec2aa83d901ba361c0b282a29c83090c5b84e3f82b216fc6524e3d8346009271bc28701c110ee1e08e36816702cc058843a9773089c5dc4ba9844e085c5d44e3b820205140654e398b720caa71bc4ed0a3138d6654850a9c671c0c1eb4e31845a38be2e3850a9a4b01ec6924e2d8b8e052c2244e2b89e62552714cd2112a935561df8d549c4f1b343e34e2587ae388e381850a9c4313cc5e44045808a2c4a70fc0230ed9387627683c70c65354627683c70d791b0e11685c71aa110ee21d86c29c3710c46904e1989e6088c6fb4395896e0e5270bc4f30432141a688c07b1a21383e03c8e0e9c2b13b42834e1381c6008c0e84e1188d20f5a2e9c5d30c4111de21884769c1f10dc6bd4deb9bd60f5a706cc9d0a15382e21b8d7b0e013826143828b039d044615a820481bb00d408880b501b9381e10081f9058938162798a269c070b8c1094e0182c604d26ffc6b1149d2dc6279821f16e137f621b814b0cdd37ee01181c89bf308b43724df78b82141a6facc97004937be21b8dee9be713cc699867f0a11354627685311aa137c614f832881a300440684def827e111a6f6cdb90dbe36026f5cd7b0d9137a634f82ac838f02dc0b1876c8377071c0dd40e5803603926f3c4371bcb05242244de3853e05946f0c365065d14d61e08535090e0f5a4cec3c1077a26726efc59507292e460cf8b909bbb0f0429983d69a2310c427a8d109ba707f46e94c1387820ef46094ddb886e10c45bd4dd9851a0a2409a4dd7816e058c01d829f01c537562ce842e9ba70a640e54dd18b2e03dc1624dcf82ca1c8c0c84db58dba1b226c6c29f0395360e1e38db499ff08dc6c1462d806218b238cc2190e310e2e03c8cfe861b01e41c54305861a0c123f0c1410fc1356e1df8d5a8e3f14c438f4d6d886e36322f5c48d0bd50ed600a83b497970f246b64b0f85fe2f2a3edc22f161d1f263ed87c89ac700d46b14ba3846e2e8a24ac3790929361e01a8d869ae70f246b94dcd82f632d264bc597192d16962bb85a49b9713d41084dc986ca09fa6e3c43108ad37161f08dc3806a04543904345868a147a2d1c0370b4537060bc835b032d36fe24b826c9b1300ec6c44dbd82c20bbc0bc812e8d5b36f403586ad00d936f6027804d17fe1c6c0384c0582f605840984a5b94b6301223bc47707ea0f1422b4cc7806a331a6ddc1150f61312e01b8c4a9a130f9c223413b827634226dbc02d1b6d36e61ba8431078a18ca6dbc1f11a7536d603b8047073a34e26d9c3d907f536c62188d109aff0e6c5274d1989da346264dc46d1af61b7c6bf417580aa05d2589c3c5193515c62b882948fd30b443f44af3811a2bca2c0c5810545296e589808d14b52e2e10e8b8a9b5f087c5054dad844a2b2a5c1c225170518be279819f0c5e14126d5c235044a2e922d1c1ff039915d62ba85a28f1725b4046878a9b5316b41764da78b56178a6d2c33d05f9368e19e8522978b0dcc2bf40178066005a107c21f1435082e3418c45041e082c1dc8011025505f60be80688cf319e40d7457b843a08945e242a585a616140e082a485af15ec16b4c6986e631a216bc2d70b4d36862408a7c9b3f089403f4d9d8af2317a131c1e504c517ae2f5817f08c5366e2d48c6500e1186e32a86f485ab186c0cd42a185aa0a826ccc047149d365e1f384269b2b335c2244d93846201fa69ecd3d07ad338636c86cc803300646704d91804231841c847178a321a3438b4d8f80a20e4225cc49709710ed61da8013076e363417286710d1608426c6c2e5029604aa6c5c0bb02ee04c26c4c29f0391361e05a811101c1) (ReplayFast.packedGroup 6 0x26fa0ebc1db03ad1a3e34f868e903b00ac1f38e3a8d47009c5798a3a86e310dc1b8846d0d4511c60b7847108621f9e1ce83088e1310dc3848de68fc711f42df8de68faf16fc665442593fe025c4db41d783ae00920d8c3f508ea10920d5c1b1000a06aa2aec4f51a2d15462a8855c861f1b84398830e8fab00b473a47d389e6067c2848cc9042101161e280448e8b184413e472f899a1f5a24dc49b0e5e1f5426187d88e5f137426888788937138c26484d50fa50e3664b8025071a03e4200435583c2126c0d2435382561ba218ac31514950c7609586c6862b0c545fa431b993e359a18cc0b1086e00ac5fe4317843e1d1200bc047002d0c560468b0286230c4418a831d0632207218ac3110fda0c6c3f14311862a0c5c18887e686a30a1c16982c4854f0d541538352858f0b1c397835088f3113c61c8478961f2f1c5d04b0d92421f3450a821f14512c1e1f08444927f00e41d5805100dd243e5878b0c86c308e41b0471f879e1c7a19bc0b7160d0a062b9828085d70cdc17540f381e63232451c8a3121d18be463893e85cf01ec317428385060b9a619c05319410cc603d8330982f0f1c69c40c98036032231fc6310c7d2486490802697fb0f9c5f186611c752f8e23d8d0897a305cc21c847306112ee62358d96887709141e681730e323474327800f01090e7e297843a808b0e7c0224baf86ea3872586c7db17a2085c5f14a55804e29540468b0c925324a46c24ba98ac612a24e9c4ed1af1249e02d8c4d1ce9247e129887690bb158c2a983ec8edf20e43b7842310b924161178bb89207006c5d748ff845e2ea247ec343032123962da82fc91b704540b2819091b3056462d8cea91ab05746c948779b3230ec41bc52b096213b41e38518905f10dc235882d82e60c223cdc01b003e01b23cbc1591b0d1e566978bca8e9f35ec36f46098a4e14842f3854a8c0f01441c88dbf00d9181627685311bf11806246874e8bff078424d84bc861f249c284429d806a1ab408a8dbb03fe0a72184c3cd07ea2ff440c40dd81ba1002183c57907b20fb2140c2cb018a0a02182c26112a50c0e1848305060e1e541818796860f0c3c183879a8bf717ec2ff882d0c0221da2ffc5ff0c1220da2fdc6070c0a17ec41741d180760a7c0e848d194a6274c0a289ea88f311e461a846d1839208e5f58a41011a2be223cc46f08f2305240dcc39186e305c2408c328d1b0b0c6b245af806e343403742eb8b5e0baa1eec3dd01e602fa339c57916ad04ae339868d02550a2e0468137074623c209bc08d11fe2364463803f026e240c6bb881b05160a1c14688db044a027c44781ff039e127428287010d6233f44738a4f0082009240dc539118d04de47f8137011a231c6bb890511b2236c29e832911ca170440d815d11ed206e463865d0e161a3411288a3194a027c002802f111e357c46882e517162352194c8a30ac2155c144828706ca08e42e68328826f23fc45188c705160a1c1b78545011a35dc46c88db007e14e409b88d51036239448f8239027205940e88dff11a1206e1128289050e0b940a3882310360c4c32e8ca50e0200143418d5e826f231c45188ff11b214e41128d7700ea04dc47b88fd1aaa1b2c3988d750cba1d442e3823911c923fe46382350a72023447f88d1013e223c01c899711ce0dd41de8d771a5623da6bbc4f311b523fe04688ff11460a3414388f7007a00c44638235022a2e2c71b8d7701b52e2e01a8b8a9d6b023447fc09f111d231e47f808d118d35de1f0813911e2235421b807f08f635da5c5c287051a04545c54c55806a315209bc289051a04da71bc1151c6d247e144828706ca08e4193426584ca09da09bc17b026d235e4638217123d018e031805d0049228e46b808d012e228a759c3b908950c2e1858d5e91af235c051889c9d63067c6eac0331ba93abe25185390a0907260ff81c89d5b3484359499785160a344cb4d7b988a35b2004c009001e35ea755c49d07c20dfa700c0b705e6380274cc1551d3137c611c8df08913122453a4ea98196004468f4dff893a33b2631c47b07ad318623d8a04897337fc38041cd98c612e463081cc9d4f35d43658d549a570564017807519d6329432086430c661b2c6954c7588f631d46754ea184363a82752c0b71c013a8e0f5805a9d430b946e54d138e02141235fcd130e1501161ba84310d7e011274fc24306ce09f23afca4f19161412150c75f05421e2200bc07b002d3a760ad844c9d37056c74cc5c70899300e27683c70a321c3c38886850d6a300c68f4e97893e0fcc0d04e958c8a196c00c414d805e053237ac07f0c961bd2749c67f0a0935f610f8d7c9d2305646758c591acd35f627984a30a7235f41eb4e8f8072329a6c9c0311b25143e1c2850f0f8d3a260198d3a9c4f0c3436f4d01873614cc7138b91873a340238bc4f50e2e2e4226cc4d90351398e26b84e51a65389e35a8e26976f0e8c1cd8bb69b0f128c6c34e5181de10026e5c19f1b95375614981ae8cf3055c149867900fd2dce45488a70589072601b81c8969705045b9406580ca39425a3cb47028e05745a542f9826e04c40b082f89b0f08d4276852b0ded2e8e18987908f9b2e8c3e64bb382ca0a7c193484d9d122b140a88b0a82531f24426884909a21f2a092c125025200441dc82108e53361c17280810e5103960fb80e4969b)))) (q (q (ReplayFast.packedGroup 6 0x17ba3f7c1571b251fb621b814517c51fae0b0817b02651e160ff80708af715ec63b851e8f071674245883e8ef312fc2f6852281c30b5c43980e08ebf096c65b45f18be2152c29147298e621b8424085bf1cb624b238bc3c719111aae301888314851a5e5c482251735198e1d584bc8c6b0f046f541e58b2a0794162457b8a3e079429145678bfe00922b2c8790af510ee21c843a852b159c2b240b58472378c5d980b50b6a0fac2e641b181162ab2061c59d0362030c14a46238a3a188a301c15902822de40468ab08b9f0e745e542958b3a11d421640c7818e0a522b3c5670fda17dc3f545678bfa17e4402456590121fbc30188068aaf0e8c23d8ddc8a4f13cc10f85048a2b10c42df8d04850310c4140451181fe10ba25bc04705990d5e058881c85e32944013808d16110ae66478aba81730ae443d89fa816b0a7c01e801d01c607446c480b9016a15a40fb835705e20c9a02ac055096e0e42287ccd907ad13162588247180510363988e2e87ff0ef41fa847308ad0ec66a6870685772a8c15d8b68865317b412d8526860313cc11186e4859b13b4295839d0ebd0aee04689e285732e1c11a8b8281cb02ec072428180ee39aa084c28118f2042215bc03903ae32c2083c2cd0cc6041a154c2cd0d2e1a5431a81078d560aa408340f981f21de206cc3d901b10abe2e38e4c85170fd41dc83b1073211cc14586f108aa144428a87c71a5e0e12145c39907ea0ec435b86cf0a1d0a1e1b78600839313b41e786c6826f237c143805780ae04dc144805711d624e41458915039207fc2e7862f042a08e424e891b004e13cc0ae85c70a121c043858c450c96367c00180891ada228c5c5890a8517015c144828b12160abc48d428b91d62e2c14542af80ae00c410e828911d624e40a4807f0c82311404488a30ac20594394802685130a24317428b8112228a144c557055e169c091856505720a2418084bd05160adc24d84a904720722144c289004e0c0402b8289121200bc11b815700fe19043588649193a155c15785a711d6048c2b282b9125e12f44298d73123613cc14582b7098a14242e38938856f0184747428b824615942ab8129052e07fc254428980ae04de1808136850f237c02b8eb518e2225a02bc8bb00ae22d4180878280af015c01c878280af0a241c088c7024615942ab82b9055e0aec4528ca700ae12f425485390736128c4228061050d0a26653839b118e14e42b28381057212f41de81230aae0abc2b382bb00ae07240ff82150b9e229c24e88c107fe169c27985050252327402f837d0da2384420642878b4e126a091c289050e048c1458925044a2462145c289024608bc46b428985720adc15782bb16e618bc1438123043222b2143c2870c5e048c14488a5044a244a144c1230c5e087c11a88a6850f0a1c3178123042a0724444822511250a1e3c2862f024622ec112891a82470a2c09188ba84eb094c258871682470a2c475882502460ca429482871236094c41a89150062337434586830c921c0413a862f111e02246cf865d004e228c09c85b91bc109d614588eb0246246c2948329104a094c41a891519ba1a0c380868b0c9200c413a862f05120a1c6cf865d047e04e471c483589ea07fc0e4862f0b9e08e424e80270a0a1c04341820d000a20d2447c031024614a441accff12712096639828b8f06231c091832905160c0409b889d116a128c4108c8b1c9504de09b808d11ce0e64478428b8516231c15c82b7055e0aec44e88a519fa2dcc45a8853123d20860238d7e82470ca409189430516232a3d0c3250335173e01b8e088ac30a1c1468c548653048c2a443018072265a091c7a10a52155c157862f133615145ab832911d6246c45d807709e600e44cb892f06ea011c1e48301122a128c018819f0a0a0b9c380870b0d0618cc3258211024601fc48581391bb10c064a3862f0ac2155c1448287039208e413a85cf004e24d42e0859d10422094180883486530ae415b82af05760a2c44e8b73078600e427988cd132e22d41cd888f1afa0f5c45286cb06521cc46fb88b0911f121c46047a38946389200bc3750792005a3d0cc730f071e0c3c2c093013e22723c1c88f011a22223c0cc8308ad139e1cc83d689cb013c03644e189c21e143d184e50f651386273878109c21e0a273c4e709c61e8247fc0971369234646881e39396078c54748d191a226ac04b89d691a3078c0518a9a814f1994053455b8ab60fb2441c14513d115ee58782290af519963328e728af70864508420f841e28ba269c4d309972ae473b84ca841f15ec1078a7890f736bc4fc487991fe2c3a425ca0714d6025c4df481b814602940468aba8e73026459644c98d461ce44904297852e13223ecc69f14d51f26351815d029627a2397c47910350e5602a839489a739ec26541438286134c5a381591695134e0a188d0814f134c053894a89a7134c501808f12b9134e049809712a1132e2658a2c884b39fc212412989a604a43e484cf09ce1f62269c1290f92220c26987dc852f0a5c397884b09aa2122423ca0b108729bc34cc0971385132e4fd80971365050e26581431392052c4ed414382861a62265c157168d132626484cb10f2138443d44cb899e132c43e44c9908e210c26488448e5f135c26d88828937126c61e887d0e5e21ea51dc59d10e91a7e52181db8132) (q (ReplayFast.packedGroup 6 0x27a44e880b106e11cce2bc85e987561cec386805518a115e62bc8cd517c915e62bc89b9013228f22bcc0a50af10b4605882d08bc30efc1e18b1a88431bf439985e086bb2c640468a60821f096c2f4835d0e8900ee01d829f02ca043c210435b84b60d6c13d49e180760a7c0b287230841272e37087ec939310c40ad850e8fdf351c556474f82ba052455443e588e6056c21883e71ace143c373867d07c913660ad831a87cb067c10d8293006613621f1c3e507c61a9a168c74f0fd9034614987ef05a203443224125810204924cdc5c31b2a26524cbc4cd07092656240854307ad25be0b5830888cb090c724846492a3352c22349479a8e10dc5564943975602444c743db88260f6a49cc031005e2d3a49ac14b13dd24be590859d16551c260a48708925b03e420049259a8e2dba48dc0b702be33ca48cc17f19a10c6e18d8bca868b11f46f3425d8a420d1412e49139a0603d2485cd471301242605b8267026e00fc11c829f11c238f42528d5c8f1705243c548f183fe32aa0a3c14715611db614f81650ed9239e0ae86a291c3380464a8dd6892b04540e343b389d212541d948d79c3628ba468c543151923362e284a10a05232e4ee83e71d39231e2368e5e9183059406f48b5886e38b2179c16105e604ca458c4871509167e00d8c868a230f9c28843b38b3e166c1d944f7886a13da457ce43152122b652a8a971a8e2aa2453c6111a8122966d08a748b0f358c67343ed8b0e0fb244ec7310dc2171c6fc815b1d651e36255851e8b6712742d941a9852600cc36586c90cee1ac40d4878d1ba9225e279821f1d5d224e2588808911f120c05c46d382561b4a444c47b08da2cba441cd8b179921ee6e6898090f3171c72d8df890b315146a9430f8466171c0aa830e8d7b216423342af84660aba2c7c5c7197d16362c6858f070913de27b86bc8cdb0d54012407980f234b205cc0b91402023455f40b98cda0dd41de8807017202341cd896f10f22b1a416ce150b8220b243cc539011a2b1443c8ab703fe134c11284f3158620746318c75084a1b2c468873119b6363243cc08d158a134c21fc4f3087d218e1c284c11cd916ae11284b11806094427686cb0da21b2439887150d621974282851719f216ac6d384a11d2d102e276839b0a660ef4251840b106b08d4757445f81f60a3221fc22500ea00c46be8eaf0e021c2c319864b087e01fa05cc807077a19b44a8839b135e20d45058539140a117c2a289fb017207fc4298a07103a27fa429c2391cf9117e4d78a05141614e4023839b077a283c2438e150b3a1b4436486f30d62206458983ef1412283c50384930b7e117c2eb860a8173282c4fd839b077a27e405c8d7d0e0211a423984870d622824507884597f6206241ac9af07362834258853313f62026023880884f308e413c482d8d961cc432e40b9941627e44fd80b909e63aba3e6c4f30f9a2dc2412c5e70921207663187030601202612984f50e2d201e40d89fd013226ba3e6c6830e023aba26cc4d91d611ee625182cc8f2b10c4287478d898e35ca3c4c39917a11cb621c882c876f00541db8e9303591a26218846d089119e61da8dfc8cdb016405346238dc6196c066457b8bce15ea2fcc15d0d1117c62e38507063e38ca185c509061606ba2c0c3230b0117b60ee8c7681a3196c06845d389aa10ba2d9c3e11b09169652080991379034e604846b1815033606980030199079e0468aca83c307840f380248b2700bc301807e8b130dd42188cee8aff188c314442d87360ef40f587c707ea11cc36486cd0d621b6458983850082134403480fb085915e60468af488171c043828c9d0d621bac3688cf919c6102c1eb4523886211ac6a7413d827a009a264c08b1329118657f88e1115e0234491443d887a1af222ec08d1599104e04a808b14050f6e51f80891719091e1ed8af7048e2b921edc24904a62f221c8ca05012e26f2168c03305a10d062b0872c858308dc16040c78ae6031a143c545050d0cf61658c808633218c09b431180a20e3a173c14506310a1610f82e680cb017c03240b3850a02ca17ac43119350b461188678858300bc72b42a1805e38fa14ac14f1a0d0a361d18b4c851316442e9427386ea3542107c9c7012625a20c7c08b1655062e66f866d1795062610f8df2821703ac1688413021616220a1c7950f8d03664f789d7028a29aa05fc2890e3501b608a811301f600e400f8391031606240c7848d00da11740f5814306fe0f6c1b9885d0afe0fb42c38579017e04cc1a082ef067a119c06c826d0a4617c46258273051a1f34107428d852a296c188878d17460a820a1c039003e01b40f582a50b4a0a3405f83dd0aaa158c23385b30bda0d04195814300da12a42a38c4b037e0c0c49084c90d4614ec3c7428d85820a3409980bd05ea0d041778569047e174410787cd052a296c5b3878917461e32107c20f13c228945468a391d1229ca107c23f052a083c586859d06221ee43db85f90f3d0e4600f81150072164c0bf8cd108c203cc1c8806d0c0e0dfc42e826c8b2732e4146801f022a044c08d803900da30cc70380f31ad202fc2aa856307b612a41bf445d851a007c089811b007201b461f845d08ce363c079445d82260a3408d8039003e01b461f848d022a164c22e8bff0d5a381c0ec8609100e17bc2a8837e900f1184233848d06e6) (ReplayFast.packedGroup 6 0x12740db8b57034e01640c287f50fe61f140758769022a07640c140eb859e101c075810d0212199c3f2872705ae1fa43ff41b7893a08540db8115030603c45c381c0830729740c18c08836f071410a849d00b206140db8c5d0b4e0db40dd82ff018a08ec0ecc3f5038103163ba8855103e20a419e80c5055107061e28375038106ee01381bb126a0fd43ba8855103e20a420c831310c2185c43541b7842a06dc0ec823b94ba30246038e9111822d620ecc375078a04a40e0cc1517262f520dbc027036e06ee52e8c09180e034c2188e31037332a42fc41b7825224d20dac05900ce31ac0df81c1070608bc52e812914d1039e01c81851b660fec2008c971ca215542b182b5058601342d3866301ce03e45ab825d093606cc0da87f30ed21ffc662841b16e5039e20080e71ca2325c6d983ef034e03e40dd81b916ae1e7c3f287691746042206dcb0d01b606dc0ec420590d2130c43341d9969a08ec3fd87f509462e320dbc0390802394415a82c3009a324a06dc05d161a0df406b83fb01b6019c0db40db81ae0fec06d81d8836f2d340db41d981ae0fec5a68b0d036f08ec3e287f503de2e3206dcb4d00b231ac06d80c104761fcc3b487ff0fea15ac085412987ea1dd4434841b10a9036e6358b4d00b20a943b740d78aaa2ea202ec0a1161a017406b80db1b0a04a46ce84de825316bc16b84de81b72c34050805d01ae01c4253803901b503c6534885b07ea215206dcc5f09c9035e01c877101ae045406d8d8510ba31fc14b40db8ee206fc2f68b5701b5035e01c877101e236146d9883b0116035a078c771037e06dc2f6892d01ae08bc06dc7f1099e1ff206bca5d170629a202ecb0d00ba36146d9883b01b6022c06b40db807201743b880db18a2077414b40db80721dc4586805d1b0a36cc050883b0116076202ec4a90aa6125c02e80db18be04a206dc05d00e1035e52e8a1914d207bc1ce87ca80bb12a42b183fb092e00e40508b0d01ae045442e805c81af00e43b884a90ac60284078885d01b6035c16982b70409036e06083fb169a016447f824102ca240c06d41d9884629741fa8a6881e300e405087710952158c1fd8497093215445a68b0d0aee370c5d682d3040a0af40ec80f10a4217cc11d88030fea114c3dd4577854a2eb2254c0390142160c25485550b0a15dc1fd8bad09cb13940944bad969a016458685ed00ba1dbe11d83838fe61da43f280c511fd01765a6811500ba1dbc6b883830a42216c5c38b7290b729ac4eb83e714d10e0e42a88390706216a099c17905de04ca5c9c431175920ee5c98bcd1075295e2518a56979b2c841ce8b1497470fec2aa8563174612a25e3c2b508012e8e7288401056a03e42d381b90ffe106c3b4479f8fe621540dc8df489cb31dc2f684e4864f0c9c3cf4ba198da036a5c9cb2107ea2c525c6cbb507ea2eea5c5cb8713f92e260458b22970f022c482ca9b1d222c8a3b7c9051811108e53484231b6610043b782b501ba29ac1f389d697070fd4211c83b0eea108c4344b73982a29a46038c1b16b610c403a8baf0c8233aa5abc22f043228b25a6c229045e2862482ca5d120a060e0c18c06961b2c345a68b56907b0e8c41e4b4d969a2c325b4c3a310392d9e685838e96af29140468afc8cff38c433f81aa969f0f9c2874b4d814a02644e04b4b84920e7a5a3c8b5082a112a597c23d10012c3e08a876c961b2fbc3508a6c95933a445a94985961e02344c24a0d941a028c0468ac8941b2c345064b0f938a024c4b34b0d812e2712355cddb08722de2350c08b16490bae35082ea86e3274452186ab06e1186e05e81308bb30f3c0b985d90c360212267c4cf0ffd2bfe0ad81570fb122464488aff11192246046809f112104ce0b081328bf71cbc24785fa9607022c5944aff8126227a209c165022a387a050c413014113de03d84f68a2311fc28841438732050a262c21909890b8662e82e08f9b087c3e644138132104a292c5450a4917861de85e0867b15cc19e44c58a62131231ac52f0c6910ee10c843a8ef30af43bc47d3843e1f4a15bc04f056d072603b81c88abb0f3c2ae41839d222d62078c0f103052b0e4bc8ac314b9167e1008ce71a510fb62cf80d707d92bce05c8b9291cf28f44738be8904b0b0c1fe839485c331ec63281ca80df01444c3805517fe01ba14cc20105320d8c08d82e08f3f0c0c01346298c522094310401b803637ea3cec7d1004d014e02a80528ec30f74012474f8ec21e743cf45b782f2014a17bc5b71b460bda0a3c08d0e9e051a563c315013202944e349878b2e377a49ac9fd14d123fe3b487e50ffe1fd42b6810a9037009c403c6a3013202944db42b9857202ae403881b015623fa415c627004d1f463e88a6b02b6275a3e8c15d02ae2d72313ce6f126a29aa2fec5e7091a189a2fdc5fb0fa221bc2fe882a841f261c10740539ba2014c1c74ac5862a12042438bf6868f0d1c6ab4ac39cce266255fc47b12f92aee0b58cc28e4b1c944b04ab1851e3a12554c15b18012a8e21b814b13352a3e1d1895e9497028c05c4a0f84ce1dda4bcca0f011a027c4bc4a0f9372024c4ad43db94d2167453942b987b6028415c40d180620f9c068484d909a364c55e4a09812e028c4dc4a01812e02e24ffc08b153527f60458b20865f0a3c19749e3850e271a088c3fd022224fa1b8c9b5148a))) (q (ReplayFast.packedGroup 6 0x28fc0938bf11246237c12e81dd995a17ac39d870d03ba2ffa12ecbed15ee2fcc1e784ed00ea12345f58be506ea011c12e836904322d4c01783e7056a2dbc21b8079016218cc35986570dbe032c223841f1a950ad61b48263891a0ada12ecaf717ca011c5f68bf3079e13b403a8beb004e09245b78d4716a600bc0db42498b8e0dd421b80790c661acc36f8b46824f2fb449188df024e066624683ab056a015448c8bfe824f37345b78437147e12345f5819906d218042dc821916a600bc1f380b108961b7c3718c450cb6049c55d80ca83332bdc5f283c906ea37345b78bf104ba009a0c7c05d031e29cc0cc848d037a0da410c82b701b106f64158d470f390666537819905960b3c1b489bb14e20f3c12484ed0a620144246807714d229ac10c885b075632b41c784ab0bd61464131870f10221d4c406881310161cc421e8307083a06f428342cf93760b2c53883cf049229bc0cc802714d613b429886050e021b7428c84ab19590b2e0cc88bf11760b2c1b485fd0c02172c62f82b485970b2c537853b1b9a009c5378a6b10b6059c2e387a718d21ed2165c199117e22ec08a82b58bce014424683ab127e0e3c02a861107f20d7a0ccca6f137629a452e819914e2092412fc39d10ed091e1b48218833329bc4dd8a5d07920dd42468dcd13de06641b48601043216e442d8a6b086e112c36f8d251459066653580271b9a27bc4dd8a5d07920dd45378dfd1459063e0c78411059601741238b8901162c8415a825f004e0da4117848d056e2ab421b8219153600bc67583e701621abc322816b0cb6066215bc17b02c2065a15ac08b165214c467f802f19ea2a6a123cb89056a022c123825f82b205243f78a9a848f022c594853106d208bc2468247056e0b4a123c16104be2c0c1238792856b08bc03a802701162ca458a82b506ea0f1c67586c3128e2a6a165cb8900ba1044165808b06d218042dc822f091a2b9416782d399d62a6c10cc11504310b3e3248c9d0a76385a165c0270b8e3734415822f01162c845568437047a0bdc57284f305ca1f840958a9b0dd204543848766858708bc20842b78822192438a8c9d0c8201d44e985b90c4a175c38f8b15155a10dc5d742b58c9232743028410855329ac5c48bec854b275c4ff8b52854711b44e441c588e6071214bc3f5006201fc32486410cfa1ac45898385001a34d20e2c3f507320a2c1ba84311d4e35d435986ed070a144c22a405d838a01742078a4684bb37f45e441c5838a0ae210bc539107907163bb8b0d042e0efc0e2805d062a097414b8a43086211b452089b500ee0eac29c83a30eae381469e4297961a017418a81c5042e09745218217161a017418a81c504ba28f41b48a411a4e26d41cc846d08621e241848bcb13d205ac35b816111b6064436d89d101f62ee212ec3bf011a09741d5805115f6331c444882308622a5429c83a302b22d3a12ec23b011a01d41df857915f62a541ba843108da0564411839907ce3a4428784ff09f2353a11dc08d06d2236c0b583bf0af22bec411837508620ffc3768d2115bd036e02883ab0072028414f80db071d085e15c82170eed08660b2819a842f017451f8b0d17da08165f581e1075601446638b5305463a420f0cbeb17ca01d457b839d078a011c7108588838b01740e28b0c83b316541c941d3805e394a0e2c2b903761a8c0e28a430a72074c4ab83a71aaa1b2c3988301144d074e29c8109948611b41df86a303a60eac0288cc71482042454a41d3936a15e40a18a40838b1a8c3ed81b50eed07061d1839b17cd06d60468afb0862171c236853911b206d454a83970736331c0288578837728fc3ed8bed0eee06ec1d5805117d6331c56441bb95ee2fb42188a3f0d462f940238beb08d60e745898c9f0bf106de2958cfe836b2bec4da80f18b8e057407841b39c0e01ba094c24302d6074a02ec05d08210446239846d0e7104362a7855a82130f9c1d189c880bb2c3402e87770212029434f8431013215041df89bd07461f1c36589b906ea34844d9410981420eac05285410b4a0e8c08487f10432042e04c89b282130eac028870d0366325c1c74107866e220a078cd5519ae1a22075c3d90621039e10b8bda80bb104402e877681bb244c1ab40db992e2e84071405d8a760172062c401056a037202ec05d01420eac028803916ae03146c2838f192e31b449f877103661fc43fd84db0ffd03161d58051071e014464b81c30e1902861d5805100720e3c6568c9703c202841ec80d71b090286134811080bb2c34050805d01b6039c0758059018a03c40838a5d1812301c1178e910fea1fec0c184a1022a1da408587ff05ae21cc0e5410787c20dd41e2893507ea1d6443287f509f61404117852314d503c60788a5d180e08bc3fa87f30306101c08a876881e324d41fa8b570fe903162bc8b0d0142017406d80e701d6031449a83f510ca03c40338d9d0f9e137443440f1961a028402e80db01ce0e5c07580c5047a24d41fa8865020e1d641e280f1145a29ac2798589008e26ea083c5950b220812078c2ff07ea1dd4432821500b206145c380c107d205943b6829f0ac20fb440f859f059615c41ac8695020e20a2062c215018a04540c18b8b01e103162bc8059030a24d41fa81290eea215416b8419103e2184247861f0c2e0314414831310d503ae1be84a7036a) (q (ReplayFast.packedGroup 6 0x9c2e3804700ee0e7445c88bd022a08b4286805d0a9617d411389ef086e20bc1248a6d09de13c424685e7047a1b7c45a844b0832105c1f187350bbe1dfc30a877c847b19343588d73103212ac1f784650c11089e08a815f044e08f43c841dd814a009c188805d0a52022c2088b23164205740ee8a9b03a60f9c19941dd8af20dd40458b23004e10442e3831100ba14a404e8ae503ba19e42188aad1a8e2c92199c5c70c92191c64e8c571d6637e2192c3bd10ad0c8e1e180851a7e0f5a190c3c310390c461158cc0836701444c380370365039e5ab80e685ef0e640a242d78b8e0ec46fc42d587322072137c5c704b909ae1d18144844f186416a4217845a0a4c0f784a30cfd07e61ca8c9702e906fe6248cea83432d341138bc0831b0eac10b406b8b3a29e202ec41100ba06340df806b0b7e0b5a035c05d0bea00e403582d9037e14f40c6826b0ba2068402883ab0e1a331c0fc41a18af201740c685f500d606fc01c82d9077a0dd42fa8ac50a7a208c18983990b3a1b2c36886c910de1cc437986b1091e183c305858d089e0ccc1378a43136a22ac51388211ae6206427984f70bca12bc1f988cd034109be046865d15bd09ae02e88850b3a208a0dfc05d0bea01ac0c68039147e2fb45f585bf0a6e16740df82d9110a1ecc2e88325179208943ff41bf829205640ae8b6f16a61254013418d80ba06340df85bf014a1f6210bc5a9062a24fa0dfc05d0bea01ac0c68039037e0b6410b805107561c3466381f904d5085e02e818d042e09ba167c3a30736297a137c53f014a02642bc85a513660c4c3818e1684d714fc44280a50b3a16920fcc3ab00a22f146c284a703860e3c2e68c9707ba16d43f541bf80ba14fc2fa85d10b422cba0c6c05d031a16fc5c48a6a831b01742fa806b031a0bdc5ab81bf0aea14fc16787ff06420c94418826b04de20543ee81f900ce23f20dfc05d0bea01ac0c682f716ae366c29f8039059e1ffc190883104d609bc40a87dd03f206fc1a1837f11b62f1217bc53f007217d416c82cf11090b662d48c7b18ca3174633418d80ba14fc2fa85d1004e17041a5818d1066022c16c892f11090b3e2fa83db011624ba12ec5f1063e0ee46ca83d6842f1204243873880d701ac46f8039042e01441d58c42842f017410b806b04ba284c5218a3d0aca08a212ec21700d6117410b806b011a2bd410b806b011a2bec10b805d046a08a61de839b0621085e02e853700d62eac51f8bed17d601742df8235007217d417b84a30a161c1c3858c570c961f8c6758b6f16a6045410b406b84ba01ac4ba825d00d601741148323075602643ec85e9137a0b3c4e2833d8d96155a191c22904ba01ac19183970d3e01ac04c822904ba01744dc83bd06210c8e12e806b0d3e01ac04c825d00ba14fc24089bd059e1b2c2bc8313877a139a167c73106261ca2152c3c3077e270212ec0a500d5046e2ce84a310f901ae0358a6b171201ae5a6805d0a7e01ac08d83970645046e03580c100ba16fc5a6853f0bea097442d811b109e2f1441c411b80ba01ac1678b4d04ba22fc45d8113023600e415280510e1a30cc15e8c52854b0a9453442cf80d6017429f8b4d059e0c8e19182d319d60f9c3248bbb193a128c5f042cf80d601745a6839704ba29a439d82a5873a297212ec53f05a633ac1f086491b0a327424e8be080d70974035805d0a7e2d3417b82a50b7e14fc01c85f502ca085c191808b15a62ab44978149059e31943d94323969a14fc2fa8a1907b607bc25184eb0df62f82167c1ef14ae31743ee406b80d6097608a82a480d70e5c02e853f169a0bdc2df8039063211840358903009e013415282cf0bea059410b88db1ac61bfc12e431580721dc2189c5b317c10bde2fa80270b82090417b431189460c1e29e85bf1c46265217bc5d110010b4e0ac85bf19d60a8432383b91cc909760b285f50e5e123c43887f7032a0d1c1918c910bf619cc06f421782ca351c05b8e010e5e123c67d85cd10e1063653485f50ba229ac419847d10e2123c0c681bd0f69077669287011c2d06662e88e010b99049e1d18b1680bb10440cc88df062a017423081dd03320b4c520825d00ba049c54a83150af20e6410b8a4914820e644da891f144d085e6e689e9136a0f0c29c821685a701740cc846111be0c540ee805d0332049c12e8823011a2a5418a848d0af20ef41cc82d3160214bc57d815908f631d40a287af0fb6058455342d39b9a2a9c29c814515f50666208825d024e01740528099158e1dcc4de819913720ef41cc82d3138a13144d942d3813202942a08dcd135a085e34f814588f60f9c21b81450a1d06660ed83ab091a066410b89bc83330eac2468199042f11ec10b419983320eac0288cad095600e453d8b4b0e1e063c39882b50c0a29420ccc051130e3a3c0cc425d824e097416982d795f6023452142d380ba097418a82cb0822097402e8d470d46049c18a81150e7615e41ba882308f60e6416989b513d201dc21b88b50c6a1b7c52486b10bce1e346b942d3877a0dd4351808d154e37f456f42cf86c60d64162425d84ba049c02e82cb158d097602e8d47022a049c20880a501321a7c403873b0a8226b4116809d0cf226ca0e4c64b0391063e1c78d910ec1049e02e818f147e049c12e8bec85970da4246821884bb05640a4892516a5049e02e818f062a) (ReplayFast.packedGroup 6 0x70623d83a7013e0b9c08083e7135a3734107828d0dae1b6c37086cf088a0ebc4ca41bd9a8e2aaa0ddc111036b20744d941b38a06141c24e84a3042a26c414f801d03a106ae11c8e1e830716e42df89e2814302842c74123846e088c4d94111913e26dc48489aa821737bc330813a81d7053c3118e98818b10dc27a807b1d42086c34583b50d3502963428e0281430b941a9409d844619e204ccb7104862162037c53904b901762978cfe80a70174294809d00de029406280a10a960ad404c81230a9206cc0294099859e036c1de80990d3e2744520814513d1036e4ea8a61137227b452f83c3028902661de80990d3e039c4de40a1818a0294037809d00ba048c29480db01421524075810b1486274452083e706e1042e0ed82a50b4a0e8c04c80e7935605144d640db814a01bc02e852901ce0294037805d0a5215e434f810b00f60dd404c8411138213cc1cd8ea6818b01742a5809d059602740b280db00ba02940378529018a039e51e81bb1481031602e806f013a152c05282cf06d214a42bc82a501321a7c46d89bd138204440b583f518c610c43c040a580ba1524037805d0a96027409180e7014a031402883ab071e06cc64b8b0f03550316062805d0a9602940378529036a37340c141b5814a01bc06281ab8822023454a882315f62b7c57e81a1844a3a420c1c325011a2a542bc882315f60bdc55340eb875601441c78c97161e00e407581aa81cf027402e854b00a615e404e805d0a96014c052806f064a039c294808d152a10445668afb073608d463a8af881cf027402e854b00a60316052806f00ba152c04e8411011a0b2c11d8afc80a701444c38052814b0294037c05d0a92039c04e80c514ba26ec02e854b0756014445f8a3f02460e3c5378053036628b45ab8a6d192e060c58789ef01b210ea029ccad096a14741d58051071e0da401c8123014212341fb8463195e2464029857f05ba01ba073c05d0a92039c02e854b018a2f945f68123034206cc5f8820517dd068606280e70bd22f92073c05d0a920684062805d0a96048c07381b30af1039e35080c5013a068466983ab00a20e3c0738c97161e2e2a0c1c039092a060c02883ab071e03ac64b81ab9b7a01ba0d0c733018b08ac06289bb0792011c5378a3f00ba152c53581a114da12346e685e713de10dc5348a2d073a1c64122864f0d66021440c816b0e5506860628a3f14d610c453789bb079228b438c86b30b9e29a2062c05d0a96068406281ab15ee2fbc5b7809d17da12341b48bf107920dd404e8149086e08645a9802f179234940d8c6411b3d03160d0805d0a96027415a80c517dd06ae02e80c5818a15220d0c05d0a9203145f68bf107020782062c09d00ba152c06281ab03421a840458b2716462ab454d822f086e1abc0b58cb4835703141618b8a818b027402e854b018a0b2c35041a1856a1a82062c09d02ca0454060838100ba152c1b485f505fe06140da81bd08d2184c30e80c5161e0a7c07982a913fa0fd40d0874f0f561eb43cc859b058d06860a481b0818b113c3558165022a03041c082ff030a03140d089fd07ea022c46d8b23155a05ac0a481ab0e9e1eac3d6856d058d06f604e805d048e152a0dac09d00ba152c08a83690072125474281a1051e086423489fd197a05ac0d58431055106ae1fa839d078a115c18486ed164e2b4c33b81ef094606aa084c46d0f29027602e854900ba152c084809d0d46048c656851d037a33d411381b30382070c48781b50821070e4f48a4313a229041688a26838303ac38641bd82120eac04e86a3007201742948bed17e228fc2e387db02ba06f45a9802f03a6329432486470772327462b850b1d56112a0deccf50213042411541bb936a050c522414787ce0b4a084c09d00ba152c3518529082204246e681bb064a051c1678a41148627a463185c70f9211ec21b8d94828f1a8c3ed81bd011a208c0a3839b06222bea0dec6a317d2239c5f381c1062106ee02e854b013a04242f38dcd091a10443518af717da2f945f581bd147e2dbc02385c7073a0f243ed8437047a190436f807f0896379c00184150d66118c3358d1a8213027420881bb00ba0274351852902121f6c0da4109821229120dac08d036a2bf20ddcbf103762fba04ec22b013a070c10b805d024614a42a58cad0a3a33d440d82270366029415289bf137a270c5b489b28387026410b40eb84020eac028838f192e261c02a80390b6e070c1bf80eb06e60ff415f82f8844f32b4028898707560e3c02a8039014209042468dcd07f2118c0b385eb06be01bc1a8831506060bec2bf4217813a009c10b82270457152402e4227937608ac59083ab00a20174091854b0bd2331c0d989051649085e02e8549004e027402e81230a52152c1138411011629ac42d8a6913ae085c50c81b314da10c42358a2d09e60b5a0d9c3ab00a20e3c1fc85eb0365089e67a809c8223044465141dd8b860d1204ec05d0a920174294809d03ba089c04c82cf137e26f44db89c318c611ec11686cb06221b843988aff029621e43b98dc513590c462e3847b04b9089e0ee8a6f004e077411389bb00ba14a452e87d114d2152c535885b13ae0e7444e831b0d6629b440c848d17f5089e01381dd00ba14a404e8a5d137629a4535839d0b8e089c0de862714da370c218846b17960f8464f8444844f))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc11284f31a4a1b1c32086df0256164c6cf8de705c625ac01885b91be225c20a5c94b129e01dc21b8965077a0dd40e0839b1c5634f2063c12f026e052c4bc80a7011a031c240846d10f6083a0c1c5f90dbe34944b940c7811a260c29c80c7073625dc0ae823704dd052e4ad80a702961204236820f1b9a258a0a5c0a712960f0c03b837512ca07041cd83d70d961cc410b8955029613cc4ac8d750306258a10bc22b12c904be0978217130a2b0c046896d13062afc1ba8e0f0d9214bc046831312f904be10b80a7025e351c4c2808d12d600bc4c1852f09da01740398365056e25cc2468225044d08b61cd8ddc842f26744b3894b12b6070c23d895e825f26744c28ac3025e01d40468981038a25f2097c9851296258c03b8047025e257a0e1c53310420e6c698412f87320a2c2c440098126002205ac21d1d21029627a822105ca0ed418e4009801204dc10b81c3014e2614052808d1306031c4b68437029225cc2798225042625c411c80b50a8a04bc1df83d1130212343fb40b5811a260c05383651122083c05a82a112d504be11287510f1e34940b286410b2625aa063c08d014e25cc279812f12e2084c0638159077e242c4b5412f811a25cc11284f3014e05844488239121225ac0ac82a10f1e151410740c7811a25cc11280a70062128c3e68d3b048607ac2b7820f12fa0e8c18340a5814e0d94448894b12ca0f0c052894f12aa031c4a9822d0a8a02d4097422d84720d9413d836106b6096473c89e1025f2534135895e818f13cc21b83c300ee221c445836505fe087c2518897033e1f3438087050e0e090c0408683061a18cc1558c57042204e4003837906ee06bc17182e91a760a3c16481eb065615bc2dc89690902111406385730c6d02961e1807712ca2554279822d12a608e40c1896308da10c4052896912c610c4236895f05c2123c1d1859d0eb634f2052c23912aa05841b2854504f60d844af82431cf20e8c05d817707ae34f409786cb002a0292116c4f3043e225c0cf8701193a1a0c368821105c61fac4b18a8f1aa9081e14d82068457254c6be8954838701cc0e182178382023429c89828387070c0ae808d130625f411b83a30621070e4a5896512be0f0c1d1881d12a9070629c89648297070c4b24009826e052c00480a7011a085c0e042278542083a10bc97d078214cc2ab86cb0e62260c276883512e2060c4b6843704d6085c4b541e1844a0b4a0e0c009026e02340e0896d130210c4053814b078214cc4c181e1042f0524276821312e208e41b28bb312e625f417182250da6155a109c031046a1afc41a41e192d609ac4be41c1814e052c0b0808d1302224403a898309da07044b88239121225ac0ac802f12e6367c11286410e8236c20e0c4ed106a3274368855712f9002609b800912be07044a7821303c22532109c137001207044a78437014e257c0a5894b00ee25944aa825309da11ec1b2855707461f34365863512a61a1400a823904260b8c5d941c18a1a029c4af847b02960d944a583c11a8e05843f5817b030614cc15b81331b160bcc4a6895505c60644182848d0bde0f9c27a8253033e084c07d811f05b625a423386870d061a1415883ef0db21c0438782770852146c10a85f70a5a2592004c137042e253c4b1814b0012257a096c4ed044d00264a58173086211b403b888711160bfc1e085330aae0e8c36586c90e6219ac36284590382176c1f8896509da18d400488cd06f2004c19186a7025a094c1754217826e085a113c253043e067c198800f17f1085e0a58963042e25344b2895f09da029c1b2894b0aae089c365821504721cc47578304844f05842ab83e70d961b243708685118e16e4196895505c613d41298d11002a084a10bc46d111a0f04484830512be25541d18d7d12c907863f68c570d9e155a0a5c14b07820784299808d12d601cc4be897304420e8c63a41e180e6052c4a6815b12ca14bc2e3895f08f60f9c22686e7193a070e18089548297029c0a5852f00e6171c0e181e100ea023411b8cff12da39340038e0a83c3253c1e0809d12a9070e6a3815f038601d4046815d03c226020e1c89112be0cf40af80b7007a070a0f0c46d0b8e14bc17a87490e8e1d2c30c848e83871cc4157895302eb05d4083414b930602344b240938126052a073cc830381024e07381c3013e14bc1e08093136e26cc1808c9d0da207844de4205860228ca0d9c3e907bd039e05383c1026e070c276852f013e0e9c04989bd0aae1b2c37087310cb226cc23d836500f635f44d882390366030401583e70202039c0b080cf03062702067cea7118e004c2dc832f019d06ce17f89ab022205946f189ad0b7210dc58381b2840303ec74241ef860228aa0f0c3a518c5076e23d8a78836b06d44de41c3813e024c4e141c1877e11b46e341bb93ce0c044f5414b8126052a0c1c17b180a32ec05ec2f3017a15a4072c23902660394602414b814e04dc4c2809f13860e9c29c89bd03060a944e081c1038626ac4e181bb0295070604f89c30a720e9c63186cd0db218ec3658431005604041f382a3051a01cc1078545136636dc6908261001e3a8c4294183813e26f44e18539074e060c0e089ab1a8e052c0e1c3051b6e26ca0a5c9ad138622444d9814b00e60d946f18239176602d42da85451b4a09ea0a5c14b04460c4205ac1650169) (ReplayFast.packedGroup 6 0x4240938a81124228844e18a35151a076c0cf821b132a2a8c0d489f51a8e2772093c3bd024e29d46d080da824f04941de8539013e128c1238a31145208cc1838a38813f0ef404f8a1c824b11ec45841098a8a0dbc2f3848d114d036e1788a1b04660422050c53901b602840a1823314a9042653a82f11436171c29c87a281b70ef429c80a107ae050c25186cb14fe103452a40d58532391a067c54510a5012e0258700816716744e340ab877a24841238ae08143050c50f405d80a602aa025cc450d060494105400d81f61c72005c00d00ba002c06a800d1826028458c804b167200245858053137e23dc47d88f911ea14bc11b80db15ae0e6c5968d010a6a2cdc59e848d15d216ac11680b3153a045414e817f0e3902ce258823709da01d40e9802f02ae33b43208645194a128424f86b1175e196c2de80b3070a100c6a440a1811a03540068a6115020e6c48f8a3080170034005805d96760234541400b8012017400680cf014226fc0298b3909da14bc06d8ad703fe08e44788e450826090c2a384b107362cb454e88370e2e3404017870f0e221c54020800b166e196435a86d10f620ad467c822d01f6180c20180ca81b726fc2058b2c81430234050839b0962202451840cf81aa00341ae405d801a0354025c0b90146212a024c43112dd003e22f8190801b00340078b43011a2a2a007c00d0012035412280b900a6003c0248b1f1622271411b815d0a720e6c1888b32809303540468a670786296429c839b14f6207451b400f8012003c4e28b1f077a14e41cd804903fe08e472284130a8e2ccc550815907ce05140848ab5056a2d02024c375077a0e6c4e28add087e2bba007c009011a0f0c53385390736003c51181ff04723914209854714f6277c0a1814515120ad44fb400f94f60f0c23d8247146d003606a824501720024029800d001e2c744e18049124205740258d9315b62cc42ab86cb0d9219643588d7f0082000400587b11b7603ec3528a9e8097190c36585571661012600480d5048a02e4029800d001e2c744e18075078204bc1cd804915b607fc11c8e450826151c5988a9f038a051459f82b51565012600680d5048a02e40078b1d13862cc403a83750782155c0e286cb167e2bb434284f5043a372c03c82e30fd62aca007c08d078229940ed81c2801b003c06a82450172033c06d8127001a2c241cd85c700ba08dc00084b91c990036297847b06261b2c398800d0b8e08dc726400d89da0f04297847b06261b4438a858b0d921ac431886cb0dc201d41ba83990c6a10cc21a8437038a238c45684b11afe20dc0ac83e718ea145c006804b0092113419c85010765049e06a80db0a5e0f044db839b0369040e178812b152d036e4dc8b0500ea171c02e823702ba001c0178e4d05ea2a643808b1b1a8e383c55540cf801e14bc27683c101aa091405c800900a6033c1ba80db03fe23c472282430a8e049c03a810309620e6c3b58ea7086e326415a8aae824f26f4081c8371b6a155a06dc0d5048a02e40048053001e033c081807506ea049c56a8bb71a0211ec56c8635086e2a946a380da824f0dd41e0840b073610fc573410393620f0465980e9848e26ca06dc07506ea14bc1e0839908f60c4c31a86cb0c861cc406d8a9103ce089463a40db806208d4115807e819f14bc1e080091372033c56881ff047239142098547162e049c54c826b02b20f9c5558109056a2c6a067c4ed106a32743688557162d027e50a8a1b05aa2842007c00f011a14bc1e084b103860e6c404847b145d005e4ec8a2f002e27c2007c08d0a5e035452f85570d961cc400781ef1499003e276852f011a035400482450172014c04f81ff14be155c3658731119a1b4438a86590dc20b3c13288b7116601dc1e08365047223c472284130486151c4ea80db073e33941f38161056a12cc2568a63041e17742ed8007001e0ddc06783230a9a03a4081869c84cb11ec52f409f942e027c5154245830a0ae40c28245141909861de8246848b09142978097025d091e1cd8d7c848b061406a80a31086134c2768097014626e41ba83c1090601ec1cd822d1afa34f436586c9136210dc39886590d6226b41808d7f0222000400582951379035606a800904830eac028813f0072014c02b86ad198e1c3415e8cad097609b411ec85d1b09035600483ab0072035439d8607023908ee50f88971465047602883ab125103560048051075600e41c783f90e76181c08e8d9101aa3612117c22f09063182117c489140d039e1cc83f501cd024e049846d14ed08ae2208e4c8013283c00440e781ce355208fc16106ca1fac6028d4702f60bbc05d81910d1a047c16d8264844f1a0c3808526842f0b941118e8a80e713cc039420f94c614cc75341c18066128c142409f84a61f32004c009013e07020e9c23703a5076624e8d18838325fc0468960830728bc70c8a50813f002404f8724827f165c0ec412f8a662d0a050c5331505024e53b847314e901ce09f843704460282004c77701260024039412b873231d2063c39b133502960a4843700ea0292039c12f018e25e41ba83bd014e01cc234848107aa0f4c236820f025602344b68983130210dc14389730b7234940a5c7010cb904ae1ba894b129e25944b18845086e38a43594073814e0ef41ba814b00ea02344b68983086e05240c1807306ca)) (q (ReplayFast.packedGroup 6 0x5742e380f100d2097464c8481018e2cd2035c39b0a72003c046804d077a0dd40338e5908f601a40558ace80d30574188406795ce10fc56a404d801e292c00b806700d22c640048c4b009a333c0ff8539001e015c00583bd07362cb45748b0b11f620b473c856f167901a603380171632003c005823f1cb214e41cd87f10a8a2cb40878b3c80cf005c58c800900ce07fc1cb8539002e003c02b800b00720ef45968ae9161623ec4168b3d0a8a031c2b78ce9166e09641fa842d1c8e2f1c3e74067872e005c007800b047e397458c8b2d15d22b5c08780311a762cf40f580618a8a350200bc08d001f003c4238017001201441d5838f07de027c0078a7907462a0423d88c900ae00e43568cc70e76277407d83e70266109c4fa89cb0dad005e0058009013e003c53c83a3150211ec4e188c900ae00e434c80b9002e1ab412d80610ee2019c546806b107e203c247808102fe1efa033c2bd14ca2a040348525022a12f42f6823c80c300244e183c300e21e6c67481151b7a14a403d4017813e002c004800f0d3202e41b28a6514f20e8c540847b13860f0c46480570072005c033806100d22a342a18143150e05f40c888db02c201ee4ee826b13e901a653c89c300f6017e0348108802f027c0058009001e1a6405c836514ca29e41d18a8108f6270c1e188c900ae00e400b801f00be024c546854302862a1c60289f5028a27740b288db1ac605fc27e4093938615146a0806900f72a1c218882f061227d40b58161190901a61b28287091a1e8200bc09f00160024007869901720d945328a8114f211ec4648057007233c4034866901f6044c4ee8e7907ce09f42b78529151a0c4c670828c801f024c00b8009001e08bc29c80b3135e26f44d984f300f633f44dc407b8016002404f89b300f60e8c0ff82ff06ea0ef41898d3d0d9a10dc06786d9135a271c088859d0a2102ce00b800919fa003c50040978b7218a200bc009001e00e400b83ab00a20e3c65684ab06aa0e34117800b0a72025c4d889bd1366128c1d188970f9a1c1412186eb196e02cc274409781b60e8c04b8a0481b70f0c2698d7d025d024e007884a802f003c11780b9012e03e2007c009013e015c0058039001e07fc11c88f1019e0b84209825b04b20a64723854f0ab2231408688a11186233c2e683e70b7e167442f400f8012027c02b800b0072003c1d5805100aa0e3c39d813f198e32b45ff813307ba19b2007c00f196603e2007c093024a07ac06d82cf002e0f0c04f83650a720f5c36586d10d9a18c436c81270a7200245088a2f0946003c27589cf0b3a0b2c51c40938bc2024c09589b901d226c2095c0770126178406d82cf0a720f5c36586c90e6208ec09584f31afa36e450b412b9456050c517412581b60b3c0928cb3137226c44d983bd1af9049629c809f06ca002402b83c3002e0f5c36586cd0db20494093c4f31afa286c0938a1713ca0dd403c412782c2351c15a817b139a28940c883e708bd049600488a9145e003c4e7816511b619a40bf8123803e161a007c3e704d6279c0b082b502f6003c51c4017813e0d94004846904ca11ec15b8219002e286a06dc009013e002c50e80db075601443868cc703d6276c0198d3b1461036e53a8a1d06ca29840938a3102ce1f342348125048615142f3874480df02e40aa85c7111e282404b839b024601ba04fc09f108e027c00480db109633f421282cf0172282404b84d3077a26f429c881c8143178458e8b3f01422d12055c0ab160903e64dc89b104c226ca06dc09f01b61a6450540db813e1094004809f045e059c00580db00a20eac1c78039195a0d541c680f900ae171c0c18155035204ac0ab41a98756014409f8545196e1d7c73c871b127e046416f816909c1060e4d78a0513f614e41d1832082cf26fc50e8a7514620e8c1e18d7c82af17442498840825f025c4fc40eb87ce0a4c07f80ea82570e8c1c840db8172282405c884b084a0554167822f077a036c04b89b10a7208cc188409f801200e404f83ab00a233f439d838f195a0d54036c02500da0e3204fc09f14c229944dc8a4d078614e451582cf103a297a087c3bd090e3854381853d077a043c2e08bcf048e2ec2087c50b0a0e128c2798ba6813f027c167810f02ae04ac4e18a79150e2a342a181428257024c1de80090a72049c1eb812b025e1b2c02080470dc236ec4db89c1155226aa0abc10f001207fc00580570a8a0dbc2b78ce90512096414e8bff0f6201040ab8a811242270c53c8a8709b227720abc093024e14e4097c3bd06ea0f5c36586c90e621ac41c3812f07ea235a097c20514a9049e4df8a7514fe14e40a1410f801207fc00583bd00ae00e406382d9021e049c540892114f22a3455189950b8627d43658d470dc2232a093c10f0ba20ef429c83d70d961b4436486e10e621bcc35881270256060c2df859d0c161f7c2eb812f145226dc2798d73098e140a097c8b5060206ec4d9817b0d7904ae53e8a39103a296a093ca53150a3864518410f824a2292063c1ff0a8a37341b7848d0ade32e40878259053a2ffc0b3819a814310c4063409f801608fc1de800900ae00e41678127013e2a044908a21138629e451a8a8707ca1e240a189dd13ea23442a2836f1a820d6c144820303f62ffc48d409f81260ef406d8093077a14e405080e9013d049e005823f077a) (q (ReplayFast.packedGroup 6 0x37e63d86c101bd0e3615c838580a61dda1c1c08705d208d42518d190e021a0c66e820e86e70b545798047046a1ee21b8c371046a0b421b8c2d103b6128c25b436d846e01fa1b1c39d06c60d8203dc02d00f50d8e35c863119c50d861ce8d9884eb0f3c295821f04e90c9e18b82fa80cf0e74033400980120c9a1afc00910550d76004879c86b700244a14359801224e21aac0091bb50d4e004892e86a300241ed40d38012034a09ec00902790d2e004869681b3002406c4347801236aa1a2c00911290d0e0048c2c867b002444d433980122432199c00912810cc6004893a804f0024013432f801222ea196c00911710c960048a708647002445e4321801229ba18ec00914d10c560048b76862700245ce4311801223b2183c00912b90c160048a02860700244f742fb801228b217cc00914e50bde004894885eb00244a242f1801224f2177c009126d0bb6004891085d7002447742e980122692173c00917810b7e0048c0c85bb00245ed42db8012309a16bc009185d0b560048b9a85a300245b042cf80123062165c00918410b260048c14858f002461242c38012307a15fc00914d90af60048c2a856700245cc42af8012268a154c00916a10a960048b5e854700245b1429b80122d7214bc00913110a4e00489d6851b00245b2428b80122d6a143c00918350a160048c2884ef0024611426f801230c2136c009173d09ae0048b9684cb00245ca42618012307212fc009123909760048b48848f00245b6424580122ab211ec00916f908ee0048b7e845f00245b5422d80122dea115c00916f108a60048b80843700244c5421980122dd2109c00917a9083e0048990841700245eb420580122f4a101c00917b107ee0048bde83df002457241ed80122f720f3c009181d07860048c0a83b700245ac41c5801226620e1c009176906f60048a5c8377002460441b58012301a0d4c009126106960048c10830700245dd417d801226820b3c0091351055e004898c828b00244cf41438012264a09fc009113104be0048bbe825700244c7412780122e12092c0091749048e0048bbc8243002450c411380122f0a088c0091229043e0048916821b002451f4103801222fa07cc009153503c60048b2881df002456040e980122c92073c00915a503960048b2081b7002459140d5801223aa05cc00911d102d60048b14816700244bd40ab801226ea051c009164d02860048b2a813f0cfc4724093875214ac27686530ca21c5431d86d919ca146402d84d108561144217407b8b3a01ea03ec0091406014c499407b83e2128c02d863f09d501be0048a6a80db0024537825f1375019e0048a6f1376247c516405d80a60ae202bc3e71d35013612d87790a49005e1338137006a0232007c49d01c9002e1f187348013002402e800f009a005c7468009009a002c00b890100ae00e4036806100ce2b6c0ff88f1019e096c12c82d901a9019e0268017166200240268017163a0e6c1de800f006201b41b2890100ce015c01c847b00de2a7c46d821902d6023459f848f07ea039c727807b0dda1bbc03e86770d6a218c576408d86ca236c0b2811502fe048c0be407b86ca236c0b5803105962cfc5768e4f043a1bd2037c04d0016005c58e839b077a01b4033800f00de2d142a18e8118e901be02f8b3f016a2bb2036c00900160184033800f00160134490815d0012005c4808057163a0ef41cd806d03fe2cc423d806f153e0a7412d856f168a028455182b280df002c0268017001201b4598800f12422bb4110839b077a019c02b8c751d22150c59f80c7168901b6026800b002e019c0078b31077a0e6c490815d15b6364c32186cb132a2d1432086b10462318c0348b3f07ea265c14b4069847e0422033c04d002e2ce202fc54506ca0a1c2fe805f0b96317a030c3ab00a201541c78cad096a01b2026c009009a33f400b8009001601341d5805500a20e3c65684b500da003c0518ab900d22ada026c539009a003c00480570016005c0378067149608e40ff803911e2104c030825b04b20b6414c8e4711e6241c46988dd07ce0782033c06f002e003c00480391b5a028c05c806715a22b8c01884a3033e13cc44b82130e0a05640a482ab15322aac0d781151561019e007806f002e028c05c804d00160e6c1de83751b5a14e403a806718c631d436586c900f613cc21f8db900f222bc56c407b86ca002429c8acb152608a408a88db15e2017c0b580e715d501be00b804d001e002402b800b00de292c11c81ff007223c4030825b04b20b6414c88fb1c8d01be00b806f077a2c62037c0171632003c6d6804d05fe099c005850d06ea2ba42798ad7006234ec0cf87cd112e084c0f687010d0634946af8121066a16c4176868f04ad01ae39d870d01de080c61f404d80d601340058009195a12d402883ab071e01540078539002e028c0368abd0b8e33f4037406d80a20eac01c8c4b0e760694036406f9cba2adc2518e0d109901ae004804d00a20eac00b8c4b0012003c56b8ae900d300c469d81eb0e190136034804d001e01d429c8017160a3964571815d0b8e13cc1808ca50e0232740018007005e01bc6228d5b1ada2a640de8b1a80d30024007808d009a028c05c8e59077a0dd403a8539073601ac034810305e22b840608dbb18c613cc02086cb0b1201e445640698012003c04680570016) (ReplayFast.packedGroup 6 0x2419282fb09e60f9c07f847f073a04f417c80cf004e171c74c805704461b9c3718c9d0db2174c2844033811204841498009064a025c0de839d006604f42a282f8812f00e41d5805116ce1cea019c47f01d6009c01983e7029e03fc00483250792011c1ce813d05f20d9c17d84f3033e087c33d86db18ae10bc2268599012d04f61f3814f01fe04f2087c537021d04f60fe87130909023e044808f060d01b629b8166802b34941b54009802a002415c401580da022400a413198823462048c15d0b8e0c9c6cf401580da021c00481570012024400a8cfd15e5005600482d50a560054265412d804e0aec09e824880db01b40478009060901b6096830705f6094c67e806d037904b60908321094614ac17d8227062d015e02b8ca90601047e37186d903f9046e1f383570cc21132083c09d0492081206fc4a3005a07c40c44009830a002206ec02b1a85034e01b82d881a30f1472740a582b20342049c5a901bd01f61e285888043057c0834015873a224a004c00907090036234800c8013008413381370012024403e80a51d06005406e8087067a0abc069843108d6242404940dd810e083c14b81a1055d005600a8d47010e034e1e7820f0f16086c1298225013a009c11c836502ca378c5d987870b6a369200ac08709da143410782970a56094c112802f19fe33ac013864904721a2c08f820d002a065a052c37100fb00fc1e78cfd05be06ec03e81e101a610c410282251d22076c6dd801f161e024e01381b901d901f60d482df00fa076c6a3808d0432009c04e820480fb0b7c295802f07ce05640db8027047208146768d9f093a3a52027c087055d0086004809100420e041d683a1007e0dc47418047079e01dc276858906c21ae438a86b30e6212c41c08267079e143427688770a56360c07682550a2e10d4013823906ca073441388490a8e17d42f186a9054d00860498381007e14341ce836109621acc398807d1b76007c010804f161e24b425f802701ba057407682db07ea20bc3d4815f047901f61b086b30dc2190c1ce807d05a20b6c08d82ca81270f3c1ce83610d661cc40498dbb1a8e007c587802701ba03b411e80a505b903b6276852b046e1b9206ec2cb123e082a049c3610d66190c258839d03fe01f416882cb19d6085416e8809044214a46e4802680fb21dc48f824311e2009c0e982a8803b0f9c080812c8013024403e806f003a002202dc17301b9002615f846b08620cbc081803f0642360c0de8cfd060e010c02d800902be02dc0ba400985f6094c27683cf0606019c0b985d904720a7c1b281651bc6021417c80090b92193c17e8da500f20cfc3a6405b857e10c41908d83037a0bec1298cfd060e010c295832f02060f3c149805b07ce0404015815b0126009c042836502c205ac0c882f30c3615a46e980ed0261019e013830306be05cc71388b4803b0cbc081806f079e0c8403381bd19fa0c1c17d81711a8e06cc181809d004e08e414f836502ca378c5d985b50ad207440d18c95003905c62958253037e13b41978103079e01dc14983e7020200ac096802700b605ec05e405b852600ac08082530752010c29584ed06460f3c06c830306ae197c32b85d5193a1c54692830d071618f4466851906f20ddc0b8805b096607cc14141bf865e040c21b83031a8e05ec14983e7020200ac0ad8027017b02f4602415b8602056c11187010e0a1a0c32d8ea8825b171c0ad844b0dbe1b8c319865b0026032a003c007076d046e0ac8d66821f16fc08d84a30aea21fa062c159063502460488305024e00c433282d506e608d42518d190e1a1c140f582ab1a66132a048c3850122031408781bf025a33d41c1412d84ce04dc096419784361e2c21b81c900fd04b6043803d079e065c0e281a904c60d9446d808d02d6078421882df025a0812131c027072223520cbc3610d66190c3428cdd11aa009c107836506c21adc378803d079e045446d8e8702d611a4727825f011a080a062c091021e06fc1b881150e760d8a048c0c500a604340488306818b0c8403781bf021e03140b2836504c60c1c02182fb033e0c5c10f855d0d0605ac3808e6905f2065c24682bf02e6090665e83028223112c20a8448818b098c1838043004e0c8411984ed079e0bec129819f018a2fe4181816b0ea9043e0df8121021e014c1ad410f9caa048c088810f079e01dc01a811504820d940468e8711b604bc234816b08620b9c276873b03860dd46238e4e8483045401a8123079e01dc286802702ba049412984f5014a08bc0af8dc31a8e246c1f0812f05622d5421887431a2906fe120830504d6078c09381bf09950c9e62c844c84830e14133813704820c9a0dfc21d037e33721c8c6490d1633741024371810e05f21b1c1bb06c21acc3428cdd041509061b18391010e14341b8824105d21e5c63e437186e2076c3cb82de86e30dc41b081590d66361c3428cdd05b90e46286829b05960cc411a84a31b0e021c68c835d02fa1c040c786b106c206ea1b1c123010e04ac08783590a1a0b9c0db802706c6070c0c7c03900a20eac3568133031d0d8e1ce891f02490c9e0378121052600cc1b1804302020ea40f8805b0c721a14193832086c70c1c131c1210a1a0c8413182410379098e29584a309da0f3c03b8047073a0d8c6c182cd0b120d4421b8233057e0dbc1818263004d)))) (q (q (ReplayFast.packedGroup 6 0xb408a815f190a05ac02280550fce06a202ac11502be32142a2836f02f202dc08a8267026e33dc27e827f00c608fa022c11502be32140bc836f04ce04dc14e8495051100b603b81db008e0e7403e84f3055100ae2a2836f042a089411a873d0249008623580150056035c19e8127052e00b424781670b7e167429b802104361f8c3738c9d0cba083a010c03d04ce04dc0af80b70042024c08b88750ff216040cc83eb01c500b62a28015079a00b410d878b02e6083c19e8267026e13cc04e830d004e190404b8d9f006204aa016c01506de00f40938345067a04fc1338137016e008409580310946083c022802d0b8e0e5c01380551b7a1c8c6e780630b6d00b625180310a8a00541b7802d008b13cc0c4850903d61c042b786831c8100b627984a3006217d42358431002a00242dc85c50b76011402d8683050200b45b8837906ee108202dc19f0062190433a86d51b3e06bc221828f040210ba022c4a30b3218842eb802d0e0219d429384e31a6500b61e686830d8a39845b8402b9d22035c093401d810a0afc03b80c3060e00740de80eb0089007604282bf01860c1c00e8293005600b424782f90b7e0d44181817308d60f3400a82fb09e6037c033812106ca059411c8de301262ecc04f87c0805b0bec18181730752010c23583cd065a0c8c081801509e6019c02d8121005a128c06f819f043e055c3ea85c50b762fe408280fd0cea093c1258281055a0de41bb86fc80b715141338137012d00ae04282bf01860c1c00e829308d6040c00a8267026e057c0108121094600ac17c848f06a2024c2df886d10ea15444f9402b802a099c09b8103057e0074149802102420dbc17d802d016e00540af803d0752010c06f81570b8e03ec0138721032236f403183e902ee20941624021807a07e4010401d87520f9c08082fb0056007417c402b823e145200ec05b0606040401583a9008610c41e68103002a01dc279801d004e055c04a812082af128c0f8821f124d02560b0854506de099c09b82391b160252061c085057e01dc06b81bd008e0e74075807c810b01bc061829b06e20b0c1e68331002a035c0dd8047073a0fd45e586b70d761bc432a8119045605cc21c872d08b6021423484790bae090c1b785450e89046600a811504ce04dc0af834103360644247816b19ee046404240c386e200bc06082c30662005406b81bb073a2f2c0c586b30d6e08ac32186850db6074c01381610416367c06181331b160b1c05f85450ade214c1218b71024505561468475029f076c12e812d873a1cb2061c3f50185049e112820e8233090c2b7410f886e34543f140cf91aa026662c85f8812f0d9411c803b012901ae1e4809c80c705946b0403382ca06aa00ac00900660054189401b807e08e414f8d8d00361cfa028c5bf0131005605382b9006609ac04b803d021e0c141a584cb00a22bcc1e48047073a00540318126802b2bcc1ba82d509e600c40cf80cf004e01ac15d843702920052067c03102ba171c6c98d37194901ae05b82d509460bb445181631d4a32f419b8d6305c6060467387d303be159c2df885904d9018e019826b021e0144579804707920dd416a84cb09e60c1403b81ff00c60aec0968437019e0eec1368c570fc5018e019810f012e014401e82ed114602dc031806b0a8a15ec026406b85aa09ac01385c704da124c06985d108fa28ea026c1ff0a8a179c026811880a3132c182826b075601441c78cad05aa228c67e870d00d6049c0f5875f0062128c13685bf0311025e0538097057104f629b82d2812f00cc04b8af3073a00cc0f1810f060a09ac02383c905aa0d2c2658ceb09e6190432686b10712206425583ef023a09b42f3885918de119a08ec5370541043e05382b900660acc16a810f01ae2bca087c03304d601dc023839d00fa13cc26540d780a20eac67e873b071e047406b8268821b14dc160409584f609fc12d81f6806702540194063816e00f4470829f038e12940d18063039d038611e82290b820382083c4a3043e1f5207bc4f3041d00ce0198089021901ee1d4853700f503862ce877a813314dc2814033811201bc04480330641023e692820280670224047847f0066026424882bf02de11c40de83ab00a20e3c07083e91b0a33f406b40e1992e0eac01c83fd04d203dc49f80e10f7a348c3b140eb89e60bea04cc033011200241928137013203ac2a282f9092616fc09e8009064a15141a882f903fe11fc1ce80d30f0621d42e8837b1b1903ae0048325020611fc08780eb00120c942f382fb09e607fc01c810300ee06f41e48047019e009c0aa8107060602dc0268d0f06f6046628f85ff0ace24ac0e7410f85f20d4424985bf0a6e21bc2ba88708133022400483250066040c23f81370242128c04c8cad096a03ac17c8351092606342df88750afa21b2075c3ab00a20e3c1fc8cad196e1d7c0f2871b023224fa04cc12109460024192847f037a0dd41e480990a52151417c83510b7e03ac013834d061e0d22075c5bf05f6149c3e9870105c634947528437060502660de839d008e0f242518009064a11fc08782fb09e6067c10f80eb004e171c18785090d661c041c4868309560262075c2fb037a011c1e48ccd048603ac5fc410f85f20d442498537021e317443740eb82d605b4120403381120a4c01981ff01d604f667e81bc81d7) (q (ReplayFast.packedGroup 6 0x19043238c9d0d62315c28483b90221005e00a811500a6003c00482f5002e0d94743828511b611a4024400d8012003c1928019022600c41a1823504ee005467586410c8a191c622865b18ae003411d801f004e128c052400d87ce0564029843701621f8c07a8447019609bc0b5800c803f014c1b28e91050a0adc15a846904de16fc00e4019801e002413b801500a60d0c03b8cfd03fe079c1e48047073a007c1518115006607b401384f3013a01f400c401f801e002400a805319fa079c1ce8047079209dc1a1815906360a1400f80270b8e08dc0e986490c82191c64e86b118ae04446b983b90a121304283401f80a633f40f3839d06860bd402781ed010208ea00cc2851a8e08ea007c00f0822003c31783330642006400a80770596021c174806300c20b5c16f847d0792011c1ce801f047a00ac1688017004e077436f86e90d62192c6b988d509560b9c194829c8057052421b8375005e0f9c058802b088e1b7c315863304120b7200fc47d1a8e007c16880270b86007411082dc803b05641f3832719d5003e00e80a9003a010c02c8019002a012c1d683a1010e01bc01682f906a216fc23e800f008a00f401f85d110a21b0462e837e807f01bc17c85bf08fa01141a881650126214401f85550abd012e00e804300320054043804a809f05ec13381370179012e037802d05f216fc23e800f008a06cc01fc2fb060601bc17c85bf0a6e040c06f8121007e009c1af8223063e027201fc03f04ce04dc1b282391bc6059414f8bb30b6a17342b483eb1c250116181806f0526036408d400f88fa14dc1d4810304ce04dc6a3829302020f9c03d81fd05f6048436b84f300ae1cc4013800f00a100b60378dcd05f60c0c02f802706be088c04e8cb7025232d200ec015070a007400c8015009e00b409381c5074205f41ba83c9008a086c21b804b02ce1f8c36f8d25041d012e1e48375091a2114756820e808b37340368044805b006401c801500c600b403880270ba20d7c02585c7046e0054133813700ce045403585370b3a11f4041825f048e10dc067812501a60a740bf8064810708dc18f85c709e6027432e8ca504321c04383800100620e743588c57045e0e1c22680d3080e0382035c1a5045201ac0fd404b84560b1c29b85c1041608dc172804b0cb901c600a8085002a01c4033801702ca153c2ac859106720bdc2e681490b7e16743db406780ee019c279808303b60a3412e83750792043a041c11d010501c6198801700e102161338137042a08941a382e104be07fc478829904b2096c7234083834a08a40fd83c9008e0e74040c437044a00aa038c077037608ac163829b04160dd40238537005e05040588ced1b3e18b424e8641024618ac11c819d0b4500b600a801900c6351c0bd801f004e17441ae8237005a019e10581fb00420aa2016c23709e600b414d828d0b8e14dc2ce8ca500ca034c1ac40658f862014442808104e2205a016c4f3046e074c3248641193a1ac408681a5058e0e740168d72803f05ec65d8d470072099c09b8365180a0584099801f004602ec07981910d5a33c405f846700ca39e40f4851d04f9013e00e8019002a01dc18381bd00de0dd41e48047009e0c0c03182f90b7e11f417d8437020613cc04e8d4f004e0f9c00b829280c7099c09b810900be031c11f404f837a0dd417d8dcd05f211f429b8d47052600e40818267026e015c0138c050266007c05680bb19e2070405f8e791956048200ec015003a0e12022cd471b9a0a5c0a38166803b005400c801d008a013c031806700c2049c0b3821b025614dc2df87e3094638d2033ccfd02ce086c10785370b7e1f8c654865c80c7005400c801d008a0dbc2a2848d0bce042402f80610e8a0854013835f0436083c12180830139013e030817c808b351c6e68061024e05f414b816700430f9c09e401d860e01840294019803a00640438320803b00641748019002a014c06b82df05b60e745e586bb0caa011c1e6833306420b2c417823d02320314168401b80a6050a00cc015070a0074042801900420d54116804f0292011400a80d703c20dd41e48047073a00ac1528115003604bc018807f011e190200dc1ff040601c400d866f004d00ae0a4802f07ce33ac05886410c8a191c358865b18ae2542010c01d0032013c00c8085003a00840f082f1002a00e401582a5022a057c1a0819b091e016c02a402b808a0f9c015813d057901161128202805700bc00a839d005633ac3248641193a19f43588d73008a04bc25182031a66133429340458a8a07fc101885309e6009c016c5c706021304284402181ae013a00cc01d010e02142358431079a007400a802100c600e4022848f003200b40aa81151d0e009c2e885c70bf21d7436f8d2500cd00b60ac8d670dbe311466f8219073a0c6a00cc48f002a11ac2188019022a057c6e181930126066c6d9816b0682102418481a8803300542358267026e00b401783e702b23a446b38215044a08dc37180270cb605846e087a5068e097c356837d0031018e03b83a1038a011c07b807c808b0054235802b1d2201140a7805b08d6018c033c247025a0812031c07709e6018c0b98219008e0e7403e406389e611ac21883cd0fce070c10c803102920c340d8405b8a8a0dbc133813703fe214c67482890539011600a802b1d2200e42a2846b0862) (ReplayFast.packedGroup 6 0x2c018c0ff01c900460048015193a02ac284801901f2006c37b85c7004e07bc0048529001e039c0ff82790486002c055801901f20534322865b005e1a2c68f8011052a039200cc0090d16327400780e7002a07fc055801d01b607bc00c8027047236346c4849d033a14242828d1f0b7e14a41218279014100660048c9d0156007406d81ef0d1600542e383010a1200640788031006714dc05040318012002c00780e70a52039423f8073048a02dc24e80ab003a005401b807505d6035426b84d500620f846c283ab016a01346f680e880630024005847f0156024474c80050dbe1b8c68f86c50db2090c2178ccd01f6061c074873b08ee02d200ec009008d006e00480ab0016054c06d401980121434003400f801202ac01882350016128c0078027002a07bc0cf801702a601fc3248c9d0cfa1a2c2828051035a347c29480a103d63a7a00bc00901b5005600484f303dd003e00480ab094600c411a800b02a20db43248c9d0cfa1a2c0f784f3033e0c2a005c0090156002400780270016039c07780e5014608dc06d80070b8e05740f7801501f2016c06980a106a6174423e85370f6e0c7c0af809d0489005600480db004e028c11b80c100320054050400f8012002c07381ff01de08e420980f91c8a036c00385450146006c050400b801203bc00580a30012028406d800f0156005c07c801b803207ba00bc00900720bac06a81151d0e0234247400f804e002406d8009046616fc25185370a161c2c32588d50155002e00480ef0012002c051800f004e08cc05580158012036c07c800701ca3a4403180e8801f002400580f9014602ac11a80090156036c00380e51d22017c074400b8012069c1758311017200d406d800f091a001c07280e90a1a028c0558055068e01d401882450292018403f800b0169003e00480db022a0dbc0d3831101723a1c0cd8027027202ac018823101461cec0db80b5000e0394034800f01d1004e0048006801f01d403f800b878a0fd423584310c82191c3628db918ae034422a84ef09e22d543eb84490676002c6ac400d8166002601d80450026003c00a80090516003408a8cf5036a084c167800904ea247c0c183970f09003e029800e802b003404380090026006c00b8145002a009c295802f001233fc164401580120bbc2768267026e0f3c286802f018201dc1648159031e005401f81b50e1e060c1ba827300f210c418a804f193100561778267026e143401780c1031e00fc0da8183106e090c478401380120b3c0048015050d001e1c680db01e20394055800701f20f9c0198013008203bc07f80a3003a039c11c81ff0086011e11281ee8087056467586490c8a327432d80cd051e07640e5401d805e0f9c23f80ff02160bfc0ac8311017208d4675801d0c921914345865b052a0334057829103de2dc46e5824d04a237a46d44041802600cc00380f901560e3417580db01e203940518041086210dc0748245009e010c073404180ea1e5c07388f119fa090c05a883704e61c3a009c0ab0cca02cc01980db0156001c07c815901ca0f9c03a838d05d603c405184ed0082091402180e7009e03a41e58d671a8a1b8c009865b01b9010e11a8e9119d603a432487eb0d160b8c6e581ee808302cc07c802f02b20d5c2ea86471b3e07ba019c00701e2009c05580f9005e036c0db80a2800f036c055838d05d603c400380ef02a600cc02080271212039c0f78031043a01fc324868b1b960b8c752404181b602ac00380ef02a60e3407880e5014619940db80ed0086000438080e70d6233f405a839d149d00ce06d80ab000e03bc0a98075071a03c412284370066010405184ed0a56010c07381ff1b1a12740f782250a0a1c045d7870d0169010e018803e80830394003824501b603bc23f8027014601cc0f740338cca02aa003c38d05d6036c07880e50082057c6a380e908d60f2c00380b319ea04541a080b503222e441fa816b0d6e1bc46e3400781e201046a380e90796036c21880e508d602ac1c682eb0052028c0168027121207bc6d680e70a56128c0f88007006500b60ae802c8083036c0558075071a03c40728245086e05240218cf5016a0e740518c17008200046dd803f01cd010e06d8245029202cc01480a3036e009c27680290a5600fc0738de303de16e46b7403f846a128c098807e805b02641b64015802a0e1401f40158086099c09b80150076002401c8213068e060c018819f0092099403081b509460f24023802d030600c416482ef19d6235403f828b004e052408a808d062a3a1c02a848e8093022401d40438012010c01d402d8c92327433e85271cc634da00ac03b005a00540168053007d00560438014805b00ec01680458012010e0438144805b00fc01d800900c2084c0da837507920b240218c9900c6098400c802d051610dc6a383148087002416483c906ea13cc1128077086236e4016864104c233ac02d828a807f00ec006c009001900ee004831c806713cc6928d12805b14dc69285bf0295006e045801a8057099c09b816506ca00ec0d5819502fe07da00fc2170139006627982250239005e00482ce802b0024264400f811600240448b8e801b02241324009801a003c00489a706490036007801500120d0c19282770032044c11a800d054633d40f3839d09460f240238017004e171c0ae88d50c92))) (q (ReplayFast.packedGroup 5 0x140038225002a000c2a2801d0632002467580970031003e0008013000a001c11284f3002a000c00e8369005e00a4007819f004201fc675813902920064011803d016e037c08385b90cea1a0c106821104860b8c2b7832b03ae081a010c005005e192433e8106803b0074012401f9d22002a00ec027003a00340088431000a001c018802c803b00bc0148006802b0074011801f002a0034008846f000a16fc0178007005205246f386e90c96367c00d401d8002001c3bb801f002a00340088431005e00a42378005005a009c00e80190b7e0024484800f01be006a00ec01f002a0034008846f086200142df8007003a236200fc033005d00360008777001a008c6a38019000e006c00b8013001637340028003044a0082006c001001a001c00b801b003e00640a4802900160d5c00285d50c8e367a00fc007002e0524000800d0052006c0048013001600146cf86490c82191c33e868b188a315c083801f0fc6003c01380031bc60d9424685450bfa172c62f802a8067026c003403188d6002a017c0010019009600080a68013002417540238012091200dc00903dd006600480f8802b00240774011801203a2007c00901cd002e00480e4800f002405540058012028a001c0090141000602e8009014600cc004800f01ce000c00c80110d72192400a801b03fe02ac005826700b201fc00280010e1a07bc05a80e5073a0b3458980f101d2001c2a2857a800f002407280a106a614dc24585050e021c1438386830dd61be41088d1f09d60cd40ea82570d221a4c340873703ea0d3c307860d0b5a1792001c0090032004437386b90ce2192400780e7003600dc0ff80ab00160bac06a81ef044a367c0a68001000603e46c6870d01b6009c05a80e5000e36042e38d6d073a11fc07482451d32313c05b8387009a10142e880d31101006600480110dce1ae43388649001e039c00d803703fe02ac005818505d6035424e81ef044a367c0a68001000603e46c6870d01b6009c05a80e5000e36046b6839d08fe03a41228e99189e02dc1c38389009a101c20284c709261d92008c009001e039c00d81ff0156002c00c80f9006605340088645093a196c01c80231ad60a3c01880cc8047002401c800f01ce00640198011093a07bc00580ab01f20534322865b005e1a2c00a801b03fe06140128023033a0844171803502760334122828f039608e40b481348073002400c80f901b60f9c07240258012003c0738037004a002400580ab003203e4019814d0c8a196c008849d005e003c073801b03fe00c406440338012011c05540118012006407c8015003602ac37b80330012004406d40358012) (q (ReplayFast.packedGroup 1 0x43bb801b000e00340088431003a002400780030c8e315c00280191212378c00580230b7211ac6f24005800a00340088007044a007a001c00f0026) (ReplayFast.packedGroup 0 0x5c003802f1ce2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21981 : (runProg 6 (evenMask 217) (s21981,get4 s21981 0) p21981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h52 h71 h85 h98 h102 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5504,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,(R Z6937 u70 70),Z1029,Z1029⟩,⟨(R Z2221 u108 108),(R (R Z7709 u104 104) u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3273⟩,⟨⟨(R u8 Z308 8),Z5860,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7024 u70 70) u110 110) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2449,Z3510⟩,⟨⟨Z580,(R (R Z6160 u71 71) u118 118),Z580,Z580⟩,⟨Z1501,(R Z7116 u71 71),Z1501,Z1501⟩,Z2771,Z3810⟩,⟨⟨Z763,(R Z6743 u71 71),Z763,Z763⟩,⟨Z1765,(R Z7376 u104 104),Z1765,Z1765⟩,(R u121 Z2979 121),Z5078⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5650,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R Z6956 u70 70) u118 118),Z1103,Z1103⟩,⟨Z2242,(R (R (R Z7805 u104 104) u110 110) u118 118),Z2242,Z2242⟩,Z3312⟩,⟨⟨(R u8 Z367 8),(R Z6036 u70 70),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1354,(R Z7051 u71 71),Z1354,Z1354⟩,(R u52 Z2552 52),Z3593⟩,⟨⟨Z628,(R Z6462 u104 104),Z628,Z628⟩,⟨Z1541,(R (R (R Z7145 u71 71) u104 104) u108 108),Z1541,Z1541⟩,(R (R Z2855 u103 103) u117 117),Z3854⟩,⟨⟨(R u65 Z859 65),(R (R Z6857 u104 104) u110 110),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u52 Z1828 52),(R Z7489 u85 85),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3075,Z5153⟩⟩,⟨⟨⟨Z88,Z5772,Z88,Z88⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R Z6975 u70 70) u108 108),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,Z2339,Z3372⟩,⟨⟨Z459,(R (R Z6074 u70 70) u108 108),Z459,Z459⟩,⟨(R u91 Z1389 91),(R (R Z7074 u71 71) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2648 52),Z3665⟩,⟨⟨Z676,(R (R Z6620 u104 104) u118 118),Z676,Z676⟩,⟨(R u91 Z1592 91),(R Z7165 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2875,Z4131⟩,⟨⟨Z924,(R (R Z6896 u70 70) u71 71),Z924,Z924⟩,⟨(R u37 Z1961 37),(R (R Z7543 u104 104) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3173,Z5295⟩⟩,⟨⟨⟨Z177,Z5819,Z177,Z177⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z7003 u70 70) u110 110),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R (R Z2430 u103 103) u109 109),Z3420⟩,⟨⟨Z509,(R Z6124 u71 71),Z509,Z509⟩,⟨Z1446,(R (R Z7096 u71 71) u85 85),Z1446,Z1446⟩,(R u52 Z2664 52),Z3743⟩,⟨⟨Z700,(R (R Z6725 u70 70) u110 110),Z700,Z700⟩,⟨Z1643,(R (R Z7269 u104 104) u118 118),Z1643,Z1643⟩,(R u121 Z2941 121),Z4910⟩,⟨⟨(R u91 Z977 91),(R Z6916 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2117,(R Z7635 u104 104),Z2117,Z2117⟩,Z3233,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5508,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1049,(R Z6941 u70 70),Z1049,Z1049⟩,⟨Z2228,(R (R Z7770 u104 104) u110 110),Z2228,Z2228⟩,Z3284⟩,⟨⟨(R u8 Z355 8),(R Z5954 u70 70),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7029 u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2453,Z3522⟩,⟨⟨Z588,(R Z6202 u104 104),Z588,Z588⟩,⟨Z1506,(R (R Z7121 u71 71) u108 108),Z1506,Z1506⟩,(R Z2778 u38 38),Z3816⟩,⟨⟨Z810,(R Z6756 u104 104),Z810,Z810⟩,⟨Z1788,(R (R Z7415 u85 85) u104 104),Z1788,Z1788⟩,(R u57 (R u27 Z3003 27) 57),Z5089⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5728,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z6960 u70 70) u85 85),Z1108,Z1108⟩,⟨Z2246,(R Z7810 u104 104),Z2246,Z2246⟩,Z3316⟩,⟨⟨(R u8 Z372 8),(R (R Z6052 u70 70) u85 85),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u27 Z1365 27),(R Z7057 u71 71),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R Z2589 u116 116) u118 118),Z3614⟩,⟨⟨Z642,(R Z6502 u104 104),Z642,Z642⟩,⟨Z1548,(R (R Z7150 u71 71) u104 104),Z1548,Z1548⟩,Z2859,Z3866⟩,⟨⟨Z904,(R Z6862 u104 104),Z904,Z904⟩,⟨(R u52 Z1838 52),(R (R Z7498 u85 85) u118 118),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R (R Z3103 u108 108) u116 116),Z5167⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5779,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1158,(R Z6980 u70 70),Z1158,Z1158⟩,(R Z2353 u38 38),Z3378⟩,⟨⟨Z480,(R (R Z6092 u70 70) u118 118),Z480,Z480⟩,⟨(R u27 Z1396 27),(R Z7080 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2652 52),Z3689⟩,⟨⟨Z680,(R Z6628 u104 104),Z680,Z680⟩,⟨Z1606,(R Z7180 u104 104),Z1606,Z1606⟩,(R (R (R Z2908 u104 104) u116 116) u118 118),Z4175⟩,⟨⟨Z930,(R Z6901 u70 70),Z930,Z930⟩,⟨(R u37 Z1971 37),(R (R Z7570 u85 85) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3188,Z5377⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5832,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1203,(R (R (R Z7009 u70 70) u104 104) u108 108),Z1203,Z1203⟩,Z2435,Z3441⟩,⟨⟨(R u27 Z518 27),(R (R Z6137 u71 71) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1467,(R (R (R Z7101 u71 71) u85 85) u110 110),Z1467,Z1467⟩,(R u52 Z2668 52),Z3749⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z6730 u70 70),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1648,(R Z7299 u104 104),Z1648,Z1648⟩,(R u121 Z2945 121),Z4962⟩,⟨⟨Z985,(R Z6920 u70 70),Z985,Z985⟩,⟨(R u98 Z2152 98),(R Z7654 u110 110),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3246,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5555,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1067,(R (R Z6946 u70 70) u85 85),Z1067,Z1067⟩,⟨Z2232,(R Z7775 u104 104),Z2232,Z2232⟩,Z3293⟩,⟨⟨(R u8 Z359 8),(R Z5960 u71 71),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1321,(R Z7039 u71 71),Z1321,Z1321⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3539⟩,⟨⟨Z593,(R Z6320 u104 104),Z593,Z593⟩,⟨Z1512,(R Z7126 u71 71),Z1512,Z1512⟩,Z2808,Z3821⟩,⟨⟨(R Z824 u72 72),(R (R Z6810 u85 85) u104 104),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7436 u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 (R u91 Z3029 91) 121),Z5100⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5747,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R (R (R Z6965 u70 70) u85 85) u110 110),Z1112,Z1112⟩,⟨(R u37 Z2278 37),(R Z7817 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3326⟩,⟨⟨(R u1 Z411 1),(R Z6058 u70 70),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),(R (R Z7062 u71 71) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u52 Z2600 52),Z3642⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6572 u104 104),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1559 27),(R (R (R Z7155 u71 71) u108 108) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2863,Z3881⟩,⟨⟨Z909,(R (R Z6887 u70 70) u71 71),Z909,Z909⟩,⟨(R u37 Z1880 37),(R Z7516 u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z3124 57),Z5176⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5786,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1163,(R (R Z6985 u70 70) u108 108),Z1163,Z1163⟩,Z2388,Z3385⟩,⟨⟨Z484,(R Z6102 u71 71),Z484,Z484⟩,⟨(R u27 Z1404 27),(R Z7086 u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2656 52),Z3694⟩,⟨⟨Z685,(R Z6716 u70 70),Z685,Z685⟩,⟨Z1629,(R (R Z7219 u85 85) u104 104),Z1629,Z1629⟩,(R u121 Z2931 121),Z4355⟩,⟨⟨Z934,(R Z6905 u70 70),Z934,Z934⟩,⟨(R u8 Z2020 8),(R (R Z7585 u85 85) u118 118),(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R (R Z3208 u110 110) u118 118),Z5400⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5848,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1231,(R (R Z7014 u70 70) u104 104),Z1231,Z1231⟩,Z2439,Z3447⟩,⟨⟨(R u91 Z550 91),(R (R Z6142 u71 71) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1477,(R (R Z7106 u71 71) u85 85),Z1477,Z1477⟩,(R u37 Z2708 37),Z3754⟩,⟨⟨Z735,(R Z6734 u71 71),Z735,Z735⟩,⟨Z1656,(R Z7345 u104 104),Z1656,Z1656⟩,(R u57 Z2955 57),Z5026⟩,⟨⟨(R u52 Z1005 52),(R (R Z6925 u70 70) u108 108),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2171,(R (R Z7664 u104 104) u118 118),Z2171,Z2171⟩,Z3260,Z5469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5587,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R (R Z6951 u70 70) u104 104),Z1099,Z1099⟩,⟨Z2236,(R (R (R Z7800 u104 104) u108 108) u118 118),Z2236,Z2236⟩,Z3304⟩,⟨⟨(R u8 Z363 8),(R Z5999 u104 104),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1344,(R Z7044 u71 71),Z1344,Z1344⟩,(R u121 Z2523 121),Z3570⟩,⟨⟨Z605,(R Z6402 u85 85),Z605,Z605⟩,⟨Z1517,(R (R Z7139 u71 71) u110 110),Z1517,Z1517⟩,Z2829,Z3835⟩,⟨⟨(R Z828 u72 72),(R Z6848 u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1823,(R Z7463 u104 104),Z1823,Z1823⟩,Z3052,Z5119⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5757,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1132,(R (R Z6970 u70 70) u85 85),Z1132,Z1132⟩,⟨(R u37 Z2291 37),(R Z7836 u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),(R (R Z6069 u70 70) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),(R (R Z7069 u71 71) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2641 u116 116),Z3649⟩,⟨⟨Z671,(R (R Z6606 u104 104) u110 110),Z671,Z671⟩,⟨(R u27 Z1571 27),(R (R (R Z7160 u71 71) u110 110) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2871 52),Z3888⟩,⟨⟨Z916,(R (R Z6892 u70 70) u71 71),Z916,Z916⟩,⟨(R u37 Z1885 37),(R Z7536 u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3158,Z5191⟩⟩,⟨⟨⟨Z141,Z5799,Z141,Z141⟩,⟨Z1181,(R Z6990 u70 70),Z1181,Z1181⟩,Z2406,Z3413⟩,⟨⟨Z500,(R Z6114 u71 71),Z500,Z500⟩,⟨(R u91 Z1427 91),(R Z7090 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2660 52),Z3727⟩,⟨⟨Z689,(R Z6720 u70 70),Z689,Z689⟩,⟨Z1635,(R Z7257 u104 104),Z1635,Z1635⟩,(R u121 Z2935 121),Z4633⟩,⟨⟨(R u91 Z967 91),(R (R Z6910 u70 70) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2093 121),(R (R Z7607 u85 85) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3219,Z5408⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5853,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1249,(R (R (R Z7019 u70 70) u108 108) u118 118),Z1249,Z1249⟩,Z2443,Z3491⟩,⟨⟨(R u91 Z558 91),(R (R Z6147 u71 71) u110 110),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1495 u85 85),(R (R Z7111 u71 71) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2757,Z3767⟩,⟨⟨Z753,(R Z6739 u71 71),Z753,Z753⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7371 u104 104) u110 110),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2975 121),Z5039⟩,⟨⟨Z1018,(R Z6932 u70 70),Z1018,Z1018⟩,⟨Z2214,(R Z7697 u104 104),Z2214,Z2214⟩,Z3268,Z5491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R (R Z6938 u70 70) u104 104),Z1032,Z1032⟩,⟨Z2224,(R Z7710 u104 104),Z2224,Z2224⟩,Z3277⟩,⟨⟨(R u8 Z309 8),Z5863,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7025 u70 70) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2450,Z3517⟩,⟨⟨Z581,(R Z6162 u71 71),Z581,Z581⟩,⟨Z1502,(R Z7117 u71 71),Z1502,Z1502⟩,(R Z2774 u38 38),Z3811⟩,⟨⟨(R Z776 u71 71),(R (R Z6745 u71 71) u118 118),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1773,(R Z7398 u85 85),Z1773,Z1773⟩,(R u121 Z2980 121),Z5084⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5659,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R Z6957 u70 70),Z1104,Z1104⟩,⟨Z2243,(R (R Z7806 u104 104) u110 110),Z2243,Z2243⟩,Z3313⟩,⟨⟨(R u8 Z368 8),(R Z6042 u70 70),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1355,(R Z7053 u71 71),Z1355,Z1355⟩,(R u52 Z2554 52),Z3596⟩,⟨⟨Z637,(R Z6464 u104 104),Z637,Z637⟩,⟨Z1544,(R (R (R Z7146 u71 71) u104 104) u110 110),Z1544,Z1544⟩,(R (R Z2856 u103 103) u117 117),Z3861⟩,⟨⟨(R u65 Z866 65),(R Z6858 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u52 Z1835 52),(R Z7490 u85 85),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R (R Z3099 u108 108) u116 116),Z5154⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z6976 u70 70) u110 110),Z1148,Z1148⟩,Z2348,Z3373⟩,⟨⟨Z472,(R (R Z6076 u70 70) u108 108),Z472,Z472⟩,⟨(R u91 Z1390 91),(R (R Z7075 u71 71) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2649 52),Z3666⟩,⟨⟨Z677,(R Z6622 u104 104),Z677,Z677⟩,⟨(R u91 Z1596 91),(R (R Z7170 u71 71) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2876 52),Z4135⟩,⟨⟨Z925,(R (R (R Z6898 u70 70) u71 71) u118 118),Z925,Z925⟩,⟨(R u37 Z1962 37),(R Z7544 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3174,Z5310⟩⟩,⟨⟨⟨Z181,Z5820,Z181,Z181⟩,⟨(R Z1199 u71 71),(R Z7004 u70 70),(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R (R Z2432 u103 103) u109 109),Z3433⟩,⟨⟨Z510,(R Z6125 u71 71),Z510,Z510⟩,⟨Z1447,(R (R Z7098 u71 71) u85 85),Z1447,Z1447⟩,(R u52 Z2665 52),Z3745⟩,⟨⟨Z703,(R Z6726 u70 70),Z703,Z703⟩,⟨Z1644,(R Z7270 u104 104),Z1644,Z1644⟩,(R u121 Z2942 121),Z4930⟩,⟨⟨(R u91 Z979 91),(R Z6917 u70 70),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2118,(R Z7640 u118 118),Z2118,Z2118⟩,Z3234,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5538,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,(R (R Z6943 u70 70) u118 118),Z1063,Z1063⟩,⟨Z2229,(R Z7771 u104 104),Z2229,Z2229⟩,Z3285⟩,⟨⟨(R u8 Z356 8),(R Z5955 u70 70),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7034 u70 70) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2454,Z3524⟩,⟨⟨Z589,(R Z6262 u104 104),Z589,Z589⟩,⟨Z1507,(R (R Z7122 u71 71) u110 110),Z1507,Z1507⟩,(R Z2779 u38 38),Z3817⟩,⟨⟨Z816,(R Z6771 u104 104),Z816,Z816⟩,⟨Z1791,(R (R Z7420 u85 85) u118 118),Z1791,Z1791⟩,(R u57 (R u27 Z3012 27) 57),Z5090⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5734,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1109,(R (R Z6962 u70 70) u85 85),Z1109,Z1109⟩,⟨Z2247,(R Z7811 u104 104),Z2247,Z2247⟩,Z3317⟩,⟨⟨(R u8 Z373 8),(R Z6053 u70 70),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u27 Z1372 27),(R Z7059 u71 71),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2594,Z3615⟩,⟨⟨Z643,(R Z6503 u104 104),Z643,Z643⟩,⟨Z1549,(R (R Z7151 u71 71) u104 104),Z1549,Z1549⟩,(R u52 Z2860 52),Z3868⟩,⟨⟨Z905,(R (R Z6884 u70 70) u71 71),Z905,Z905⟩,⟨(R u98 Z1848 98),(R Z7504 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u57 Z3106 57),Z5169⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5780,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1160,(R Z6981 u70 70),Z1160,Z1160⟩,(R Z2354 u38 38),Z3380⟩,⟨⟨Z481,(R Z6094 u70 70),Z481,Z481⟩,⟨(R u27 Z1397 27),(R (R Z7082 u71 71) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u52 Z2653 52),Z3690⟩,⟨⟨Z681,(R (R Z6713 u70 70) u71 71),Z681,Z681⟩,⟨Z1621,(R Z7182 u110 110),Z1621,Z1621⟩,(R (R (R Z2911 u104 104) u116 116) u118 118),Z4183⟩,⟨⟨Z931,(R Z6902 u70 70),Z931,Z931⟩,⟨(R u37 Z1972 37),(R (R Z7575 u85 85) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3197,Z5378⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5833,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1209 8),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2436,Z3443⟩,⟨⟨(R u27 Z522 27),(R (R Z6138 u71 71) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1469,(R (R Z7102 u71 71) u85 85),Z1469,Z1469⟩,(R u52 Z2673 52),Z3750⟩,⟨⟨Z724,(R Z6731 u71 71),Z724,Z724⟩,⟨Z1649,(R Z7312 u104 104),Z1649,Z1649⟩,(R u57 Z2949 57),Z5021⟩,⟨⟨Z989,(R Z6921 u70 70),Z989,Z989⟩,⟨(R u98 Z2163 98),(R (R Z7660 u104 104) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3247,Z5461⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1068,(R Z6947 u70 70),Z1068,Z1068⟩,⟨Z2233,(R Z7785 u110 110),Z2233,Z2233⟩,Z3298⟩,⟨⟨(R u8 Z360 8),(R Z5978 u85 85),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1324,(R (R Z7040 u71 71) u85 85),Z1324,Z1324⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3543⟩,⟨⟨Z596,(R Z6350 u85 85),Z596,Z596⟩,⟨Z1513,(R Z7127 u71 71),Z1513,Z1513⟩,Z2811,Z3823⟩,⟨⟨(R Z825 u72 72),(R Z6821 u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1815 u97 97),(R Z7453 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 (R u91 Z3038 91) 121),Z5111⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5748,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R (R Z6966 u70 70) u85 85),Z1113,Z1113⟩,⟨(R u37 Z2281 37),(R (R Z7818 u108 108) u110 110),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3327⟩,⟨⟨(R u1 Z415 1),(R Z6065 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1380 91),(R (R Z7065 u71 71) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2601 52),Z3644⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6574 u108 108),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1560 27),(R (R Z7156 u71 71) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2865 52),Z3882⟩,⟨⟨Z910,(R (R (R Z6888 u70 70) u71 71) u85 85),Z910,Z910⟩,⟨(R u37 Z1881 37),(R Z7519 u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z3132 121),Z5187⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5789,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1164,(R (R Z6986 u70 70) u110 110),Z1164,Z1164⟩,Z2401,Z3388⟩,⟨⟨Z485,(R Z6104 u71 71),Z485,Z485⟩,⟨(R u91 Z1422 91),(R (R Z7087 u71 71) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2657 52),Z3696⟩,⟨⟨Z686,(R Z6717 u70 70),Z686,Z686⟩,⟨Z1630,(R Z7230 u104 104),Z1630,Z1630⟩,(R u121 Z2932 121),Z4407⟩,⟨⟨Z935,(R Z6906 u70 70),Z935,Z935⟩,⟨(R u8 Z2029 8),(R (R Z7597 u85 85) u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R (R Z3209 u110 110) u118 118),Z5403⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5849,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1240,(R (R Z7015 u70 70) u104 104),Z1240,Z1240⟩,Z2440,Z3449⟩,⟨⟨(R u91 Z554 91),(R (R Z6144 u71 71) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1483,(R Z7107 u71 71),Z1483,Z1483⟩,(R u37 Z2710 37),Z3756⟩,⟨⟨Z739,(R (R Z6735 u71 71) u85 85),Z739,Z739⟩,⟨Z1658,(R Z7347 u110 110),Z1658,Z1658⟩,(R u57 Z2956 57),Z5029⟩,⟨⟨(R u52 Z1009 52),(R (R Z6926 u70 70) u110 110),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2172,(R Z7665 u104 104),Z2172,Z2172⟩,Z3263,Z5477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R (R Z6952 u70 70) u108 108),Z1100,Z1100⟩,⟨Z2239,(R (R Z7801 u104 104) u108 108),Z2239,Z2239⟩,Z3305⟩,⟨⟨(R u8 Z364 8),(R Z6000 u104 104),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1345,(R (R Z7045 u71 71) u104 104),Z1345,Z1345⟩,(R u121 Z2529 121),Z3574⟩,⟨⟨Z608,(R (R Z6418 u85 85) u104 104),Z608,Z608⟩,⟨Z1519,(R Z7140 u71 71),Z1519,Z1519⟩,Z2830,Z3837⟩,⟨⟨(R Z829 u72 72),(R Z6849 u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u52 Z1824 52),(R (R Z7465 u104 104) u118 118),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u52 Z3066 52),Z5127⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z6971 u70 70),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,Z2299,Z3353⟩,⟨⟨(R u65 Z443 65),(R (R Z6070 u70 70) u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R Z7070 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2642 u116 116),Z3651⟩,⟨⟨Z672,(R (R Z6608 u104 104) u110 110),Z672,Z672⟩,⟨(R u27 Z1572 27),(R (R Z7161 u71 71) u110 110),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2872 52),Z3890⟩,⟨⟨Z918,(R (R (R Z6893 u70 70) u71 71) u104 104),Z918,Z918⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7539 u104 104) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3166,Z5218⟩⟩,⟨⟨⟨Z165,Z5807,Z165,Z165⟩,⟨Z1183,(R Z6991 u70 70),Z1183,Z1183⟩,Z2408,Z3415⟩,⟨⟨Z506,(R (R Z6118 u71 71) u85 85),Z506,Z506⟩,⟨(R u91 Z1428 91),(R (R Z7092 u71 71) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2661 52),Z3729⟩,⟨⟨Z690,(R Z6722 u70 70),Z690,Z690⟩,⟨Z1640,(R (R Z7265 u104 104) u108 108),Z1640,Z1640⟩,(R u121 Z2937 121),Z4663⟩,⟨⟨(R u91 Z970 91),(R (R Z6911 u70 70) u110 110),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2100 121),(R (R (R Z7609 u85 85) u104 104) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3225,Z5409⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5854,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1251 u72 72),(R (R Z7020 u70 70) u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2446,Z3493⟩,⟨⟨Z565,(R (R Z6148 u71 71) u110 110),Z565,Z565⟩,⟨Z1496,(R (R Z7112 u71 71) u110 110),Z1496,Z1496⟩,Z2760,Z3794⟩,⟨⟨Z754,(R (R Z6740 u71 71) u104 104),Z754,Z754⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z7372 u104 104),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,(R u121 Z2976 121),Z5054⟩,⟨⟨Z1021,(R (R Z6933 u70 70) u85 85),Z1021,Z1021⟩,⟨(R Z2217 u108 108),(R (R Z7705 u104 104) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3269,Z5495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1037 u116 116),(R (R Z6939 u70 70) u108 108),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2226,(R Z7711 u104 104),Z2226,Z2226⟩,Z3281⟩,⟨⟨Z326,Z5869,Z326,Z326⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7026 u70 70) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2451,Z3519⟩,⟨⟨Z585,(R Z6166 u71 71),Z585,Z585⟩,⟨Z1503,(R Z7119 u71 71),Z1503,Z1503⟩,(R Z2776 u38 38),Z3813⟩,⟨⟨Z777,(R Z6746 u71 71),Z777,Z777⟩,⟨Z1786,(R Z7403 u104 104),Z1786,Z1786⟩,(R u121 Z2981 121),Z5085⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5705,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1105,(R Z6958 u70 70),Z1105,Z1105⟩,⟨Z2244,(R (R Z7807 u104 104) u110 110),Z2244,Z2244⟩,Z3314⟩,⟨⟨(R u8 Z369 8),(R Z6046 u70 70),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1357,(R Z7054 u71 71),Z1357,Z1357⟩,(R u98 Z2577 98),Z3602⟩,⟨⟨Z639,(R Z6482 u118 118),Z639,Z639⟩,⟨Z1546,(R (R Z7147 u71 71) u104 104),Z1546,Z1546⟩,(R Z2857 u103 103),Z3863⟩,⟨⟨(R Z878 u85 85),(R (R Z6860 u104 104) u118 118),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1836,(R (R Z7493 u85 85) u104 104),Z1836,Z1836⟩,(R Z3100 u116 116),Z5158⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5775,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1151,(R Z6977 u70 70),Z1151,Z1151⟩,(R Z2350 u38 38),Z3375⟩,⟨⟨Z475,(R (R Z6080 u70 70) u110 110),Z475,Z475⟩,⟨(R u91 Z1393 91),(R (R Z7076 u71 71) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2650 52),Z3668⟩,⟨⟨Z678,(R Z6624 u104 104),Z678,Z678⟩,⟨(R u91 Z1597 91),(R (R Z7171 u71 71) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2894,Z4147⟩,⟨⟨Z927,(R (R Z6899 u70 70) u71 71),Z927,Z927⟩,⟨(R u37 Z1969 37),(R (R Z7549 u108 108) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3175,Z5323⟩⟩,⟨⟨⟨Z182,Z5824,Z182,Z182⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z7006 u70 70) u118 118),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,(R Z2433 u103 103),Z3437⟩,⟨⟨Z511,(R Z6126 u71 71),Z511,Z511⟩,⟨Z1455,(R (R (R Z7099 u71 71) u85 85) u104 104),Z1455,Z1455⟩,(R u52 Z2666 52),Z3746⟩,⟨⟨Z709,(R (R Z6728 u70 70) u118 118),Z709,Z709⟩,⟨Z1646,(R Z7271 u104 104),Z1646,Z1646⟩,(R u121 Z2943 121),Z4945⟩,⟨⟨(R u91 Z980 91),(R Z6918 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2129,(R Z7652 u104 104),Z2129,Z2129⟩,Z3237,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5547,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1065,(R Z6944 u70 70),Z1065,Z1065⟩,⟨Z2230,(R (R Z7773 u104 104) u118 118),Z2230,Z2230⟩,Z3289⟩,⟨⟨(R u8 Z357 8),(R Z5956 u70 70),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7035 u70 70) u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2471,Z3525⟩,⟨⟨Z590,(R Z6264 u104 104),Z590,Z590⟩,⟨Z1508,(R Z7123 u71 71),Z1508,Z1508⟩,Z2806,Z3818⟩,⟨⟨Z819,(R Z6785 u104 104),Z819,Z819⟩,⟨Z1811,(R Z7426 u104 104),Z1811,Z1811⟩,(R u57 (R u27 Z3014 27) 57),Z5091⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R (R (R Z6963 u70 70) u85 85) u104 104),Z1110,Z1110⟩,⟨Z2248,(R (R Z7815 u104 104) u118 118),Z2248,Z2248⟩,Z3321⟩,⟨⟨Z406,(R Z6054 u70 70),Z406,Z406⟩,⟨(R u27 Z1377 27),(R (R Z7060 u71 71) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2595 52),Z3619⟩,⟨⟨Z644,(R Z6504 u104 104),Z644,Z644⟩,⟨Z1550,(R (R (R Z7152 u71 71) u108 108) u110 110),Z1550,Z1550⟩,Z2861,Z3875⟩,⟨⟨Z906,(R (R Z6885 u70 70) u71 71),Z906,Z906⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7509 u118 118),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u57 Z3112 57),Z5171⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5783,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,(R Z6983 u70 70),Z1161,Z1161⟩,(R Z2355 u38 38),Z3382⟩,⟨⟨Z482,(R Z6098 u70 70),Z482,Z482⟩,⟨(R u27 Z1400 27),(R Z7083 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u52 Z2654 52),Z3691⟩,⟨⟨Z682,(R Z6714 u70 70),Z682,Z682⟩,⟨Z1622,(R Z7194 u104 104),Z1622,Z1622⟩,(R u57 Z2929 57),Z4199⟩,⟨⟨Z932,(R Z6903 u70 70),Z932,Z932⟩,⟨(R u37 Z1973 37),(R (R Z7580 u85 85) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3205 u110 110) u118 118),Z5379⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5840,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1216,(R (R Z7011 u70 70) u104 104),Z1216,Z1216⟩,Z2437,Z3445⟩,⟨⟨(R u91 Z541 91),(R (R Z6139 u71 71) u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,(R (R (R Z7104 u71 71) u85 85) u118 118),Z1470,Z1470⟩,(R u37 Z2703 37),Z3752⟩,⟨⟨Z726,(R Z6732 u71 71),Z726,Z726⟩,⟨Z1651,(R (R Z7324 u85 85) u104 104),Z1651,Z1651⟩,(R u57 Z2950 57),Z5022⟩,⟨⟨(R u52 Z993 52),(R Z6923 u70 70),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R Z2166 u108 108) u110 110),(R (R Z7661 u104 104) u110 110),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,Z3257,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5581,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,(R Z6948 u70 70),Z1095,Z1095⟩,⟨Z2234,(R (R (R Z7797 u104 104) u108 108) u110 110),Z2234,Z2234⟩,Z3301⟩,⟨⟨(R u8 Z361 8),(R Z5997 u104 104),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1330,(R Z7041 u71 71),Z1330,Z1330⟩,Z2511,Z3564⟩,⟨⟨Z602,(R Z6370 u104 104),Z602,Z602⟩,⟨Z1514,(R (R Z7137 u71 71) u104 104),Z1514,Z1514⟩,Z2817,Z3824⟩,⟨⟨Z826,(R Z6822 u108 108),Z826,Z826⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7461 u104 104) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 (R u91 Z3040 91) 121),Z5115⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5750,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R (R Z6968 u70 70) u85 85) u118 118),Z1114,Z1114⟩,⟨(R u37 Z2284 37),(R (R Z7822 u108 108) u110 110),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3337⟩,⟨⟨(R u65 Z434 65),(R Z6066 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1381 91),(R Z7066 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2632,Z3645⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6602 u104 104) u108 108),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1564 27),(R (R Z7157 u71 71) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2867,Z3883⟩,⟨⟨Z911,(R (R Z6889 u70 70) u71 71),Z911,Z911⟩,⟨(R u37 Z1882 37),(R Z7531 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z3138 121),Z5188⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R Z6987 u70 70),Z1168,Z1168⟩,Z2403,Z3390⟩,⟨⟨Z489,(R Z6106 u71 71),Z489,Z489⟩,⟨(R u91 Z1423 91),(R (R Z7088 u71 71) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2658 52),Z3725⟩,⟨⟨Z687,(R (R Z6718 u70 70) u85 85),Z687,Z687⟩,⟨Z1632,(R Z7240 u104 104),Z1632,Z1632⟩,(R u121 Z2933 121),Z4539⟩,⟨⟨(R u27 Z941 27),(R Z6908 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u8 Z2031 8),(R (R (R Z7605 u85 85) u104 104) u108 108),(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R (R Z3210 u110 110) u118 118),Z5404⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5850,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1242,(R (R (R Z7016 u70 70) u108 108) u110 110),Z1242,Z1242⟩,Z2441,Z3488⟩,⟨⟨(R u91 Z555 91),(R (R Z6145 u71 71) u110 110),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1489,(R Z7109 u71 71),Z1489,Z1489⟩,(R u37 Z2716 37),Z3757⟩,⟨⟨Z744,(R Z6736 u71 71),Z744,Z744⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7362 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2973 121),Z5032⟩,⟨⟨Z1010,(R (R Z6929 u70 70) u118 118),Z1010,Z1010⟩,⟨Z2175,(R Z7666 u104 104),Z2175,Z2175⟩,Z3264,Z5484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R (R Z6953 u70 70) u110 110),Z1101,Z1101⟩,⟨Z2240,(R (R Z7802 u104 104) u108 108),Z2240,Z2240⟩,Z3307⟩,⟨⟨(R u8 Z365 8),(R (R Z6030 u70 70) u71 71),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1347,(R (R Z7047 u71 71) u110 110),Z1347,Z1347⟩,Z2541,Z3579⟩,⟨⟨(R Z614 u108 108),(R (R Z6420 u85 85) u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1520,(R (R Z7142 u71 71) u118 118),Z1520,Z1520⟩,Z2837,Z3840⟩,⟨⟨Z830,Z6854,Z830,Z830⟩,⟨(R u52 Z1826 52),(R Z7466 u104 104),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u52 Z3069 52),Z5140⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5770,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z6973 u70 70),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2332,Z3355⟩,⟨⟨(R u65 Z450 65),(R (R Z6071 u70 70) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R Z7071 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2644 u116 116),Z3661⟩,⟨⟨Z674,(R Z6612 u104 104),Z674,Z674⟩,⟨(R u91 Z1590 91),(R (R Z7162 u71 71) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2873,Z3891⟩,⟨⟨Z921,(R (R (R Z6894 u70 70) u71 71) u108 108),Z921,Z921⟩,⟨(R u37 Z1959 37),(R (R Z7540 u104 104) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3167,Z5270⟩⟩,⟨⟨⟨Z175,Z5811,Z175,Z175⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z7001 u70 70) u104 104),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2414,Z3417⟩,⟨⟨Z507,(R (R Z6120 u71 71) u85 85),Z507,Z507⟩,⟨(R u91 Z1429 91),(R Z7093 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2662 52),Z3739⟩,⟨⟨Z691,(R (R Z6723 u70 70) u104 104),Z691,Z691⟩,⟨Z1641,(R (R Z7266 u104 104) u110 110),Z1641,Z1641⟩,(R u121 Z2939 121),Z4667⟩,⟨⟨(R u91 Z971 91),(R (R Z6914 u70 70) u118 118),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2106 121),(R (R Z7610 u85 85) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3231,Z5412⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5857,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1252 u72 72),(R (R Z7021 u70 70) u108 108),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2447,Z3495⟩,⟨⟨Z574,(R Z6150 u71 71),Z574,Z574⟩,⟨(R Z1499 u85 85),(R Z7113 u71 71),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2764,Z3795⟩,⟨⟨Z757,(R (R Z6741 u71 71) u108 108),Z757,Z757⟩,⟨(R u98 Z1752 98),(R (R Z7374 u104 104) u118 118),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2977 121),Z5055⟩,⟨⟨Z1026,(R Z6934 u70 70),Z1026,Z1026⟩,⟨(R Z2219 u108 108),(R (R Z7706 u104 104) u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3271,Z5499⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5507,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1039 u116 116),(R (R Z6940 u70 70) u110 110),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2227,(R (R Z7769 u104 104) u108 108),Z2227,Z2227⟩,Z3282⟩,⟨⟨(R u8 Z354 8),(R Z5953 u70 70),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7028 u70 70) u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2452,Z3521⟩,⟨⟨Z586,(R Z6168 u71 71),Z586,Z586⟩,⟨Z1505,(R (R Z7120 u71 71) u104 104),Z1505,Z1505⟩,(R Z2777 u38 38),Z3814⟩,⟨⟨(R u8 Z782 8),(R Z6747 u71 71),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1787,(R Z7408 u118 118),Z1787,Z1787⟩,(R u121 Z2982 121),Z5088⟩⟩,⟨⟨⟨Z35,Z5712,Z35,Z35⟩,⟨Z1107,(R (R Z6959 u70 70) u85 85),Z1107,Z1107⟩,⟨Z2245,(R (R Z7809 u104 104) u118 118),Z2245,Z2245⟩,Z3315⟩,⟨⟨(R u8 Z371 8),(R (R Z6050 u70 70) u85 85),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u27 Z1363 27),(R Z7056 u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u98 Z2587 98),Z3613⟩,⟨⟨Z640,(R Z6501 u104 104),Z640,Z640⟩,⟨Z1547,(R (R (R Z7149 u71 71) u104 104) u118 118),Z1547,Z1547⟩,(R (R Z2858 u103 103) u117 117),Z3864⟩,⟨⟨Z883,(R Z6861 u104 104),Z883,Z883⟩,⟨(R u52 Z1837 52),(R (R Z7495 u85 85) u110 110),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R (R Z3102 u108 108) u116 116),Z5161⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1152,(R (R Z6979 u70 70) u118 118),Z1152,Z1152⟩,(R Z2351 u38 38),Z3376⟩,⟨⟨Z478,(R (R Z6090 u70 70) u118 118),Z478,Z478⟩,⟨(R u27 Z1395 27),(R (R Z7079 u71 71) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2651 52),Z3670⟩,⟨⟨Z679,(R Z6626 u104 104),Z679,Z679⟩,⟨(R u91 Z1598 91),Z7177,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2906 u104 104) u116 116) u118 118),Z4163⟩,⟨⟨Z929,(R (R Z6900 u70 70) u71 71),Z929,Z929⟩,⟨(R u37 Z1970 37),(R Z7567 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3178,Z5376⟩⟩,⟨⟨⟨Z187,Z5828,Z187,Z187⟩,⟨Z1201,(R Z7007 u70 70),Z1201,Z1201⟩,(R (R Z2434 u103 103) u109 109),Z3439⟩,⟨⟨Z512,(R Z6134 u71 71),Z512,Z512⟩,⟨Z1461,(R (R (R Z7100 u71 71) u85 85) u108 108),Z1461,Z1461⟩,(R u52 Z2667 52),Z3747⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6729 u70 70),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1647,(R Z7282 u110 110),Z1647,Z1647⟩,(R u121 Z2944 121),Z4954⟩,⟨⟨(R u91 Z982 91),(R (R Z6919 u70 70) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2130,(R Z7653 u108 108),Z2130,Z2130⟩,Z3245,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5548,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1066,(R Z6945 u70 70),Z1066,Z1066⟩,⟨Z2231,(R Z7774 u104 104),Z2231,Z2231⟩,Z3290⟩,⟨⟨(R u8 Z358 8),(R Z5958 u71 71),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1307,(R Z7038 u71 71),Z1307,Z1307⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3538⟩,⟨⟨Z592,(R Z6318 u104 104),Z592,Z592⟩,⟨Z1511,(R (R Z7125 u71 71) u118 118),Z1511,Z1511⟩,Z2807,Z3820⟩,⟨⟨Z822,(R Z6798 u104 104),Z822,Z822⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7427 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 (R u27 Z3015 27) 57),Z5098⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,(R (R (R Z6964 u70 70) u85 85) u108 108),Z1111,Z1111⟩,⟨Z2249,(R (R Z7816 u104 104) u118 118),Z2249,Z2249⟩,Z3325⟩,⟨⟨(R u1 Z408 1),(R Z6056 u70 70),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1378 91),(R (R Z7061 u71 71) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2597 52),Z3620⟩,⟨⟨(R Z665 u69 69),(R Z6570 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1552,(R (R Z7153 u71 71) u108 108),Z1552,Z1552⟩,Z2862,Z3880⟩,⟨⟨Z908,(R (R Z6886 u70 70) u71 71),Z908,Z908⟩,⟨(R u37 Z1879 37),(R Z7514 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z3118 57),Z5174⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5784,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1162,(R (R Z6984 u70 70) u104 104),Z1162,Z1162⟩,Z2382,Z3384⟩,⟨⟨Z483,(R Z6100 u70 70),Z483,Z483⟩,⟨(R u27 Z1402 27),(R Z7084 u71 71),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2655 52),Z3692⟩,⟨⟨Z684,(R Z6715 u70 70),Z684,Z684⟩,⟨Z1625,(R Z7207 u104 104),Z1625,Z1625⟩,(R u121 Z2930 121),Z4239⟩,⟨⟨Z933,(R (R Z6904 u70 70) u85 85),Z933,Z933⟩,⟨(R u37 Z1974 37),(R (R Z7582 u85 85) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3206 u118 118),Z5393⟩⟩,⟨⟨⟨Z191,Z5847,Z191,Z191⟩,⟨(R u8 Z1218 8),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2438,Z3446⟩,⟨⟨(R u91 Z548 91),(R (R Z6140 u71 71) u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,(R (R Z7105 u71 71) u85 85),Z1476,Z1476⟩,(R u37 Z2706 37),Z3753⟩,⟨⟨Z733,(R Z6733 u71 71),Z733,Z733⟩,⟨Z1652,(R Z7335 u104 104),Z1652,Z1652⟩,(R u57 Z2951 57),Z5025⟩,⟨⟨(R u52 Z1002 52),(R (R Z6924 u70 70) u104 104),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z2170,(R Z7662 u104 104),Z2170,Z2170⟩,Z3259,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5584,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z6950 u70 70),Z1098,Z1098⟩,⟨Z2235,(R (R Z7798 u104 104) u108 108),Z2235,Z2235⟩,Z3302⟩,⟨⟨(R u8 Z362 8),(R Z5998 u104 104),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1331,(R Z7042 u71 71),Z1331,Z1331⟩,(R u121 Z2516 121),Z3569⟩,⟨⟨Z603,(R Z6372 u104 104),Z603,Z603⟩,⟨Z1516,(R (R Z7138 u71 71) u108 108),Z1516,Z1516⟩,Z2827,Z3825⟩,⟨⟨(R Z827 u72 72),(R Z6831 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1818,(R (R Z7462 u104 104) u110 110),Z1818,Z1818⟩,(R u121 (R u91 Z3041 91) 121),Z5116⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5751,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R (R Z6969 u70 70) u85 85),Z1115,Z1115⟩,⟨(R u37 Z2285 37),(R Z7826 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3339⟩,⟨⟨(R u65 Z437 65),(R Z6067 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1383 91),(R Z7068 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2639,Z3647⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6604 u104 104) u108 108),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1566 27),(R (R Z7158 u71 71) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2870 52),Z3886⟩,⟨⟨Z913,(R (R Z6890 u70 70) u71 71),Z913,Z913⟩,⟨(R u37 Z1883 37),(R Z7532 u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z3144 121),Z5190⟩⟩,⟨⟨⟨(R Z139 u71 71),Z5793,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1173,(R (R Z6989 u70 70) u118 118),Z1173,Z1173⟩,Z2404,Z3412⟩,⟨⟨Z495,(R Z6110 u71 71),Z495,Z495⟩,⟨(R u91 Z1424 91),(R (R Z7089 u71 71) u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2659 52),Z3726⟩,⟨⟨Z688,(R Z6719 u70 70),Z688,Z688⟩,⟨Z1634,(R Z7242 u110 110),Z1634,Z1634⟩,(R u121 Z2934 121),Z4575⟩,⟨⟨(R u91 Z964 91),(R (R Z6909 u70 70) u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2032 u38 38),(R (R (R Z7606 u85 85) u104 104) u110 110),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3211,Z5405⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5851,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1248 u72 72),(R (R Z7017 u70 70) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2442,Z3489⟩,⟨⟨(R u91 Z557 91),(R (R Z6146 u71 71) u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1494 u85 85),(R (R Z7110 u71 71) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u37 Z2720 37),Z3763⟩,⟨⟨Z751,(R Z6737 u71 71),Z751,Z751⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7370 u104 104) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2974 121),Z5033⟩,⟨⟨Z1016,(R Z6930 u70 70),Z1016,Z1016⟩,⟨Z2207,(R (R Z7667 u108 108) u110 110),Z2207,Z2207⟩,Z3265,Z5490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5628,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,(R Z6954 u70 70),Z1102,Z1102⟩,⟨Z2241,(R (R Z7803 u104 104) u110 110),Z2241,Z2241⟩,Z3309⟩,⟨⟨(R u8 Z366 8),(R (R Z6032 u70 70) u71 71),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1350,(R (R Z7050 u71 71) u118 118),Z1350,Z1350⟩,(R u52 Z2542 52),Z3591⟩,⟨⟨(R Z615 u108 108),(R (R Z6438 u85 85) u118 118),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1524,(R Z7143 u71 71),Z1524,Z1524⟩,(R (R Z2853 u103 103) u117 117),Z3841⟩,⟨⟨(R u1 Z836 1),(R (R Z6856 u104 104) u108 108),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1827,(R Z7467 u104 104),Z1827,Z1827⟩,(R u52 Z3072 52),Z5145⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5771,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R Z6974 u70 70) u104 104),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,Z2333,Z3357⟩,⟨⟨Z455,(R (R Z6072 u70 70) u104 104),Z455,Z455⟩,⟨(R u91 Z1388 91),(R Z7073 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2645 u116 116),Z3663⟩,⟨⟨Z675,(R (R Z6618 u104 104) u118 118),Z675,Z675⟩,⟨(R u91 Z1591 91),(R (R Z7164 u71 71) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2874,Z4123⟩,⟨⟨Z922,(R (R (R Z6895 u70 70) u71 71) u110 110),Z922,Z922⟩,⟨(R u37 Z1960 37),(R Z7541 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3172,Z5274⟩⟩,⟨⟨⟨Z176,Z5814,Z176,Z176⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z7002 u70 70) u108 108),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,(R (R Z2429 u103 103) u109 109),Z3418⟩,⟨⟨Z508,(R Z6122 u71 71),Z508,Z508⟩,⟨(R u91 Z1430 91),(R (R Z7095 u71 71) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 Z2663 52),Z3742⟩,⟨⟨Z698,(R (R Z6724 u70 70) u108 108),Z698,Z698⟩,⟨Z1642,(R Z7267 u104 104),Z1642,Z1642⟩,(R u121 Z2940 121),Z4906⟩,⟨⟨(R u91 Z973 91),(R Z6915 u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7611 u85 85) u104 104),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3232,Z5415⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5858,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1253 u72 72),(R (R Z7022 u70 70) u110 110),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2448,Z3496⟩,⟨⟨Z578,(R (R Z6158 u71 71) u118 118),Z578,Z578⟩,⟨Z1500,(R (R Z7115 u71 71) u118 118),Z1500,Z1500⟩,Z2768,Z3799⟩,⟨⟨Z760,(R (R Z6742 u71 71) u110 110),Z760,Z760⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z7375 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 Z2978 121),Z5056⟩,⟨⟨Z1027,(R Z6935 u70 70),Z1027,Z1027⟩,⟨(R Z2220 u108 108),(R Z7707 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3272,Z5503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21981 ok21981)
