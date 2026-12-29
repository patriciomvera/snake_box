import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29780 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199973) (lf 3589) (lf 3589)) (node (lf 60645031) (lf 58769432) (lf 60645031) (lf 60645031)) (node (lf 28642218693) (lf 15347303339044) (lf 28642218693) (lf 28642218693)) (node (lf 52837) (lf 8385584908751908) (lf 52837) (lf 52837))) (node (node (lf 38081159) (lf 210263) (lf 38081159) (lf 38081159)) (node (lf 31855040165) (lf 17475986549790) (lf 31855040165) (lf 31855040165)) (node (lf 28105348749) (lf 8317823746088968) (lf 28105348749) (lf 28105348749)) (node (lf 32407670473) (lf 8315767530480688) (lf 32407670473) (lf 32407670473))) (node (node (lf 10876100109) (lf 27431573532) (lf 10876100109) (lf 10876100109)) (node (lf 15179472401) (lf 27700) (lf 15179472401) (lf 15179472401)) (node (lf 30253883025) (lf 12116139991054) (lf 30253883025) (lf 30253883025)) (lf 8953355324476622)) (node (node (lf 15481371) (lf 14175560034320) (lf 15481371) (lf 15481371)) (node (lf 25416259227) (lf 48820282) (lf 25416259227) (lf 25416259227)) (node (lf 111193) (lf 13078754262052) (lf 111193) (lf 111193)) (lf 31780457))) (node (node (node (lf 83591) (lf 216367) (lf 83591) (lf 83591)) (node (lf 61164169) (lf 16516057685020) (lf 61164169) (lf 61164169)) (node (lf 60661447) (lf 16247776401468) (lf 60661447) (lf 60661447)) (node (lf 120515) (lf 8316453114640420) (lf 120515) (lf 120515))) (node (node (lf 53288587) (lf 199017) (lf 53288587) (lf 53288587)) (node (lf 89647) (lf 23398997036) (lf 89647) (lf 89647)) (node (lf 8318658068976780) (lf 13078212148236) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 65920747) (lf 8316454993688626) (lf 65920747) (lf 65920747))) (node (node (lf 28089589385) (lf 15416559452206) (lf 28089589385) (lf 28089589385)) (node (lf 32392960657) (lf 17482160576564) (lf 32392960657) (lf 32392960657)) (node (lf 43603) (lf 11291507836948) (lf 43603) (lf 43603)) (lf 15195230769)) (node (node (lf 81439) (lf 28491950096) (lf 81439) (lf 81439)) (node (lf 8202770973) (lf 32265789516) (lf 8202770973) (lf 8202770973)) (node (lf 63069) (lf 13491876431914) (lf 63069) (lf 63069)) (lf 17557085609182))) (node (node (node (lf 9710085) (lf 219447) (lf 9710085) (lf 9710085)) (node (lf 25144678027) (lf 16520084232220) (lf 25144678027) (lf 25144678027)) (node (lf 5912387943877872648) (lf 8313700577454088) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 26511909) (lf 8315766188303398) (lf 26511909) (lf 26511909))) (node (node (lf 27560057477) (lf 202101) (lf 27560057477) (lf 27560057477)) (node (lf 14910510607) (lf 8458840945240108) (lf 14910510607) (lf 14910510607)) (node (lf 32132402831) (lf 6204150601765900) (lf 32132402831) (lf 32132402831)) (node (lf 32408717997) (lf 8317830725410876) (lf 32408717997) (lf 32408717997))) (node (node (lf 39660179) (lf 55658068) (lf 39660179) (lf 39660179)) (node (lf 25011504274) (lf 24995984438) (lf 25011504274) (lf 25011504274)) (node (lf 32940337813) (lf 8174064210298900) (lf 32940337813) (lf 32940337813)) (lf 8495820645179568)) (node (node (lf 42286737) (lf 15414394371096) (lf 42286737) (lf 42286737)) (node (lf 11197297449266222) (lf 34146942036) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 104091) (lf 14317583900722) (lf 104091) (lf 104091)) (lf 222127))) (node (node (node (lf 10228231) (lf 206151) (lf 10228231) (lf 10228231)) (node (lf 14645746219) (lf 23395327006) (lf 14645746219) (lf 14645746219)) (node (lf 20748875) (lf 6626774849970184) (lf 20748875) (lf 20748875)) (node (lf 62771943) (lf 6626916852327466) (lf 62771943) (lf 62771943))) (node (node (lf 21378702983) (lf 26210220048) (lf 21378702983) (lf 21378702983)) (node (lf 32123999911) (lf 25010140206) (lf 32123999911) (lf 32123999911)) (node (lf 13040392777) (lf 8315762698642444) (lf 13040392777) (lf 13040392777)) (lf 6597218146260130862)) (node (node (lf 55650948) (lf 19358824464) (lf 55650948) (lf 55650948)) (node (lf 10844766129644564) (lf 62971958) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 60999) (lf 6909076073117716) (lf 60999) (lf 60999)) (lf 13096848483985460)) (node (node (lf 10277415978025988) (lf 26648) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 50160289) (lf 15348102357004) (lf 50160289) (lf 50160289)) (node (lf 48671) (lf 16245755795536) (lf 48671) (lf 48671)) (lf 211225)))) (node (node (node (node (lf 9735) (lf 208165) (lf 9735) (lf 9735)) (node (lf 43862665) (lf 66649112) (lf 43862665) (lf 43862665)) (node (lf 30791801541) (lf 16247770109988) (lf 30791801541) (lf 30791801541)) (node (lf 58987) (lf 6697147352768548) (lf 58987) (lf 58987))) (node (node (lf 52765321) (lf 210267) (lf 52765321) (lf 52765321)) (node (lf 31859237549) (lf 27421874206) (lf 31859237549) (lf 31859237549)) (node (lf 31864494789) (lf 8601222870259720) (lf 31864494789) (lf 31864494789)) (node (lf 63296229) (lf 8175717235849264) (lf 63296229) (lf 63296229))) (node (node (lf 6581131785) (lf 99868) (lf 6581131785) (lf 6581131785)) (node (lf 10703752285149200) (lf 24995984436) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 28105347729) (lf 6625951021549582) (lf 28105347729) (lf 28105347729)) (lf 123505)) (node (node (lf 41760403) (lf 17474107500560) (lf 41760403) (lf 41760403)) (node (lf 33738815147) (lf 27701320776) (lf 33738815147) (lf 33738815147)) (node (lf 25473609) (lf 16239850215460) (lf 25473609) (lf 25473609)) (lf 33355323))) (node (node (node (lf 99979) (lf 208177) (lf 99979) (lf 99979)) (node (lf 15966584522888) (lf 26862446620) (lf 15966584522888) (lf 15966584522888)) (node (lf 10890808901) (lf 11013942417416) (lf 10890808901) (lf 10890808901)) (node (lf 100003) (lf 8317827504185380) (lf 100003) (lf 100003))) (node (node (lf 6047408653) (lf 209257) (lf 6047408653) (lf 6047408653)) (node (lf 14911036971) (lf 23116933164) (lf 14911036971) (lf 14911036971)) (node (lf 14919441935) (lf 5851894561392652) (lf 14919441935) (lf 14919441935)) (node (lf 61707947) (lf 8319478650687538) (lf 61707947) (lf 61707947))) (node (node (lf 28089588361) (lf 99892) (lf 28089588361) (lf 28089588361)) (node (lf 63267473) (lf 17482429013044) (lf 63267473) (lf 63267473)) (node (lf 108227) (lf 12253580518420) (lf 108227) (lf 108227)) (lf 29676113)) (node (node (lf 10069198377856014) (lf 32250060816) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 49641133) (lf 28508203086) (lf 49641133) (lf 49641133)) (node (lf 42523) (lf 16790411339818) (lf 42523) (lf 42523)) (lf 8989227831901374))) (node (node (node (lf 39129733) (lf 198973) (lf 39129733) (lf 39129733)) (node (lf 8245123388097674) (lf 54041628) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31325523593) (lf 12116138418184) (lf 31325523593) (lf 31325523593)) (node (lf 61196965) (lf 8175715893671974) (lf 61196965) (lf 61196965))) (node (node (lf 14041896524426) (lf 213369) (lf 14041896524426) (lf 14041896524426)) (node (lf 14914706959) (lf 16515791380524) (lf 14914706959) (lf 14914706959)) (node (lf 8389164117101710) (lf 8174475453420556) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16524545476780) (lf 8389848737566780) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 47003283) (lf 58820192) (lf 47003283) (lf 47003283)) (node (lf 16655124874386) (lf 52465718) (lf 16655124874386) (lf 16655124874386)) (node (lf 32939281045) (lf 8314939138657300) (lf 32939281045) (lf 32939281045)) (lf 124531)) (node (node (lf 30107057296) (lf 14591636559896) (lf 30107057296) (lf 30107057296)) (node (lf 66944699) (lf 17484844953696) (lf 66944699) (lf 66944699)) (node (lf 25475661) (lf 13494292351036) (lf 25475661) (lf 25475661)) (lf 208137))) (node (node (node (lf 39657095) (lf 211277) (lf 39657095) (lf 39657095)) (node (lf 14642600485) (lf 14039999604766) (lf 14642600485) (lf 14642600485)) (node (lf 53843595) (lf 8315762161771528) (lf 53843595) (lf 53843595)) (node (lf 62770887) (lf 6909079025907754) (lf 62770887) (lf 62770887))) (node (node (lf 27824824975) (lf 14044983498768) (lf 27824824975) (lf 27824824975)) (node (lf 25681546895) (lf 8459665847402542) (lf 25681546895) (lf 25681546895)) (node (lf 15187876369) (lf 8175712404011020) (lf 15187876369) (lf 15187876369)) (lf 32409245359)) (node (node (lf 14433815) (lf 11839091005456) (lf 14433815) (lf 14433815)) (node (lf 10915271640894486) (lf 8458018190561338) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 111315) (lf 8386819711858708) (lf 111315) (lf 111315)) (lf 32946899156)) (node (node (lf 5263726381305709572) (lf 34124360728) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25550741664) (lf 21513676308) (lf 25550741664) (lf 25550741664)) (node (lf 114335) (lf 16386415975528) (lf 114335) (lf 114335)) (lf 220441)))) (node (node (node (node (lf 4650039322884967428) (lf 204071) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 61170343) (lf 41434140) (lf 61170343) (lf 61170343)) (node (lf 8036632260609156) (lf 15349720840234) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120549) (lf 8597103459721252) (lf 120549) (lf 120549))) (node (node (lf 11278859) (lf 215393) (lf 11278859) (lf 11278859)) (node (lf 31855037069) (lf 8951420279105566) (lf 31855037069) (lf 31855037069)) (node (lf 31864494733) (lf 6202638773266444) (lf 31864494733) (lf 31864494733)) (node (lf 120427) (lf 8316592164207664) (lf 120427) (lf 120427))) (node (node (lf 9575649051678728) (lf 42810398) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 90799) (lf 16519547359284) (lf 90799) (lf 90799)) (node (lf 32405562057) (lf 6626913094231054) (lf 32405562057) (lf 32405562057)) (lf 15195757105)) (node (node (lf 49100427) (lf 25002275856) (lf 49100427) (lf 49100427)) (node (lf 8809175004832938) (lf 32264740936) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 23368217) (lf 12116950016038) (lf 23368217) (lf 23368217)) (lf 65922747))) (node (node (node (lf 68101) (lf 205107) (lf 68101) (lf 68101)) (node (lf 5370334616419582986) (lf 26652) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14112034313) (lf 8172413332232200) (lf 14112034313) (lf 14112034313)) (node (lf 30724709) (lf 6274522836128806) (lf 30724709) (lf 30724709))) (node (node (lf 4830534739116168196) (lf 209261) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 8468585999) (lf 23116934188) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485730830) (lf 6625950753114124) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12814822679300140) (lf 8316593774820412) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 6203464102779016) (lf 51213370) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 15450532403) (lf 62971956) (lf 15450532403) (lf 15450532403)) (node (lf 15725791765) (lf 14315164835860) (lf 15725791765) (lf 15725791765)) (lf 32409246441)) (node (node (lf 25677872783) (lf 13645848) (lf 25677872783) (lf 25677872783)) (node (lf 8471211551) (lf 8953350866919502) (lf 8471211551) (lf 8471211551)) (node (lf 113355) (lf 13492681738288) (lf 113355) (lf 113355)) (lf 31777377))) (node (node (node (lf 43326085) (lf 205119) (lf 43326085) (lf 43326085)) (node (lf 6588487205) (lf 58769436) (lf 6588487205) (lf 6588487205)) (node (lf 31325522569) (lf 14315161690120) (lf 31325522569) (lf 31325522569)) (node (lf 64342725) (lf 8601226896791590) (lf 64342725) (lf 64342725))) (node (node (lf 6316368399) (lf 199555) (lf 6316368399) (lf 6316368399)) (node (lf 23802500751) (lf 12805191788590) (lf 23802500751) (lf 23802500751)) (node (lf 15187877453) (lf 6274931663331340) (lf 15187877453) (lf 15187877453)) (node (lf 16524543891628) (lf 8601230118017086) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 11416121877) (lf 19340996624) (lf 11416121877) (lf 11416121877)) (node (lf 7126927893) (lf 17482160576566) (lf 7126927893) (lf 7126927893)) (node (lf 8599858840176788) (lf 6626776460582932) (lf 8599858840176788) (lf 8599858840176788)) (lf 64349875)) (node (node (lf 26147) (lf 45636632) (lf 26147) (lf 26147)) (node (lf 25684696735) (lf 66649208) (lf 25684696735) (lf 25684696735)) (node (lf 24418845) (lf 16380510395452) (lf 24418845) (lf 24418845)) (lf 197903))) (node (node (node (lf 52252295) (lf 216399) (lf 52252295) (lf 52252295)) (node (lf 8199096845) (lf 41445406) (lf 8199096845) (lf 8199096845)) (node (lf 14649955909) (lf 8175711867140104) (lf 14649955909) (lf 14649955909)) (node (lf 8671741968485542) (lf 8386822664648746) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7258857692533894) (lf 26213891096) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6697148857535630) (lf 8953346571952174) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 15192072721) (lf 8176262159829004) (lf 15192072721) (lf 15192072721)) (lf 34288819919)) (node (node (lf 19244814706696) (lf 11976529959952) (lf 19244814706696) (lf 19244814706696)) (node (lf 8471737899) (lf 27697650746) (lf 8471737899) (lf 8471737899)) (node (lf 111255) (lf 7331838297147412) (lf 111255) (lf 111255)) (lf 31780467)) (node (node (lf 15691169481860) (lf 14595394670616) (lf 15691169481860) (lf 15691169481860)) (node (lf 102083) (lf 16787447004692) (lf 102083) (lf 102083)) (node (lf 30257033937) (lf 6626091413294116) (lf 30257033937) (lf 30257033937)) (lf 220445)))) (node (node (node (node (lf 83589) (lf 199979) (lf 83589) (lf 83589)) (node (lf 90789) (lf 23367539740) (lf 90789) (lf 90789)) (node (lf 5876288089845695494) (lf 15971287879740) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 120551) (lf 6697971986495524) (lf 120551) (lf 120551))) (node (node (lf 44898955) (lf 200035) (lf 44898955) (lf 44898955)) (node (lf 8315629705185420) (lf 41480222) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 31867640461) (lf 11703822603276) (lf 31867640461) (lf 31867640461)) (node (lf 62773995) (lf 8390122004863024) (lf 62773995) (lf 62773995))) (node (node (lf 21647138445) (lf 14041878660652) (lf 21647138445) (lf 21647138445)) (node (lf 90797) (lf 14183613110324) (lf 90797) (lf 90797)) (node (lf 7895689420968080) (lf 8175712672446478) (lf 7895689420968080) (lf 7895689420968080)) (lf 29679185)) (node (node (lf 9998687764228108) (lf 14038132103184) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8809174868251802) (lf 28507678796) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 59093705) (lf 16377557605414) (lf 59093705) (lf 59093705)) (lf 33349183))) (node (node (node (lf 18092549) (lf 220469) (lf 18092549) (lf 18092549)) (node (lf 25144679083) (lf 16519547359260) (lf 25144679083) (lf 25144679083)) (node (lf 14112033289) (lf 11015016163336) (lf 14112033289) (lf 14112033289)) (node (lf 28625477) (lf 7330466323521574) (lf 28625477) (lf 28625477))) (node (node (lf 27552717451) (lf 205711) (lf 27552717451) (lf 27552717451)) (node (lf 6319525391) (lf 8458291189422124) (lf 6319525391) (lf 6319525391)) (node (lf 32132931271) (lf 8314800625960972) (lf 32132931271) (lf 32132931271)) (node (lf 32408721101) (lf 8317006091683900) (lf 32408721101) (lf 32408721101))) (node (node (lf 7330465535301768) (lf 14595960645708) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 5516420680164066322) (lf 66649140) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 29719112389) (lf 5992633124538388) (lf 29719112389) (lf 29719112389)) (lf 32408720081)) (node (node (lf 7824008820896918) (lf 21220047896) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8470158879) (lf 8952252160589908) (lf 8470158879) (lf 8470158879)) (node (lf 128735) (lf 16378899782704) (lf 128735) (lf 128735)) (lf 199939))) (node (node (node (lf 51726981) (lf 200005) (lf 51726981) (lf 51726981)) (node (lf 8199099941) (lf 61468) (lf 8199099941) (lf 8199099941)) (node (lf 8177095005538440) (lf 6626087655197704) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 118375) (lf 7330466860392490) (lf 118375) (lf 118375))) (node (node (lf 4866635141830415366) (lf 211867) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32124526247) (lf 16516057688110) (lf 32124526247) (lf 32124526247)) (node (lf 10892382737) (lf 8174887770284044) (lf 10892382737) (lf 10892382737)) (lf 15195741743)) (node (node (lf 39134340) (lf 19340998672) (lf 39134340) (lf 39134340)) (node (lf 15719492133) (lf 55617590) (lf 15719492133) (lf 15719492133)) (node (lf 61017) (lf 8597101312237588) (lf 61017) (lf 61017)) (lf 8813030826419378)) (node (node (lf 91811) (lf 27400366104) (lf 91811) (lf 91811)) (node (lf 97981) (lf 14527762571272) (lf 97981) (lf 97981)) (node (lf 30122813644) (lf 15968461967422) (lf 30122813644) (lf 30122813644)) (lf 220433))) (node (node (node (lf 9293624183622660) (lf 212309) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 23801976461) (lf 14589757516830) (lf 23801976461) (lf 23801976461)) (node (lf 5984586550283113540) (lf 7331424369671176) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12674084653025352) (lf 8390121199556650) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 7259959083209862) (lf 99864) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8386960926002318) (lf 27400367156) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 28105874065) (lf 8601223407130636) (lf 28105874065) (lf 28105874065)) (lf 34288293551)) (node (node (lf 19253271211016) (lf 23391656976) (lf 19253271211016) (lf 19253271211016)) (node (lf 5660817894048289818) (lf 8951424037201978) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 11704364717092) (lf 126663) (lf 126663)) (lf 33353271)) (node (node (lf 10351220965000198) (lf 15421642156056) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 5839625836689654788) (lf 29977296946) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 7931769028452512) (lf 6696735035905060) (lf 7931769028452512) (lf 7931769028452512)) (lf 217375))))) (node (node (node (node (node (lf 5637) (lf 202021) (lf 5637) (lf 5637)) (node (lf 15828877395078) (lf 32243769368) (lf 15828877395078) (lf 15828877395078)) (node (lf 30789702341) (lf 15348108648484) (lf 30789702341) (lf 30789702341)) (node (lf 54885) (lf 8596691142857764) (lf 54885) (lf 54885))) (node (node (lf 52761223) (lf 214359) (lf 52761223) (lf 52761223)) (node (lf 25412589197) (lf 7471889933956126) (lf 25412589197) (lf 25412589197)) (node (lf 31863445189) (lf 8388192490790920) (lf 31863445189) (lf 31863445189)) (node (lf 63296231) (lf 6697973597108272) (lf 63296231) (lf 63296231))) (node (node (lf 6581132809) (lf 28496930844) (lf 6581132809) (lf 6581132809)) (node (lf 15179471377) (lf 14043757704244) (lf 15179471377) (lf 15179471377)) (node (lf 32401366673) (lf 12940773718030) (lf 32401366673) (lf 32401366673)) (lf 8953355324476590)) (node (node (lf 8140307) (lf 16512031156240) (lf 8140307) (lf 8140307)) (node (lf 33738290859) (lf 17479744679994) (lf 33738290859) (lf 33738290859)) (node (lf 25473621) (lf 13491071125540) (lf 25473621) (lf 25473621)) (lf 31779433))) (node (node (node (lf 99975) (lf 198961) (lf 99975) (lf 99975)) (node (lf 90761) (lf 45636636) (lf 90761) (lf 90761)) (node (lf 54365831) (lf 16383604743228) (lf 54365831) (lf 54365831)) (node (lf 120483) (lf 8386821859342372) (lf 120483) (lf 120483))) (node (node (lf 44906123) (lf 201065) (lf 44906123) (lf 44906123)) (node (lf 6589011495) (lf 12804923353132) (lf 6589011495) (lf 6589011495)) (node (lf 8318657665534092) (lf 14315162738700) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62772939) (lf 8597929972496434) (lf 62772939) (lf 62772939))) (node (node (lf 28093784719) (lf 45696558) (lf 28093784719) (lf 28093784719)) (node (lf 90769) (lf 16520352668724) (lf 90769) (lf 90769)) (node (lf 58963) (lf 11428946791444) (lf 58963) (lf 58963)) (lf 29678161)) (node (node (lf 10069194215795726) (lf 8459661820870672) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8201198109) (lf 8953350598484044) (lf 8201198109) (lf 8201198109)) (node (lf 47643) (lf 15965777612842) (lf 47643) (lf 47643)) (lf 17557085600958))) (node (node (node (lf 18098693) (lf 210235) (lf 18098693) (lf 18098693)) (node (lf 31590276779) (lf 27411912732) (lf 31590276779) (lf 31590276779)) (node (lf 5912387943877871624) (lf 11291504691208) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62247653) (lf 6697972254930982) (lf 62247653) (lf 62247653))) (node (node (lf 11839114384516) (lf 205173) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468057615) (lf 28499290156) (lf 8468057615) (lf 8468057615)) (node (lf 8389164252632262) (lf 6274519346467852) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32408705709) (lf 8388199470112828) (lf 32408705709) (lf 32408705709))) (node (node (lf 40708755) (lf 55674452) (lf 40708755) (lf 40708755)) (node (lf 32529540770) (lf 48788534) (lf 32529540770) (lf 32529540770)) (node (lf 32941386437) (lf 8314801699702804) (lf 32941386437) (lf 32941386437)) (lf 16593399685296)) (node (node (lf 30241275537) (lf 21237873688) (lf 30241275537) (lf 30241275537)) (node (lf 11197297449262110) (lf 16522770702432) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 128667) (lf 16241729263666) (lf 128667) (lf 128667)) (lf 198921))) (node (node (node (lf 10231303) (lf 213321) (lf 10231303) (lf 10231303)) (node (lf 14641550861) (lf 21220583454) (lf 14641550861) (lf 14641550861)) (node (lf 28089931) (lf 7330462296989704) (lf 28089931) (lf 28089931)) (node (lf 64869095) (lf 6697285597029418) (lf 64869095) (lf 64869095))) (node (node (lf 23526186631) (lf 13421542128656) (lf 23526186631) (lf 23526186631)) (node (lf 25681548943) (lf 27426068526) (lf 25681548943) (lf 25681548943)) (node (lf 10891858449) (lf 6697968765270028) (lf 10891858449) (lf 10891858449)) (lf 6597710796860988462)) (node (node (lf 77335) (lf 37763088) (lf 77335) (lf 77335)) (node (lf 8470160935) (lf 17486992433206) (lf 8470160935) (lf 8470160935)) (node (lf 36375) (lf 7331288541329428) (lf 36375) (lf 36375)) (lf 32946899156)) (node (node (lf 10280715588487714) (lf 34124359704) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 96945) (lf 14525079255052) (lf 96945) (lf 96945)) (node (lf 115423) (lf 16383194750032) (lf 115423) (lf 115423)) (lf 213273)))) (node (node (node (node (lf 34311) (lf 197927) (lf 34311) (lf 34311)) (node (lf 61165221) (lf 21220047900) (lf 61165221) (lf 61165221)) (node (lf 28642216581) (lf 14525086070822) (lf 28642216581) (lf 28642216581)) (node (lf 54851) (lf 7330466055086116) (lf 54851) (lf 54851))) (node (node (lf 13763258682500) (lf 207763) (lf 13763258682500) (lf 13763258682500)) (node (lf 31856089741) (lf 27690310686) (lf 31856089741) (lf 31856089741)) (node (lf 28105345677) (lf 11014211902476) (lf 28105345677) (lf 28105345677)) (node (lf 61197001) (lf 8316454725253168) (lf 61197001) (lf 61197001))) (node (node (lf 10876099081) (lf 13770109259806) (lf 10876099081) (lf 10876099081)) (node (lf 20905766181904) (lf 48788532) (lf 20905766181904) (lf 20905766181904)) (node (lf 32405562061) (lf 6626088460504078) (lf 32405562061) (lf 32405562061)) (lf 15195757161)) (node (node (lf 41760395) (lf 16512031157264) (lf 41760395) (lf 41760395)) (node (lf 25145726619) (lf 28506630216) (lf 25145726619) (lf 25145726619)) (node (lf 31769177) (lf 16377289169956) (lf 31769177) (lf 31769177)) (lf 66975475))) (node (node (node (lf 83603) (lf 197939) (lf 83603) (lf 83603)) (node (lf 87595) (lf 27669325852) (lf 87595) (lf 87595)) (node (lf 14112034373) (lf 6624300948789256) (lf 14112034373) (lf 14112034373)) (node (lf 8530729332999330) (lf 8319476771639332) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10342375949) (lf 199021) (lf 10342375949) (lf 10342375949)) (node (lf 8468586023) (lf 45115436) (lf 8468586023) (lf 8468586023)) (node (lf 6020685853485732934) (lf 5992632050796556) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 121453) (lf 6909218880781372) (lf 121453) (lf 121453))) (node (node (lf 23798817421) (lf 83510) (lf 23798817421) (lf 23798817421)) (node (lf 91699) (lf 28485658676) (lf 91699) (lf 91699)) (node (lf 124627) (lf 12940775290900) (lf 124627) (lf 124627)) (lf 29676081)) (node (node (lf 5155429569463331854) (lf 8953342545420304) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 49640620) (lf 30118821966) (lf 49640620) (lf 49640620)) (node (lf 63051) (lf 12255731147824) (lf 63051) (lf 63051)) (lf 33354353))) (node (node (node (lf 43324037) (lf 203069) (lf 43324037) (lf 43324037)) (node (lf 8245948021818506) (lf 28485658652) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31327621829) (lf 12940772145160) (lf 31327621829) (lf 31327621829)) (node (lf 64346853) (lf 8316453383075878) (lf 64346853) (lf 64346853))) (node (node (lf 14041895736452) (lf 214393) (lf 14041895736452) (lf 14041895736452)) (node (lf 5444222897855681550) (lf 32257400876) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 107089) (lf 8315212942824460) (lf 107089) (lf 107089)) (node (lf 8460567284127916) (lf 8600954971672636) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 76309) (lf 63014512) (lf 76309) (lf 76309)) (node (lf 8201201189) (lf 17481623703606) (lf 8201201189) (lf 8201201189)) (node (lf 8600134121530564) (lf 6204151675507732) (lf 8600134121530564) (lf 8600134121530564)) (lf 30729779)) (node (node (lf 18979) (lf 15416273426456) (lf 18979) (lf 18979)) (node (lf 50159263) (lf 34150087776) (lf 50159263) (lf 50159263)) (node (lf 25475613) (lf 14318926078012) (lf 25475613) (lf 25475613)) (lf 198925))) (node (node (node (lf 43851399) (lf 212301) (lf 43851399) (lf 43851399)) (node (lf 8200149517) (lf 14177439082526) (lf 8200149517) (lf 8200149517)) (node (lf 61710027) (lf 6697968228399112) (lf 61710027) (lf 61710027)) (node (lf 62770855) (lf 7331291494119466) (lf 62770855) (lf 62770855))) (node (node (lf 27829019279) (lf 42803216) (lf 27829019279) (lf 27829019279)) (node (lf 32128196263) (lf 30110433326) (lf 32128196263) (lf 32128196263)) (node (lf 15192072777) (lf 8316449893414924) (lf 15192072777) (lf 15192072777)) (lf 34288819943)) (node (node (lf 41758355) (lf 7189451003418640) (lf 41758355) (lf 41758355)) (node (lf 10915272581729302) (lf 26892341306) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 114393) (lf 8597925945964564) (lf 114393) (lf 114393)) (lf 32946899156)) (node (node (lf 45435525) (lf 15418152481816) (lf 45435525) (lf 45435525)) (node (lf 35395) (lf 29972572180) (lf 35395) (lf 35395)) (node (lf 115297) (lf 16386952846444) (lf 115297) (lf 115297)) (lf 211229)))) (node (node (node (node (lf 69253) (lf 207143) (lf 69253) (lf 69253)) (node (lf 85641) (lf 23099103260) (lf 85641) (lf 85641)) (node (lf 8036632797480068) (lf 14525088692272) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 124645) (lf 6626916047021092) (lf 124645) (lf 124645))) (node (node (lf 11279883) (lf 220075) (lf 11279883) (lf 11279883)) (node (lf 31859235469) (lf 15414400696350) (lf 31859235469) (lf 31859235469)) (node (lf 31867640517) (lf 8313701114325004) (lf 31867640517) (lf 31867640517)) (node (lf 29153899) (lf 8598067143015472) (lf 29153899) (lf 29153899))) (node (node (lf 9575653213215756) (lf 51199006) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 46489233) (lf 26875039796) (lf 46489233) (lf 46489233)) (node (lf 30253879953) (lf 6697969033705486) (lf 30253879953) (lf 30253879953)) (lf 29679209)) (node (node (lf 12803069781130) (lf 8458012553416720) (lf 12803069781130) (lf 12803069781130)) (node (lf 8809175004832922) (lf 52490312) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 31765017) (lf 12941583743014) (lf 31765017) (lf 31765017)) (lf 65918651))) (node (node (node (lf 3412485) (lf 212277) (lf 3412485) (lf 3412485)) (node (lf 5372024291182269986) (lf 34124359708) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14114132549) (lf 11014210853896) (lf 14114132549) (lf 14114132549)) (node (lf 27576901) (lf 6626366559638566) (lf 27576901) (lf 27576901))) (node (node (lf 4830535838627795972) (lf 197999) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14914708015) (lf 45116460) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853350202382) (lf 6696319497816076) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6561189211801688108) (lf 8386962519522364) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 7330463521249416) (lf 14045667956808) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 15449482771) (lf 17486992433204) (lf 15449482771) (lf 15449482771)) (node (lf 6128138514200037396) (lf 15964432289812) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 32409246417)) (node (node (lf 21381328527) (lf 32241629208) (lf 21381328527) (lf 21381328527)) (node (lf 17062196791) (lf 54063182) (lf 17062196791) (lf 17062196791)) (node (lf 128733) (lf 14317315465264) (lf 128733) (lf 128733)) (lf 51572699248))) (node (node (node (lf 51714693) (lf 209815) (lf 51714693) (lf 51714693)) (node (lf 8200149547) (lf 32243769372) (lf 8200149547) (lf 8200149547)) (node (lf 29180138121) (lf 6625950216243208) (lf 29180138121) (lf 29180138121)) (node (lf 64342693) (lf 6274935689863210) (lf 64342693) (lf 64342693))) (node (node (lf 10611335695) (lf 201607) (lf 10611335695) (lf 10611335695)) (node (lf 32124526251) (lf 14042147088430) (lf 32124526251) (lf 32124526251)) (node (lf 10892384785) (lf 6626775386841100) (lf 10892384785) (lf 10892384785)) (node (lf 122479) (lf 8601230923323460) (lf 122479) (lf 122479))) (node (node (lf 11422413333) (lf 16512031141904) (lf 11422413333) (lf 11422413333)) (node (lf 15717393957) (lf 16520352668726) (lf 15717393957) (lf 15717393957)) (node (lf 8600133718083732) (lf 7330463907602452) (lf 8600133718083732) (lf 8600133718083732)) (lf 65924851)) (node (node (lf 84643) (lf 14182424) (lf 84643) (lf 84643)) (node (lf 34275686063) (lf 14525078206472) (lf 34275686063) (lf 34275686063)) (node (lf 59095765) (lf 16792827258940) (lf 59095765) (lf 59095765)) (lf 211217))) (node (node (node (lf 70153) (lf 218447) (lf 70153) (lf 70153)) (node (lf 14645746213) (lf 17475986548766) (lf 14645746213) (lf 14645746213)) (node (lf 14651005509) (lf 8316449356544008) (lf 14651005509) (lf 14651005509)) (node (lf 119401) (lf 8316591358901290) (lf 119401) (lf 119401))) (node (node (lf 7259957204161670) (lf 26894700568) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8386960926004390) (lf 45674542) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105874121) (lf 8598474628040716) (lf 28105874121) (lf 28105874121)) (lf 34288819887)) (node (node (lf 9857674860046344) (lf 7893275889392656) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8202774059) (lf 7895892866672698) (lf 8202774059) (lf 8202774059)) (node (lf 126675) (lf 8317000722974740) (lf 126675) (lf 126675)) (lf 33354359)) (node (node (lf 85543) (lf 52465688) (lf 85543) (lf 85543)) (node (lf 104131) (lf 29973626916) (lf 104131) (lf 104131)) (node (lf 30257029793) (lf 6204153822991396) (lf 30257029793) (lf 30257029793)) (lf 210207)))) (node (node (node (node (lf 99973) (lf 203051) (lf 99973) (lf 99973)) (node (lf 46484105) (lf 13767268129820) (lf 46484105) (lf 46484105)) (node (lf 54366919) (lf 16243057796668) (lf 54366919) (lf 54366919)) (node (lf 124647) (lf 6909078220601380) (lf 124647) (lf 124647))) (node (node (lf 53287563) (lf 202083) (lf 53287563) (lf 53287563)) (node (lf 8316454742348940) (lf 34132786206) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 8318658068976836) (lf 12116139466764) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65919723) (lf 8601228238968880) (lf 65919723) (lf 65919723))) (node (node (lf 23794622093) (lf 45172268) (lf 23794622093) (lf 23794622093)) (node (lf 63267501) (lf 16520084232244) (lf 63267501) (lf 63267501)) (node (lf 8459670569719952) (lf 8316450161850382) (lf 8459670569719952) (lf 8459670569719952)) (lf 29679153)) (node (node (lf 9998691925767188) (lf 27418204176) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 96829) (lf 8459669873934412) (lf 96829) (lf 96829)) (node (lf 48733) (lf 12117486886954) (lf 48733) (lf 48733)) (lf 6885977045520137278))) (node (node (node (lf 5511685) (lf 210231) (lf 5511685) (lf 5511685)) (node (lf 23533541003) (lf 52465692) (lf 23533541003) (lf 23533541003)) (node (lf 14114132489) (lf 6202638236395528) (lf 14114132489) (lf 14114132489)) (node (lf 28625445) (lf 8315628749348902) (lf 28625445) (lf 28625445))) (node (node (lf 23257750149) (lf 209263) (lf 23257750149) (lf 23257750149)) (node (lf 14910510631) (lf 27425544236) (lf 14910510631) (lf 14910510631)) (node (lf 28105870991) (lf 8385169370662924) (lf 28105870991) (lf 28105870991)) (node (lf 32408721069) (lf 8387374836385852) (lf 32408721069) (lf 32408721069))) (node (node (lf 75283) (lf 53577292) (lf 75283) (lf 75283)) (node (lf 5516420955041973266) (lf 13768878748726) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32941388501) (lf 6203739358644244) (lf 32941388501) (lf 32941388501)) (lf 32408720049)) (node (node (lf 7824008820896910) (lf 21220572184) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17062194735) (lf 32267886676) (lf 17062194735) (lf 17062194735)) (node (lf 108235) (lf 16791216646192) (lf 108235) (lf 108235)) (lf 201607))) (node (node (node (lf 6907426824589445) (lf 202053) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6051088909) (lf 66649116) (lf 6051088909) (lf 6051088909)) (node (lf 8177644761352328) (lf 7329775102217224) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29151847) (lf 8174891796815914) (lf 29151847) (lf 29151847))) (node (node (lf 21378702987) (lf 215423) (lf 21378702987) (lf 21378702987)) (node (lf 32124526223) (lf 23385368622) (lf 32124526223) (lf 32124526223)) (node (lf 15192072783) (lf 8315625259687948) (lf 15192072783) (lf 15192072783)) (lf 17074804303)) (node (node (lf 28493292676) (lf 14038120544272) (lf 28493292676) (lf 28493292676)) (node (lf 15719492117) (lf 17483234322486) (lf 15719492117) (lf 15719492117)) (node (lf 45591) (lf 6626913899537428) (lf 45591) (lf 45591)) (lf 125557)) (node (node (lf 84517) (lf 27669325848) (lf 84517) (lf 84517)) (node (lf 50166433) (lf 15352396292104) (lf 50166433) (lf 50166433)) (node (lf 49759) (lf 16243339876414) (lf 49759) (lf 49759)) (lf 210195))) (node (node (node (lf 9293625257364484) (lf 214357) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 31856089771) (lf 15414394383390) (lf 31856089771) (lf 31856089771)) (node (lf 5984022775292528652) (lf 7331836686534664) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12674634408839240) (lf 8601227433662506) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 74257) (lf 34142485528) (lf 74257) (lf 74257)) (node (lf 8386960790473870) (lf 27669326900) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 30253883081) (lf 6624851509913614) (lf 30253883081) (lf 30253883081)) (lf 34288291535)) (node (node (lf 19253271209992) (lf 19341535248) (lf 19253271209992) (lf 19253271209992)) (node (lf 25685227179) (lf 15418158792762) (lf 25685227179) (lf 25685227179)) (node (lf 102039) (lf 12116681580580) (lf 102039) (lf 102039)) (lf 66973427)) (node (node (lf 10351222038742022) (lf 28485658648) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5840188786643076100) (lf 28369829950) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15491736383648) (lf 7330053738222628) (lf 15491736383648) (lf 15491736383648)) (lf 218399))))) (node (node (node (node (node (lf 9733) (lf 204069) (lf 9733) (lf 9733)) (node (lf 46485157) (lf 62971928) (lf 46485157) (lf 46485157)) (node (lf 30791799493) (lf 14525085546532) (lf 30791799493) (lf 30791799493)) (node (lf 58981) (lf 6274934884556836) (lf 58981) (lf 58981))) (node (node (lf 38081157) (lf 217431) (lf 38081157) (lf 38081157)) (node (lf 31859235499) (lf 25005945886) (lf 31859235499) (lf 31859235499)) (node (lf 27567950477) (lf 8599298724896776) (lf 27567950477) (lf 27567950477)) (node (lf 61198025) (lf 6909079831214128) (lf 61198025) (lf 61198025))) (node (node (lf 10876100105) (lf 28505319452) (lf 10876100105) (lf 10876100105)) (node (lf 20897309677584) (lf 14181197182004) (lf 20897309677584) (lf 20897309677584)) (node (lf 30253882057) (lf 13078212672526) (lf 30253882057) (lf 30253882057)) (lf 8460704723606702)) (node (node (lf 8140299) (lf 19358836752) (lf 8140299) (lf 8140299)) (node (lf 25684698795) (lf 34140126266) (lf 25684698795) (lf 25684698795)) (node (lf 31765077) (lf 14315704852516) (lf 31765077) (lf 31765077)) (lf 13237654830239832))) (node (node (node (lf 75403) (lf 201009) (lf 75403) (lf 75403)) (node (lf 119473) (lf 14182428) (lf 119473) (lf 119473)) (node (lf 8106588688450694) (lf 16385215355964) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 124611) (lf 8597928093448228) (lf 124611) (lf 124611))) (node (node (lf 53302923) (lf 202089) (lf 53302923) (lf 53302923)) (node (lf 8468586027) (lf 14041878652972) (lf 8468586027) (lf 8468586027)) (node (lf 8318658068973708) (lf 16239308101644) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62772907) (lf 8316592432643122) (lf 62772907) (lf 62772907))) (node (node (lf 21647137417) (lf 26659) (lf 21647137417) (lf 21647137417)) (node (lf 123569) (lf 27680349236) (lf 123569) (lf 123569)) (node (lf 42515) (lf 11703824700436) (lf 42515) (lf 42515)) (lf 29678129)) (node (node (lf 10069198377858070) (lf 30102568976) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 11122461266434076) (lf 53538892) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 48667) (lf 16240655521834) (lf 48667) (lf 48667)) (lf 17557083503806))) (node (node (node (lf 18106885) (lf 212283) (lf 18106885) (lf 18106885)) (node (lf 6556273527833738) (lf 53516316) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 31325523653) (lf 11428943645704) (lf 31325523653) (lf 31325523653)) (node (lf 64344805) (lf 6909078489036838) (lf 64344805) (lf 64344805))) (node (node (lf 14038137640068) (lf 203659) (lf 14038137640068) (lf 14038137640068)) (node (lf 14914706983) (lf 15416279744556) (lf 14914706983) (lf 14914706983)) (node (lf 7825252091006094) (lf 6626363069977612) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31869737645) (lf 8599305704218684) (lf 31869737645) (lf 31869737645))) (node (node (lf 47000211) (lf 16522790363232) (lf 47000211) (lf 47000211)) (node (lf 32527697042) (lf 17479744648246) (lf 32527697042) (lf 32527697042)) (node (lf 29718055573) (lf 8596276678510612) (lf 29718055573) (lf 29718055573)) (lf 16593398636720)) (node (node (lf 59064991) (lf 41434136) (lf 59064991) (lf 59064991)) (node (lf 50165423) (lf 32271032416) (lf 50165423) (lf 50165423)) (node (lf 8811378329097370) (lf 16791485081650) (lf 8811378329097370) (lf 8811378329097370)) (lf 201993))) (node (node (node (lf 37556871) (lf 214345) (lf 37556871) (lf 37556871)) (node (lf 8200149541) (lf 12803044304926) (lf 8200149541) (lf 8200149541)) (node (lf 54368971) (lf 6626912288924680) (lf 54368971) (lf 54368971)) (node (lf 61197991) (lf 8315766725174314) (lf 61197991) (lf 61197991))) (node (node (lf 27821153927) (lf 11979104214032) (lf 27821153927) (lf 27821153927)) (node (lf 32128196267) (lf 27694505006) (lf 32128196267) (lf 32128196267)) (node (lf 15192072781) (lf 6909074999375884) (lf 15192072781) (lf 15192072781)) (lf 6597710796859939886)) (node (node (lf 8139287) (lf 10877018323984) (lf 8139287) (lf 8139287)) (node (lf 15988452903) (lf 61494) (lf 15988452903) (lf 15988452903)) (node (lf 60951) (lf 8175713477752852) (lf 60951) (lf 60951)) (lf 64349412)) (node (node (lf 10280714512909316) (lf 30089964568) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 96929) (lf 15349712975884) (lf 96929) (lf 96929)) (node (lf 114383) (lf 16795511613520) (lf 114383) (lf 114383)) (lf 214297)))) (node (node (node (node (lf 9739) (lf 200999) (lf 9739) (lf 9739)) (node (lf 90791) (lf 21220572188) (lf 90791) (lf 90791)) (node (lf 30791797381) (lf 15349719791654) (lf 30791797381) (lf 30791797381)) (node (lf 6381115388755739682) (lf 8174890991509540) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 71179) (lf 211297) (lf 71179) (lf 71179)) (node (lf 25412586125) (lf 7895889108576286) (lf 25412586125) (lf 25412586125)) (node (lf 31867642573) (lf 6624438924614668) (lf 31867642573) (lf 31867642573)) (node (lf 63296201) (lf 8386823469955120) (lf 63296201) (lf 63296201))) (node (node (lf 10884489741) (lf 14044987168798) (lf 10884489741) (lf 10884489741)) (node (lf 20905766180880) (lf 14045636759604) (lf 20905766180880) (lf 20905766180880)) (node (lf 30253882001) (lf 6626363338413070) (lf 30253882001) (lf 30253882001)) (lf 29679213)) (node (node (lf 49102491) (lf 37776400) (lf 49102491) (lf 49102491)) (node (lf 33737762475) (lf 30117249096) (lf 33737762475) (lf 33737762475)) (node (lf 25473561) (lf 16789606033444) (lf 25473561) (lf 25473561)) (lf 66975467))) (node (node (node (lf 99987) (lf 199987) (lf 99987) (lf 99987)) (node (lf 7931189803) (lf 32241641500) (lf 7931189803) (lf 7931189803)) (node (lf 9816541705) (lf 6905775927597064) (lf 9816541705) (lf 9816541705)) (node (lf 117349) (lf 8390120394250276) (lf 117349) (lf 117349))) (node (node (lf 10346570253) (lf 200045) (lf 10346570253) (lf 10346570253)) (node (lf 6589009423) (lf 15416273431596) (lf 6589009423) (lf 6589009423)) (node (lf 6020121941324106766) (lf 6203738284902412) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 14657821229) (lf 7331431348993084) (lf 14657821229) (lf 14657821229))) (node (node (lf 28093784717) (lf 99894) (lf 28093784717) (lf 28093784717)) (node (lf 7933291059) (lf 55617588) (lf 7933291059) (lf 7933291059)) (node (lf 108179) (lf 13078214245396) (lf 108179) (lf 108179)) (lf 15194169905)) (node (node (lf 21650814607) (lf 37810192) (lf 21650814607) (lf 21650814607)) (node (lf 97855) (lf 16520354783310) (lf 97855) (lf 97855)) (node (lf 38427) (lf 12942925920304) (lf 38427) (lf 38427)) (lf 33354337))) (node (node (node (lf 51712645) (lf 201023) (lf 51712645) (lf 51712645)) (node (lf 8245948290253962) (lf 55617564) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 28104297097) (lf 13078211099656) (lf 28104297097) (lf 28104297097)) (node (lf 62245573) (lf 8386822127777830) (lf 62245573) (lf 62245573))) (node (node (lf 14041896524420) (lf 215971) (lf 14041896524420) (lf 14041896524420)) (node (lf 23802500775) (lf 45150252) (lf 23802500775) (lf 23802500775)) (node (lf 10892384841) (lf 8385581687526412) (lf 10892384841) (lf 10892384841)) (node (lf 16524545464492) (lf 8390123615475772) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 11415071251) (lf 99960) (lf 11415071251) (lf 11415071251)) (node (lf 8201201173) (lf 16520084232246) (lf 8201201173) (lf 8201201173)) (node (lf 7755433910044820) (lf 6626364143719444) (lf 7755433910044820) (lf 7755433910044820)) (lf 64875251)) (node (node (lf 20003) (lf 45111320) (lf 20003) (lf 20003)) (node (lf 66944687) (lf 62976112) (lf 66944687) (lf 66944687)) (node (lf 24422989) (lf 15968193531964) (lf 24422989) (lf 24422989)) (lf 199949))) (node (node (node (lf 52240007) (lf 210255) (lf 52240007) (lf 52240007)) (node (lf 14645748269) (lf 16513910204446) (lf 14645748269) (lf 14645748269)) (node (lf 8247326714725514) (lf 6909074462504968) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 64868007) (lf 8175716430542890) (lf 64868007) (lf 64868007))) (node (node (lf 27829026447) (lf 51191824) (lf 27829026447) (lf 27829026447)) (node (lf 32123997839) (lf 16516059815982) (lf 32123997839) (lf 32123997839)) (node (lf 13040390673) (lf 8386818638116876) (lf 13040390673) (lf 13040390673)) (lf 32409243343)) (node (node (lf 41758343) (lf 11839108831248) (lf 41758343) (lf 41758343)) (node (lf 95803) (lf 8950599403475002) (lf 95803) (lf 95803)) (node (lf 111303) (lf 8316588406111252) (lf 111303) (lf 111303)) (lf 64342228)) (node (node (lf 60119717) (lf 48788504) (lf 60119717) (lf 60119717)) (node (lf 36419) (lf 14525081352212) (lf 36419) (lf 36419)) (node (lf 25475665) (lf 5992772710976548) (lf 25475665) (lf 25475665)) (lf 212253)))) (node (node (node (node (lf 71301) (lf 208167) (lf 71301) (lf 71301)) (node (lf 119463) (lf 14179318126620) (lf 119463) (lf 119463)) (node (lf 101959) (lf 15349722413104) (lf 101959) (lf 101959)) (node (lf 117443) (lf 8315765919867940) (lf 117443) (lf 117443))) (node (node (lf 37558923) (lf 221537) (lf 37558923) (lf 37558923)) (node (lf 6626779844921484) (lf 30106239006) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 29715958413) (lf 11291505739788) (lf 29715958413) (lf 29715958413)) (node (lf 28628523) (lf 8319478382252080) (lf 28628523) (lf 28628523))) (node (node (lf 9575653213215752) (lf 14041878648867) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 63267503) (lf 52465716) (lf 63267503) (lf 63267503)) (node (lf 32401363601) (lf 6909075267811342) (lf 32401363601) (lf 32401363601)) (lf 15195755089)) (node (node (lf 8194894349) (lf 26881331216) (lf 8194894349) (lf 8194894349)) (node (lf 8809175004828826) (lf 34143796296) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 59093717) (lf 13079022697510) (lf 59093717) (lf 59093717)) (lf 17488499299514))) (node (node (node (lf 5509637) (lf 214325) (lf 5509637) (lf 5509637)) (node (lf 5372023466279846922) (lf 27676) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10890807817) (lf 6624438387743752) (lf 10890807817) (lf 10890807817)) (node (lf 27576869) (lf 6274935152992294) (lf 27576869) (lf 27576869))) (node (node (lf 4830535840238408708) (lf 201071) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14911036943) (lf 25009615916) (lf 14911036943) (lf 14911036943)) (node (lf 32132931275) (lf 6907425731921932) (lf 32132931275) (lf 32132931275)) (node (lf 12814616116631596) (lf 7331843665856572) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7330465535302796) (lf 14595423774792) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 5514450355327091730) (lf 61492) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6128983214411523092) (lf 16239310198804) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 32409246385)) (node (node (lf 25677346447) (lf 31471640) (lf 25677346447) (lf 25677346447)) (node (lf 8471207455) (lf 34145369166) (lf 8471207455) (lf 8471207455)) (node (lf 113307) (lf 15966582919216) (lf 113307) (lf 113307)) (lf 197891))) (node (node (node (lf 43330181) (lf 222127) (lf 43330181) (lf 43330181)) (node (lf 6588487181) (lf 62971932) (lf 6588487181) (lf 6588487181)) (node (lf 8177645701663940) (lf 6907425195051016) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 60132005) (lf 6626779413372970) (lf 60132005) (lf 60132005))) (node (node (lf 10615529999) (lf 213919) (lf 10615529999) (lf 10615529999)) (node (lf 25682075303) (lf 14179586566190) (lf 25682075303) (lf 25682075303)) (node (lf 13040393801) (lf 6697144131543052) (lf 13040393801) (lf 13040393801)) (node (lf 17075330639) (lf 8601235755161704) (lf 17075330639) (lf 17075330639))) (node (node (lf 11422415381) (lf 37761040) (lf 11422415381) (lf 11422415381)) (node (lf 15717393941) (lf 54041654) (lf 15717393941) (lf 15717393941)) (node (lf 48729) (lf 8174888844025876) (lf 48729) (lf 48729)) (lf 64874163)) (node (node (lf 85667) (lf 24979728408) (lf 85667) (lf 85667)) (node (lf 34275686047) (lf 15349711927304) (lf 34275686047) (lf 34275686047)) (node (lf 59095757) (lf 13494560786494) (lf 59095757) (lf 59095757)) (lf 215313))) (node (node (node (lf 9804456457) (lf 221519) (lf 9804456457) (lf 9804456457)) (node (lf 14641547789) (lf 12803044305950) (lf 14641547789) (lf 14641547789)) (node (lf 10891856397) (lf 8386818101245960) (lf 10891856397) (lf 10891856397)) (node (lf 16270021193) (lf 8317828309491754) (lf 16270021193) (lf 16270021193))) (node (node (lf 7259959083474570) (lf 27431573528) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8385998717799566) (lf 34136980526) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 30253883085) (lf 8319473550413836) (lf 30253883085) (lf 30253883085)) (lf 32409231023)) (node (node (lf 19253271211028) (lf 8456225847008272) (lf 19253271211028) (lf 19253271211028)) (node (lf 8471209515) (lf 14593525065786) (lf 8471209515) (lf 8471209515)) (node (lf 108183) (lf 8319474624155668) (lf 108183) (lf 108183)) (lf 31780407)) (node (node (lf 10347922430116870) (lf 53516312) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 100933) (lf 29975199786) (lf 100933) (lf 100933)) (node (lf 30255981217) (lf 6274522567693348) (lf 30255981217) (lf 30255981217)) (lf 213279)))) (node (node (node (node (lf 71303) (lf 204075) (lf 71303) (lf 71303)) (node (lf 84617) (lf 14042147085340) (lf 84617) (lf 84617)) (node (lf 60658375) (lf 16246165788732) (lf 60658375) (lf 60658375)) (node (lf 118467) (lf 7331290688813092) (lf 118467) (lf 118467))) (node (node (lf 40705675) (lf 207203) (lf 40705675) (lf 40705675)) (node (lf 8316454338906252) (lf 11980288056364) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 7754883078391948) (lf 12253578421260) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62248651) (lf 6697973865543730) (lf 62248651) (lf 62248651))) (node (node (lf 28089589389) (lf 51206188) (lf 28089589389) (lf 28089589389)) (node (lf 46488209) (lf 27411912756) (lf 46488209) (lf 46488209)) (node (lf 8459670569717904) (lf 8386818906552334) (lf 8459670569717904) (lf 8459670569717904)) (lf 29678185)) (node (node (lf 9998691925767180) (lf 8458424870280208) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8202775085) (lf 30118297676) (lf 8202775085) (lf 8202775085)) (node (lf 47699) (lf 12942120613930) (lf 47699) (lf 47699)) (lf 34291445487))) (node (node (node (lf 9705989) (lf 213303) (lf 9705989) (lf 9705989)) (node (lf 25144153739) (lf 14183613110300) (lf 25144153739) (lf 25144153739)) (node (lf 5912387943877872708) (lf 6624850704607240) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 30722629) (lf 8597103728156710) (lf 30722629) (lf 30722629))) (node (node (lf 27552717445) (lf 218023) (lf 27552717445) (lf 27552717445)) (node (lf 8468059663) (lf 27693980716) (lf 8468059663) (lf 8468059663)) (node (lf 32132931215) (lf 8596275604768780) (lf 32132931215) (lf 32132931215)) (node (lf 31871310509) (lf 8598481070491708) (lf 31871310509) (lf 31871310509))) (node (node (lf 13380115) (lf 54085198) (lf 13380115) (lf 13380115)) (node (lf 5516420955310408722) (lf 15418152481846) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 29719112341) (lf 6274108103346196) (lf 29719112341) (lf 29719112341)) (lf 32407659185)) (node (node (lf 7824008820894862) (lf 12803044293656) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17062194719) (lf 55636052) (lf 17062194719) (lf 17062194719)) (node (lf 128723) (lf 12943194355762) (lf 128723) (lf 128723)) (lf 203659))) (node (node (node (lf 69127) (lf 206149) (lf 69127) (lf 69127)) (node (lf 14641550885) (lf 11840970053662) (lf 14641550885) (lf 14641550885)) (node (lf 8177645701663880) (lf 6626362533106696) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 27577895) (lf 8315629286219818) (lf 27577895) (lf 27577895))) (node (node (lf 23526186635) (lf 203137) (lf 23526186635) (lf 23526186635)) (node (lf 25681548967) (lf 45639726) (lf 25681548967) (lf 25681548967)) (node (lf 13040393745) (lf 8597100238495756) (lf 13040393745) (lf 13040393745)) (lf 17074789935)) (node (node (lf 55650962) (lf 14175560022032) (lf 55650962) (lf 55650962)) (node (lf 15717386773) (lf 30096277558) (lf 15717386773) (lf 15717386773)) (node (lf 42567) (lf 8597238751192084) (lf 42567) (lf 42567)) (lf 16271059509)) (node (node (lf 7125355013) (lf 32241641496) (lf 7125355013) (lf 7125355013)) (node (lf 97969) (lf 29972568076) (lf 97969) (lf 97969)) (node (lf 48719) (lf 16380778830910) (lf 48719) (lf 48719)) (lf 198933))) (node (node (node (lf 9293625259201030) (lf 218453) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 25412589221) (lf 21237885982) (lf 25412589221) (lf 25412589221)) (node (lf 5984586550283113484) (lf 8176261622958088) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12674635349150792) (lf 6626917657633840) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 2285640201) (lf 26213891100) (lf 2285640201) (lf 2285640201)) (node (lf 90673) (lf 32241642548) (lf 90673) (lf 90673)) (node (lf 32401366729) (lf 6695220254615566) (lf 32401366729) (lf 32401366729)) (lf 34288291503)) (node (node (lf 79387) (lf 12801165256720) (lf 79387) (lf 79387)) (node (lf 25416263339) (lf 30113579066) (lf 25416263339) (lf 25416263339)) (node (lf 126615) (lf 12254120535076) (lf 126615) (lf 126615)) (lf 66973415)) (node (node (lf 5299825684776764422) (lf 55617560) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5840189336398889988) (lf 29982015556) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 15491736379552) (lf 8174478674646052) (lf 15491736379552) (lf 15491736379552)) (lf 220447))))) (node (node (node (node (node (lf 5639) (lf 207141) (lf 5639) (lf 5639)) (node (lf 85669) (lf 61464) (lf 85669) (lf 85669)) (node (lf 28641168005) (lf 15349719267364) (lf 28641168005) (lf 28641168005)) (node (lf 54887) (lf 6626778608066596) (lf 54887) (lf 54887))) (node (node (lf 52761221) (lf 221527) (lf 52761221) (lf 52761221)) (node (lf 31855040141) (lf 26885001246) (lf 31855040141) (lf 31855040141)) (node (lf 31863445133) (lf 8319473013542920) (lf 31863445133) (lf 31863445133)) (node (lf 32407669449) (lf 7331292299425840) (lf 32407669449) (lf 32407669449))) (node (node (lf 10884489743) (lf 83484) (lf 10884489743) (lf 10884489743)) (node (lf 20905766181932) (lf 16517668303924) (lf 20905766181932) (lf 20905766181932)) (node (lf 32401365705) (lf 14315163262990) (lf 32401365705) (lf 32401365705)) (lf 8953285932850350)) (node (node (lf 15482395) (lf 37775376) (lf 15482395) (lf 15482395)) (node (lf 25684694683) (lf 27432884296) (lf 25684694683) (lf 25684694683)) (node (lf 23374361) (lf 15964972306468) (lf 23374361) (lf 23374361)) (lf 128635))) (node (node (node (lf 83595) (lf 203057) (lf 83595) (lf 83595)) (node (lf 119433) (lf 24979728412) (lf 119433) (lf 119433)) (node (lf 102985) (lf 16795921606716) (lf 102985) (lf 102985)) (node (lf 124579) (lf 8316590553594916) (lf 124579) (lf 124579))) (node (node (lf 72205) (lf 207209) (lf 72205) (lf 72205)) (node (lf 6589011471) (lf 16515789252652) (lf 6589011471) (lf 6589011471)) (node (lf 106063) (lf 16789063919628) (lf 106063) (lf 106063)) (node (lf 65918635) (lf 8317004749506610) (lf 65918635) (lf 65918635))) (node (node (lf 23794621065) (lf 83508) (lf 23794621065) (lf 23794621065)) (node (lf 63267473) (lf 54041652) (lf 63267473) (lf 63267473)) (node (lf 109267) (lf 12116141563924) (lf 109267) (lf 109267)) (lf 15195218481)) (node (node (lf 10069198377858062) (lf 16512033284112) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 21723557161004) (lf 34144844876) (lf 21723557161004) (lf 21723557161004)) (node (lf 42571) (lf 16378094476330) (lf 42571) (lf 42571)) (lf 17556546632894))) (node (node (node (lf 37032581) (lf 219451) (lf 37032581) (lf 37032581)) (node (lf 8245948290520738) (lf 16520352668700) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28104298121) (lf 11703821554696) (lf 28104298121) (lf 28104298121)) (node (lf 61196997) (lf 7331290957248550) (lf 61196997) (lf 61196997))) (node (node (lf 7189451020506244) (lf 211321) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14910508559) (lf 30109909036) (lf 14910508559) (lf 14910508559)) (node (lf 8389164252632206) (lf 6696731814679564) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16524545476812) (lf 8319479992864828) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 47001235) (lf 58803808) (lf 47001235) (lf 47001235)) (node (lf 16655124874386) (lf 16519547359286) (lf 16655124874386) (lf 16655124874386)) (node (lf 32941386389) (lf 6626089265810452) (lf 32941386389) (lf 32941386389)) (lf 16593130201264)) (node (node (lf 59064977) (lf 17475986537496) (lf 59064977) (lf 59064977)) (node (lf 50165407) (lf 58781792) (lf 50165407) (lf 50165407)) (node (lf 25475669) (lf 13081975487548) (lf 25475669) (lf 25475669)) (lf 206089))) (node (node (node (lf 52236935) (lf 216393) (lf 52236935) (lf 52236935)) (node (lf 6588484109) (lf 13765120649246) (lf 6588484109) (lf 6588484109)) (node (lf 61709003) (lf 7330599735944200) (lf 61709003) (lf 61709003)) (node (lf 64872167) (lf 6697972791801898) (lf 64872167) (lf 64872167))) (node (node (lf 23529857679) (lf 13770105589776) (lf 23529857679) (lf 23529857679)) (node (lf 32123999887) (lf 28499814446) (lf 32123999887) (lf 32123999887)) (node (lf 13040392721) (lf 7331287467587596) (lf 13040392721) (lf 13040392721)) (lf 34288819947)) (node (node (lf 14430743) (lf 21244165136) (lf 14430743) (lf 14430743)) (node (lf 10915272581735446) (lf 66649142) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6165082517612825622) (lf 8316450967156756) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64349396)) (node (node (lf 10280715586651140) (lf 27672) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 90785) (lf 14525079779342) (lf 90785) (lf 90785)) (node (lf 130783) (lf 16248977021032) (lf 130783) (lf 130783)) (lf 217369)))) (node (node (node (node (lf 34315) (lf 202023) (lf 34315) (lf 34315)) (node (lf 46485129) (lf 14039999593500) (lf 46485129) (lf 46485129)) (node (lf 8036082504795268) (lf 15348110221354) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118501) (lf 8315628480913444) (lf 118501) (lf 118501))) (node (node (lf 3938827) (lf 213345) (lf 3938827) (lf 3938827)) (node (lf 31859235493) (lf 28495620126) (lf 31859235493) (lf 31859235493)) (node (lf 29717011085) (lf 11015017211916) (lf 29717011085) (lf 29717011085)) (node (lf 16524007557320) (lf 8597929704060976) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 10884489737) (lf 14594742986782) (lf 10884489737) (lf 10884489737)) (node (lf 23802501777) (lf 14183076237364) (lf 23802501777) (lf 23802501777)) (node (lf 32401365649) (lf 6626775655276558) (lf 32401365649) (lf 32401365649)) (lf 15195757137)) (node (node (lf 49100435) (lf 17474107501584) (lf 49100435) (lf 49100435)) (node (lf 6697975103968410) (lf 16519549476936) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 31765065) (lf 11704633152550) (lf 31765065) (lf 31765065)) (lf 66975419))) (node (node (node (lf 6836920372497540) (lf 202035) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6320051723) (lf 31483932) (lf 6320051723) (lf 6320051723)) (node (lf 10890808841) (lf 7327988395808776) (lf 10890808841) (lf 10890808841)) (node (lf 28627557) (lf 8601226628356132) (lf 28627557) (lf 28627557))) (node (node (lf 10346576397) (lf 203117) (lf 10346576397) (lf 10346576397)) (node (lf 14911036967) (lf 16515789253676) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853485732878) (lf 6274107029604364) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195216429) (lf 8175856285416508) (lf 15195216429) (lf 15195216429))) (node (node (lf 28093784713) (lf 48842298) (lf 28093784713) (lf 28093784713)) (node (lf 15449483827) (lf 58769460) (lf 15449483827) (lf 15449483827)) (node (lf 109141) (lf 13490531108884) (lf 109141) (lf 109141)) (lf 29663793)) (node (node (lf 21650812559) (lf 34129116176) (lf 21650812559) (lf 21650812559)) (node (lf 8471211567) (lf 32266313806) (lf 8471211567) (lf 8471211567)) (node (lf 6237280849675981850) (lf 13080364874800) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33350241))) (node (node (node (lf 39131781) (lf 203071) (lf 39131781) (lf 39131781)) (node (lf 88621) (lf 16522768597020) (lf 88621) (lf 88621)) (node (lf 31329718981) (lf 13490527963144) (lf 31329718981) (lf 31329718981)) (node (lf 62245541) (lf 8597928361883686) (lf 62245541) (lf 62245541))) (node (node (lf 73231) (lf 221561) (lf 73231) (lf 73231)) (node (lf 25682075307) (lf 34136456236) (lf 25682075307) (lf 25682075307)) (node (lf 13040393805) (lf 8596687921632268) (lf 13040393805) (lf 13040393805)) (node (lf 16317982808236) (lf 8601229849581628) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7121154581) (lf 66684542) (lf 7121154581) (lf 7121154581)) (node (lf 15719492147) (lf 53516342) (lf 15719492147) (lf 15719492147)) (node (lf 8600134121530516) (lf 8315214016566292) (lf 8600134121530516) (lf 8600134121530516)) (lf 65923827)) (node (node (lf 22051) (lf 23367539736) (lf 22051) (lf 22051)) (node (lf 66944671) (lf 34154282096) (lf 66944671) (lf 66944671)) (node (lf 24422941) (lf 16243071440956) (lf 24422941) (lf 24422941)) (lf 203021))) (node (node (node (lf 43855495) (lf 215375) (lf 43855495) (lf 43855495)) (node (lf 14642600461) (lf 21237884958) (lf 14642600461) (lf 14642600461)) (node (lf 105037) (lf 7331286930716680) (lf 105037) (lf 105037)) (node (lf 60657319) (lf 8316453919946794) (lf 60657319) (lf 60657319))) (node (node (lf 6132957785691270) (lf 51132440) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32128196239) (lf 32257925166) (lf 32128196239) (lf 32128196239)) (node (lf 15187874321) (lf 8597924872222732) (lf 15187874321) (lf 15187874321)) (lf 32409243311)) (node (node (lf 21246059654) (lf 23123220496) (lf 21246059654) (lf 21246059654)) (node (lf 8471737907) (lf 27429214266) (lf 8471737907) (lf 8471737907)) (node (lf 126681) (lf 8598063384919060) (lf 126681) (lf 126681)) (lf 126583)) (node (node (lf 60115589) (lf 17479744648216) (lf 60115589) (lf 60115589)) (node (lf 101059) (lf 15349715073044) (lf 101059) (lf 101059)) (node (lf 12391577405141072) (lf 6203878945082404) (lf 12391577405141072) (lf 12391577405141072)) (lf 215325)))) (node (node (node (node (lf 75397) (lf 197931) (lf 75397) (lf 75397)) (node (lf 61165193) (lf 45111324) (lf 61165193) (lf 61165193)) (node (lf 20746823) (lf 16247773255728) (lf 20746823) (lf 20746823)) (node (lf 117411) (lf 8597240898675748) (lf 117411) (lf 117411))) (node (node (lf 40704651) (lf 197987) (lf 40704651) (lf 40704651)) (node (lf 8316454742348964) (lf 32253730846) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 31863442061) (lf 11428944694284) (lf 31863442061) (lf 31863442061)) (node (lf 29152811) (lf 8389847126954032) (lf 29152811) (lf 29152811))) (node (node (lf 19499129481) (lf 14041901471788) (lf 19499129481) (lf 19499129481)) (node (lf 32392961681) (lf 17481623703604) (lf 32392961681) (lf 32392961681)) (node (lf 32405562001) (lf 7331287736023054) (lf 32405562001) (lf 32405562001)) (lf 15195755057)) (node (node (lf 9996488740972556) (lf 8458287431325712) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8809037429298330) (lf 27702369356) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 56994505) (lf 14315973287974) (lf 56994505) (lf 56994505)) (lf 130687))) (node (node (node (lf 9703941) (lf 219445) (lf 9703941) (lf 9703941)) (node (lf 5372024291182003210) (lf 48788508) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 11964549641) (lf 7328125834763272) (lf 11964549641) (lf 11964549641)) (node (lf 30726757) (lf 6626778876502054) (lf 30726757) (lf 30726757))) (node (node (lf 23257750155) (lf 203119) (lf 23257750155) (lf 23257750155)) (node (lf 8468059687) (lf 26888671276) (lf 8468059687) (lf 8468059687)) (node (lf 28105873039) (lf 8174063136557068) (lf 28105873039) (lf 28105873039)) (node (lf 12814822677714988) (lf 8176268602279996) (lf 12814822677714988) (lf 12814822677714988))) (node (node (lf 7330465535302792) (lf 52528712) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 5516420955310679586) (lf 34124394548) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6128982939130169364) (lf 16789066016788) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 32409244369)) (node (node (lf 25677344399) (lf 14360) (lf 25677344399) (lf 25677344399)) (node (lf 17062196767) (lf 30120394836) (lf 17062196767) (lf 17062196767)) (node (lf 114379) (lf 16241460828208) (lf 114379) (lf 114379)) (lf 199555))) (node (node (node (lf 51718789) (lf 198981) (lf 51718789) (lf 51718789)) (node (lf 14642600491) (lf 17486992433180) (lf 14642600491) (lf 14642600491)) (node (lf 7614145052117128) (lf 7329637663262728) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8601235784829092) (lf 6697148158074922) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 10615537167) (lf 210303) (lf 10615537167) (lf 10615537167)) (node (lf 23802498703) (lf 14591904999470) (lf 23802498703) (lf 23802498703)) (node (lf 15187877449) (lf 7330462833860620) (lf 15187877449) (lf 15187877449)) (lf 17075330607)) (node (node (lf 4974933053048890372) (lf 10877012555792) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8201194005) (lf 15421642156086) (lf 8201194005) (lf 8201194005)) (node (lf 45639) (lf 8315626333429780) (lf 45639) (lf 45639)) (lf 65922739)) (node (node (lf 87715) (lf 26862446616) (lf 87715) (lf 87715)) (node (lf 34275679903) (lf 13074975980552) (lf 34275679903) (lf 34275679903)) (node (lf 58043085) (lf 14319194513470) (lf 58043085) (lf 58043085)) (lf 216337))) (node (node (node (lf 9290325648739332) (lf 211285) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14645746189) (lf 13765120650270) (lf 14645746189) (lf 14645746189)) (node (lf 14649952781) (lf 8597924335351816) (lf 14649952781) (lf 14649952781)) (node (lf 12674635349150820) (lf 8319477576945706) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 7259959083474566) (lf 28505319448) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8386960926004366) (lf 26862447668) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 32401366733) (lf 8390117173024780) (lf 32401366733) (lf 32401366733)) (lf 34288293583)) (node (node (lf 9857674860046344) (lf 11976547785744) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5660817894048293914) (lf 28502960186) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126687) (lf 11429486808100) (lf 126687) (lf 126687)) (lf 31254071)) (node (node (lf 10351222040579618) (lf 54041624) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 11428729413) (lf 29976772656) (lf 11428729413) (lf 11428729413)) (node (lf 15491736383696) (lf 6626366291203108) (lf 15491736383696) (lf 15491736383696)) (lf 215327)))) (node (node (node (node (lf 75399) (lf 208171) (lf 75399) (lf 75399)) (node (lf 119461) (lf 14591904996380) (lf 119461) (lf 119461)) (node (lf 52792967) (lf 16243057802812) (lf 52792967) (lf 52792967)) (node (lf 124651) (lf 8175715625236516) (lf 124651) (lf 124651))) (node (node (lf 44899979) (lf 209251) (lf 44899979) (lf 44899979)) (node (lf 8316454742345868) (lf 7189592200469548) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8317833031813260) (lf 12940773193740) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62248619) (lf 8175717504284722) (lf 62248619) (lf 62248619))) (node (node (lf 21647138441) (lf 14179608861742) (lf 21647138441) (lf 21647138441)) (node (lf 63267501) (lf 53516340) (lf 63267501) (lf 63267501)) (node (lf 8459670569193616) (lf 8597925140658190) (lf 8459670569193616) (lf 8459670569193616)) (lf 15195230801)) (node (node (lf 9998691925764108) (lf 27686640656) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8202775069) (lf 16520086347852) (lf 8202775069) (lf 8202775069)) (node (lf 47691) (lf 13079559568426) (lf 47691) (lf 47691)) (lf 34291441343))) (node (node (node (lf 18094597) (lf 214327) (lf 18094597) (lf 18094597)) (node (lf 31590275755) (lf 14595931543580) (lf 31590275755) (lf 31590275755)) (node (lf 5911824443228325896) (lf 7328538151626760) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 30722597) (lf 6697285060158502) (lf 30722597) (lf 30722597))) (node (node (lf 27560059533) (lf 199029) (lf 27560059533) (lf 27560059533)) (node (lf 14914706987) (lf 7895890987624492) (lf 14914706987) (lf 14914706987)) (node (lf 32132404879) (lf 6626088192068620) (lf 32132404879) (lf 32132404879)) (node (lf 32408718029) (lf 8177093236006972) (lf 32408718029) (lf 32408718029))) (node (node (lf 4938833749578622995) (lf 54101582) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32664020627) (lf 16517668303926) (lf 32664020627) (lf 32664020627)) (node (lf 32940337861) (lf 6625951826855956) (lf 32940337861) (lf 32940337861)) (lf 16593399697584)) (node (node (lf 7824008685366414) (lf 14589757504536) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062190623) (lf 17483234340948) (lf 17062190623) (lf 17062190623)) (node (lf 128715) (lf 13080633310258) (lf 128715) (lf 128715)) (lf 209815))) (node (node (node (lf 3936775) (lf 209221) (lf 3936775) (lf 3936775)) (node (lf 8199099917) (lf 23126890526) (lf 8199099917) (lf 8199099917)) (node (lf 8177645701662856) (lf 7330049980126216) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29150759) (lf 8597104265027626) (lf 29150759) (lf 29150759))) (node (node (lf 27821153931) (lf 26210218000) (lf 27821153931) (lf 27821153931)) (node (lf 23533014671) (lf 45640750) (lf 23533014671) (lf 23533014671)) (node (lf 15187877393) (lf 6626912825795596) (lf 15187877393) (lf 15187877393)) (lf 6597710796861000750)) (node (node (lf 28493292676) (lf 16512031143952) (lf 28493292676) (lf 28493292676)) (node (lf 10840916898629652) (lf 58769462) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 42519) (lf 6697969839011860) (lf 42519) (lf 42519)) (lf 13096641922902068)) (node (node (lf 13569907237) (lf 31483928) (lf 13569907237) (lf 13569907237)) (node (lf 97953) (lf 15346491738124) (lf 97953) (lf 97953)) (node (lf 65119) (lf 16793095694398) (lf 65119) (lf 65119)) (lf 205077))) (node (node (node (lf 9293625259201028) (lf 221525) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 23264578189) (lf 41446430) (lf 23264578189) (lf 23264578189)) (node (lf 31864494795) (lf 8177086256685064) (lf 31864494795) (lf 31864494795)) (node (lf 12674635349149768) (lf 6697286402335792) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 6581132813) (lf 26894700572) (lf 6581132813) (lf 6581132813)) (node (lf 6589012497) (lf 31484980) (lf 6589012497) (lf 6589012497)) (node (lf 32405562063) (lf 11291506264078) (lf 32405562063) (lf 32405562063)) (lf 34288279215)) (node (node (lf 8141339) (lf 14038120556560) (lf 8141339) (lf 8141339)) (node (lf 33738290867) (lf 32261070906) (lf 33738290867) (lf 33738290867)) (node (lf 8670640303869078) (lf 12941315307556) (lf 8670640303869078) (lf 8670640303869078)) (lf 34156176614)) (node (node (lf 45960839) (lf 17483234322456) (lf 45960839) (lf 45960839)) (node (lf 5840189336935760900) (lf 31733923948) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 15491735330976) (lf 8315216164049956) (lf 15491735330976) (lf 15491735330976)) (lf 198949))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a798de3dc98be368813212581861bd81f663c86121b1904e0fb913f3de901d368c3a60f88caa63d8c9e6408432631985e24f88ee48c8da13dcdec634a903e3068f7e44f4d5b10c98c60e9849e3569ed262f4d5b127843e63f840e62d8cba7bd9e5a633843263183a67be8d5a6418f720f88c223168c9e32a8ca6125990263d990a1368d261f58e966378c1a1bd913263c8f761b1901a0fb4f73356849e10f843263180a20f7985e137990234f8e8a3644d5b7be849e10398b67bd9e5a63383a6352849217385ca61b98f203186c60fa90164068f6e3dd90ae4508f72416913235683e201880a202c80aa61798f661f811e1f5827a0084d5b10f98fe10398b632e9e5a63384326318c5a3278caa329990263d990a39087d63a58cee306867a3ae8d5a00287fd7bec49e10c98c60e9802a04c83e26178c9e13799017bdde5a63384327b9840e78b5ef33599eef23788ee35198f57b9c54210c98c60e99ee663c840e10f98b6157855a641986e352813e12684921bd83da13f98de1a6869e61f990a1409eeb5ec97b61ef87921e382723a38e060778c3633380d23b48a822a48afe22c80db1f880da2608cd22125ee710c98c61559ebf10398b5796c3a6796987e02a9ebe0f88c2665a5ee312b84da54fd53e62f5ec734a84657afc432631849e7b19ebe62f4d3b34d8d3a2e25eaf12784327ab98c57acd8be12784327ac98c57b1de5a61f828a0e986821409902127828a02a843263183a61c2847a63c9ec6312805e02e840e10f98b663f855632e8e420fc9edf1839edb40591a24115ec70e99969796de5a62f9ec613e83da63786b66429ed73a88ec97b1c3a67b18c223098ca664286b663786fa1a3804a1255ec70e983e200a802e7b1868e30f84957b1c6fa63786b67b299097a0c6fa7a05e5b10c98c60e99ec67969ed312a84ae61799020289ecf32783e1796dec610f98fe11584321039e2e62d98c60e99ece3098c9e32a83de796868a64098f6237804a34a8e4223b8466617902e0638f6e07d90461845ecf7b2990a3188cba0e983e200b806202880b21a2985e63d8c3e1f58f9623788ee36799017b2c3a63298ea20f8802e1a25ec71158432631849e7afc40e10f9e2e63f9ebe6408d2a3178e421199ec340b8f6e4559dd17afc49e10c98c6148985e7a9902e3db9ebb4119eb7395860d7acc40e10f98b678b98fe32e83ee4068f7640c9eaf7a984666178d2a14899017aac45610c98c60e9840e10f98b678b98fe32e83ee4068f7640c9ea661780a20f88c9e6408d2a12b84657a9c12212a84617a8d01a7a7d1a640c5e9b09e86697a5c12211b8d2234b8d2a641990239a8d917a4cf321e05e8f0ca812212f874a1189e7e4245e8b1f780b232a881d7a1c7de02c8caa2085e8334f849579fd1a240b5e7b0fb866e79dd01a4699059252c03a124493f2528b6224f5e73234894179bcf9e79ad18a42d5e673a8868d798c59e122554b457922f462900548ad54a48b86a262b84320f898c610f840e48a98fd55ccd52052849554fc6fa637523304f85fa339922e0f88c22327849264085ce3908e8255c522b54f98b633985fa5528cba150922a48b923200b806202880b202a985e36898f661f8c663e598be1739e613e5c1223e58f6e405902e0fb846219686da1a098cd3e5cf9642b816a0aa87fd798d90638b8e8a55c553f62d922e17e953e78b9e5f156855e61b990604f8d4a1245e5b3168c9e6408d2a3908466359902e46891554b5c6821a1802e30983e1368d85e17e986e09981fe4b54d9b3668c223685e570e780c615c83f1794cfa66b2d1b23f941ef3238d1d07ac1ea00e81ed643d8ae63786ae61f58fb4c293be03a9625618d8fa64388ee6185a836b29a821ad9c3d793c6b21ae98796b2c6b21ae9ac9791cf067915e4b0308cba0fc5e4738e9799790c14a2e25e3f04f8d3e1265e3b3358d323835e372f18bea3d08b7e2615e3345e90cd78bd8b6631854662f5e2b53394de33a94d9789cbc627a88ca2625e2304c84f2061489f1709e1d222c89e2228afd787cd4a3825e1b3508e013a9cafe2e28ea63158f1a3bf5e171cb8f273c98f2231543170c5805d22fccba0fd48b322f8ada22c4d471f78a923288825350cd463508b8933fd1aa43c4cfb33f8c0233e5e132e78a660cc90f64668fdd783cb960cc8bde782cfda46a911d781c8c223d5e036c184326d85dff64a843264d5df72cc8bc627d9df62d88bed77ecbca20d88ca279898977dc8362f189f62625df33c78f4977bcbc62828baa2fb5deb2328935779d8c262c85566355de33528499777c2f2776cfe646c8fc1775c3021cf86ed1c8c70205184951c7c7222e1871d774cd2a3585dcf0b583120df5dcb1768405771cc8a3475dc30c6837138ac65a1b34b3738a8e1e7634aab2908aaa2cd8a6976fc2d20d25dbb641990238898c504dc12e04d8b8976dcc463089db302a83e176bc39e15f86e2119596b0a2868962ac3960f2585b62a807a01b985962ad96a01998a9) (ReplayFast.packedGroup 6 0x62d866a1b686621408c0a640513309981fe4c14c0b10f98fe10c98c638b8d2610f98fe31783a210c9132631466b10398b619a9546302850245f554719a843e63f8432631990638b865e551850211c8e82583554710f98fe10c98c619a990638b83a21978e8a553466b19a98ce10f98fe10398b632e839a0e884326318d4a551986e031855a0fc90163db90467979eaa1838e1239099027b0cc9e3645eab61b865e10c98c613f8472617826607f92f9797cc0a13f8d6d551cd4a10f98fe10398b6197843263183a604f85ce1249de2140870a64098f23908556509ce8e56c517f10c98c610f98fe6408e4210398b619799063a0855e56c4d6f617865e10c98c661b826607f855a4b8466b10398b610f98fe32e866a3db901679e8c0a14084323a38d6d424c3626284d6f10c98c610f98fe10398b632e866a3db901679e8c0a14099023909ec1302c3a2197843263183a6797953919ac40e62d866a1b198f210f98fe0e8865e10c98c60e98c0a35b80a204c83e23088c9e12499021728e423a0954d35bd85e63f83a21978da255180aa1bd987e637832a5094c0b45f840e62d866a1b198f235b843e63f839a0e8865e10c98c60f683d613e850213f98de640985e3908c5e424987e7aa8542198855a157847a11f986e6419eea6428e9619d8ebe09d8a5e0af466b35b843e63f840e62d8cba0e683a2197843263183a619b9e9a19a8c0a3048e9661f801264280aa0fd8ca60f8901614084fe3db990261791563909ef135bc40e62d843e63f8cba4168f764069e7a4158f6e45591420e8843263183a67b8855a157986e641813e352849214084fe640985e3908c5e33c884e35b88de23b9e8a63d5093424832a1d25ee310398b610f98fe32e905a3dd901a79e90563db83a21978432631953a14099023909ea90dbc36e0775e7b0e685420fb83f21b180c663c85c661b43a3197843263183a61279f1a3088c923278ca663f990264284de12b84da61798be6378132124849615086da7b886f663398f20e88e9610398b632e86c679e5f1b127843263183a63f498de135985e02883e17c5ccb638b8ced7c4cd4e2e25f0f462915d7c2c0a27c1c3a60f85f037b686157beca5e29898f67bdc7de76cc92e2094fd31f298a1249c3a676c490724989062e24f833e08fd17bbcb7e2505ebf3af88de7af5ee717598f17b0c65e5985ebf2978a6220998f57acc7de20952d70388afd44ccd621838f97456867b4699049198c54210c98c60e9855e156990661b813e778465f3e5867a19786da0e9866232983e200b80aa799987e633869a637913262f86ea48ac7b263c51330e9867a19786da32983e200b9e6663380aa61f80a261780b200a8432631849634f99021379229198d90a19892d6633466310f98fe318840e62d8cba3e5867a19784320e9866219686aa61f80aa0f88c9e32a990263d87d67ac98be78b8d2a0fb8c1a40691a644c5eb376d80aa19e865e1b683a612581327be8da14b5cf9619e865e1b683a64b54f9719e865e10c98c60e9849e3e598be7ac98ce103843e78b98fe7af98de146851e61799020488d2a3178e427b084697afc6da1a186823a8828a64286b661f5eb33e598be127867a197865a1b998de146851e61799020488d2a62f8432103843e62d9e2e63f8cba0fb9ea211a4f970f5849e19e865e10c98c614084fa13f9902637985e3e598ce1a69ee61a7865a61f990a103843e7bb98b663f8cba0fb8c5e390902a796cd6e3dfcf7e4584f9719e865e1b683a63e5828a61f86b66428ea21a14f9719e865e1b683a61a04d5b468901519ec39a7af465f7bd9e5a6338432631840e10f98b663f8cba356867a0f683d63e584fa14084fe63799021a6869e3178e4261f990a1979eb200587d630583f263d90163518f6e7bfc8de4558d65197c65e7bf5eb310c98c610f98fe6408e4210398b632e9eb27bfdede0fb5ed33db9ea97acc432631843e63f99023908c5e10398b632e86c663c9eaa3db901644b8c1a3488d266419eb20fc80c661b5eb310f84320e9813e1719eea1265eab411860d3e5c67a356843e63f840e62d8cba7bd9e5a63398be7ac9eae19790323dd901a0fc80163e599023178f713e5c40e62d843e63f8cba7bd867a62f9eae40c8f7640683f2005800240d8f7a44d902e3db9e5a6339eb219783d60f68d5a10c98c614798de1a6869e61f990a3e59ea763d92332a48ed93e5d0ae4118c663068d223b48f961ff8a5e0b04f972378d8d3b4ce12183467b356843e63f840e62d8cba7bd9e5a633843263183a648c802a00b806202880b20f780aa61798f661f87d6319869a1aa98de642867a62f9eaa7a98f96197903623788ee3de990244d8c1a3488d9d19ec27a63d8c661f58cba48a8d3e1258d9e1bd88de63c86c60fb90164068f6e3dd90ae41687fe19e8a5e3a48ed148ad8f6617990224f88ee48a5233356843e63f840e62d8cba7bd9e5a633843263183a60f88c223168c9e32a8ca664098f66428e421f58e96)) (q (ReplayFast.packedGroup 6 0x5ad8b663183b200498ae05a86821a28ea2642874a00498ae31f86da0e583e262f86fa63786b21d383c50f8d02e40584661188c0e00383f105ad02e62d98c60ec801262b8396012802e01682760a4828e0a2987e020816a0f886863098c3e3a48eae3aa8ea26428c7e1ae83ce401900a46291724578fbe4618f763dc849635a98de14299023af801262b8c7e5ec97b62978a6263d8822209888a23798fe3908d6535ac01262b86ba31f8f7a6409ebe35a4f7b00498ae1ae80825ec97b6143985e0ca82ae2978a6263d89062094f7300498ae02083961ae8c7e0f3900a45c918640b901663198be3da846611a8cbe003812204999060fa985e61b8f723de852e7be8ebd3dec01262b80820e586ba31f83ce401918a45785266408e4a7744f735ed953a17798f21b887626378f7252e4f7700498ae12784a212598bd0f8c01262b83e21d2c4ca128953d0f8c6da00498ae61f80820e5846662f86fa637990e0f0900240191a6462904a425860e182874a07d832a617818614383e105ac01262b828a61f808240b901662d98c60e58c0630383ee0fc800e031986e05a86da35b98be1be98de64384ca0f3874f401918a425874d35bc396128846105ac0120a2987e0a3829201298c60ec86863098c363ab8eaa3a8990a35b990205a84513dcc7ca0dc4d6f3488d2a35b8f6f12698bd05ac01262b86ba34897b25ed816a12698be34b99063988e0a2608afe347888a2cb98f629895ad05ac01262b80820e58c060f390064628f9e40091a64128d225ed816a62f8d2e128990611885de63c86e21d8876663787ca3d18372539416b00498ae0208496143849e142985e637832a05a860e2378e123634d6f34a8d2662f85ce6414c132cb8afd1b9ca920af465f02b8d45004c40e004401f11a801e306451f33b904e11dd18a45243a334c8d91005c3220c7805d004c3a211d98be62d843278b843e63f8cba0048f6a3db90467ad98c5004c65e00480160e8843e63f95527b28f06642401711d98be34a9902147852261798de0f5801211d843278b98be0e7865e00598f21b89e8e006d87e0a282b1005c7be628401362d843e63f8cba11d843278b98be0e7865e633801a40c90363dd8f7a406905e0fb83f279586c6004986e63c80163048d2e19d99061b985de637942635b401762d98ce11d98be0e7843278b843e63f8cba00690323dd901a0fb86c663c9e5661b83f202e916a40b8f6e41180160e898c63e68f720f6847610c9e2e62f839e62d843e63f8cba633801a40c8f7640683f200490363de905e197942663786e619d8e925514f9b11d843278b83a2197953a62d847662f839e10c9e2e10f98fe32e801a40c8f7640683ee1b198f2795986e0fc80ba45a902e3db904600583a26318f73177990638b861237081f62539092078401b62d843e63f8cba11d843278b98be0e8865e00686e61ba922a637401b0e784661188c12003801a0fc9e7619d4f6b0e7901640b83f20038469368d1a63e643e33929901005cda26338016012802a0e983e23098689368c016046802a11d843278b98be0e783a20e98da24068f7640c846a34a9ece6404da30468f72368847610c9e2e62d98be0e783a263183ee79586c661b98f210f85de63f990638b8d2e11a8ed37b4902d005d8b63da847610c9e2e04680166338ed240c8f76406902e3db904636898b662f839e0e898c60fb9e561b1986e63c843e17798fe6418e2e1834ed311d98be0e783a27ab846a1b98d2a637851e6404017046847610c9e2e62d98be0e783a23b48f72005990214d8d2a04a846a61b913740d913e79540173dc8ed20f68da2046804a11d843278b98b662f839e0e883a65ec97b655383f2795801661b86821a2813a1b68f221ca8c3e3a48ea211885de64290366418f7a34b91363068c6231e98fe63d89067a28d1a363554f11d98be0e783a64068f7640c95a13dccf6a62d4ed3046804a11d843278b98be0e783a2147990234a846a40c8f76406851e640847610c9e2e62d98be0e883a61a0868a1b68e923a8990a31b8f6a0e783f20058f71368d54e368804a11d843278b98be0e783a63b495a37ab86da1a04ed310f98fe11d843278b865e0e898c640b8f6e4118ed239595b1553d8b610f98fe32e8da20f6811a014847610c9e2e62f839e0e8865e0e998ce50998de1b995a21188322785903240d8c363dd8f7a406905e0fc801219d95473a58eca642542710f98fe11d843278b865e631851e6408e42509517f34b99053daccba10f98fd368c47610c9e2e35b40233da802135bc3a21979539302c5be035849230c840519ac56618346630c7872511dc3a210c98c60e9840e10f98b663f839a32e866a1b686623028d4a36884fe617847612685ce61b80c607f83f240591a2411860911dcda213f840e62d847604f8d6d368cc0a352866a1b6843e63f83a20e9849600a81323684c0b10f98fe10c98c66418e2e19a86da0e8865e0e98c0a5538e823278d3e0f8802a1254c0b641840e) (ReplayFast.packedGroup 6 0x498ae0e586e2469903220998be168859a61b98b603186c60fe901e462916e14448270e586ea12e9ec51b8c11a640859e63c854245a85133cc8e1a36f411b16798f2150801a633801262b83962098c9640198fe1b898de14488be62f86ea04698b616c85ae641986e049846e40c91a645a8f323898dbd046c59e63c801a6338c9640198fe20986e2637851222f98be1ba854200498ae0e586c60fb901640691a24698ffe40c83ce7a5846e1a8985e046812661f986e027823708d818522fc59e63c854200698ce00498ae0e585a216685a634f986e62d990636480c61b18e1222f902f4078f32462916e36f46e316798f200698ce00498ae0e586961b884b262f85a2166986e62d80c61b188be3a483cd401c82616798f2150801a633801262b839640198de1b786e212c98be168859a169986e62d990603186c60fe901e462909e7a446e300698ce00498ae1a5859e63c86de15083960f48ffe468901640b846650998be62d85a21b186e261b500739d8c961448d923dacc3e3b24d471448e763258d9234c8d3634f8d9a5ec97b624c8136351842262d4d4716798f200698ce62f86ea150801262b83960f986c617d8236061809e61f86a27a6906245c902240e85ab0fe800e11b459f00698ce00498ae0e5859e62d85aa16e85d617498c662f990661b84a234b918640d903e46290a640191620f086a21a9987e6428d463168c827a94d4700698ce00498ae0f086a664286a261f83960f28062022882663d990276e8d462378d65167d54e16798be00698ce00498ae1a584b216798be00498ae0f0905e3ff986e46885de3da9905167c01a633801262b83ae16785ca631990632f9e7a40591a23ff955213384ca134985e63799021bd9545554c01a633801262b83c21a5954f1ec98dd0f0c01262b83960f083c6018808a020807a31d8c7e63d987e6179902642892e351554734f8132143849554fc67a400553b3258d9d52ec1462e24d6b04c9e61066c3b235a4193064802a0665427150859a3af98bd252ccd6352894a101522b3288ec93dacd2e3da518734b85820498469417c0c615c839646183f23008c0e0f1905e42e51870e5901640691a24698ffe40c83c630190b9452c1de0348afd44ccada2b79e3542ec12615c84693dac57632f8f69222cba62a7401b22280193afc01262b84b20e58ebe118990604985b661b509730383f9424cb8a04d890a065505f79f8ffd3e6c0260774f7b0ec8ea21a24f7744590b93dccc863634e933568ffd3a0cc2630f8d9d35bc1962a2c90e24c8b89222c7ce62846ff02782b119fc67e1f198dd19fc01262b84e2139985e640813234f867d1b8c0c60fe467f13c849505ace160f8401f1f58a621fe401b63183b200498ae0e5801a05a86da3dd85423dc98be1288e823de86e2637842a22286fe63f8f9a3128e9219f8ea26428a8a3ff91a240b912e35b801e0499906176986d2a2c01262b83965ec97b60f183ca1ae8062022807a61f805e63d985e04d8a8a0af4f9b00498ae12885420ec839665a8f9a61f990602085da0f2986e3ff8126468902e1184f7b00498ae30d8cd6332990663f8c6a3e64e831b6802600f80d63de986e3a88e826424f73631801a05a8f76150801262b85c21be990663784ca38d8f713ddc6da0ec801262b8f763de840610a8cd663f990631a8e2e3e698be1be870a63798f213285663dc4f9b0ec801262b8396128855234b846640d918a40183ca020996a61f4f7b0ec803e1a24f771b683b230d8c3e19f8ea2101990a009803a035842a61b98fe3a098be12486fa1c2849e63798f21588e563dc4e8300498ae31f839615384a2049846240d918a40183c61ae82b261f416b00683b205a868630d840600f86811a1c3b21a146e70ec8c3230f840600f869105ad8c6006816a0ec801262b839610a98fe3a098be12886861a08ea20a2990a61f80821ae83c240091a64129eb5007cd2e32d801d1b8c01262b84a20ec86e63ff91a240b86e2049986e77285d264198f23afcd2e76b4e8363f98c60068ebe05a801262b85c216f990638b8e8263784ca3dc4e8363f98c66418e2e61b83b200498ae1a1868230f8ea20a28496642987e14285061ae8e8244c985d3dcc6e63dbd00219e860d3afc3b201286811b8c01262b84ca0e5846a35b8d2e1b89ee6641416b0ec854205a8d6b00e804a1018c361a4416b15083b205a840600f80d61a4986e30f854e3db416b1508c32335849a641855262f401b63183b262d801a150855a78b855e155986e64198f204f8d4a1c28499006d8c600498ae0e5816a4688ffe1b998de35a888a0f280620208019222c01262b8c7e6428ea22224d6b0ec801262b849e13384a2134985e62f990204c9e81222cc5a3b246e700498ae0e58736132874a642888a6408c760f183ca6438062022828a1b998f5222c3b23a8801262b839620983c265a990d209cc9600498ae018808a020807a63d987e61787de2a49db11d2c39631f86b20f143e33498d61))) (q (q (ReplayFast.packedGroup 6 0xeb957177bcb3277b5dcf2f49dcd0dfcbd20df5f1b0d18b5a2565f0f0b3866f2c68bb60bc97b619b5efb23289411b8cefa1b84bf30b38d45282cbc62ea8a0a2fc50b73599f0e42d50cf433917a3f382e143cd0f246a8fc60b858c72f198c53a5c82e781887e3a590d521ecebe21e5e3778d8f09070c1b6070805d7bcd0c60b85eeb2329ee72ea89ea24d5ee32f082ca0d25ed327c8935432d19a4324fe342a8fe17b3cfde3f282e17b1cf121d998f57afc17a0174a672908a650cec1560ce5eb70b29eaf0a78b9e3ae8d457aac7360cd5ea720b888179ecba279e5ea30aa83357a6cc863155e970b282e918bc62e28a826d76fcbc21de9dbd7a4cbc21dc9dbd568c836568512778c8fcd43ed12643e4fb342a8fb1436c2e23f28fa9407cfc22add1b243642f70eb901d0b8c2f62ad82e1439cbce439590b2908b0a0aa8eba2e78a692a5ca4e2a551b705589a608945b329385b1439cde63d2507f2c399092d5cbbe420907e449919a43991b62578b563cd504345e90417a3d09e0ba5e830c0873e0a7833579ec1560cc5e772328b891d3c2aa2e78eba1d350332e782a20b28d4519ed03219e8609798cb662da8725797c97a07a59032f1990178dccfe4645e2f1b39e171bb907b41e908b46a9089775c08e063507746c907576ecdf276c510346c91022b35db33bd8efa3155daf2f18a222cc8bed438d17a438590f03a82f1642c2a20ba59073ba8e29640ca2e2fe58ff1e78bd23c78aee3d158f71969dd563ccbd21ea9dc1633ca562e258c72ea8a162fb58bf03a82e562bcbd262b58b72c489da2f74aef2bb8afa62bc78e770488b29388893fed0aa3fe587f3fb86ce61bd19a41f585f0ba97b74488fcb4668fc95eccace3f091b244055af1a791b241d86cd460d18a46055a33788985554cbce1e783722e18f45415c2ce1d8955140ecbb60c38bde44691b20b2876a40e4fe74158fe5554cb1a2ed830e4258349553cf1a3c58c55509c7b2695523302782b2012819546bca563c58eb1461cbb62708bdd45fc5827464a9f2938bae2a7516f2938a9d2a5c8022a5516b2328939458cc8636450f72938a95431c336427c67e3f1509b0bf82ca19d8349425ddda0ba50632f387ae3798f4d417cdf237e8c551d3ca421d3505b3738dd6315505746c911940ecfe60d24d472c38a42351501f34f8491405d1b246b4ff707e83313f6c31a2f49dc21c982d61a24fd320d88b93e1c15603a98513afd0f23a5d1aa4314d4729a82ea22fd0f246a8fc5209cbce1e48f451d3ca6a43d919a3f783351b8ccc23d046df3508c551a3d1263fd467f46a8fd919dc33619ccfe646c8fd519bcb1a2f743cb02283c916ccbae2008a9916bc0f240591a23e145ab3378cda2bf459f3528e05166cc623c18ced0f4cf7a3a8805a315411b30f8c460a4868d006c932065400b00698ce00498ae0e597b25ed800a63183d2046849e12884d213384ca62f990261798de0eb8d3e55181321c887062a283c261f80821a8827a16683ce3ff91a241586763a5953a642459b5ed97b200298c600498ae04684d264084a262f84ca637849e0eb8d3e1c884ce61795461c18a8a3168d9d0f0c09e065411b04683c20468fd263783d21d3451304c81850fecca248c411b00698ce00498ae1a581190f4c59e63c801a63386de046cfd2637400b16798f2150801a633801262b8396046990a1a98c7e3a585121b686ea62f83ae168859a169986e62d990603186c632f83fa405901a46891a63ff905a19c800a19f83d1144c82614498be00698ce046990a3a5801262b86a616798f215083961b1866e4189172408903a16b986e16d990634b8cbe16a45af04980c6425846d144c01a633811a6428e9600498ae1a9859e63c85420e585a216685a661b98b664186c60318cbe19b9e760fe411b00498ae144811a3168c7631a990263f8e7616b84f634f8d9116bc512046859e63c854200698ce00498ae62f85b261b85ae62d88be1b1903646286e122fc59e63c801a63386ea00498ae144811a31a98fe31d990230085420e584663af84b66378d4661746e3300839640783ed16cc59e16c801262b85120468c6a63f819e10885f516cc5120468c0216798f2150801a633801262b839616985b216d98be62d986e1ba86c603181260fe9ea211b451316798f2150801a633801262b83963488c0e14498b61b188be64185a616d86e262f986e64086ea03181263258e6a0fe901a469903211890071278d9122fcd2234b8d2662f990213d8c9618a8d91144c59a16c917e62f411b16798f200698ce04685121b1882710698b5144c59e63c854200698ce00498ae0e5851264185a616c85b662f98b661b86ea031812611b9036462901e0fa451316798f2150801a633801262b839632f98b616685ae62f986e1ba812611b9032469909a7a4411b04699021b8851264146e316798f2150801a633801262b839616985b216d98be62d986e20986c6031903644f83f9144c11a640859e63c854200698ce) (ReplayFast.packedGroup 6 0x7a7de9e41260374ef917a57f5ddb64598660849a01561c83627e88b90b0c2c256153933798f4d3fdc29e0ba42c34e693920e2838e50b8ff656582c277694bd0b0d4be0b0956680d91790b0d5660b2917a3f09aca4b7959e80a879281b42bb0b0802e0ae513b273815644e53934e4a05256353934e49399811c80635f89354e4d42e0a893922e78a423fd9596563959a56795662ed8eea45e8bce0b38fc23f18fca6b2910233f91222998bde214956e81c94be0e0a0464b760730bf90567b89e9255a875a81be04a550606b28782653fdcff65615e2700a81153fdd42e789a02122fc2ca0bf8b0e0a88b9e22f8a6a43b90fe6b28fe23fd8345789d39a2e78a420e2838e0a88b0e56692de52f95662f082fe0b2917a3ba8fc23f19aca440867e0d1882a0cc819e069815655e9e2655d5ddb559917a776a001819c0a206155633d895624b682ce278a065302c13e302422b18082297b0cd3e7b06023808958d819c2ea5eda03d818c132124605f2658e8d816c7e62e26057563959e814cf5a566604f1e4a04b3799df1215c8563c2604727389ba55d957a810c8ca44b603f2e38bdd80ecde226160373f09aca7ee956980cc79a37f8f4d80bcafa0df602b1dc81a20d460275538f41808cf62566601f1da834d345cc9e7c24d0b3428d16315601b37f9579441d1063dd87f5805cf1e1c960131768e092d6c1a62d6895d803c1a6088539706983454e4d3964e48b1a55f53972c38b064e54df742f901137bcdf637b8c55802cc9a20760070aa8879800c2fe76f5fff0bf83497fec84a2bf5ff72d790d17efdfbe0d151b746d8e2223e5ff33229dc67fbcc363b248d323489457face9e3b25fe704a81857f8cf1e3d45fdf20d89857f6c2fe0cd5fd71739e1d7f4c8c22d75fcf2878e8d7f2c0a632888217f1c822326894142ac0d642a515b20b915977ac9ee77a5fc33f98bdd7acccaa7ac5fbf2b189597eec7620c39f212d6cb5a0d15fb720d8a3545ccb2a45c5fb32cc8a222ff5faf19f83317ead7b64695fa72bc89917e8d85e2f75f9f029881d7e6c2ca06982e67e5cfca7d45f9304a818d432cafa0dc488320b81a62209f5122fc8be29a488343288817e3cb322fd5f8b0b28b2623081a60d18fee3fc91123f290e20ba895e25682962b0916e3ad8e263c25f870328115456c1a64565f831ea9f757dfc1167dec03e0ac5f773c78f457dcd0e23fc5f6f02781857dac10e20388ad7d9cd263178cf27d8cd6644591457d7c31a0df5f5b02481157d5c04a0ac5f533fb90de4565f4f76c8f417d2cd4225f88d97d1c82a2585f430b382f17cfc82e2565f3b3258d917cdc12a0655f330b282fe0d15f2f6b283457cac3e6114487b2e687ee21e8a657c9c2d60175f1b328881d3b6c8ca2614ecf3b68c263b34ebf62a953e186487f3af887d784d22e62a519b2e882a24665e0f2cc8bed772cc8e20748bf22f82e562dcba62ca8bed3eec0223ee55a302c91b332a9f0546ac8c225551a72e59f1d468c0ae207519b1fb8a6643f8f8241f519723f8b89462cbaa2fb517b0b3907d45dcfca41f51732e98bf5459c0920268a99456cbba7c6509b2f09099454ca42784513b2ed9e0d40ecb1a40e43d30ec83d144bc9fa56850bb2ed98b50f2cc820f24c0b0eb8c0905acc5e05a4d6b13c8d69149c39a42e401b1498019252c3ae252434f2f0834d0fac39a0fa50ab0ea9dc90fcc39a0fc43ef0e683ed11ac39e11a44630e78461119c39e119446f0e7846d1fdc7d61fd47fb1f587f91fcc7d61fc47ff1f587fd29bca4229b43c70e583c5256cbba2564a6b2908a690d5cbc20d543472f083450d4cbc20d44f372ef8f35259cbba25949632ee8961255cbba255495f2ee895d0f3c3960f3507342a90713e2d18a3e250b346990b1400d1a6400511746991593ebd17a3eb4fb74668fb5444d19a465506b4669069435d1aa435506746a90652d7d1b22d7427f46c827d421d1b242150a74299175443d0a645450bf42990bd20cd11620c4f8f4458f8d428d1724284fbf45c8fbd306d1a230640234688021442d1a24594fa34688fa1306d12e306510744e8c192d7d1122d74acf4428acd430d10e2b34fb74418acd20cd0c220c427f3ed827d0fdc39a0fd5f230b4834b2f083497c7cb1a2f7cbb62f7428f3a8828e1a24a972cb8bae2a546e32f386e1640c38e6405e3f0eb9e3d799c3b2799489f335889d77ccbce77c5de30eb9de1208c7de2084eb32958eb11c8c3ae1c844070ea8405122c3ae1224bfb2f18bf92fdcbc62fd4bef2f18bed2a9ca4e2a94a9b2938a992a8ca4e2a848db1f988d9207c7de207498b2f289892ffcbc62ff484b1f88849126c3ae126448f0eb848d125c3ae12544930eb8491263cbca26349872f28985264cbca2644f532f38f513d0cbce3d04f4b2f38f491a4c3b21a4468b0ec86891a0c3b21a0596b0ec99690decbd20de5dc32f49dc10dccbd20dc43772f483753d1cbce3d14f4f2f38f4d282cb3228251af3bd91ad551c3ae5515573)) (q (ReplayFast.packedGroup 6 0x699df237f93b5509cb7e3d253e3112838a4fd93e2596541b0c786894fdc2ce0b294c54f8c2a22e782ba11287ce1ef8b562c9838a0ba8d463f08fc66b2867e53882ba11287ce1ef8b560e382fe0d183324c381fa07f98763c1844e6aa4b570e3838a2d593be595945e80d94de4c293162e782a23f08fc60bf9aca19f83460cc81a6080815607f964a58e89ea6a94b570e3838a2d5536b56b8fc14c7cb9e35153170b3a0a92d5d1922d594b2503977a5b2a0a641f8fc254c935a8249aca0bf9fba0d197020699df237f9765464d19252582a64da51930a782aa4fd4b5783296ca5de940e52c8b5654c50ef3ab86893b9c2da7c9444b11294b21128ee65de507b07383753b9c44a3b996693c0cbaa83b4ee7112940e5b282a22c38b9e3b997a22b095320bf9e962d58fc61d6877219f95e60cd86221cd87d13b9c44a0ae940e5b282a23cba0725c08ee62d595321e39a593b9cf2e11282ba50396ca0a8875a831877662b831a5798ae20dd86220738bf61f4935a2ea87525d28192055991d2ffd4266964bbf3bc865a41e4b570a88b0e0bf909522fc65a1d89e16641485f2808bf9112c8be217844a0ae8b552c2cb0a2c793e12d5e07a3b393fa0aa9a6d22fd36e217c85e820487b0b382ca506485f22f887a21797752b0d0ca2fd8a0b2b78ae2554485f21788be3d58a0a4329781282cf5621788be2fd8ade2b895525e0485f22f951e282844a22f887a0ae8b262f0829e3b397765ac9a6e33a8eea2d5987283f882e21793425d48a026984a0b22f844a0a78b2654782fe7a58fc23f19aca19f9ee21d696b25c59e9228295ce5cc86222e89eaa1f448bf112829e2c9990a43f8f8222f9e9645e94fd22fc44a21e82ba464884e64290fe3e08b9e3ae829e2c98bfe2fe8bf62b78ae255498ae2b09e3633a88be0b3a0ea0bb8bbe2ee9356280976122fd90a43f8fe23e090ee2e78eba29088be4c596c659f8a1a2808bbe0c08f125a69fd25a94ac3265884e64290fe3f88f823ae8b262b08eea3b98f0222f931e8018a1a5a64bff3ae829e2c98b6a4328ece5f88bfe66782ed2ffc29e0b182ce2ff51931128eba0a7887a0ae94ee46482c60b38b6a3b38bfd53bdeae112519364290fe41c90ee4218eba7e38bf62b78ae255498ae46494ee5b696d3196873e1b054ef3d59ec65b4535f53b935d432cb6a2d9879e432967553bcf564d4487b11282ba82094ee21e56771e78f4553bceba0a7a0752ffd8ae0dc87b26b5873e5a148bf2e7829e22f82e27a080ea59d98ae53b487b5ac844a820829e0ae887a81d4b570b3829e3fd97d25ec487b112a0820a7887a7ec864a0ae97325c598724d08a2e2ff8ade2b8a07e6408b6a2d5607f0398f0683d4b572e882ce0a78b2609b82720538b5654782fe0cc909e3fd4b570678eea55498ae0dc81ce07497825bb875a573975281f8dba2668b5583dc29e0aea0fd61cc0ea61c8f061139a65820d49a11282a63ae82ba81dcece69b444b518844a21e9fb259693c22c2960258a963e0b3919923ec79e2b78f4521ecbaa820444b59682ba51893c22e78b0a0a8a0fa598960221e962a83d8a0a2cc963e2ff917a699815627489f63f1844a59390d669388c239288f921ed6020b382a281d887a4c380ea83fda66113987181dcbfa2eaa07583ed6020a88b9e0b38f0635160f758a930e83ccb322898bfd78dcb0a78d8a6983bca1a2fe60eb2c980ea7d059070b49905839c8da2e250831a39081777d4de4efa0a663e9dde7ee60e3695869669059071d89905425c2d24259f2121ec9962868a0258f887a59360d720ba0d541bd06e1b060df48b8f9d836cd1a28a88b1667ceea3b996cd5bcd70a3d696f95a3d68e66796f272a84e2660599f12884ce13299895bcc4b212d99a55a3d68e703995a12f9be55a3d68e65584d66fb56a312884d21329cdd5a5c4b212e9d155a3c4aa12999614f7c4a2133999d4f5c0aa4e3cca67c151935a38f565a548632c596a1215cf5a5bc42ef290885643b90fe33f91023e091920bb88623c253834e38f5a4e053d34f58f5a4f753cb4f28f5a4f4568b59e8f5a5a2487b20b88792aac2ca4259ee129bc0ea19b48572908aaa29ba0da0bb8fc23e091024678855836c85a21c91024638f09835c0ea7e660a70b482ce4e156a32c28b264fc54e75368f56539569b5a68f565a85d431349d41828c39e12883c9826e0a6826869e82860d332785227c160cf0b382e9829dba68299b89832d6ca831d7a21de9531830ceba4c360b782c8bf23d6a0b52fcd76e5008bf25af60bf3d695d61dd96bd82ed35e3d6934982dd7825b394122fcceba2fc60b3597a0af3d6967182ac2ca53e60a71a59b19828c6b26be609b8269b79827c9fe2fe609b1a99afd825c50e0bd60935de96ca5039532579935a2c382ce425a029823c78a822c4721ca60871ef872543ec63214f506f43e906d820ca162fe607f1d9990581eceba4fe6077466963d81cd6ca5e8940e81bc2ce814c65a1d98ef241edec641e86cd) (ReplayFast.packedGroup 6 0x7083170b5837a0dd82da0c5519376c8f4d06ec1ba071805d214c10a040805d0c4c0a283442ef0c482ee214965d45ec12a07948530c4885259a507f37888ca3a289863418d122bca02541cd54e2c1cf4676e8f4929bc9da29b48530c490723d696725968f6259896020b388524c38b065184cff27e8de23a24b8f26589ba3a28de25934b072e38bce0a8907e2c18fca58f912246990ba26e962a810964d214c31241c96020b38eea5968b8e2908f625988b1a2ed94620a8907e3f08fc63f2910233f912229991a61fa88522ff9629209cf1e20950ff33c9083443901141cc3124f050570e0878e1f44d472df89352efc78e0c68725147c31a0dd41cb21181ca262444b0b38fca61b82f21b580e67ca43130c48bbe3ae851e2e390560a9844a35182ce51a5057112936d2ffc1128364bf32fca0e21a8869a6bf4bf36949b7a1ab9af92efc44a526431311294b10b5c3120b583712c1cb8e2c195812b2cdf61fd486373084a273e48570b598ad147c44a0bb94a1112c44a0bb851e500829e2fc8b9e5db444b112851e525887a215a07a3b382ba3d88f5a50294124f693fa192879253b48571128b960bb851e21882fe0b2829e2d582ea3d88fc23f19aca33f834a642875a2159e9282d96ee5dda04a57348571129082147d6ca112851e46482fe0d0a0a65038b1a42590560ba875a1dca0ca5c08fca5798f1e3d291223798dfe469979a26d9765147c2ee5e3444b0bb844a5e38aca1f187ca1cd885611291920ae8b1a2ff9a4e4ff8ece69b935a14782ea0b396c9147cb1a69393fe2e58fc63f2867e448833e469814e2658e5e09c80e6109a0fe6918c621558cba14786152b2c44a54c885611291920bb82ba2b287ce0e0978e2c68bbe6a893fe4d64bbf21582ee1128bbe2b283825e382ce2c68ff63f2912246989962e587ce1d182c24d690ba27389e25c9974a5e68d1a3f8cd863a34acb2ef82ba0bb844a46488562b28fe21f4863256287466954fe30b38b1a3fd9a563f2874644887d24698632191864a4b689e25644bbf11296c92b2c75a1ef879e1e38aca5a0873e2ff4acb0b38aca5df97925c18b0e2d54acb0b38ef22ef96ea4c7907e4da8bfd215d40e112c2ee2188aca11288561e787923f8951a54194f20b38b553f8cb9e64290fe3e08fe27a0917a53a48570bb8aca11287be1ec88620ae93761e388562e7990a41c90fe3e08fe27a0917a59e528331a8ebd215c8565ab92825b948570a79a561cf88554ddc2ee4dd95223d695194ddc2ee2b2844a1ef990a43f8f8241c917a53d507364290fe3e0917a4fc444b4dd844a1e39381112c44a3ae990a0aa93ca43f93d241c96d14ddc79e1e4937e4dd937a41bceba64282aa1cf865a41b555f4f3865a4f6555b33c80f22e6cf8e4534acb2b282ba0bb87ca2e682aa3aea075540c61a31d9e1241353f364290fe3f882aa2e78eba4c79e823d682c65a298ae5404b9b2e6844a5db829e2e5a0b54a0c2ce2d5a0525dc4b570a78b962d54b9b2e68f1e3d18aee5474b9b21893fa5db829e2e596b25bb82ce2d5de8e7a04acb2b293fa0bb8aca5db82ba0bb8b562b28b9a1f3955e1cf829e4fc886255681f64a0839156bc97a28d55832739fa14a0d6b24a092865bb82ce3c79df20c6872a0ba8f463528fca3d88efa3bd8c5644897763448d8281791a5556caca5568b9955fc132558c08e062555f0a788626a8976e4ff955b4d0838256b53ff2e593fe0b8821e0848bde782833d4ffcb963f18fca19f91220cf821a46953f30b087464fe829e6a895ae0e0829e0b087465db93422e581520cf8fde19f8fca447955a0b84b9b2b282ee0ae87d218c864a4fc829e695874655f8f625604acb0bb88620ae93fe5578aca1f486321918b992b2c2ba3ae8b9e0aa990a43f8f821f3917a4c78aca78d8ece6ac8e565b0555f4ff990a33f911e43f8f820aa8b9e3ae82ee0ae864a1f4917a0b88ece56b9ab20e08bf24c6955b08791a54ffcb560bb82ba4fc864a1f4990a33f911e0aa8eba2188ece56b9ad60e0873e50092aa4f6a03e26e9df237893ed4fcd4024eacf625024b9b64290fe3e0917a0aa9a561d1955a558955d2d5c2ee2e68b565ab8f5a5ad4b9b0bb88622e682ce3fd8fc633f990a5db8f5a5e04b9b4fe8b572e782aa82d444b4fc8f5a4ff42ef0ae844a1f387be0e28b564ea82ee2e695af4e294fe2c982ce3fd8fc633f990a5474b9b2d5838e0bf8b9a3b394960b4887a56b8b263fd829e4258fc23f187726b28cfe0d1990a57393425bb81a677c8dfe5d455af81e93fa53bc87a3ba8b9e0aa9e366ac9ade4f68e561dc9df25028de64e84b9b2d58b9a525d3ce420cb260b2829e0ba8fc633f990a5ac4b9b2d58b9a504a0023fa8cfe64293f92e6c2d20bf8b263fd829e4258fc61de8cfe642978121ed9064209fb90bbd3aa0ae844a1f387be2d5838a508936e526946a2f08b2621e8eba0a98eea35182ee2e6947677b94894f8c3da76c53ab51893e24f0539f0b49fba80a83464ea939e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1d98672984ce6fa48fb00c803676c433f33590a90cbc32e2d1833d0bec8aa11388ad0bcd3c20bc94e249392520be96690c1c95e2cf8bdd0bec2fa0c1879e82c43070be965e3d896620be830682c444b6778f06674430719282fa59782ee11288fa3218d7e3258c9a3608c9e58f95564188f4a3788de6593899e0c150632d98b863c78aa643d875648c8ade2b8968e4189e3e0df48fb23e907f3d28f4e3be954d112c64a11288fa39f8f4a341954d23ecdce375866f76c954e59d444b19282fa59782ee58082ce2c68d123a38e7e2658de60c18ca632a946246991223f282ea0a58aa62a88b6623e43070be965e56e96023ba844a7dd96161d794622c68306469444b0be965e56e96023ba82ce2c68afa3ce94622e591a619b9122039844a114875e0ca96160359f5d3eecd1a5614e971e781c12d3cb4e3ed4bff0298b8f04a81892d4c13206249574538cf123dce8e25e8e7d23cc3aa0e9845120ac0aa2a947eb02a80b22a645b330b803231382b23b2916d0cac4063be8cd63d4430711291210bcd66a5808eea0be965e2c58bb60bb93c23d696723d8966219282f20c1962a2cb8d1a33f964e0ca880228385b22ff88aa22c82964c3882a0398b8e7e6432b58f832a2678bdd0c1c30658f832a461430749392520b48bb60c19f1e2d18b3a2cf830a593882e3ed8fee4379fba7b88956585875a3699df10c2c9ee41f4307493925226589aa41f964d0bcd24e494924a0b48eea297911a4489aca3f29fba56282f258582960c187921dc93f256e430701a9ee20d48b520bf830a0c180be3ed82ae1f68fb90cacb9258f42fb0bb8ba62ca95821ef838a0e398b626582fa4ef95fe51794de4c5930a0bf88f277b89f60ca963a59287ea0698a9a0d1829659e48f34c294de4ef962663e8b220bc9dde3f096126b28ab680a9dbe45695b659b95aa592432b0bf899677b89f658e964a0558ba223088f60699f2e43442fb560838a53895920bb8ba62ca82fa0a5916e3ad8a9a1fa958262d838e0e287be3a58eea23c930e0ca93623d5939e3fa8fee435911244093ae2c78cea3c251032659dee27d93b244093b53f3c136062432b3d598b62658ba62ca82962a687ea0e3916e0e28e964c382d22218b263ba8eb63f38f0a3958e3a0ca962a27d964d0cad8b62658ba62ca82962a687ea0b488861f395060699f8a0d18ff23eb822658f9dee24494520ca9d153f3d8b62658ba62ca8a9a1fa838e0e28e964c382d2221918e6b29fba80a83460698fce59489f658b4fcf1ef961677c964e37f95b923cc2ee560838a0e38ba62ca82fa0a58a9a1fa8e9645b8ca262d89961ef95063f38fea43591264ac930676b98c627f92fe7a2881e4c08ba223088f623c80a60578d5643e92d1449cfee3f28fea43582d23ba89964b291262c792a264393ba27f93b54a8cff24388fee2f092a14b2c99677b9dae27d963651691025915127265962251498c627f961a58791030558ba27814fcf76f92e13a5d8b62658b2a2e993a651292f62c993f63f395fa76b98c627f95ee57c95f603a81562e88e953f3d8b62658b2a2e9888657b9dee27d95f27e295f5221cb2633a80ea0bc912622142fb0bb958262d838e0e287be44082fa4e9944a53192f64fd958a0bf8fc23f19aca19f834679e81a657c89ea57d42fb38498b6265838e0e287be2e98b2a54192fa4b294164dc82ce2c9958a3f18fce19f9e320be9e7a5349dee27a94ce78a94d603a9ea50bed41638482fa0c094ca4c494e54bec7be2e98b2a54192fa0be830e0bf8f5651394664c4cf1e54887254bed8b60e387be4c382d23ba92fa76f82d23ba92fa0d181a680a9fba50c939e5628fc619f9e7a4c494d94e7d39e4f15433519944e50c95aa51554db590960656995aa58c531327a964d4becfee3f2958a3fc90e23fa867e3fb8bc2265936279e93b277b89ea4eb93b62c792a3069882e3ed8b4e256510362d8b2a2e9965a59591024be93c64ee92a24d898c60bf93b259e939d4bec2d22c982ea3f09aca56492e37ee82d27a4834653681a64c193124bea04a4b854db536960e59995b259195ab37f9df1536c9fe594960a81295a9440ceea53692ca505937276b98c627f82ce2c994ce53494d60ba81562e88bba44056572ca9656538510320b8fc23f1910219f8b520cc565759593ba4a8936263182fe80093b259ecfea0558ba27eb565b26593a657e94c64bd8b264fd9dae27f82ea57b95f63f2882e0699f51595c77a2c99096564c2fe518558b2c982e9560d1720bb55232ca8ba65258ea265a94e9546cc963b240af43d80ae45b55071f28bf553dc6863ab8eaa3d154f31c994ef0c6839153aceca3288a99525d16e43d828a02bc0ae0ac53ff2d98b6a1ca53f33798f4e3d28ade3be8b662a6916e328954d4f4cbba0b38eea2c9882e03aa0ea5eb97b14f2ca3a4df8a354e0cb820df537f2cb85b14dec18a274815666b53772cb88b94dac4923528d3e3a1531f02780a62a641c30b581c14b6cc8611441c3) (ReplayFast.packedGroup 6 0x7fb5e2b30a8c4a3b248431018842335899130ccc1e30c5e1730a8c3a3475e13009818d782c0ca0775ddf1e69391772c0b27ac5dbf34f849976ece663d05cff1719e3d73dc0aa6a95cd304a81dd732cad643d4eff3a68eca3078efd731cb2a2229f1a5d85cc3357860605699b572fc14a1265cb720f8c11729d5722e25c7f34f849571ac3a60eb8529718c79266b8bf5717c8967725c4f0a2872570acd3e3634c3330c8d8d22dce9e3ca410720f810622d4f6b3088f69421dab254646ef42186ed702cc2230f8ec5701c2ca4e55beb1458d996f4cad62e25b7b2f3957204c8b8a3c684956b7cc963268aa56accc2630f8d8d6aacd3e1234fbb2cb8fb96a9cc9e7c15a5704c818d235cde22355a5337a81d626349c72f28836304495b271882e2564cff04f85f1255c7921f447db1f68955235d12e33f8b7e2358d0e7d35a471e49df159bc76a59b59e735d8c554c2d30a39f59e318a87d166cc8b67ed88b166bcade7dd599f3298ec91bccbce3c79e421ca445b1ce845a1bc495b23081a60d19f7225659873418d12553595f707969672e590b05b8176017524b492990a13484a273d590b74d84ba72f52077429d0e2399d1503fd206482805d03ec0fa00080fd641c7a214758fb3bd868922fc30e22f433b2e883393fdc2ce3fd5697128969561dc2d280a58731d4a08d514cb2e7da4a4b2c99f4120ccb967f6427f292827d1f6c7da20c52d32ea92d1037c0de51453af35293ad4ecc1324ec4b0b2c98b0944bcbce44b43cb0e583c935ac3ae35a494b17089493d4ceaa30f8c363828eae3d457632ca97612b0c38a2b0582f3be8ef6553905a3d24c132938c11050cb8a0509f4908ac0ea08a58234948eba4a1581f2878939604c7de1f99ee5601cb2a2e990f5600c7de1f98baa28689355ffc7de1f88b32289811222b43b70ed92b213993011c3c70e2e257e34ef852d5f4dd0a68a854e73457cb28197bd5f0d9e63c199e15efc7e61f8a0395eccc565dc92995ebc73e0c083355e4d1a67829e815e0c2ca2d5577f69486a6690577b1e287d15dccf624a457632e98a995c1c7a67dd56eb00982b1519c13e35294655a9d6ea5a9982213298015a9c4a65a956eb60a980612c981d5b9c132825878a551569b5a696e613284e660b56e760184da60456db0298c9a7bd56d33778dd231556c704ca0955adceb2315545b03194590e6c39a79256b34208ced5abc3ae1258c4201756a7128980d5a6d84260a84d2603568b04c84895a0d7e65ff84d25fb567f59f97c25f284ca5ef567f59f9806135980d59fc4ce138982959bc30e7b8566703c965b3e3900d532c4aa532533b2549339595d6f25c056534a78f5a4a4564b34a8469529d4ae5278f5a529564752c94b63d694a1590e0ba4d64dab36a95c958ecdba5d7563757a95d658ccf5a579562f5b296be3d696cd589cd26359562302f80f1587c1fa02f80ed586ce9257e53070ec83fe4c18c4a017550716f9505584c0c257c560f15e812611a43f703083f5555cbca2f4812a55555b717095b5582cd2e11a555708b9555581ce2e57fccb633c55fb031858e57c55f703195f332f83f135ecd7a31555ef3d6978956dcbca2f38d4a3358e0d56ccbca2f38d4a3308e0d56ac13e77855a73e2904d564ccf2561d10e40a555703281e1531d4c618255072f28bd204f80d607c54e704f85be124416301f87f679b8161536c06e62a54d75528d6543fccb643f54cb04894c943fcc6a43f94cd534cd323358e6625ea011533c07a62a54cb34b855218494c77a78469517c0c651754671738491517ccba516c55a1849eda0fc4c033008c0e359545703c907b42f8f911e5c7960e09079514cafa3d08f46513ccd617584052e3c08e08b8b8d512cd323634ddb376884226154332eb88ca27b8d7e505c81224d53f7269a00d4fcc28604e805d0cac0d60ca53c76699c0e13a9d154efc48e126813214f53bb0268c8e228881d365cd3e327850236553b76f59b723909bd14ecc4fe02881954ebc5a612451030eb83aa0ec91027319c621559ca54e9c03201381854e7dc2213899b93e6cf9a062537300b81894d8d3627369c3e1289d114d8d36212984ca6fe536370684b272d5317352a0614c4d31270f99d21339d114c4d31266c84ca65b531313884d6706530b3788a323a353070a286914acd3064ac998a12e99614acc4c64ac53076759c4212d9cdd4c0d30212f84e26ff530366584b265c52ff0d6813a07752fb010804676c52f74bd92fa71384da70c52fb13284d275852f77049d221399d054b8cfb244a52d327a8bed4b2d93212c99294acc4ea6fb48fb34c8c9e23e9f054a8c1367db524b7019c5e12b9c21463c5a6461cd4a123515b456918612e84b6670518770a84c6657515b7329bea13a9985449c2ce2d5cb1a2d55113444912674084a270a512712b84ba70251137329ca61349be9440d102152856e71a510373f854671f50d304d931e06150ab42a995e12899a142ac4b612a9c09418c0560169db1)) (q (ReplayFast.packedGroup 6 0xb291997b3c38e45c516707381c24c7916609850f30a79ece0cb4a6b43c8a697e9cdfe509d4267e953f70559fbe3e993f5856c03a06243332e782a20cc61570e29171781cba20559e051dfc77e0d361537ef8fd5853cdfe3d2614b13798e5641c1ce641517745d8fdd20dc8ca77e883624e822e22b60f72458bfd165c1a2165585b319a0f5561c31a3c787aa1ca446b32f8d2e15d8469149cd5a79f9e563038525438c3f25618ced2f0c0726164b4f2eb880224d49673fc90e23fb8bc220b81ae2d38965830d57234f94ba1255ea328d8a9628e4043010804e0795d47295869170bd93607e9891058c8ee0585bd76f59af5702c4c66f95bd76cd84b664d4e3f7029f3925ad35a8309341236cd4225a88d92cdce3e2cd9d7e3859d8138fdd867648e3e76656976f596a25a59ca96f5dc0e71084ae6fb5bc72e79ea16f0c9be2ab5ad71578dc1430c82e2c990c23e0990d6aecd7e3155ab72e9916673151071f591056a2c60e413913e57e5a7b124878a125513744d852545bdade2a9916e24b8b2e7e748233238821586c8e621a87f538ccc3e364493f1a886aa6c646b3361893d0f3d61a0f346af1ab8e323919bd51abdbc63869bc11a5da7a1ab9ab61ac86966ae5a7b69e9a8a71286aa7095a8b1a686b670b5a7b69e9a7e1a79a896adc6ae6ad86a66b546af1ae86ae1a89d45824c20264d5303824940d4acd2b24c084ee1309955589ce225895ac33879625021c086020808a6b0408769f808670d4c7f31f86ba02083cd596c07259680f140fd02a40f846b0fc800e11a61472e1837d0d4c1ae0b48351783ca26783590f2c8990d850cb922739f1d7efcab66b282fe7ef613f01480360634ca33289f9d84ecc8a3b2613700f804a079532739688764c957730a183254a2d7724a2612f84b94b1596d65a0f261332e8973984bcf6252a612b04f8499849cf6254b45970bf877e16552e34b88225848c7aa0c69f7677c8afa519837d41ecc6621c80fa41e87f5847c13e122611b3178cba21d8e3e33c6117319839a834c7f642c901980bc21262553c74f1a0d153ac14280b4cff1238cfe12540b72cb80b52a7cd4e125498f2eb94ea2a74847261898e21181dd844c8ee843c11e059610b031855a0fc53c784293c613284ce67553c784299b613893c5842c4e613a84d266960d3842a0d265684ee4f160d3136a0d1842dc1e65c84d6710610716a9ff9840cd4e123509b0a790997f4cbba2e49fd161dc2860ac42c34c781820b04ed72938a563b5422b277822946dc9ce7f09875435c8c226981a62e881560bf83463fe8fea3fc90d63eb91b583fcf1e3d060fb0198c5e23ba0f721c87f583bc12611860eb1c29de172fc5026a94d531a0868600f8c361014b5b35484912abcab66b28b590c1cff20c190e22ab8961439c79a43946e73549cbd066c5ba1c2819a1b98499434ca4e4344887277888516cc05616c53070a29305466cb0e4664fdb8018fd97ebdfae24e5fa77e98f4d838ce8a2448e7d3fec1a63fe895d836cd7e3a35fe34df97251e9c7a67f860d313799617d0d38e7d09f05187c4721878535832c7e61f78945831d79a3d797a1340cd0e34060bb2c59e95340cd02315605b294a05982dc1d627ca0b3232898d82ac2ca562543323289ee25048ab34688a9376ca4e2f288ca27b8dda50c5e772f29e75829c8162a6609f2f288ca27b8dda77a8d7e35c98cd825c1ae4cf60933d69411823c9222438985820c9022e2601f42c91452d6c1a62d68ac62585fdf0c3a01d279c8ca2799fdd7a3c7a62c150432f28dda63345970d385964108ff150cd4327a358cf3158f266335fbf23081a67ef43073fc9aca438911a0c1603b23289ee80e607f4c889ba5b8601f068a01d81ec8ca44b6077281a039095c25a0958e8d7c8c7720bf9f2146bd1ae4164a6b0a88a6981cc03201582b1817d82e3d1605312e9b39812c06e31d83cd810c0aa0af603f1059b0180dc4ea6db602b42990297c6ca9a7c6916d804c0161c95f8b1879f89803c2fe0a78aa9801c3b20eb871d7fbcd86190853d7f6cbca23294323768f262e281ca0055fc71e99df17edcade7eccc9a32590f543ac09e0ad4ffb43a8ffa0d1509f4279e957ebcc9a3645fa334f8721311cc463644a13284880224e405f032805d7e6ca1e09c5f8f0b282d24f35f8b11c85297dad49a51d87ee5225f537f189397d3d5ca06992f17d2ca1e24f5f432048aa57cbc0d6077480f4c7818902dc80e459931e1fa80b544cd13237889fe2d88b662618af23d05f27030913e57c5ef720498057b8cece2df8b667fa88127b85ee72df8b662a588027fa9ee3325893548aca9a48a916d7b1c6fa6df5eb328a8e8d7abc9fe62d5e4b7a29e4a2075eab35488d9781c9a67815e8f3c98b8979bcae63d0488b2ca8889792cc9a14b5e432ca931e73151ab3268c8622a513337889fe82791322fb50973218d1d16bc39a03085ad2d7c2ca4259f221a6987d2aec8c22ad8b5e2ae91a978dcc2e3138ec978ccc1e) (ReplayFast.packedGroup 6 0x24d8d8606154373108c4a3148c3a30a97b24a552b347c80ea49b43b70d483b64ac52d74b59c126fc84aa659542f7f09ffd4fdc38e47644132678411431c2fe4319e954e6db626dc52e30bf967a7ff4b732de8b722bf52df3498c76358954a53652d74b584ce12d9cad4b5d9aa128998d48dcd3e5394dcb4b88bdd371cdc63038dc946dcb965e4509f427832d46cc25a06451ab36099e534ecd3a45851530d885c678244fb13e938d424d092574510707f9851433d43650e87ee50f50bf04a9e1245e50af0c08b221fb81560a89151424cf5a3d895e13ead63257a4fa73618e853e4cf521a24e2b0b38e293bbc9a64fd4a6b3a494d9299c2a22e78b1e4339ea63c18a6921fcb9e2c8887e2994ee30bfa15279e4ddb2c898bd306c1a626c882e0b29f9664343570b281a23068355355c7ea4e3488303a8881343c36207a40df03792d68414cf701680360ac9cc50d2c2fe20c86720d24c6f0249f7d306de5208a4b4b55283c92b3cb9246d4ab32e582fe7f09e91291c0726164967343a0d9257ca1e36748e371b9a1e15c9ca9036cafe036837d217cb1a3fd48472eb8dd91a3c68e7ee437b0de83762be8b8659d47db18a97791f5c052016832681646671cf874d117d122850439f0e3885d0d4d59a0d4839e4e6942e5678f5656582ee45c98b60e2838e2658a2228589fe52f92de55b957655e80ea4fd439f0bb835245c838e2b082f25668666559939a50b94be4b7887a0b38b263fd829e0bf956a3f08aaa77c9aca1dc939680695410d4d58e808a056199959a48e92365658b1619282f24e695663ba82ce117839e52f9df281388263698de25508ade2bc982e55e877234481ae0d4830625989961f5956d117d39a55982ce0bc86661178f1e63f831a84887ca1ca47d746a8e8d199c2f20fda0561e4879e0e7d59a55a839e559446f0bf8aa9117d56a2d5942d10dcab278b441f28898b5104cb922f7440b46989963a143f70bb87be45c439f21e94bd0a6cc863988d9109fc84607a424f2459c5d08dc0a642440f73239f9d01ac0a208d401f01a801e13184ae130a16a355849e31b80f677f9f0a32a9e0101ac01e13184ae85a849e46c806a03d843264da17e6da40f71f19af501ac01e12ba16a01a8872093843203d424f09f9af508ddf56061406b007a16a01a807208d824e09fc446621424f10c823712b9af603dc43a624406b00784ae85a806a32e827e10ca16a01a8cba08d406b00784ae85a80f601a824e09fdaf61039b21093c43285a80f601a82371069aed03dc0f631c801e131a16a1279e56093914645390b23e387f6237827e08d80be03c81f60a6840a06499290a6c19264b427f00784ae85a9af66c8846e10481f65889891093cc7238e8cf108dc236622840a621423710784366bb40f731c901a814902901ac0f601a801e13184ae85a849e08d827e10d992a67f808e0939fe509fc49e6bd9936680809685e40f731c801e1318d2a12b839e85a849e117857215d856e03d823638e8cf245190b21fd88de239827e11b99360949b6509fc43664a99fe023824e7e442371279886624985261980a208d40f731c87d60308cf645091464538d5a306802242c8f8e0fd8a46586985a1fe80f603c82ce1998eee35788e22c3829a0898fa63eb8ab609f895e2d287da2b34cf70308c721f58cf633ca11a357985a44190ae42f8ee235680223e483f603d80f20b3866608986ce61b8fa946cc01e12b84c285a8d5631bdb7210c9b5901accba21c807231ca1160e68d5e564401f46c9b4231ca16a6bc8d56127843a10c843e623a1666cd9b46007a16201a914669280a231b51b385a9af202cc0b212791b131bd0b231b5b532eb882931bc07221c87fa6168a5e23782be01283c1007c49e85a9af2355a16685880a26cd938e6d48c6e0078f76453806985fcc927c2406b103843e6c79b4632e88723908cf1007c06a127a16a6bc8d56859a162028938e6d48c6e007887210f9b4585ec22e7f9617700e818585cc136061616b3559b6213484ba1f19b3508dc12a08d605342c910e1fd8d5e33c4c7b31e993e64c84c26525b736bc9b121309afd6d8db62139a0516d8db4a12c9b9d521ccba438409b026a00951fd32e05792bd4ccd3326bc84e26ce533312f84b66bf52c33da8d9d298ca62054815a5214c7b31e9b4a12f9b9d31ec4ee1319b39298d33205792c1160c58264c84a264a458313384aa6bc446f85ba16a1279b3664d84b66bd846e02c9aa511bc49e12d9af632789266938d9e3da9b7634c9b723489b62298947e6dd9b6212d9af612f9b5a1278c9e2499a4e01d81222a88ae26a980966248c7a327892669387561b698ae160846e40d913e79a96120079b2221c84166da458300a802615085820779a01807e01e33e547f4d08152056947d85bc49e064616b127a166064a161859e16613784c66cd61676d284aa6db616364d994a12b9931857cc821fe8df737d83c920ac0b220a4ee73b98afd7efc82e26c8961299c2a2299519b))) (q (q (ReplayFast.packedGroup 6 0x5b8905a19489aa26796d625996dd607d802604899603f8f1644996aa495865226a899e4169692259969d604cf1e5bf91265b058033c789b65ffd6e244996a95ddc2263c78de249e91262d582ca5dd81d253f57774d48f624d6527b5bf8f625c0460706791a646d911a4c89aca0749f3254242270678b1a3ce8f163c78b662588dfe378897a49e91a646d912a498925e57096fe3ec8dee1808606089835205381565ff96dd49ec9da27896fe5c8873e0c089c65dd874e5e649633698f162df8b6603f896226589da26e89ce278975e5c4927a5cb8ac78119059258cb1a0a78f1e46991b644691225b88ab63f289622b182e95ffcd8a7be43571da83555f2d6623d896695efcb9642e57937b382ed5decd2636f50e30318cba15690e15b6c232587567b2ca922958cdc6e1639d19587c52a5a383514b6cc9e4b6561b14b96960d4560b0f6852a14b8d8a062508f7eb8d991a3c68e4234a5b2969d45578c5be84755d315a8611294c3ae2958a5234f9e9956ac03a778559f2de9e6d566c55258255972938a5a810559332ea109563cc6a55eccba33c557729382ed55bc55e584526721c926555ace6a34c8e09554c0be08180f152fc5320d4405f0238a52296812a01750eb2938a5a43a543f2b49bd150dc5c634349432eb894150bccbe57ea02a37053f712999d5131d3f6131998213099a5131c4ee1319ca94fdd9b672e84be74553b74ed84ce13784aa6ff53b74ed997212899954edc4ae13499553b5cc963b54e073078c22381537701180520774fe73f99fdd1c4c3ca40c9d711c3c7121c345831609bd54c9d32674b8e3a74c53273868e2674a528b0c6a01521fdf4e068a095181c60621f527f21c87f949ccf1e7a3526b08793253a5c3823a5526701ca11541ec07241e4acb0228ac948ec066587521f2c9a0cd454c13e4544f132c88f110dec79e0de521b022a15d485cb2a6ad520b31c9619480c4ce53351c732091c53e1c4ae3e151ff1409ec10a6cd320a64bc30398bc147ec23a83d51f73a6a13947cc5ca83a51ef2e5a131142c50a7e8414b0529ea92d6c14a2d651eb5ef80fd479d7ca03f4bbb60480fd2aecbba2ae51e32eb9f411bcc3221bc51df05f9fed474cb1a7a54a132eb8a11473cba679051c702287fd470c6720ce51bf2e5942d466c08e7f950d74f1853e0d450af023813209481852b2cc822b283c9426c0a65b6892e4dda00919ecd2e154867a119503331d98a93e1c54e04996492d0c4d213799292bacbae8294a672f48b8a2ba837122acc7653648834ed88823888e2e6f348836db8e166da482f17395a90fbc60e7b683ed10dc4366cc85526c7443715785466d343876c99b5a1579ba10c3c78e074851d0adc2d61a09b7d0a8c73e19687620c382d2426846e2d0843503fc2a203f9212299929a0ad96522098ade3bb42b760891f240c92850a8cc4a30a8eca48480fe49f82a25ff91da22a929677b925a49d82d243542a3484927e4a680fe49b87de601882e0a88a4249d42a32c2803601682b64a59e1633a89ae0a8927247b82ca0e188824d043873108c2a0e142a347c82a23c493f6699482f1f79806237803601682b61f792861fb882e47c838e55a4f1326ca0d521fc15208940ff3c480fe4a4482f47c91da484928649d926e4ac89a620b87ee21f4f134898f030e2958103fc0fe4894eef1f7803601682b278a8aa103fc0fe498929a3d6929e1e3831a2f5805201198fe7e09a460e094362be8de6079837d290cbaa640943d0e1d8020e18a4133dc01e6db4a6703f92611dfc1ae1df4a431f787e62868baa24e495b1a2873103fc0fe4a648c30e38f0103fc0fe2308bd650d48c303f927e230929648487de0bb976245c98b60a591f20e2838e2658b2648991da0b290d6835927677b926d230c0fe4a2438705f8d9103fc0fe0e1929122bc7de1f989590e1d27e484838647c8b960c08b161f787e22909f1e1048f5a26589aa49d929e49b86b22308a660cd9ef23f780e63f288ae7a58ade2b892260e09551299c2960a8937e4a14a432e5911e19f9e82494495b2eb981d230c74248e4387476921249f8b9626e91f25e4925103fd27e00d805a25680fe0e3a0f228b91720ad91f20e1928649b87de26687ee6b882a248440ff256927e2ee88aa50f80fe47791e247a91e646f83022e88ac20e288c247d91723c491ee29087ee52f40ff22a803650f8052062895a49f8a6603f838a47e91c648590ae33d921d03fc03601181161f7805a01491720ad8eee47f80fe47087ee03a989d3bbceee4d08f8649a4eef1f782a2697991e1fb81564734a67480921a49991d20e280ea26c91722999271256d27e560838e22a943e33d91f249d82ca0c38eee466895a47f519b466926d3bbd20a4d0926a03a8eed256c95a470556b0a89a5d559dcd672c84ca6fd438749d92260e18f011acca1e05f86b1552ca0e3618b4d550d7624f5980552fdff678148ab1f787e22cc8a2222a543f1f780361f980522ea98c677b8a162ca9f52) (ReplayFast.packedGroup 6 0x26a89b6267845a4f9940a4fa954a0d4435737893a908acf1e3c5868603682f23c793ce55780da5038f1e4f683020bc873e08994023cf8f162e18f0e2d9906e3ba93fa08a8a0a0dc837a0b5922a0b1882e02b88360ac9e2e6678c964c7875e45693a20d485b614c422b3d8940a37993a21d782290adc7ca0ad42e384995310aad6e25d996aa545873e22f42272d980da2b0938a3c793da0c082f21cf8f1650382aa08993a20d592aa7f78fea19f9bc60ce832e4fe93ea0538b2a62d89ea0b842272d98f160bc80da0aa940e3c793da0c0873e0d582264aa42ab0a582aa59e93f90d5dece78393fa2c2874d089c0da3ce9dde502a0324fb8f1e4f683020bc873e2b0938a3699bc226f8fd63b89bc60cb93ea4fe814e2ca82e1036cf3a36982f23c7829e08980da5be8ac254282ca0d595c280c9dde5b896fe5c09eb656296ee3f09ece6f093210d5c0da3c782265be8ac254282f20b2829e5e496864c887720b9d2e211b96de2c89dee5b5422b1f29d39036c2260d582f23cf80da08a89d50b8cf3a3c58b7e2d98bce48a88367ec89660fe894508ad34a3c78b861e5860657596be196875e0ad40db0d582260c0978e2c982f21cf874e5db829e3ce8f3e2e18f0e2f382e25d58dfe37895d65e289ca54a822a03682c656296be3f0865a1d786ed036cb862de89c6036422b2b88b2e0df971a06780ea43682290b8c35608983025e38b260bc873e1d3976e0b9829e3cf8da62e18f0e26989a25ce952a0dd8ae22cb837e5c6819e03a9fbe40782e10ddcf3a3cf8da63c58b7e2de8b662f3922a20d9fb22048946053931e0cb82b23f582827738ab62bf819e7d143573ce82f23c58b662f383762ca98b659e88363079fb226b9ece0d592d220489b10d5c3020a78f3a0d58ba27a08fde3f289725d98b267a58ac2545497327d89722dc82c6562935a37697250d5d72e4cd913227d8dfe2b097425c395c60d5951126bcb660dd8b2a3c5967a20d9fb230791720b98f3a36982f23c38bce25389660fe89a626c8ac20e389ad26ccb2a2df8b7a2d99dee251931e0ac803e0a09ff926bd5122689335269c3022e88aba3f59e81268c2ca0c08aae3fe8fd62cf9e81259cc1e2de8b6602b90f600f82822029ff920dcb6616c8eee3ce8f163b2954e02b8cd20a08b71201c2a24c643775e48b660bc82e60dd8ac220188362c39341201c3021cf829e3698f0e201896677b89f626897525478ee25cc49a32e78b0e1d39bc65d9974a2ae8fd5259c3021cf97165c98b0e1d348070c0873e2c88806547874e54c48070c0873e0a782ca3c48dda3f08fc66b2867e59b9bc65d48dfe57343770ae873e0a78bfa1f29ac50b9c2f20898b6626583760b9880625998b62fb8b022cc838e20d89be26c9721259c29e5e289be18189632699529201c2e60dd89960bc82263c68b7e2d98bfa5e289ae26f89a25c6934a5ce89622848b4e2a5817e7ce42e70dd82260bc82e65e2975625989d24d289de2728805277c606275c9ca54a49d326589de274971a7b99739272c29e269c2a25af49670bc89635db86665e3480754a81d20de46672c3830219942e726582f22d98bfa62d8bee2b68b022cc89960c0873e0a78b7e2b0838e20d8806262819e0b9952e277950d0b9c2ca0d18fea3fb867e3f2832e08582e5201d75e27797110ddc99608982f20a78f3e2d98de637883765d595ca2b0990262d951607a887e0ae876a67e437726582f20898b660dd8b2226c899a20198b664088370c0873e4d6874e4d0480747a8f162df8b664a3934a5ce905a1948d7e3a38c8e24d437726591ea3798dd60898f3e0bc8f163c68f1e0dd928e5c688064168d02269934a1949eb246a8c9a32783521d5918622c968e09287d10ddc9962d98ac276b98b60dd97267ad9715201d1ea3c58b7e2d9928e5ce8ac65c646072b083824d243772d9952a76b990254389b24b342273cf82f23c58f1e2e18b7e3c38b662e5822618180fe20183760b18abe0b2837e4889516542905a7a0830246d8fd67f4899626a9512811950d0ddc2f208988063798e122d5860603f8f3e3c78b865b895c20dd89625dd899626a899e259437706a81ae4c8950a0e08375201c6062c6829e3cf8f1e2018b565b896fe26d933d201cf1e2e182c60b2837e54b950a60091b5181cf3e2e186060b182ce0b2837e53f46073788f1e2d59279089cf1e08982c620186062d5925d201c2c63c78b56498460706797fe25e8de237f82c62b88b1a0a78f163c68f1e37b880646991b6181912244a96fe5708fca3ec822a0b996d634280e63f448070b18ae23c788062d5932227896fd201cf1e2d9981227589ca2d596d65b7880620d57ff3c797fe25882c65dd980226580fe26a899e2d589673c58f1e49793225bf96d65b7905a19489655ddcb1a0a7933f61791a5089cf1e5dd822646991b6475d1223f2885e5a1422703f82263c58b7e2d98996600981e475933e4d4905a26a899e4caa0464cd581f600899603f8f163c79812607925e)) (q (ReplayFast.packedGroup 5 0x651496331a98a922fc57616bc06616b485f0eb91f25ad436f2eb9e75034c0d20db483703f8e0a41c8e0120cc4ae081854e3e19e9e184480702b82b91e5cb7e2d994151d3cf163c6905e46446ef63b9e4e629468f0ea83ae17946773c58f1a4169191199dfe60099179181c20651745b70099f79116cfe65ef43570c086767f7434f00a9f550cdc7e203f91e64dd8de226440db0bc80da3c78f161a1946e51a865a0bb936e52c834e528887a5088bb63ba82ce0cd8b860d592c61168ade2cb8f4e51d8a6e3d88b3a52a90c23789491116c0da3c7946e0cd8f1651a82f24db94b20d382ee3ba82ce48392122d9922a0a5958a3f0907638a875e5118376379939260b862a102dfb20898e7d0dde12e52843570e087966df875e511434f036946a3c7946e0bc8ac20cec87a50843370368f1e51b82f21e7830751a82ab508887a52c42273238c8a43d40db0aa8bd60c1822603682f23c7834e0cd83920ce834e0b28b560a78f1a3c78b66498925e5c08f6282e9eb65bf8fca5bb8f4e46486524488ade7ec84090d3cb1a0a78f1e1d6846e0ce43372c6829e3c783363d8833a0b291d211b8b563f296865bf8fde1dc88325708736678433b54282e744994fd0aac3060bc82260a78f1e0aa89625be42ab0c182f2089829e0368f1e3c395820e3833a1cf950a4c882fe0b282e61d6833682a8fc26b283464e5819e50982a90b9c2ca0b9433b56080da0c182f2089838e0a78f1e3c383362c987be3d3833a0bf82ca7a58fc26b2834606794260aa939620193210cecb260a78f1a3c79222489950a53f92ce76c83021968ff641b8fc6547867e419833a1b095123ad9ef50cdc29e5c095320a896c90c1c2262b082f203683061e78f1e5be978e199976e1cf928e4a4829e3c68b7e2d98f4e46496be2b79fb24878fc619f9e820cb91ee053881225143073c78b960c1867e7a091d61e78f1e2e18b7e46989963d38afa2bc8372261838281f43073f1911e21791a62658b862df879e3d38afa2bc8372261838208ad6aa26e9319089c0da0bc82264e28ac25008b964f3822a4478ac2500879e5038b162e18b7e2f789963d38afa2bc837226183824fb89ba4aa422b3c793da089938a1e7940e41b93fa2b094022e583021cf8f162d9867e0cd829648a8ade3d342273c793da3c393ce1d8868e63d40db0bc8f1e2df8f0e36980da08993da500873e0c0940e2c5822a4e2874e4fe83564fb83064e88de64ea430706b876a0d38fea0c1908a) (ReplayFast.packedGroup 4 0x6ea86226d786da1199b3e1188ffe82886790c8c7921889b5e1e9a04e15086da0c88c8e34788a2225989a6eb821e182904e411922e1189b3e11c84860f1867b10f9b010c8c7921889b5e81385421b69bb21199b3e1189046182860e07d8e2e3968e420c89bba6eb9bb632a8912512446711c83510f1c3ca6ea84666ec8c6a0f198aa0209a5a0fe9bbe1d286a67b19b8d119c3ca6ea8c8e3478d9211943231e49b021889b5e1e9a04e15086da6cf84a21188ffe411a0a21839baa3959bb2323832234784676ed88a222a9899118c5423569e7e118a0ee119800e6828c0e34b83f26ee85da6ca43231e49b021889b5e6cf84a281386da0c88d9a364892e2448df26509bae6ee821a19e43233c7875261c852a0c880a624b81891e9cdfa3be87a52adc71e43b87292abc0da3d14a6f2df8f3e2644a13470a001234cbae234494336186b205f8a1e47785367a186e625049df1949f99275c8ca7b449d33c78731272d3b67079cba12d99b5271c4922d6848e0c88b891c8c72272949bf859a16126ddaee6c086c66be46f312386f212449b32b994e9050c1420df488b60191a222249af1ea9289269c5ce032897a0908971268ce167d9497304f81e5259db666288212))))) (q (q (ReplayFast.packedGroup 3 0x1379b020f1d94204c84923089f090c8c79281386226d783220f19bb21189bb613484de00784da6c099426e380a213e9e466ef44630c8849e1e486226d7a04e36684626c091fe6cf84aa0c49941118d7f63c78bce13284a21339b8e6cf99421c08a890f1c49e6d783c66ed829a45884866cf85e6128a03d0f1c49e13484de6c0a17e65043231e486226d787a681385423cb86da0c89bb21189b3e11c84861829bb647f9b020f18ffe4008d5a41284661838e2e6ee460b1508e42183904e411913e44284666ee8cb65de446717085ce6ca9592682446315084627ae43231e48322) (ReplayFast.packedGroup 2 0xc8c3221d4879218c87d10c8c3520c887920f19bb6127882623e9a450c8c7926c083226cf84a212c84610c8c7926c083c66ed83225b1994213384e2118db5e1f19b8d0f1c49e0c8879200783c66c084ea650931669143c71e483221189b5e007849e1f19b8e13b83c5118c01e12784d2)) (ReplayFast.packedGroup 0 0x4670a78b2642744631f291710f1c34e61da0e5)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(4,14315832778760),(5,6838640511356036),(6,8353908593595524),(7,22859012653),(8,7009925527627107332),(16,14179608895631),(23,14521590422153),(26,11841935057037),(33,6909078241572869),(38,16313948932745),(43,16797136956050),(44,51726893),(45,15146926024837),(52,6732192562617994),(54,130811),(55,1206513735508808806535335),(61,16039071025805),(62,18151611834377),(63,105667),(65,15971962423431),(70,31590016667),(77,8811378329066123),(80,605593606955883048860464278),(82,27702433451),(88,1007151529888315349514),(90,25028816327212),(100,27425579149),(102,25682597543),(110,3500961728144154244),(112,3501489495608205956),(114,14321487258247),(122,14179607584911),(123,16524007542981),(137,16042431721685),(138,14175565029942),(141,2309849960702234670221),(147,16039741299332),(149,8495682650710669),(159,2198916658883004014218),(163,64317079),(166,32140284588),(168,1064788298824954388),(170,10865610615324),(173,6698043684191282),(174,108693),(176,3970781605596039724),(181,25543392915),(184,32253723166),(185,2849691910161316377),(187,212),(188,52),(189,16309915047562),(190,14871377054916),(193,21221894684),(194,4602165306088579234),(195,14250072424081),(196,62212749),(197,3501489495608204420),(200,34274623550),(202,8989220298903183),(203,19524392069132),(204,9998206727893516),(205,8988603439733918),(206,5567453780011548),(207,62738063),(209,19657937923086),(210,1749582213826227220),(211,76427),(212,88108),(213,849633170413145303057),(219,8810758510844570),(220,13078217176214),(221,63029276),(222,34267545230),(223,13078081645710),(225,4294053624159434799),(230,20217631100425),(231,30256766609),(232,16524814698668),(237,8316454204688524),(240,14041897835146),(241,1182753896725525078026884),(242,39209687077),(243,2003120250418372100),(244,16867739158707),(248,12814822948522028),(250,20210785996294),(251,2021205156455536679),(252,20217228447238),(253,115391),(254,64326293),(257,30915776134),(258,4349859687687105200),(260,24202298039885),(263,32405564105),(269,8385585190298159),(274,4403688948722071564),(278,1749969175347739153),(279,28875219546641),(280,59091645),(281,2181856928273281548),(282,10505161318356519),(283,3100489519739412),(285,203625),(290,12805221734026),(291,16105367754923),(292,16103756617354),(293,16105367230090),(294,16105367754378),(305,4258024827672092717),(322,31859234459),(324,11842739051140),(327,13081841319566),(329,26737793322511),(352,6204153852401709),(357,1173351524601920502289),(358,24754744513126),(359,8953355323399339),(362,8142874722520726),(363,1894048284620626441),(364,29584632483),(365,76423),(385,2021310365301480969),(391,4258025584266125964),(395,4348554146996362376),(407,32936921749),(408,8809175004832915),(409,7259960962522765),(410,10703760611107372),(411,4601920599118922911),(412,147229),(413,4602519489358691490),(415,213789),(416,48850578),(417,63534259),(418,63530642),(419,16380783058595),(420,32529540754),(421,8597929985124405),(427,16386965454961),(428,16588959996561),(439,586250867773563779649455258),(440,34291176167),(441,27295046827),(443,2253895264338122402312),(444,1206365692757855750936747),(447,39134349),(451,4006951489216804523),(452,2697482941874087938564),(455,13081982624938),(456,1182753896725522791618731),(467,4602518591441034914),(479,10071468406488602),(485,8847525982609613),(501,8811378325157022),(502,16586675936928),(506,15147331832453),(508,11405519212284420),(509,11406618723912196),(510,11406619797654020),(511,11406619798702596),(513,16797136923282),(515,3970782161124006538),(519,15695473642116),(520,16040144767620),(521,66972859),(522,16797136145029),(523,32126883471),(524,3948146684861961),(525,2217922979068116565154),(528,7297069754424454),(529,2226677025043123094682),(530,15833181032070),(532,6836920374334601),(533,25140739731),(535,310080955790626680631388362378),(536,1737206710003250518565),(542,8322989976095),(543,14179603856911),(544,8390129538383985),(545,2183723079348530193),(546,8600685085300936),(551,16524806543015),(554,20080728492553),(555,8494098487779980),(556,15970888681608),(557,17488500085946),(559,1025688344169342310921),(560,59087505),(564,8318176627595403),(565,4602165305551708322),(566,1130697148568806995342474),(568,1737170469836129591343),(572,31184733832),(573,8495682662785167),(577,4511953607518947994),(585,30646815381),(591,8596278272615957),(592,1139984723146309065333393),(594,32123213479),(597,17548748611744),(598,4512127327259931794),(599,4349824847984285841),(600,20080191621636),(601,3753198353402339345),(602,28491966992),(604,7259960828305030),(609,16383207118022),(610,14321487285390),(611,16659160341140),(612,16383071587470),(616,2003440560365408300),(617,16452051345033),(619,17548748612767),(620,1182874106877834518150810),(621,3429009964520205860),(623,8315629299898413),(625,2310066204542032763051),(626,4257602202084890669),(628,8985096728695962),(629,8318657934755985),(631,8493542679058568),(633,31998188233),(642,34282487967),(644,1172757472211851555857),(656,32405560003),(657,22279223282185),(658,19257708261896),(660,16317849118379),(662,55407795),(664,14038132087309),(665,4511354096107732634),(666,20285678963209),(667,8989291306385038),(674,4511953607518925965),(677,32805067465),(678,15147331848340),(679,17273598334602),(680,16796599290004),(681,16797136160916),(682,3100489518952980),(683,66972862),(684,1750498385116020253),(685,6697975101863058),(688,66962079),(690,5232362018853),(691,1750498178957590033),(698,14872049166469),(699,33200881823),(705,4602483407068946082),(717,4295746327954907708),(720,5781250957926957),(721,1644936749329871821354),(722,49007581221),(723,8318177032639689),(724,14041762306692),(726,27291900075),(727,558052020760602333688857),(739,27417975433),(742,185097),(750,31734471363),(751,17205151229087),(752,13491065852421),(759,24202299093072),(764,6626916073285685),(765,30256771232),(766,30256767136),(767,14045251968653),(768,12814822678501420),(770,23130361487),(772,8670639898856598),(774,5438644695569),(780,32274501324),(785,16524543875235),(795,26882678921),(798,8316453933619245),(799,39222266389),(808,16863704746637),(829,8315629299851309),(830,24755147166280),(831,2199384611858842474150),(834,8530729728574626),(835,7261129466519695),(837,31854774925),(846,2217886914535896995994),(848,8425243860378778),(849,8847524773337796),(852,25011510439),(853,8635318493599909),(854,199463),(858,13150431041165),(859,1182781566487173585507460),(862,2236333553466789681826),(869,16524537583269),(870,32274487468),(872,201485),(874,7259954914582062),(881,12886153900104750),(882,896327513966534466572),(893,43638872101),(897,17487022115502),(908,16731107346604),(911,16868546291884),(928,32677140652),(932,151333),(933,8985368246166148),(937,146062607159184021505996707411094),(940,17212950832818),(943,2021134443440513028),(947,125652),(948,20562168798252),(949,64346835),(950,16383207119558),(953,595841864647958121852769412),(955,56732355),(959,66711285),(960,115359),(969,8847113526539938),(973,13449173917031486),(976,34291182830),(977,34291182782),(978,34291178686),(979,34290130110),(980,4602237942708659886),(986,125675),(987,20149851937836),(988,16524545479372),(989,207685),(990,64317074),(991,208749),(992,221977),(993,20493046666767),(994,203529),(995,207625),(996,4602130050979814546),(997,187185),(998,3681070253720017546),(1000,199439),(1001,8495816879988909),(1002,34136965678),(1003,217873),(1005,7588219999861902358),(1006,16590036636296),(1007,204565),(1010,215833),(1011,2309849960703166847620),(1012,8177645703238280),(1014,4512127327398609055),(1016,8495404563128493),(1021,9857678894709273),(1024,201509),(1025,16524545476653),(1029,211839),(1035,5318195852086902318),(1036,20080728492548),(1038,1750639123141246489),(1039,7317582353863300647),(1040,298910405483810527054027113626),(1045,12944406560401),(1048,17556679805075),(1049,213813),(1050,215861),(1053,211767),(1054,3699591016882185),(1055,8988400770710690),(1056,185125),(1057,32946379468),(1059,2217886949581217421452),(1060,4584116887258193966),(1061,16524545215688),(1062,4277589541349825160),(1064,204607),(1065,208751),(1066,3212766672973224491),(1067,14385500985993),(1068,201541),(1069,5858627669931890732),(1070,24202299085329),(1071,3718155685171633805),(1073,1660425014953128468),(1074,34283536543),(1075,3826243863183645724),(1076,2309849961116699009165),(1077,16243075664012),(1078,36648003592),(1080,2165675699791482383),(1081,34291180207),(1082,55388813),(1084,2114708356470792),(1085,16797136956100),(1086,16243074877580),(1087,2021525323584129549),(1088,13080365655087),(1089,2887238926039522824),(1090,199535),(1091,208745),(1092,4257672983957496877),(1093,201581),(1097,3416945937627673),(1099,17555867407561),(1101,3736558744915471),(1102,1750498175462418449),(1103,203559),(1106,595841864647956746922434186),(1108,6731987746365065),(1113,272870072253681146879520358033),(1114,7754883347613836),(1115,8601302889474189),(1116,59091616),(1117,19596466991638),(1118,7259957204163206),(1119,2198555448270330287631),(1120,203637),(1121,16448965138603),(1122,30255718605),(1123,16448965925035),(1125,2310120247737570400922),(1126,11839114910345),(1128,15695473642133),(1129,24202295917081),(1130,4367980190405057186),(1131,2356363878522562372770),(1132,14389796225677),(1133,3418389583510041),(1135,1750498386051349014),(1137,22276404709925),(1139,7931148401453197),(1140,19254480744980),(1143,8493546444507281),(1144,7508381876430980),(1145,34288797329),(1146,34288804035),(1147,30118296093),(1148,16449637537418),(1149,64875241),(1150,28103220877),(1151,32274470565),(1152,20079521843725),(1153,2180469704667532916784),(1154,11407237869474308),(1157,7931148401453193),(1158,5782117832741),(1159,19257708261908),(1162,16659698002580),(1163,203557),(1164,27425581709),(1165,16309646347919),(1166,18145167022601),(1170,4403828865614538797),(1177,3699591022661129),(1178,4330502426412212745),(1180,8987709010697890),(1182,32261063226),(1183,5840366359381545476),(1184,2021310365300957188),(1192,2309849960698873192589),(1196,26894672393),(1200,16868141275308),(1202,3068228997557279244),(1204,30255718093),(1205,3428939870648695853),(1206,16317298068616),(1207,3948292177152521),(1213,4258096021861596205),(1214,17556679805063),(1215,6133165420781190),(1216,66634264),(1217,3356988173729469572),(1218,1206430545368884688543888),(1220,4185967232828887085),(1221,16447354001037),(1223,15147331820165),(1225,8390129538359856),(1228,6626366317419021),(1230,2217325329199181078543),(1239,17486997156368),(1240,4185967233640484909),(1242,4348800508206601866),(1244,14038541081226),(1246,257985602372919063354015758865),(1247,28642218644),(1248,13975596903566),(1251,32928516740),(1252,17556547402927),(1254,8316453934678061),(1255,2253679091003568709677),(1257,23128252557),(1259,16447756654218),(1260,27425327757),(1261,8315216172442157),(1262,31326309001),(1263,2180937797416389269156),(1265,8316454739974189),(1266,4331351606977702032),(1268,898506192869054740181521),(1269,32928516757),(1271,4401504215877573157),(1272,4602378266265078434),(1276,3500503850672786564),(1277,2180107440857894114828),(1279,15212555105962),(1286,32529802907),(1289,17555464748174),(1291,2021525393109437967),(1292,8495681052187276),(1293,7261129063866511),(1295,17209454072986),(1299,32128192134),(1300,14665218624645),(1301,11439870881041412),(1302,2021204812185214991),(1303,2021310365301481487),(1305,32123213455),(1311,4330643164830638093),(1313,2165675699790695942),(1317,16797136956083),(1321,17487018123292),(1326,4511425704497862283),(1327,8315629300946988),(1329,1911253443250233354),(1330,3948284123815949),(1331,20079520533005),(1332,16455819415183),(1333,5282166917628467244),(1334,20079520533001),(1337,16103487917711),(1339,15418303788688),(1340,2309884932454921880208),(1341,34275423411),(1344,2021451102789312516),(1345,29975465615),(1350,64349421),(1352,59091635),(1358,16868142848172),(1359,156453),(1360,15490522110117),(1361,31858448013),(1363,8989294401258658),(1364,9293628614382084),(1365,29968112265),(1366,529875341137305143610372),(1367,24978417176),(1368,14038137640073),(1369,1921854294739407362602),(1370,8425382369387182),(1371,20218437193225),(1372,27295045803),(1373,211),(1374,12674084652486695),(1375,14041762306697),(1376,115360),(1377,17548748608671),(1378,19257700396052),(1379,12674084645129765),(1380,20217631886863),(1381,55397013),(1382,10492577332614666),(1383,66968787),(1384,51730597),(1385,156425),(1386,16448965138055),(1387,4331880128472752271),(1388,16455286217899),(1389,32136582823),(1396,5480325431006601231),(1400,12804953034383),(1403,16522772542064),(1404,20218436406790),(1405,20218436406799),(1406,39489129999),(1407,12674085459118152),(1409,12674015933009969),(1410,2115545107720338216068),(1411,10492235614279183),(1412,20218436406793),(1414,8316454741559356),(1415,12942928595084),(1416,9293624185197060),(1417,6561154026617987628),(1419,66699318),(1420,2198555455556205698575),(1421,34150112302),(1422,8458422588595759),(1424,34150096912),(1425,66699292),(1426,10492439491008010),(1428,34150123129),(1429,34150118458),(1430,1299467442984063494),(1433,10313970974198788),(1437,34291182751),(1439,7859057902819373),(1440,8318859921670189),(1442,12805221734029),(1443,6626779440683053),(1445,4258024827678390317),(1446,8318861535430701),(1448,8316453904472613),(1449,7859057904404525),(1451,3356741605425482884),(1452,10317282419199076),(1457,31855302285),(1460,4367980327575576226),(1462,3392911073635279503),(1465,31859758733),(1466,39134343),(1468,17484860682810),(1473,34290103983),(1496,30254925972),(1500,12803069782666),(1503,3212344186721561108),(1504,3416945663425049),(1508,115345),(1515,9998691797842452),(1516,4367733418503521393),(1517,181017),(1520,4403689498477889548),(1522,62964276),(1524,1811173830294194124847),(1528,2180937797416389270180),(1537,32808217284),(1560,2180902046927863978504),(1564,17205013863066),(1565,40708740),(1567,10106032023692310),(1578,20079520532996),(1579,25140739734),(1581,59091664),(1585,32405565645),(1587,566865534806481813436712090),(1596,17548607307414),(1598,34290362002),(1599,34274623647),(1601,12874072276625),(1602,3500891359399975558),(1623,2180108711771348426797),(1626,63530645),(1633,8989295878964386),(1639,64349349),(1643,34282503355),(1644,1135511821040401456898184),(1681,66968763),(1684,8493755160682129),(1685,7189454645172868),(1694,16106038318730),(1696,4185966406041653301),(1698,2021521471803772431),(1705,31854774916),(1706,16311526185131),(1708,32677944012),(1710,2236405857767107429538),(1712,6561154026619312172),(1714,211743),(1717,3377775690885187002919),(1719,16317309627028),(1748,16796194523781),(1758,2355930438593145549965),(1786,16524537586317),(1793,10068163423646225),(1794,1626381703966952278029),(1802,16524543891627),(1803,3176173276195987983),(1811,4510297602468162195),(1816,17553723324064),(1818,12942929381004),(1823,16311525660298),(1837,8670639898832007),(1839,31854512772),(1840,4257600133638937105),(1841,7931148401453188),(1842,16797540657860),(1844,6132957785692806),(1853,31854774933),(1855,16312200418959),(1872,2180108774565633874469),(1899,32405567689),(1900,8989020060222626),(1901,31586339477),(1902,8989227832695505),(1903,16311526184586),(1904,13081841319574),(1905,16868545252552),(1906,28507736741),(1907,25543124622),(1908,12814822677698603),(1909,7189451020506249),(1910,3176173414194881038),(1912,16448965138058),(1913,1755833597797380152840),(1914,8495681052187332),(1915,59087561),(1916,34288008379),(1917,30253355662),(1918,27836912270),(1922,6132957785691273),(1926,1201699009486669683989658),(1927,8460704180427947),(1928,12186336434820),(1929,13763259208326),(1930,125635),(1932,125671),(1933,125603),(1934,8953286329195687),(1935,16311526184591),(1937,32242981481),(1938,1885177719484501546116),(1942,14327750677534764),(1943,8423450695245967),(1944,15212555105970),(1945,32932193938),(1946,203589),(1948,8318658068945035),(1949,8811239547181722),(1950,9997656972077073),(1951,199467),(1952,9998691797842457),(1953,28506688165),(1954,27432946341),(1957,19253272785428),(1960,4403972907420982416),(1963,32405564111),(1964,8495682661212305),(1967,1894291770786889143430),(1970,32930355365),(1971,59091601),(1973,64342195),(1974,156455),(1975,20287290891308),(1976,33752981709),(1978,16248049867460),(1979,8847524773337740),(1980,1659437721558722568),(1981,16798347274957),(1983,6996807129196185644),(1984,20287290891280),(1985,30646815364),(1986,30646815373),(1987,3419217036325384),(1988,4241209726855632538),(1989,12674635214932017),(1990,3970782161138690180),(1991,24202299088921),(1992,19661164658205),(1993,27296542510601),(1994,15966583984167),(1995,6133578140294794),(1996,19657938711054),(1997,14041896262276),(1998,16868546303148),(1999,11757088458445326),(2002,8495679036007052),(2006,13763931607686),(2007,13081841052814),(2008,6507146016273242156),(2010,14595961948700),(2011,11839786261130),(2012,171807),(2013,34290105531),(2016,34290103967),(2017,13763260256900),(2018,3393298446534386316),(2019,15895),(2022,4348694953204193416),(2023,15695473642125),(2025,17551299534478),(2026,19323213068825),(2028,16317309628629),(2029,17005580499157),(2030,38401764895),(2031,11759150042456590),(2033,34288006831),(2034,16864778488461),(2035,8495682662260881),(2037,8460704180426383),(2038,153024760132162741365794717377156),(2040,14664802037832),(2041,11839114910340),(2042,65923812),(2044,32946377416),(2049,25550747299),(2050,16313948932740),(2051,3100492473055769),(2052,1182384384255814359649412),(2055,22349965480520),(2057,4602343361617167522),(2058,188199),(2059,3392345773231579661),(2060,34290114223),(2061,4257601499295926797),(2062,17555867409094),(2066,20080730589705),(2067,34288793263),(2071,4602484304986602658),(2072,16103756617357),(2073,11841933744778),(2074,4348694951190141064),(2075,4472477100292633),(2076,83605),(2077,8988604112669841),(2078,17555867409097),(2080,2309849960703853933709),(2081,8809037429293722),(2082,4510297602473679514),(2083,8390194910039181),(2084,3176173268814012943),(2086,8597929985130549),(2087,1140123200426475392943258),(2091,34123072052),(2092,16383207119502),(2093,16383072362129),(2095,15416550027839),(2096,2310120247737564354731),(2097,34154279009),(2098,16247378249356),(2100,10386271933336068),(2103,150285),(2104,8495820101225136),(2107,10488934797694479),(2110,11407241090701833),(2111,34290130107),(2112,17273598859435),(2114,20217229233679),(2115,4830535838628321796),(2116,2473829706062095981060),(2118,12673878489058825),(2120,17548610459295),(2122,16105367754383),(2125,14179604701327),(2127,14044990873741),(2128,24202295128593),(2129,17274131786894),(2130,2180107296821870860808),(2131,17557075360943),(2133,59091615),(2134,14038137638532),(2137,8315629299849741),(2139,27418237485),(2140,2309849960698871880324),(2141,11839114382980)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29780,get4 s29780 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29780 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68d8c82589582f71b9be27259c9a68588aa54f95d1608c206184581f0f2953e19a43e374583e27464b532d49619604c66a7219b26600c5c608e81320d88f995ffda3a4b79a35381cd3239a84f61699aaa2718f1e3818d915fdc5a635297bd022cc8202280c221aa0d257c57bf13ca061516c1fe5174e4f393820e156945a1848f96300577b1348c766b0855e455915e356922e57c800240c57771758835303cc0e0fc576f42d8a45563cc6a32e958e450914635690020fc800262a559b566800662a4b9b01c8c665548b9a58155ff2398ac9515c072515920940fc54632e8cf2443903d2ddd56e80a8b75574c2065744e1738595fd5d8cc063038cf15d5cc9a7e75753254948d507d43a51e81ae507573305694814d9d2be51c80ea4d955ab25e9fd51ebc7ae379934150ac1aa51e815a50a544f56a944d29bcde229b572f34f86e65c5d4ba126411b0468b89475d4aa0d48d5e522452f14b97e21b99f1138cd78a4759739225c4de69344fb6939a421349a69128cc2638c4487225848612884f95c4c2b261d9c4d45dc01e6e748cf233957269e91755bfc4ce6bf44eb6e784ea6bf56ef12787555bad40a35793e95b4c4ce70e56b771199da12d9ce150bca4e50b56a380b993d5a5d8ae2158ae20a380ad59ec63a1d4905559bc47225c50c35468b05050cd424308141488dba215d9b39050cbd205041cb23289f207292213c2d8c2743886a7424ce77369d5e15b9c912c7cce63468f0a2c7971907ed8c207e9a1d34bcd2e0308cbe15d8dbf0fca02a36f4d1712784a212a9afe345993d434c1922eb90d158ed41663e5633190817e7e6554b2ca8ba643d888a7a28c8e114521731b9215473cb2a2e9931e062834e4734b7732f9ad5146cb7614653ab05c9549193c64e4ea527f319927d4cfcf1e4cf474b1418749258c06e258519b08b9199454c23e454520b01c9209480cc6a480424f029824d573cdd63738de203f8c55236c55a6a2451b2d888d901ac51a01a52c332592c1268ccb626851077769c2e0819105572cba62ca853e14b8132203542f04d880d06ec31e00581ba0ff85f1163c952163942d559c34e50596ea07955435689541459c1ce4ef9165556c226347522344a826536ecdba48850bb42e9fe1552ca1e79c4b074c787ea14c49931f887e6264474f1d38b05547db566dd86a66bd54eb03f8a06261541b1c7941a1ca54bf1708e0d512d63a577541784d9dcd4fec09e2a853f726280fd202c80a2a853bf0ea83ae178461f361861d13ac4ea64f53b700e84053b6c9ea3b647a30c687a282253ab3469eb135ecd8a35e5227096853d18dc636489410f04384514e7c0ca25c53973d28f1a84a4a6f29b8f4145fda1e45f9ca94ddd63268753433d38f4a2bea1451eadf821ea8afa7d7533f1ea831a1cc5337240891e2e24d6f14b8d6d4b8c8a252f43371f983354a3ce46743528b4ef9619489cd823448e8d488c1aa7ef52132d4852d475cd5e0d451c32819a5146fc79a85351932df8b8261c4ff3009a1593ebcff23eb822145dcb7e2e08725458cade209467719da05d456c0da439513335c9ab9264c99203f461f05f861d44ac1727af430f0e0830d43bc75284850c379d8e0942ac1520cb49b33c7831a2f487aa7e089b277c509f42790aa70f84ee65b50ab13984ea674509f67a9c561389d8d422c53e14a9fb270a4db3052870d36acdaa5da8db257a4dab36b8da937dcdf647150735d8891662d506f68486ba67d505f1a28695416c3b20e986953f9c1ca2328fe51cbcb6a1cb4e2b38a905a13284ce677505b4e79d1d38adc4a70884d665e4df35598e2a12c8df138ace2a70e4b4742a8b45407d9f21aa99c13fac55a3fa4ffb0969afd3fadf025644fe7009803a0654fb30308cba5564f173188f0643848633c586a22184f3b6849c0e1539bed3c5daa21289a99214c8521144f13738856a6864b3b1f98b393b8d8ba7388e5b55b9c65390d856676956e65f4e2f2de85e538ad5661299c1537cdcd61289d0d37bcdda37b84b21329b3537bdaf61299af1376dafe6ce84a26d649871f887e626180fd35bc352355d6963558d6e12984da6ff4d6f70784c26f94d575a596a2139995d131c4c60d44d031f887e603f8a062fb4cd304c84952fbc9865198dea2d689892edd9c666a84ca6594ba304c9a792cec7e22ce80fd2e7c29e69f4b7b37a80fe5b443330bf82ca45d83312dcc9c246f4b57099882e3a144c71318b562dc84aa4fd4b732d59cde13599952d5c4da13784ae6624b43012802e06548972259a752cfc55a7194b3b28189890a8c29e0a84b331608b0f0259aa52c2caba04c89c92b1c14e2724abb0078abe2ae9b6d2afc01e6d24abb1289b11272c9ca2d09b121339949272daf680d9935228d3b622848fb35590f5228c9ca22884ea70248a365684ba660429300b829235b489712184ae6a147a7012802e061474b04c83c1024c0920ac467b3299f09182c6861a08c3e012849513ec4ba6ab44876a79a961349a71) (ReplayFast.packedGroup 6 0x7039d167469d0e3878d2614b849e43586da1e09fe619980a62799d0a21a94711e0dd16349961a16f902e71b46db7459d1a7438e1e687820a1b646cb0a98e8605a90d662686ca761988e087835205f92bd1b2d89a0a98e8605a90d658686ca0d48ffa1e09c4270e8d2610a9be2157858e510902e684478358690d605a82a63a1989a1b283523fe88de01b84d2760821e1e0817a10a9c96030956e157808a409944275c8f8e82d80f2523884e26a882262d949d1e0c2a6435816a3a1989a1b283521349d8208792bd1b6d86682c93391b2c8de127817e4af821e70e9d82349852d0a9c2a6435988658690d605a82a62379c0e7459d1a3498e1a14b849e2459d0a31d806e04c87a67db9aa21b2900e3dd98021ff46cb8128c7e1a89d1e3de9cf914bcc7653588a90a9c16a435891e240891623782a614b83521b2988e1b69c3e70d8b9a68446db13498667638b9a75c452f435891e2408916237849e05f852e7649c4675d88722b242a7626816a435891e24089162378b360d4988e1b282a6684820615a842a6f883cf7c0956d0a9c3524358916237806e134986675c80be0818c8210a9c9655b83ce406902642c8f8e1ff80ee29782a60ae9acd1b2c352623969a626899658690d604c823a1b2980a7108c0a3499be240b8b7625386651b2c352623969a626961a435813201b84d260e983e60d9d723208c0a725956e2dd901a25390b21fd885a21b866655b9022428855e06783524358132171902e4bd8d222318db61259f3e1b690de1e187820b486ca3ed4c0b57894e654f831a7c44b37626816a435891e2408916237961a04c849e05f852e7669c4631d88aa3ff90124008d5a3df904a3008d663488b3610a9c992cdd84661280c20fc98a21509d661c3849914bc49e626961a43581322cd980e6029c4270d8d2631c8d664558f7e356905255b95d219a9be2684852e70c4b37127989a58690d604c806e1c48ffe40490023568f7e412956e574866a61487fa60e98427259d6214bd53e16f870e0dac36a14b47fb31d962505ad0d65868e2205a83521fe8b363fe9d0e7039d167469d1221d806e31d8e16451914e42c8f8e4829d0a0299a5607d8fb203c981202f8c0a6874ffb2cd988e3fe9c4270f9c3a3498c5e32d88765819142356910a55b98123029a1215a89523704ffb01b84d27609d8e087887631a96063ec914e6048f8e5548c0a61947fb435986e0d4961a435988e1fe9c3e6179a122e69c360298ffa69547fb0d490d658684d276387fa68d8b9a75c80a66229a552e6c8722e647fb31a84d201b823a69580a675c8872581914642c98021fe416b388849e4d9989a05a92de7669d867118c7608797ff01b8ebd4b7d89a12792de7109c3e70e8c5e0878876581910e41486194b7d89a12792de7609d8e21d8c6a258908258152df12792dd54fc5be7cb416b388849e4d980e67ca81694d9dc0e7459d1a4c992dd05ac49e3888e7e435989a4d9816a68e82066e8825a4af416b626816a7109a3676395d254f896105ad89a5ff9c3e68495d2412911605a57ff62688aa400904a57497fd4d9c49e38890d64d99d9271191fa75d8872486980329782ed4d9d89a1278e2239f90d660093667638c6a32d8962404910e581859a21388727678ca275c5803435989a3888e7e5869be216f989e5105367435823a127961a31d88aa4049002443904a19a936621396066e698027574e2358690d604c8e223a1982e64b99427439d167468e1e61659434358e2260b992e0d480c23a1989a623956e4098f8e65584d23499c3a163994268459577609c42087806e03c884e21a80f675c594315783525868d2640b944164bd0d612799027439c0e7459d1a38792dd640c0c262699027669d86711821e01b88aa4038f763e3920a03c9d7621380f5640d56e157901a356900241186120879c3a22a9d8160bd82e10a9c6d616c19652080a62399d0960bd85a626849e640842a60b590f087820668b590362690d63888e8610a9c8e08792be62ac2326c958930939822371588f76684d27114e2338898aa371986d40bccbe15085c6584902e4bd50a70eb8f262a74dc7623835213498912ddc3525869902766956e1578b7640a8d22429849237185c63cc92f5640c4d271198f73498b7562ac0c2093961a12798227039d1a01b87123ff8d5a57e95f2687858a74198026d6582312798f6392849e63d98aa6409a3a711855a608806e54f8711640d56e4068d5a400904622a95d268458f77669c4255b806e3a4871162ac49e62a9c4662fd56e1579edd62ac49e586806e1c48ffe4008d5a412956e6289d666009ba1628c5561834e23388985b0d4842a604d85a6f84e23127981210a9c6e7259c9a388982d604d81210a9be1627c56670c98026bf5813127824e586806e1c49002412842a71b9c967268e22604589b3928e3676658933fe8191623c192622c25a6e758870969b5961bd1b26d6586768784d268d585f08e8191616dc6e1349c95614da2a6879a3a)) (q (ReplayFast.packedGroup 6 0x3339cb67724dbf36f9d6d370c5ce7974dbf68a945e7224db767281fe68a4d632f48ee5356c4fe4c54d4f31d90e1338d1e20bb485f37880fe3758dce76c885e19d40df37880fe3758dce2f395ce76c954e29580dd32fc0fe0e994664f88ca307a9f8220b4b3f2cf9a1a1519a1531fda326869a366858d2a317903d2b6c6c62b64c0b07f855a65f4b3f1538b3d2ffd86a15398b92f2c21e08499cd2e6c6961c68b8a60297da1ae984d2ddda1268886a267d4b5364398de083986906cc1b26814b4b5649c3d2cddbe26849c3e3c59c492b6ccba0fb442f3528cd652f400310b9d167468e1a00094a92b2c02e7994003000843e39f4a7732f8dbd279ceda2b692d10e1c40e10e836a4d4858e04f89a21ef879a0e195dd268c3a677c8f4a41f83da2a7499b3d69535254c06603c485b676855e65f442f216842d231cce280948b704f953d1fdc7f6726855a68e486f2d98f2635388b62a9485b10f80011fed8560868011197c21267699d663d997d163c65e61581fe61a40d32f2813e25d85c616380d229d8afd19ac21267244c714d84c5199e14a615465f0818212646458f2f285c625b870e84a446b42495d910bce7e62694a90f8d3464d38f5a4d5436b5e695ee5e742af62e98ea62c8546183904e411913e79f846906cc206625419b62e98e63e1986905acf12154854e68e408373698e2763883268c405f0368f49001c4d2763400305a80027459d1a6308e1a001849e020819a3a19d0e0178665066c49e43590ae5864083435808e5869a560929b59001c0027459d1a3869c0e31d8d2605a98c2435835200189863a19d0e06688de05f8d66457922e0f290327428082242892a6a88666435808e7458e1a609982a58681320eb80ca0da93f27418b8a3cc80da52b419b7459d1a3868d2670390d62e39a1e1639c6e066842e744419b7459d1a3868c7632d87fa742819a451859a3859d1e2138ca1066dd167468e1a31d91160f84007435816a00098c20239d167468e1a3499c0e5868132094818a31d88de2458d662d29d09000c16a435961a626819a3a1800606c800262382ae70e805e82c975268442af000988e58690d605a819a3a1800606c989a1349d82017a0b25d49865017c49e46690d5000d0d6586816a0668e8600181b202388de626835205f92be0009c427119c3a0839a12032844e70f811621389a1000c19a3a1989a00190d60d4817e4af961a05a81b20238002761820e6e89a3a45480ca75984261139c9a7648116155865d000c19a3a1989a00190d60d4817e4af961a05a81b2237805e19a8c7658991564578d5a48b903200082ae1099a160839c8d19add820839a35017d0d60d4817e02388de58681320eb805e555886e109844e242892a0da866a7259d8e157958e2139f8519acc7658991564578f7e356922e414903219a80020ab9c850dac70e0da41b3237989a04c98a663798e663a88225de8c766b0835262c8f7e05f90524af866a08398d6625986a0d8953d001c16a58690d6001849e21688220929afe1349b9d001c19a626816a435961a0019c427119c3a6298d2655f822e684858e1099be1001c19a3a1989a435800623181b27669d8668e89520929ba1254c20e4cb88e675d93ba764945e1099c9906cc19a00188c63a1989a25481f6520811251c842611387f61e18612413904644f910a06c9c9657d9a3506cc7f634981b22668dc1254d0d60238b5106ccc761fd9c8e68b80c63db83ca40c9d6a02093ba06c48c72e390d5197c84e56341b375f9c8e6b194861978f067624007066989a05a98de63998ea231986a15a820e2548612413904648b8fa240c800200181b1231c16a43588c608c9895231c16a626819a63798e663a827a62c90d610a98e21fe8bfe63647fb21995fd09ecc76349855e3db903200095f24069116358419b62690d606688de245827a7669c466239d7631d83ca1e0de5a404427b435816a586827a127878242b98a51e0c49e435961a13490ae639427b435819a247890224588de626816a58681320d4817e09e980e6029c426299c363498c723598f7e414866a70c870e0da9a1215a860d0dac5c60da9e0909ec19a4358916237989a05a961a09e82a621b84261fe9a361e09c9521bc4261fe9c9675c855e0f2944240085c6412866a75847fb1fe91564578d5a48b83ca40c9c8a00082af15795f10a9c8de435891609e844e39f427b63998da2d287f9066c16a58690d604c819a63a808e0948189066c16a435819a0968252625419b626816a58690d604c885a127818a018809e02380a662998e661e98da1c48c7640290124008fbe3df910e41287fa19a98d60a998b206698ca1a8827a0ab87ee385842a638485b0d49a56023882362984d263947f7157856a685478732d8cbe724478375c86db57e8e920f2405f01797a51b2c52e3db83ca40c9d56000866a7b695f114bdc8a6079c850a9c55e183416b435816a0a98e861b29d0e7459d1a387852e6d68232199da1e82c975114bc8de) (ReplayFast.packedGroup 6 0x5d150231f384e9404cb667bb500f65f98b20859c8d3f3dc967249e46727436b3f38369402c0320624ffb3ae835135accda4ed848906bd7f66918d6a06b4fcf3f3a0c65e34fcf3d58f625e541af69181ad3efd35a3d893493dfd5e63d895d53ddd2ee3d892e53aec7ce4e64dd33589149342c0d625c457b34285790dfd8ba0df98e912edc4612e9ce136ccd0a75b857b21d98d915cc57a15c4d0b219886a63843c70f19d8d328da827654c9332e83b515ec57a685856e686457b161857a71945736899c8615c9ccd04dc1367604be3676997e15d99890b0c20a1f082c1164dc46684859270c4a2f67699626158cb60ed4a2732e8c6a33b90825334a2377c939515fcf4283fa10114eddf28408f490f1dc3e12e9cd90edcc6a5ac89610dfc57662c42c34889b25082c2c20829c9a15b9ce10b0dcce7598576721420b162857e71941af2a78f4906ac53a0ed416372398b20829a1504ddcd612e9c39037c0a24ec81920629caa127812a34a9136687400303782c27458c9210f816204d80de0b09d160008c9277b8cc277181ee747980652c949a3ae82f104dc0de0b09d16324800233081365868d4a03781620b09d162f981aa06b80fe38285ca1d38c8a32398067429f6a52a8a264a341af03781620b09d162809d0e39194a906ac0de0b09d160588f7e475413703794aa52c8f5652d40c715085c20319c6d037c0020f18de637381623428e8e27f80fe2858a2228b82c27458be636c81ae7a29db274280de66984c623b8ca251e943a4ad81aa68740df2888a167a29d0a37589fe03f954e3798a2e609982a02893b2062837e04a813645c8be243380de2384db33758de658690d604c818a009808e10184510f1c1623428e8e28589fe2888a2e0b09d160008db27a29d0a52288ee6698f7637483c53ddd4460288d5a4038189342c0020b081623dd8e6e62d9d0e34684427a198c2742886a51d4c937448e3a52a40c7031948525ac96a741416332482c20589d1652a8e3a10f9d11324c0025868d4a0b090d60589d162f9964652a8e3a3919d127438cc232485ca37f87d203f88360968c263428a39324c0020588142591496b1ef9b59234dd0615b8ff9095ce3a74441fb07e99a506bcc923299d127478f0652c4163000900a00096463788dce09582c26099d1660a8be65118fce66984c60f78cbe68781ae7448e8e058901232a83da329849274788d23ef8969404cde203f8dd63739db2553882612686e601281461a08b8a46b8bb32eb8ecd058cdce3788cbe68781ae7448c5e0478a322138bb232a83da742942a0584bb337880fe3758dce609982a76c954e19d882659d841e126941e2ec804a23b86827428a8646b41af37880fe3738d1239b998676c9d0e59d82024ab81ae4ae4fcf10f8e8e404840e3f35013356901210388e1404c0a237880fe7979fe61e783da19d500f00e812a2388cd610142570008256402cde65914257000961a35290d62f9888a5918de2209879203f825676c4ffb1039c6d3f3cd5a08e88e13efcf0657981aa5d94ee70829a1d37ac6a26a84db358690d610b813255884512f9c3a60eb96192d8db9e6e488e66e5488b5868d4a4a2441f0528db25c542c310782c252a843e385441f0b080021078dea3798dd259183c72f1840e10f843a0bb8e8e2938ba62ca95422888a161fa83da55283c6731441f0b0800210784c622283de5e496450f7c64e35291e610f843a0bb8e8e2879e8a0f787be1e4882e09843df03683a619d8f4632983da0f78ade262caa25c4848d222c00210784c635282c22628bc610f82ee3a38a4e2e98b2a1fa954227f8a2228583da7c6888a0f1dfea0f147fb2f287f9262c00210784c635282c25918de232f843a16392c5107c2c20008d5a1079446103843e2cf823a3a3441f00082c235680a210796463738de2103843e3a380da5118b3e7f99e5e45e83da4be9675107c2c210f82ee3a38a2228591cd0dfcbc62f98a163f342c31078ee62f380025868d4a0eb90d60508dfa37f85ca17388361f480da30982ee3d18ade2be82c20968e1e52a42c329390d20b0837e0e498b62e9a08257242c3434849e2da922a50b82c261d4143435961a04c8d4a4a293161e488263c787d22b78af23338ef60bb9e1e050825a05d82325c4898a2d89229050cade05092d257241433338ae62be8f1e2f3839253b89ae05098fa2eb9371107cee6000961a35283ae4358de6378928a03f879219d825709587d1089cbae08942572098ade1e482ee34482563e898c610791cd3e8cf1e53b839258e87253b9c0025868d4a43596463e894aa3858e1e330824e56a8ee63edd8060bb4fa359180023ddd0d658681323dd85ca1f482ee0e398b62ca8ba6285880d3ddd61a43597924c58f763a38a163dfd5ca0bb4f7739b8f1362d82ed217c3ae036885d3b9ccc23809df67714edb20c9c653a4c79220b4e231e695dd387ce4a3979d81385ce4a3959d8d0b6db9a6c9945e681410735285ce25c8dc238382da0418bd2))) (q (q (ReplayFast.packedGroup 6 0x242c0da3d048cf2df88ca0da93523d2879e1e681ea2d440b7586819a1278132062802e029809e21b88ce28f8a3602d8b2e2d98aa20da91f63d091be05048cf02780a62cf8f6e1c4827921bcc26322905d1c4ccc2347945202d836a2bc8b663d1879a050427b64098ea639827a629419b04c81920619f6e2eb80a602d9ff22a940833fe80820668252156c44e3a3419b3fe80821138e8e39f843a0238e12586813242b89a60bb82f2558849e2eb8a0e245811631b803e0218aa63de8dea2dd855a183904e48b913e1c48b49020cffa02088de0668e8e1148a1e24580a20bb878212784fe3848c02003478302887a60ac91e1066c43e06647177459d0e7428f0a515466704c84fe81943eb7669d767388c721518d2a1838f9635942a70878665066cd1234180823848ffa2f9961a04c82ee0bc8a4e2eb819a07d817e05e8a1e0d48d023a1936a208969a4298d4a1508b7a17280c212592f65c482a608d871637a8616413913e0fa86c67509c250a9cbae24d8aa63a888cd066c2ee2eb8a4e297961a34488de38480d212781821e0819a39b824e0a998be75d8df6711419b5868be63448d063a18d4a21b87de242819a5908b52173882e56c8e0e1c3904253b87d1066cd122f9998606647831e098c121bd61a3a18d4a77a8f6e24d80fe2df819a5908e0e1738b51066cbe643990e219d40d304c81867db80a62a99fea3da8eca3a89a7a12594f21f440833848ffa0348e8e11493b221781f6193823a7a288e24548616020904e411913e79f839a066485f4ec80a2064818a127812a03740d310f80d11b2cb122dc40f76618f41034cffa586813203480f639b8c92127817629a40f703481f63fe82f2586813234680f638480023a18d4a1b2885e12781761868e4e413823248b9e6a1f48e160309022437485f5868d4a04c835248c931669e8822021854203086164138f8a03b99560a78c7669f46cb4818f0a5c340d33fe82f20bb961a04c8d1a03d8d123848ff2064818a00b8036027885e39b8a321b287be03486961c28681034ca4e7fa8f6a47d8f4259080d206c46cb21b90921b2486f74598c27469d060308d25217c49e3fe82f20bb961a04c8d123418be63a18f6e3ea8bbe2178aa61a5964221b8b6a47c868261c915658d4bbf7fa8f7a2ef8b524d24bbf173882e2ef9cd13eacffa1278f6e3a182f20bb961a3448d062f9914e2178aa61a5964221b8b6a47c868261c8faa455dde6155821e756514f3a1961a7fa91f63de914e59088264398889453cb522fc85ce20b92fe821514b10f8255051cb8a1c3814677846671519cd501fd14a1998dbe186807e413904a3e28da2453895221c9d8e8449a31453d8e25169869199c666137815e7639a3675c855a499514b67499d6615914e67251432169f02615956e676513707f9a05442c43e43548e70308a75004d8e662e98da0048d2a31c88e635950cf3db861a413922e79a8f8a38580c2655902322a9c3a4829c35393c64e03d81f63848a6a39b8f6e186904e48b8f8a38580c265588aa6849c3a70d88e63934e1738598a53dbdd1670398c27439d0a21a95fd29ace8629a90ce3db98a529adc0e29a98c1324c35220890ce61b8e85300c5260fc8542155854632443f3030860e413904a44f91160e683f23009d8d149dd1672a9d127428c5e34a976d037c0a200388e231f9d166879caa74480de317852634a9efd31fd13602040df0379d15181c0821818c7d037c0de32e9d11003d8c263998ba151860e4139046412913e79f9116066964a04a800e06283f22378c013b9cee67434deb73e8dea7034f6f3848e6e09398ea636855e3db83c906cc1b26d6482320898c1291c8728078a453fec64a3fe910a10c8632408510b18c813206b83693fec43218c8ff9387ccc225e9e1d385c3ca6364d5b1569ede5644b3f387928e74548e32cf88e117fc7f64dd4257385825674543b73a3854615583b617f82123248d5a442914a6714c932cf9b3a4509ccd17fc55a1518e8e77998ba61a914244243b715585fe3a38e125868c92352910a23d91423839de670c9d5e32c83b5353d1167744c9335382066849a3268d84d23244d4f63998a66388d4e61a515374598c27449d0a453cc5e21c80723ec4957435888a0968955452c4c616388f650d514323d8d0d44ddede0e6510b06c87d2370878e20b50a371b9c9660490a26f8496b74598c274680c225a46cb63998a620898ea77986c9438c7922224e1b6268e1a745496b3498969437c1f604c8e121ef9a7a58c849e65595a618650cf4358e86287989131dc4d201b8c765368ebe400821e41298a27564a6b7458c767468e86287823a0659a1e1278a6a57e4d273498f321628a751e0dd167038c76435961a04c8e120628186237849e1e094d9428c06e54042a76298e860a998e9424d0d6029818260850831278185386ce1a746503f0a793e940cc676590495303089513dfcf7e577502f1e781e90f8d02e52981560f85023408835140bd73e5cd8f5a) (ReplayFast.packedGroup 6 0x3fe8e7e10a8001037dc0e6309d0a59680837428872744407f2ff98c1019cb523b998c1003c02685d40033fe807e435843a0038ffa01f910a7249c9671b997e13790d61318e4a00098b208482ee0bc861a413904a79a8f8a368a0fa722806668580823f38a926a3829e6c992a603e824621d9c8d020ce8e39f88f604185ce3528cbe59040670198212137a10e554884e020407f01f8166037811d059c44e047c07e0039c963fe9c6e39298b2059845272482ee297811e06684fe62a8195066c67a3f3411f392811e723821e4d44167003807e3fe843e62c9c9671b8e4a5869be2428981222a820608790026c99a16723904a1ef91fa183852e1508e1e726407f0038ffa01f808e1138e8e094843a059419771b9c6612b9a162388ed23e141675869be260481320bb818a29788de2458df6722407f0039c963fe9c6e39298b201f84527248e8e0bb8a5e047823a2879a164ec8ed9047cc5e028866671984ae34a8832685812a47e818a72288de01c90b649f407f0038ffa10f98b27259c6e3929be2428981207d82060879a166c99c8e0e491fa0d88e6e01f4107287864e7a2408323788ee7a29c8901fc52e726400f3fe800e435843a0418ffa00384c60208256059807e047819609187d20da81821e4855e20b9ba1065cffa0038106020816601f811e0bc825643584c600082721ef8196173946620b83d60da940a5778f1e0a785565c49abd065cffa020810600382721ef816601f84c604f90d626189a20da411f09590d607e84c501fcffa003810602081660bc825607d90d613180022f98266098819a1ef88de27c811e03f807e32a95a2127861a413913e0658d4a20d8cb2842986a68985560fc419717c907e1fd8469059c25607d90d613180023a38e7e2878a06352819a065824617394660f7849e383861a32c9e3241384766e6859a6e941073fe800e435914a3fe800e435843a05981063fe800e43584c60bb81fa09e93522eb87fa83296a21ef836a0e180da3d18efa56a427b3fe800e13190d6041816607e827a1f483924d487fa28d95ae25381da1978a220f8985509ec7be5a8935107ed6c20bc800225a9b5a519882e1ef83d674186c673e871a5c49aa20a79409059c1063fe800e435843a0049351041c0823fe800e43584c63a38e7e352810627b81662698dc2173882e25ca13632f878e16d82f25908e0e58d8c3678c9de61a281fa0ed821211241fb6a89d1e1aa9cf9059cffa00390d610e80823fe8e8e04189ee03f88de00390d60008be600482f2047807e32a95a212790321ef82d9047c01243598c274499a64549a1e32e8066568811e12781663e784763e2859a48e9d1e0a783fa6a841073fe800e131808239f8d4a3a390d607e88f61738a3232f82ee2cb810507ec0823fe800e435800210e819b004819601f9e8a568884e127861a41384763e283ce254991a51799d1065dd166309d12669915231780667a2884e3ec40833fe800e442401316381f9003c0820038012037cffa09580e600082f202dc14e43c9409004c44e003c0823fe800e02d8256004825a08e87d209e8ffa003801209687d208e80b6114825602093b22388181004cffa02d82ee11480a2095800e020801205f91e22eb9f0a19e95a276d89d60da8c1e1e590f62b78f423d18e0a17780dd004cffa02d82ee114825600381f602093b2065849e05b83da0049f9e2138b2e22e8fd220f82a6186904e11d83ce62f860606682321f485de0da879e07c43cf63998e231795790a9dd166309d127439caa317a11a3539145004c0823fe80b60958452065849e4ec800e07d9152186904a44580120a987d208c88e231f42a71ef8b625d0419b7649d868469d99065d3b20288ffa7cd80de23885e257740b700380823fe80b6096823a1f4843e0668e1a065827b05f80dd065c25a1f4843e0668e1a0bc824e07d81961279b5a1869822413922e385419b5868cc21728956167419758681322d083c269e8c3e1a28dc637a40b710f80b5037c36a06087921e6968a23840b700381f60208ffa2f9961a0bb82f202d817e2eb836a03686e207b89361f98b5a55c92725c18ade08940b72cf8be602d849e43387de3239f9e21380de09e836a050879a1d340df7459c0e630806e22a80c259940b758681322cf83522d09232065882221b80a603087121c5988e15783cd003c0823fe80b6095845221780a219982ee237878212780de003819a245852662f83f20fa8542151855625e9b3a3439ccd066c8de095819a20082a60fc8546736926a73542a77459d127439caa317a11a34a9f61066c8de09585260fc82a64d440b710f80b5060ce220da40b70208ffa58682ee0bc8a4e066849e02d8bae06088ce093890229a836a2f380da0508b8a37f98764f24b137038df67424a6b2408bae293961a04c836a2f380da3d08f4a6918b8a2b7879e5dc8a99233cbae5868b3e2338cc207b8f6e24d88ca7f58b524d441ef20081ed233cb3e2eb896a23389362d381ee331836a)) (q (ReplayFast.packedGroup 6 0x65f8f1664641d70d4800a033845207593120008d3e3678c9638a8f0630980e659082f250383f21ef808a0678a6265882221ae90d90fcc7d269e802a012868a0ac86950fad9a665f9962674885a56343e33fa9919052c96e052400b10f844e00243df70382c26879d0a01e83ca837a10d085c21a07f9a2d022c5f2022963507ed9a6676997e2369919075c13277541c7602982613397c5002c00a0da408b1fd81b9002c00232180ce3848e7239d8d063468a520bb82f2022849e1438d86034964209c87be0e0800a58d9de606e81c6726856672141c762f855675941bb71b9d1a1629d05002c26603481fa1278a5e1509f8a07581c6002884a06e8616413922e44f9e6a085881e468802e1a082de1a58efe29f8afe606984a58497a9085ce162f0821623a886a1fc4217722961275d41bb71b9c0e74698c274196120308f324068a764008c0653340d30f780d27438bca63740d3085821a630408b03383ae0008d3e26182ee384835236788de03481f60f8967e09c826607e87be04f8cfe0bd90a615083ea022881606e89050fac616133904e6f89c467c998a5022c08a71b43e355196c65b987da08c85f1034c0020338d3e0eb89863678bae237835259083861f48cfe3c994ee034967e40389c624185420f7808a08696d1022dc0e74698c2743808a74240d30008d3e3678bae03443df6698bca615438734f96e669e813e00442470fa82450b0dd0a23a9d0d03dc87275f40cf03d843a03342af05594a9091dd1a3899d1103dc2c2033800215f82ae3cb83f20fa80f607d83120e183dd03dc57e0b082ae3cb83f20fa80f603380020f8831210d82463df43f371b9caa74698c27448e2634b43eb38d8e5676443df15481f90e1c38638d9ce212a99d90dfc0c230342af03d8369091c37e084820b3ef935103dc0ce10e80ce0e982460008c9e03d94ea0b08f2e384857e3a28a1e0c4852e13f40f7033843a0f782460b08f2e38484360fa80f608498ba12a82ad03dc2c238482463cb83e200080ce0f780f60fa858e3a292f20e1820a0d4879e0cd83f1163c8e200492f103dc3de0b0824600080ce39c898603d43df0008312033424738482c2033824607d83de15f8e8a08e824228a8a1e7a281fa1638386154c61a0ab904e44f85527269ce276485460e6458f71b9caa74698c2744808222f457f10f80cd154d4ca39643870e18616413913e39084aa3b84247033843a09143630549645091c5520b09642091836258d8be2084837d0d8c2c2590824617987be5a842470919b5a0d8963515dc7fa63099a60859d0d154c2c200080ce14880a27f983dd14bcd76149ddb224244ff10d83ea0d48d9e0e184aa34884fd03dcf2e3848c9e0e9844203d83ea3488d760d4838610d84aa13fdc6673888e662e4437676997e6628d2e61543eb0fa9c6d0fccc9e0e98d8635d9db20fc8f4225d954e20e8a3110bc08263043870918be212a84fd07ed9a6450997d033c2c20e183e201780ce10d8f7d033c2c258780ce0e1805e1f4879e691959e2f3800253a842e07e8a1e35c890e05c89323a280f60368b8a015832507ec38607e805f1ef805d07ec2c2000961e033842e38482f207e84b510bd2da32182523a243870e18369002dd0e7239d860028e3662f438703382c258783de08c838610b44ff719855e738442f0b0961e03383de08c842e58d843710d8245137da8e1579ad112dd61e3678c3e3da846b48c8b42417442f0b0961e03383de08c87d21e282f2000822e4b68e1210b81fb12781f910bcd9e48c8b4230f8f6a1a486950f7c8e217a96350e1d1de09fcdda0d440cf03383860b0961e00083e20f7890e2488f7e238820a04a879e09f43df0b083860f880ce5878f7e238820a04a879e3e643cf3dd92e9058cb8e11440cf0b08386000961e0338d7235f8d862488e8a26183dd033c2c20e1800258781620f38b8e3a2808e264819235d8d82033888e0fc804e55843f376c88c5033ca32045942603392fa29b43cf11381630b083860f880023848f2e58784524b68e72261816204a819235d83cd058c8e24bc81622d483eb72a9d1a34b98c10f8c79a17943df4e980f50f3d00a03dddb203d43870da82c20e1963608282461ef84350e1c2c200085e60e18d860d483b71ef8dd90e1c2c25878e12064849e07e83631ef85e507edb5a6e89b266bf9b3a62f81fa6258c6a1139b990b0c64a18882c23df42a71f0825509edc3e67484b673642574cc993d091dc6e72a857674641fb154860e413904648b9e7e566419716e944d050ce9a667410735a857d000c1fa3fe961a041800206582f20368246050961a03682466918f424a28d523368ef6308840616d8eca1a54247170879a3d242075a89b5907ec40e000416b05a917d066c79a01741970418369059d3420e4410705981063fe8002103961a170842a3a38a06255842d059c00210380020418cd63fe90d658685c256d888a10a8e8e0bb8a4e1018ff227b8902247842e1c38826047cfa21f44107) (ReplayFast.packedGroup 6 0x1e49de201286820ac9ab20a9d51a1a5424334c8c9e36341fb34c8cc24258e0a25e9dfa3dc41df365831223880120f3408f1888002002808a1e68dfe37e82c21f481fa0a9809a0bc82ee11496c250280e60238bae0779352090814e43c94a9090d61e17380cd077c79a37f8dfa0b08d3207780da4ef8f467ed8835023c452039809a5028d323668d8e5d0849e326808e4d482422928fca448a1425e2408f02681f6077824a02342a71e68dfe03f8c861d382170bc9e3681c905907ec08a1e687d2000800a37f821607e891a0978a3a22982a50b0cd320e98c9e20d42a703f879a0bb9fb27a89e361d341fb000800a022879a37f81fa03f92da23c874d085c002002808a1e687d237f8d323638a3609792d907ecdfe03f8d32321829a3dc874e2489c69077c5ce08b961d075d0962608b2e0be41c7026808f07e808d058dc8e735856e75641230a98571040c1c66e68e566d6409b0268e5e3949d11026dd0e3959d7d022c36a000808a360849e0028e663988e6a34c81d6058810207d809a140843a09c87be077812258d8216719854a721421715185567334123384861a413913e11d854237782160b082da7199c8e62c812253188765d842db0e68cba63583ee16686c663b83d263242c37369c9263881220df94c5085d97e674839a61541df7449d0e72a98c221d88d20b6409b04081f6000800a02281d60588d861278e663988e6a3848452044823e0bb809a29781de186904e48b821608892026bf422370f83ca75b421765883ca67241df06e8b11040c0020028e6a02281d60588e6659080d210e81d6000800a399808a0588e6a59080d20328d861278e62384852a173882e04f9636077878e5918102080821a7238556756420365f855667141036699d06040815682f974d058cd863988e6a1488161075c0020228d86127800a3998e6239a8e1207580ce590808e0998112026843a07ec3de1868dbe413922e0f29be270f8fea68440cf033821608041d7000808a127800a3988e6a384850e238963617887be071db9a6819b5a3569b25040c1fa66940c76fb9cda31a97fd022c0020b08b0e022408f669997e0f899d1022c2c20d480020028e663988e6a3848d32023968e59f81c60eb946606082ee075810a040826a1ef808a3259fea5468ea23678bae804a0c1022c08a08880c671b9a1e741858658d41d7000800a39a8e620bb8352023968e51982c23998e1234c83622eb83862d6849224e880207543870008d7e0028e6a0d4968e51981c659f8e663988e1234c8dde17287d20319ee20f494f283040c74c4968e0228e2a0888f0631880c6687436359083523678c960d88089023c00a0008e6a0b083520fa800200282ee34c82c20e1808e06181d60d3937d0fac24a1f496e637643873678c26325846a0bc42c30d480020028e663988e6a3848d320b08c9e0c4857636788de59082ee81a9f065688a5e2eb882a519806224e9e3225f8e0e15083863c283ea15e9cd612a99cd0fadcda12a99d10e1c2da185904e44f9e6a1fc98da722839a75b42db71b99a674485ae63042c3000800a39a8e6211441bb0b099a5022c08a4c441831f887e64fd40cf06e9919002c002033800a691818278f879a3d38f4a2b78b660bb8eee7ec8385060c3ea033800200282da0eb899217f83f209195de06085f10fccc8641f879a3df43eb033800234f800a0b69a460fa8d820fc838678f80fe80c8ade3bb82ed0fcc0020338d3e00282da69183ea36083ae26485250faccfe1e6848d0e1cd3e0eb9db241fa0fe73f4203687820274342db00280020338d3e13d9a46188848d090d7865018b922739f0d002c00a0da42231338b3506ed9a608399cd022c22238a400b00280020338d3e0228c9e14081ba3a2895e00281ba3a280020338d3e02285023278d9e24688fe248a0e2590843a1408c9e34f82060e182ee33f9cbe24994ee1fa8aa67fa943d06ec432022c00a00080ce34f83ae06e8d7e36183521928e8a8388a1e28389ee24888fe24680fe59f84520bb81d669e9c7e1f4808a53b80ca6339f5a78c8aa5075c03a78941bb384800a000864a3a28452075849e06e81f628a825e090809a0b69c6e7039d1a68786da74241fb71b9c0e2899d1106ec00207580ce143849e192800a1148e8a38496420bb82f207e87be022813e03283ea06e83f2079963627e9f5a59184de055903d0fcc13e293849e0eb854211c83f21a186823128eaa00b9f860e4888e2298d610fcc60e413922e0fc92026f89c322b69c250fcdd927249d5e74f87861b183ed06ec08a032849e71b9c0e7469d1206e90fe28996362138f0611c9f5a0459d1e2b28de90fac08a032849e66999da65f885a0fa99c61e183ee58d884e1b1847204599be00b868107ed64203380021f481fa0fc813e1719e3e1e39e090fcd1366d641fb07e99a621685c658d41d7192800a1148e8a00080ce34f8d9e3098c96075825e0fc443774284ce70d43f30fc82f1075c64a0028e8a26581d5088d9a6)))) (q (q (q (ReplayFast.packedGroup 6 0x338b3a00280023998426099826e008806e1038e6633583aa0bc87be101810e3f9867678e406f00080ce399800a1098266008826e3988cd62ce81f61278d8200096c600284261038e120ea87be101867602e80e216d963642680863ce97d204080dd008c0020338e660028426099840e3988cd634c8b3a38483aa15083fe37985c217582f20bb8a5e293964600883524d88df20438d9e24b8db20d481f63158d9e237817205e912a01b8e9e3ab811203183ba03e904e1859d1e1a99cf903ec47679a8cfa1fc8f0675e40c770d9c4a3c18a4501bc8de5a98a8a0a49876218812270d9a7e0a79079008c2ee29782f20ff854210982661038b3a38481f60ea849e3608d8646a8176642816e09d810a4269e4a2bc884e008922e3e280fa3a78eae044806e7448962703406f184904679f80c6047806e258955268c411f6849c3270986ea83b411362998ee1a998c903ec49e0bc83fe0ea80fa0059871008d03641386127449c0e6879caa6309d060e5806e049896202f960e3ff8c1600840fb109840e48b8f8a04483d20fe8b76047812203e89622e74123629987a1a898c9047dc3e638806e588411311d922e3ac93063288cfa3c19c4a25898ed042c072413861268798c202f80dd01cd22e79a8e16088896270d807249f41033208ebd03dda321539cd901ec07a4a040cf00280020da80ce10a8426091819a577816a5b1805e09840cf00280020da8426103842a3358d320ea82f20338e0a101803e01181ca6ac90861a285b61a540cf0008d3200285c217580ce58787d2326814e09688b2026972252a940a36c90f203d9d69033ccd60ea8dfe5dd40b715a8562759408f103961d022c40e5a34043103800b000800a022808e3798de202d80ce04080423608d7e42f4043022800a0238de237981020008e6602d81ea01091ea3758d3219b4103000800a0238e6a0228de603396c6238810a02d8e6637881020d48df204491ca49089ba48f4113000808e033810a0028e6a04082f2043808a37996c6399835247a83b619d410f3098c9635f8469040c002023800a39a808a37980ce5b188e2491808a002808e0008e6a360849e3988e6647a86761ef8101042c08a002808e00080ce02d8e6647a8dd62f38d320e98c9e0288522573954e3678a5624ca171033c0b6022800a0238de2379800239a810a043961e4e78002002808e39a810e58780b60228de23798d32033848e209879204740cf00280020238e6239a810e5878e660eb808a47a8dd63788de62f38d321278d8236181125539db219d841e58783ae47a80ce37988260bb81c67788a86012868246b410f10e810b02380020028e6239a8452000800a0238e6602d808a47a8de237983a6327867640b800a000808e39a83a60228d3239991ea3279db202d8de6209858e140918502dc00a000808e3988e6a02d8312114824a08b8002002808e39a8e620c4808a37996c6051827d02dc08e02280020028e6647a8e6239a8d3202d810a114823e043410b0e98c9e10e9db2097827102dc08e02280020028e6647a8de639a8d32099826a04280b658782ee1ef825e0eb80da19d8ade3268c96360898902dc002002808e39a8e6602d411360597ce60997c660c8e5651640b710e8265023c002002808e02d81125fd85166fa892e0a689223df87ba1118ce605888b2394857a5c8411302d808e02280020028d3218c83523668d923078c9e55a88ca3df81124238bae0bb41132f3897a2468122381918e2b98825043c1fa58740cb1e9832502dc112043808e022800a0008f7e06e820a04e81be0bc82ee2938bae032892e075809a11480e602d94a9075cd3233081d638240cb58780d220b946604f80ca1e48f1e59b9e0a1f4835a79d41bf0008d323278d92148843a03441bb34c81ba0bb8a4e2eb81be0eb96c607781fa1ef81ee36286f107ec7d23a4826907bc25e08f818276c41df2eb84520998cc207b916a7f541bf238961e08b817e0a6845106ecd320e98c9e364817e0bb843a09c825e2b78eee76c4113044810e023808a000800a34c8f723638f7e082809a3268c9e4b6974204e8b8e58781ba20b87920ab820104ec8e25b180cd044c1f6043808e02280020028d32077813a114810a044a00a30c8d9a3df8e0a12781fa08b81be08f961e1f4879277841fb23896c607141df000800a34c8f71051c49e040413b0908001043c13a000800a022808e07e8d3204388de244892224688fe0bb8a5e29381de114961e2698f7e08281461bc849e2c48db63028df668441472f38f3e05141df0bb843a47f820a163820625e9e5e1ef95664f2410f04e8002002808a02381fa34c8a3e56b82ee2cb81de114810e2268d8e6ac8f7e5469fb22388aa22d9834e77882531e49711077c43a077413b022800a0008d32023825227c8e0a333882623f891a2488bce0bb8a4e09787d23cf972e2e2961e1e7843a098813a07c803e0c9425f1ef8aad094c002002808a02381fa0908452097810a09482f21f4961e) (ReplayFast.packedGroup 6 0x3d24163044879e03681062c680e259d8f4a0bc816205990e637882ee052816a5a196de3fd97b6850416b46d912608a41672e5813a7a09279058d3224499319052d4163bd8afa2b78bae05180ae16d834e0ac83fa54681e64c7938225141472b78ef648a413b2c68b963f7867e3f2911e3fd9f1e27896c1044c1062c680e22e58bd6044831a1e380f60a780ee59080ba3fd8fc63f2867e44881227c7a1420d489ba1d4a0060bb813a5948f5a5da88465d3413b4a6974a211976502ec0ba5b3412f3d6976504ac9e27ea8ff5044c10603880f603b8112049c29e2e58bd60498f5a5bc830246d873e7bc89da26e80e60bb972a3ee9769049c29e2c68bd65c0830246d873e44e899627680025d297261d58d1a18f8fe1044cbd6590410704481064c080da4399409048c74642a410704481061e380e24c080da59d8f4a502811f3bd8de2505868a4cf90ee26b41133d8940d043ca4e0db410b5058f91041d3da4c080da1e793c22f5873e000940e55793ce3d8940a43993a21d782b5038c0e203683821e782d604090ca59d837a2828f4a3be81ce0748e0a3da80ae0bb41031e783820b580da47990e619490ca59d837a28282ee3bd81b60ca80ae16c999e47d885103ec74600040e303b8b960e0865203d93022c6829e038878e64198ae415967a14782c61cd835206d82ea3f18fca19f91220cb9f1e053899609c936a2cca165038c0e23d6970281b96c903de0ae59a40ef2f58369038d6ce4499709031c17e03140df2679769032c12e032408718a8085022c642022407f13c807d035cb6e14640d31908941033cf625b240c735e853d02fcdaa512979d02ecf5a5b2409b00e9645023c92a08d408b2878fa501ec62a01e4087379879a1a3807b37990e61e693921d38b6601e40832cb880901fc13206b4073461853901bd4924b19476306936d019c29e43140630bf8a11017cdba7dc877d010d40e5048f56502403b11882ed008d75e3d59769004cf5654d400b24f9b8a1ae9af9000c0021068009000c00a10980620178042008800a00480d6000803a04a842a0bc833e1018e8a30d892278c818a00b809e417403b018805e3848042008800a00480d6000961e48d950678f8d0a22d849e3608d861e3831a00e842a0bc82ee1f49df25918e8a1019e32293835e590814a27e85aa01c8b8a2e6871a4688112019970e055806e6744067019808208499d101cca7a29c8ca21bb80665c3815601bc44a28b4067020887219a4063017804200880120028002019961e08e8061019c0d648d9e3e04f967a07c8a06018c42a0cf8e89017c05e00280120358022018917a0008406337833e8238c31018c012017823208e81f600880025b1804200280d610a82ee02684062978cde4268dda01c904e1869c0e3c2921a742405f0108022004800a000961e78f836a0cf9a4500ed4d237880d259040230028426008800a100801217485da0ea800210a840e0bc82ee293803a0da8bce3d38f4a2b78afa2bc8b662df8b863bb9fb23a9403b004800a16f961e17487d217680023a2892246c8002004800a16f961e1768e8a248812a297824617487d2150849e00e8b2e47e818a203807200b809e4ff904e1a0860e37a403b2488a320768391008c00a00485d216f87d210396d9004c00a109800a1068062008800200496c600e816a4bc963606c87be059403b018800200496c6008800a34c8cd600e8e6239980664bc807e0218406038909a22c97d221c932900ec20a01989220178d8e3dc8c9a66c8b2e0bb4013018802200283aa00080120228992590820a4bc9a462f3816a01b86e634f81061268e8a3608d8600e804a19d9db221084061e782ee28c8cde0b78c11022c012008800a0009642082808e0228351023cde203f83aa36086761e4808d02dd0b2412408b2528089023c196023408703d9d1101bccca1058406587803a76f4063188800a109800a00883aa000806e0219642019801206c8e6624887be01885ed021cde6439879a2648f4e41f8b660bb807b2b7840901bc022000820a0da8066004879a2489fa628d40631438191017c92228f4023002841a01880ce008800a10a8e8a287840e00082f2017825a1f496e604384b5017c2ee29780ce0188352008800a10a8e8a28784261038e1207d80024c4968e0988d3e01787be36796463268c9638a8f0601b807a451910e42c9052021861616480b61339919021d9a6703815e471406f10d99c9018c49e0338022002842a3a28a2a28784261038e1207d80020bb8a5e018850e5d5816a04240630bb8a5e0bc80020338d821278022002842a3a28a0628a8a1e109840e38481f6098805e1ef8382591806e20791a2009802e01882de0219c0e37a9aa23de86ba747408712781f6186904e3e2808658d840602d9e3241b9a3d021ca4e07d84027e2884a1a086960488b763bf8a7e02f8afe03b829e5f7406f01b8072042904e164861a10b921901ecc6633e8cee21c8cb663a406f6729c3675b807a7424023)) (q (ReplayFast.packedGroup 6 0x19686c21af978a5ce8eb637d8a962219719042d36e01e9401041d35e4d640f75bc96f5038d4b20ce9461037c002034d6fa1cf965d033d6fa575875e5af40bb76c9f75022ceaa65a406f03396bd017c08a0fd82ee62d9ece2e9805e1d49522855871e11c847e03d94b252d8f5650894aa76b89fe01b408b01782ee591879202281120dd408b1e386320bb87523c789ae56187a211e847e02e8bae03880de0e096762b78ef663e906265a83da034808a2a840e33c780e1037c2ee1d489ae3c787a202e8bae561847a1e3a0062f48a4e18c98f22bb851e3f680de2b88af60a38c4a6ac8dd20f580d24fe853d02ecf1e1e3831a2f482ee2938b8a02e838259d8f4a26c87aa25f814902ed6960bb405f01780ba041878e0fd9529041c05e02e86320bc82ee1d487d20418b2a2e99ece54898b60e2871e11c847e03d801276b98c627f921654c938a53f94c254d92ce54395161dd93d1004d52e0049531041c6321d4a006500829e54a978e5af831a59e82ce3ba921e3f08f8241d901646781060da810a11c98721c78ab63c88656012802e1b4960a0f98e2d042d7960da978e5af8eea000963682f86ce1b586561a787262c78f0e3c88f36369855e39f951a749410759e934a0c687523c7811e26b8f4a7dd95861ea87a23df978a04298fa11e8602043897a00b937a5ce40f72ca8eee2e9875280186322b08f1e04481063d29f7678c8e0a05080f676c40e3040811d037cf1e3f6830e3d4405f02e82f21d4805e1e483f6038405f0d080ba0bc82ee1d480de04480e22e99ece5489dae62d871e27f8472017829e0b282fe21f83463fb8fca7a5958a2c89725017c2fe50493a24aa93e601793ed038c0020bf80e1044c7528018632813833619d811218d8d820f69ece28595c9037c0ba0bc82ee1d480de0da80422ca9ece548829e1c7845611c836a04897a2579979a4d68dae1808595048c2ca0bf935e5628fc23f19aca19f9f3279e887e06892d257140df1d4a00618c8f1e3d29f762b78efa3bd8eee506847211f9e1e31583da03d9402037978d03dcba67b392d27ec95c9038d7965e396be500877a3bc8b262d740df2c996be03d95d502ec0e202e875a1e481720bc93022c6a00d02ec0e22f5875280180ba2d98b6a61c80de04e811205c40df1d480ba79886562d98b6a61ca0060388bd60bc80de04b81130cd8125037cbd603b80ce3df9f760b49f221dc8ede61f40bb1d4a0060388bd60449e2a02e813a049817102ec11278a875280180e22f586320bc8122049930202e87d22c6829e80391d21dc83921de8fca57a861e4489192470974e03791a5049c63219d87d218d8d820f692260e441230449e3278a875280180e22f586320bb80ee3c787d27dd83922b78ef6051814203197120279089044c0e20bb8752048811205c41230388bd618c82f20bb875204881121f4839204994961c7847204bd30202e96362c680f5049c7522c08b2e4c080ba8038ff61dc877a3f295ea5ca912218791a6270974d048c7520bb80ee044cf1e4588107525866202b40f71dca00d022cbae79893fe3de847a00b818a0488c9602240d3034881a0298089034c18a0488c9a022c52a14f847e363407b058816a01e808a0388b962f580f63cb80da4398336049810618f812e2c58bde034811210489c221e964e58a924e23540d3034969d04bd40e59a91265b241272e5911a4479aca19f9fba05940f703d97824c041137e38b964f395be1da903a267925649696ce05b88d65aa407b02282ee038950a498925e5b797022c5927a5a18f5a0b4970a01e95c21dc8ace2ac86ca4c8899e5b5865223596e1034d63e0a893e9022c2ee0388bd62eb808a05880d20448bce03687d649797022c5810649e90e618f96865708ab226e830a5b8411304480d3058808a0bb8bae03881760498f2e2f380da43987d6034819659a96021168b1658a8ab281e89ba59340d30bb8b9605e82964df80d221e812d049c17602280f6049930105dc16202282ee2e597ca1cf80ce1d8887a7ee82d26b2834a446829642e412f5a4845a56f40d30bb97265e8845a02195e5022c16205a808a4c892aa4c382a24c6408b2f5810636182ee2eb817e1ac9432200808a04b8111022c6b2200881205f88ae361863e2878e8e2eb93aa02280860349de214c83a611086761ed963104bc17603d930204b89aa46d416b058927a5f2816a03382a2502416303881625424197494967202195b905ed7ae1cf8fd60d59aca7ee95bd04bc12e5da41775c98f5a5ca4173266953105bd6921b2969d05acf6205a97ca03382a2503416b03894de4e1912653e41674f39e82580416303894e20b9938904ec0e20b8412b17e8dc9048d21214f40cf03396c1044cbd659541071d580020d487461d09615038c0e22f581062c68112036879e058831a04781660a7820a04e81220d4875261c89ae042812a3d896c20bb8ff60438fca117974104acb1a5b2812a5e64167038811203681625f2811f1e790e659d811e) (ReplayFast.packedGroup 6 0x6e79afe1349b5902ec05e0d48066194812a019865201783521f280ba2c281b502ec0ba06fc03a0bc96460a781bb4c0940102ec066194805e0d487ca02e41b70179a468138dce12440bb272923213e403700d80b9021c03602141b300d907d06bc03644c41a700d8675068c036827401700d8015066c036070419700d8315063c03676c418b00d8a1e2eb8a4e7f6418305a82ed05fcc2e311417b05e9c5612c9ced05ec4e61309bf902bc03602b400705e9c3e0019d1105ec17a13284e674a417b71584da70641770178ba105bc05e367416b2eb951a2a941571478a660d99dc1046ca5a046412770084e266640cf04984e9019c06600e815632980ce0da816700d801a1e48f6a02e40cf1f2806605580ce017867a0d487c626f815b017938e00a8f6a125415703f87b2055806601795a200e82ee0da99ae2a841571f2806600e805e2498c2603f836a1e480da7dd9a4665a8ade05587321d294661f1843a4418262082415702a8b6a0c780de0af414b15585ad019c06600e97ca597406700e836a05280fe00e837647b87c6033873601783521f298fe2b1815638c96ea01982e1055c0fe1f180ce01783526528aba1d286fa13e86a26e1414b03f814a1e49a461f180ce1f2805e0d48aba1be894a26d414b00e806d050d27a5be413b01783521f1812b1f28ab9048c7ca272411754b8d5e54440ff0178755033c05e36640571f2804f017812100cd47e0549731006d24e017835231383ae0e983aa30b83b2033925603f801a4b58b4604586c61a98eca4f79c79006c0ce0858c4e00c804e30b82ee3b28056006a07245b41170eb83a60ea83b24b58b461b19bde6f684aa65440ff1ec8215015c05e0d483ae0e9805600c83b2444924a1aa82b212140cf1f18215016c1a63eb9c05014cb6635140471389bf900dd29a03380fe1f78036310805230e8c2a011805a2ca98b62e9814a4b48a0227d955a4a58d8e49d91da49b818a04592b233a9861016cc423128c5230e8c2a5ec929603f80361f98c42312805a31487e20148c2a01196524a4805e0d4a07680e95ce2c5a13e476813a49d8d9e2649a462e4815a06796ae04a8141052c0ce7ab80fd033c05e0d4814a00e80fe00d8c4230a80ce280839e0e381822618baa7cd94663678c79033c05e052803a03f87e631087e230a80ce27f8a422fb8d9e84f864a13140cf476805e0d4814a00e8c4230a92963648bba49da13e0338432730414b01783523128c2a3b180fe1f780361f98c420168c521f8805230e80465ec92924a692964a196523d6815681d912e573818e3679276476926e691815a1fb96ae5f0814a050416312191121aa9249055c0fe1f8a03a4a7414b39e91e9050c05e0d4803630a9f0622841130449175033c352310805206a93c6033849104ed2922739275007c01e6e79b3a3459b5904bc506818412704984e61389949049d92a13b9b11048c3521f18581047ceba35540672c68065044ccf61298abd043c10e13284e66db410f6bd84da6c4410b225991d040d93664f84ca64a40f75688a1e7d28e8e3449f09038d3c61448d55037d5a223e40d72eb9fb1034d3324b28255033c5a61688991031d4a252d8f5e52a40af3c780161ca405f01780ce0bb82f27b380c602b80d601e91ee034810203d94025afa06e5e540d301e80d25be94020a7810d035dece038810259140af03382ee7b3805e02b87ca0e082f203780e102bc0c603382ee7b382f218e805e04280d601e80d204480020da8a0a432837a1ec80da3bb85b245981b60b58f4a3d18e9677880ae3bd90c1044c0d20a791ee5be810f0438b264319529043d6ba0a89525038c30651b40c7033863a017817e0318a1e36180e258c87ca2d58535038c0c636180ce287863a15640c703382ee7b3863a01780e21f287be0e080c60da40df01e80dd031c17e71a8bae2938bce0368f463d287d63be8ef605180c60d397720f686dd038c05e03382ee7b380d601e80e21ec80dd038c05e03382f20bb9ece04280d6038807a2eb863a0da806e03682a23d18f4a2b78efa3bd8eee16c8d7a54a837a3a5882e2c140e301e96f9035c0ce0bb9ece0dd40cf03382ee62d83f60bc810e038805e035968645c838a4f396ce5b2829e0c08b2653f876e2aa410f03382ee62d83f60bc80e200e805e54880d6043873e1969d3a1d9876245c838a54d410f4f6970a85597020a78b26542877a11b40e351a80ce0bb82f2017946e45c838a0aa40d72ca8ba616c8eee293803a2f18ac20368f463d281460d397722e28d4203588fe76c89020f690f9033c0ce5af811e51a80cf044810e01780e204882f25bea06e196979603480da43980021ec87ca53d80ce6df4123038811f0178079038c2f20bb810e18f805e51b865a03896461e780da53d8f463d290e62b78efa3bd8dce5118eee1d791026df867646a87ca0f697e1038c0e251b41130178109043c05e127837601e810a0bb82f201b978e0b3829e29780d2082958a3f1867e419832e05596fa))) (q (q (ReplayFast.packedGroup 6 0x4484c21399c01044c4ba0ad407f0468265016d01e6494033088805a00c803a04482be435405b056805a07681e9016c15a016817e00c805e00e87ce01f939907ac8c2056805a05f8032017803a03841db02781b341c82ed05fc0a20c9415b00c803a0448222435405b01681131f39581016c2220168a1a3088032017803a2f38d6e05d82ce1f48f1e2fa82ae0bb405b2ea8032017803a4628bfa2b48ade1f387be2098f462e180524048caa07a8d6d00cc02e040815a00c81127bd82ed00cc02e040805e2ea803a2fd9c622fe8ad22b7892200c8c9e0168f4e1f481da034405b0178bce1ee879a016961d056c02e040805e325811245c8235044c05e1ef817e0b281b1032c0ca2a2403340182ca3c68f4100bc15a1f3815a00c81121f2961e32787be0c981c2090802e3de871d010c7ce1f2961d00cc15a017803201087ca017824608b81ee095813e1eb42470e2815f017827a0bc40330578d3e0178032079cc963268fb5057c15a057839105bc5a6167415f34f815a044816e3278c86325815e1f287ce091805d057cc963278c5a0568112017804238486521f287be38a94b25d2940e54c80fa05783323b08bb65b291821de91ba3d9415b0568d3e01780323268c963218c9e3168042384811207982f25bb86fa00287c6547834e0a885420b184ce6c19b0e6c68f060c581f6185904e11d8cfa7c588666c58e666c24317298805d0b1d94e64a86a664e41e70568d3e01780323278112030805e1928041056c1e605681c201781e60c5415b01781e604480d204481e601782c632783260c68eca056431b327832600b8689056c15a1c787ba0c64327018805d090c05e4ff831a07e41e701787b21f1832607e824200982ee00b882a30f8d362da868a0794327044804d090c242017412704996b50c6d61e20a82ed0c5c112034412704984be12c99750c2c7921c742a7017827b0008746591411301782c60c481120a682f2064868a0a9421737c8e524d84113044805e0a682c61a287ca01781920c4800a0bc41133da81fd007c112007413704d821613084e66fd421773a84b2714404709e804612f82150afc05e5e4a16d0addcf276684b2716428f67b9d9a1389c59085c4b265b405b085870e016417b05e83c5091ce2a3c19311090cc9e00c422301782aa0bb405b085822252e8059011c0466644113044824213584ca1299af20c49931090db3612f84b264d83126bd423f0af8c2665a420f0ad805d080c20201741ff08f805d056cb661cb41032858f1103cc1fe03c99160869a0103cc20e82440c3030810213596fd030c1026d684e26bd40970e6902a44390263e38cba0308c6621c926633c9cc203c402704187ca009828e1ec843e0568246025802a00e8ca67fa8f6a5bb81661cc802209085ce39f888203b4243098830d056c7ca05641e71cc96ed056c15a2ec8241056c28e0098246025999e0b082c627796ee3a78ca67b58ed600a816605681e61ec8731079c03a0a8843e3a285ce0c3415b0be8ad603782ed009c246025802a00980b20a38b6a2e08b86056850a6678e9a0b182c224e9dba3998a1e27b830a00e87b210385e6079830f44196410c2c03a53b96ed056c30a1c081590c2c28e1f289bd0c1c3061d2422b1c182290c1c50a55187062a243036df9b021a89a590bfca823b342f70bd9b09002c00a5df9a6d0bec91a46542f769886a26e042eb6c29b821a99bc907fdb6665181fe68342e771d8e4671c42e35f997d61a897f109cc6fa09c42df5f997ee13397b90b6c5ea1bd85f1089cd7e0899fcd0b5c18e3d1412b0b5812a74884a6739412b13681290b5dd6273384ae74141c3070805d0b4c7425be40ef03b8011003c49e00342cf1278cd10b2c49e0e842c71278e8105fc49e05f40f712780f5037c49e03740e312780e1017c05e0d4408f127808d01cc49e01c40cb12780c90b0c49e12842bf12789250adc49e33842b31279f6d0abc49e43442ab12795410a8c49e0bd429b1278b410a4c49e4a8428f127867909fc49e271427712787a509cc49e18242671278721097c49e5a242571279c7d092c49e34e4247127938d090c49e4b0423f127953908dc49e38f42331279f0908bc49e848422b1278a9d088c49e84042171278b59081c49e47842031279f3907ec49e6a941f31279cf507bc49e6aa41eb1279b79077c49e4c541db127918d075c49e4eb41d31279465073c49e7f941cb1279369071c49e4f541931279231061c49e0f041171279571041c49e7b240eb1279db5018c49e7c1405b1278489010c49e36640331278d9d008c49e12440135e29792017801206494aa008803a0d48032010993e0e28d9a67581165e7974201896c1010d4aa01783521d19661008d7924d4401301094aa0178352041815200482fe0bb9dee2ca98b64b48996008971e5d680ea01640230088c1a5c840133c08011041d79204140172a882ed003c00e061801604c8729070c2ee0bc849e55080021d1873a51b412b1309cad043c10e) (ReplayFast.packedGroup 6 0xa800a017802600d81f9002c05e1f1802a015800a0138069002c7ca1f1800a26f40571f287c600289be1ec87c600a802602c800a08c80a20bb8c260838aa60a680fe2d98b6a256404f03d819100ac7ca002805e1f18aba00b87b21f2806e018809a00a804e0bb892224c890e45b9ee205580fd00ac02e01d805624b89320bb814e0bc829e01b806200e87362a68b0200a84664318b965e34077018803a06e406f1f2805e013809e01b834e420406f01d802e013892205387c601f829601b806209b819e00e8736591802a06e832e19c9f3101fc7ca01f804f002804d01fc05e006809e1f287b206680dd01dc00a04e4057002805501bc7c61f2805e002858203980620bc803a1cd814e06e90f2591406301787b200680da03f8f462b7806200b815a03582ed018c7b20368f463bd8ade03f87c60188bce00282f24b8806e09d82ae63e8ece058406f02e898e0bb406300280da1f187b23d180fe2b78ef602289d22da831e20186fe54692e100dc02e6d482ed002c05e1f1800a142802e00d81325b1890e24c892e02d822a50f806201d806e2a64077002802e00d890e24c850a04c822a02d80623b58b8a0c482f20ae87ca0b8406300b890e24c943e24b831243d82ba01d403700d82ba002803607c87ca0b7800a00b8bae293803607c87b21f280821428d3e0bc803a01f89060be827e01b90f62b78f4654782c60ba836a086820259040371f2800a02082ee09c808e0188035023c00a00b80266d49cbd020c70603f40630b882f100dcd3e1ec802e2eb9ade00d8a4e09c87ca14282f200e873624182fa2a68ae22c083720c082f6591962e00a81ba06f877a4318bda5e5403700680da0b5402b05c9529002c0fe00a800a009812100ac00a0098f6a3b387061bd813204b87ca01b802a420a16e2ba8ade13e9f7606f402b02e8bae00a81463d1402b06f84f9002c6fa00a803604f81d204887ca002823a3a18241002c2f20ac800900dc02a048802a1be82f2018813200d87061c0818643a82b20ae8bae1f2844e09b93360939cc900dc7ca020802a27286f61c0870600a80a6352801a00e813206190ea025836a2f380360238cad029c03a77c80bd020c02a1be80770bc80631f2800900ac05e10f87c603880620748029018c05e39f80660bb9b52081402b03887ca1f1805e10f843a02c86fa1bd82f200e80a600a8132018807609882ee0838082019810a4c281bd029c0e21f287c6017843e10e80b20bb8aa22a98b2e2eb80664ec811609880a5038c7ca1f1805e10f843a1c1870203a95960bb834e008811203881d2098826e1d293362b58091038c03a0384113017803a19980a644181d2038dfc602fce7e0da40a700e820a06d9641025c05e1be82f23a3811a0258009011cc9602940070019581004c02e2488baa2fe4007001805e0bb82aa00e8102044802e04d400701782ee0aa838a00180325e4803a2f5801262d8112038802e0b082ca02989e62448126587816a38987c216d834e01181e210885f602f40e30bb8b2a2e9805e0aa803a5e487ce03841130bb97920178276076a16d038c0e24c790d5029cd3e401400708881e60018c8e3228fb5001cc2200c805e5e4816e85b810230780a60638e020548bd6004803a04487ce00141130178e56389932604486225ef416f054803a04d40a7054803a32b80a604dc7ce43540a700c9792017803a2f580a685b80e27888102245813605e8e5200441533079792017815232b816e85b892a2458bf905bc05e00e90d6427864a00e81aa43580320178bd6004816e3898e3a0a3415345c8ecd052c1ae00b41173a3803a07d8a3223d910503ccd7e06940df073819502dc6fa095407701d805901fc6fa045807d025c9ca2c282b1024cbae0374077021843e10380b601d80966449daa7289da60249da102ddaea6b99ada6209a9221c8212052409701d86aa7539d527209d4a63480931558095021dd366ab86aa740406f01b862a01780263b387ca3848a4e2979e320fe82fe0bc801a15080fe16d834e021809e1bf81920ac82820a288de07d82260628a1e3b29fea3a6823602483062bf8e863a3884a173889218b40935f997ee5fe83be0ee861602d87fd021c34e16d80fe01b862a01780263b380861f28a8e29383fa3da801a2728c9607f9fea1608702068820203c8bd221582fa02482f200e873659181ba5908152259993608790f103cc1e218a87ca00e80f2109830d03cc0fe18a803a0b68e6603c9641080c05e2778a1e09a81d21138e8901bcf6a080806e01787ca1f18026272406f1bf806e09d805d01bc09e61d86fe3da82023b38a8e2939e320fe829601781c60a687ca1f189d603f814e08082f200e87363ad8aba5a087064cd8242173889e786826e0c880e6091837601b832e3f7906a1b086c60b98e5e6cb42470bc803a1cd940a43c8375090da461ab80ed08dc2861e2873107acd363ca41db1bf9071063ddee7ba89ea62d9fc9056ddf23d18d32063411b28780b9044c2b6)) (q (ReplayFast.packedGroup 5 0x2883a6029803e02d8006018879263e9f75004c0060038646018805e00480321e282f2009801a00787be013401f1e2805e0a8870a0d387be020401b003805e01e808e00a813209681c9004c00a0bc80623c7801a0179f7677c809e0dd8ef63be915a025814a077808d003c036001801e1ef87ce00483ae003803a023802e03c800900ec006004813200d806206d800900dc0120178006018803608b836900dc0060e4801f007803602480060184037560801e004805e018878a12080160759a460da40270bc809e031401f009801e004800e017803a0a882c201182f2012868a01f4027007800e017864a02b401f001801e004805e0779a46002401f004800e01781ee0978039004c01201880360078f1e0da401f017800e007802e010801201580360b09576009806e24b89320a48089015c00e01a805d004c042003801e017801201a4043003801e00b805e00d82c21f387be01095760218066018805607a838a0324067017800e010801e00d87ce00b893201c87be02a807601981b253b40ab02195762e18f1e09280ba03b408b060802d00dc01e00b81020188d7e00d87be02280be0024037003805e192804d007c00e00d805d003c05e00380aa10c80c205f8c2205d801d030c7be003403300c879201840ab00083f6003c00600080aa01783a6028800e3c7800600240bf3c78159000c432000400b002815d02ec00a08540b7002830902bc00a03040ab00281c1003c00a00340a700280ad027c00a03e409b0029711025c00a506409300287d9023c00a435408b002a005021c00a5a940830028bf101fc00a826407b0028d6d01dc00a1ca405b002871d005c00a1f440030bb801600082f1005c00a01780b2018810608f8016458815d000c00a0178076000807a1d1806201f805a02a96463c78251016c05a135808501fc00a0188ca6059815d01ec4ee136807a668869a1a7992207199b901ec4da13b810608f99ba1ad992101dc00a01780b2018802e07c816a2eb8aa63a682f220982a5018c00a0008076018946d01dc00a000805e1ce82f101cc00a587892235b406f5fa84b25f9401f002801d01ac00a034406700296a655d8291015c00a00c80020178056018946e48381a651a8c1e309864a052915a0028072511875e04a4063017807a0b44057002800205087420dd404f0028ded00ec00a0334037002811d00ac00a0434027000800b002802600e8369009c02a017800a01980fe0bb88262b78091002c7c6) (ReplayFast.packedGroup 2 0x600480020048006018805e002878a08c8c2600393b20a6868a016400f017801202c82ee0028312003862600180621e2801609680a2014809a081400b004805e00281320088c2205f400b001800a00180621e48012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2192:=zu 41 1 [43,45,33] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2194:=zu 41 1 [43,45,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  intro h16 h62 h64 h78 h84 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u96 (R u92 (R u84 (zu 27 1 [26,31,19] (by decide)) 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 (zu 27 1 [25,31,19] (by decide)) 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 (zu 27 1 [31,19,11] (by decide)) 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 (zu 27 1 [31,19,59] (by decide)) 84) 92) 96)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29780 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z969 84),(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1768,(zp false [17,20] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u84 Z173 84),(zb 42 0 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1128,(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),Z1128,Z1128⟩,⟨Z1973,(zp false [3,39,53] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨Z2660,(zp false [23,24,53] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z357,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z357,Z357⟩,⟨Z1211,(R (R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u90 90) u91 91) u126 126),Z1211,Z1211⟩,⟨Z2084,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1500,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1500,Z1500⟩,⟨Z2242,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 22 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1031 84),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨bk107.1.1.2.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 51 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1148,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1993,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z1993,Z1993⟩,⟨bk113.2.2.2.1.1,(zp false [24,29,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z386,(zp true [22,47] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1243,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1243,Z1243⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨Z724,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1527,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1527,Z1527⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1082,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1082,Z1082⟩,⟨Z1862,(zp false [3,9,53] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,24,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z292,(zb 57 2 (by decide)),Z292,Z292⟩,⟨Z1164,(zp true [21,41,55] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2041,(zp false [5,20,23] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2773,(zp false [29,39,53] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (zp true [26,28,59] [] 0 0 (by decide)) u91 91) u124 124),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2197,(zp false [9,17,51] [] 0 0 (by decide)),Z2197,Z2197⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨(R u96 Z811 96),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R Z1594 u32 32),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 34 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1104,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1104,Z1104⟩,⟨bk45.1.1.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z331,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z331,Z331⟩,⟨Z1187,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1187,Z1187⟩,⟨Z2060,(zp false [5,24,53] [] 0 0 (by decide)),Z2060,Z2060⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R Z1330 u28 28),(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨(R Z904 u20 20),(R (R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u76 76) u90 90) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u96 Z1659 96),(zp false [5,23] [46] 0 1 (by decide)),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u84 Z1018 84),(R (R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1774,(zp false [17,53] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z186 84),(zb 44 0 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1136,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1136,Z1136⟩,⟨Z1981,(zp false [3,53,57] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u84 Z2667 84),(zp false [23,29,51] [] 0 0 (by decide)),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z365,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z365,Z365⟩,⟨(R Z1224 u20 20),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2088,(zp false [6,17,29] [] 0 0 (by decide)),Z2088,Z2088⟩,(m.sepC 55 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1507,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1507,Z1507⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1038 84),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1838,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1838,Z1838⟩,⟨bk113.1.1.1.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z261,(zb 51 5 (by decide)),Z261,Z261⟩,⟨Z1152,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1152,Z1152⟩,⟨Z2006,(zp false [5,17,18] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.1,(zp false [24,51,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z392,(R (R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u90 90) u126 126),Z392,Z392⟩,⟨(R u96 Z1247 96),(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (zu 55 0 [51,63,39] (by decide)) 64)⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u96 Z1547 96),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 29 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1091,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1091,Z1091⟩,⟨Z1873,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 59 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1168,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),Z1168,Z1168⟩,⟨Z2048,(zp false [5,20,51] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2782 u126 126),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1306 u91 91),(R (R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2201,(zp false [9,18,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u96 Z1602 96),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 37 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1108,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1108,Z1108⟩,⟨bk109.1.1.2.1.2,(zp false [3,24,53] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z335,(zp true [7,37] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1191,(zp true [22,47,55] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2065,(zp false [5,29,51] [] 0 0 (by decide)),Z2065,Z2065⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1384 u28 28),(zp true [28,35,55] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,29,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨Z908,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91),Z908,Z908⟩,⟨(R (R u96 Z1675 96) u128 128),(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1022 84),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1781,(zp false [20,29] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 47 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1140,(zp true [14,41,62] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1985,(zp false [5,9,23] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2681,(zp false [23,30,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u96 (R u84 Z1232 84) 96),(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨Z2092,(zp false [6,24,29] [] 0 0 (by decide)),Z2092,Z2092⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1514,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1514,Z1514⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z35,(zb 24 3 (by decide)),Z35,Z35⟩,⟨Z1063,(R (R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u90 90) u126 126),Z1063,Z1063⟩,⟨Z1847,(zp false [3,5,51] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.1.2.2.1.1,(zp false [18,20,24] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z269,(zb 53 5 (by decide)),Z269,Z269⟩,⟨Z1156,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u91 91) u124 124),Z1156,Z1156⟩,⟨Z2021,(zp false [5,17,29] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2756 u62 62),(zp false [29,30,53] [] 0 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z400,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z400,Z400⟩,⟨Z1261,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1261,Z1261⟩,⟨Z2175,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z758,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78) u90 90),Z758,Z758⟩,⟨Z1584,(zp true [38,55,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 30 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1096,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1096,Z1096⟩,⟨Z1879,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1879,Z1879⟩,⟨bk113.2.1.1.1.1,(zp false [18,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z308,(m.conC 0 (by decide)),Z308,Z308⟩,⟨Z1177,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1177,Z1177⟩,⟨Z2052,(zp false [5,23,24] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R Z2786 u126 126),(zp false [30,53,57] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z472,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u76 76) u90 90),Z472,Z472⟩,⟨Z1315,(R (zp true [26,37,62] [] 0 0 (by decide)) u91 91),Z1315,Z1315⟩,⟨Z2205,(zp false [9,23,29] [] 0 0 (by decide)),Z2205,Z2205⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1612,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1612,Z1612⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 38 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1112,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1112,Z1112⟩,⟨Z1949,(zp false [3,29,51] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2626,(zp false [20,29,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z348,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),Z348,Z348⟩,⟨Z1195,(zp true [22,55,62] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2069,(zp false [5,33,51] [] 0 0 (by decide)),Z2069,Z2069⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1468,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1468,Z1468⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,33,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk43.2.2.2.2.1.1⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [9,57] [46] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2472,(zp false [17,18,29] [] 0 0 (by decide)),Z2472,Z2472⟩,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1807,(zp false [29,51] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 48 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1144,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1144,Z1144⟩,⟨Z1989,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,⟨bk113.2.2.1.2.1,(zp false [23,53,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z381,(zp true [21,37] [32] 0 0 (by decide)),Z381,Z381⟩,⟨(R u96 (R u84 Z1238 84) 96),(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2097,(zp false [6,29,51] [] 0 0 (by decide)),Z2097,Z2097⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64)⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1518,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1518,Z1518⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 25 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1070,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1853,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1853,Z1853⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,23,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z277,(m.conC 3 (by decide)),Z277,Z277⟩,⟨Z1160,(zp true [21,37,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2028,(zp false [5,17,53] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2763,(zp false [29,33,53] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z405,(zp true [37,41] [32] 0 1 (by decide)),Z405,Z405⟩,⟨Z1278,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1278,Z1278⟩,⟨Z2192,(zp false [9,17,20] [] 0 0 (by decide)),Z2192,Z2192⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z773,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z773,Z773⟩,⟨Z1589,(zp true [41,47,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1100,(R (R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u124 124) u126 126),Z1100,Z1100⟩,⟨Z1886,(zp false [3,18,29] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2575,(zp false [20,23,39] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z323,(m.conC 6 (by decide)),Z323,Z323⟩,⟨Z1181,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z1181,Z1181⟩,⟨Z2056,(zp false [5,23,51] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1325,(R (R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1325,Z1325⟩,⟨bk43.2.1.1.1.1,(zp false [9,23,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u96 (R u92 Z1652 92) 96),(zp false [3,39] [40] 1 0 (by decide)),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 41 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1124,(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),Z1124,Z1124⟩,⟨Z1964,(zp false [3,30,39] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2651 u20 20),(zp false [20,53,54] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z352,(R (R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u76 76) u126 126),Z352,Z352⟩,⟨Z1199,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u91 91),Z1199,Z1199⟩,⟨Z2079,(zp false [5,53,57] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1490,(zp true [28,41,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z959 u20 20),(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1753,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1753,Z1753⟩,⟨Z2483,(zp false [17,20,30] [] 0 0 (by decide)),Z2483,Z2483⟩,(zb 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z988 u91 91),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1769,(zp false [17,23] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨bk49.1.1.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 42 2 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1129,(zp true [14,28,41] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1975,(zp false [3,39,54] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u84 Z2661 84),(zp false [23,29,30] [] 0 0 (by decide)),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z359,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z359,Z359⟩,⟨Z1217,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1217,Z1217⟩,⟨Z2085,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2085,Z2085⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1501,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1501,Z1501⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 23 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨bk107.1.1.2.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 51 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1149,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨Z1994,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z388,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z388,Z388⟩,⟨(R u96 (R u84 Z1244 84) 96),(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),(R u96 (R u84 Z1244 84) 96),(R u96 (R u84 Z1244 84) 96)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u64 (zu 55 0 [53,63,39] (by decide)) 64)⟩,⟨⟨(R Z746 u16 16),(zp true [7,47,55] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1536,(zp true [37,55,62] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 28 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1083,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1083,Z1083⟩,⟨Z1863,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨bk113.1.2.2.1.1,(zp false [18,29,30] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 57 3 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1165,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1165,Z1165⟩,⟨Z2043,(zp false [5,20,24] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2776,(zp false [29,39,54] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2198,(zp false [9,17,53] [] 0 0 (by decide)),Z2198,Z2198⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u128 128)⟩,⟨⟨Z812,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),Z812,Z812⟩,⟨(R Z1596 u32 32),(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1105,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1105,Z1105⟩,⟨bk45.1.2.1.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.1.2.2.1,(zp false [20,24,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z332,(zp true [7,14] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1188,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1188,Z1188⟩,⟨Z2062,(zp false [5,29,30] [] 0 0 (by decide)),Z2062,Z2062⟩,(zl 54 0 [55,52,62,38,22] (by decide))⟩,⟨⟨Z512,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z512,Z512⟩,⟨Z1371,(R (zp true [26,55,62] [] 0 0 (by decide)) u91 91),Z1371,Z1371⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨(R Z905 u20 20),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u96 (R u92 Z1662 92) 96),(zp false [5,29] [40] 1 0 (by decide)),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 18 0 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u84 Z1019 84),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1775,(zp false [18,29] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨(R Z189 u76 76),(m.conC 4 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1137,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1137,Z1137⟩,⟨Z1982,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1982,Z1982⟩,⟨(R u84 Z2670 84),(zp false [23,29,53] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z366,(zp true [14,35] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2089,(zp false [6,18,29] [] 0 0 (by decide)),Z2089,Z2089⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,26,55] [] 0 0 (by decide)) u91 91),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1509,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1509,Z1509⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1042,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z1042,Z1042⟩,⟨Z1840,(zp false [3,5,29] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u113 Z2521 113),(zp false [17,51,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,(zb 53 0 (by decide)),Z262,Z262⟩,⟨Z1153,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1153,Z1153⟩,⟨Z2017,(zp false [5,17,20] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2734,(zp false [29,30,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z393,(R (R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u91 91) u126 126),Z393,Z393⟩,⟨Z1254,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64)⟩,⟨⟨Z750,(zp true [7,55,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 29 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1093,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1093,Z1093⟩,⟨Z1875,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1875,Z1875⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 59 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1172,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1172,Z1172⟩,⟨Z2049,(zp false [5,20,53] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2783,(zp false [29,51,57] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z459,(R (R (zp true [55,61] [32] 0 1 (by decide)) u62 62) u126 126),Z459,Z459⟩,⟨Z1312,(R (zp true [26,35,62] [] 0 0 (by decide)) u91 91),Z1312,Z1312⟩,⟨Z2202,(zp false [9,20,23] [] 0 0 (by decide)),Z2202,Z2202⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u96 Z1606 96),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 37 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1109,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1109,Z1109⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z336,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z336,Z336⟩,⟨Z1192,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1192,Z1192⟩,⟨Z2066,(zp false [5,29,53] [] 0 0 (by decide)),Z2066,Z2066⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,37] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1385 u28 28),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R u84 Z921 84),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2435,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,(zb 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u90 90),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1782,(zp false [23,29] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 10 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1141,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1141,Z1141⟩,⟨Z1986,(zp false [5,9,53] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,30,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1235 96),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2093,(zp false [6,29,30] [] 0 0 (by decide)),Z2093,Z2093⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64)⟩,⟨⟨(R Z665 u78 78),(zp true [7,35,55] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1515,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1515,Z1515⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 25 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1064,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z1064,Z1064⟩,⟨Z1849,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1849,Z1849⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z270,(zb 54 0 (by decide)),Z270,Z270⟩,⟨Z1157,(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1157,Z1157⟩,⟨Z2022,(zp false [5,17,30] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2757,(zp false [29,30,54] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z402,(zp true [35,37] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1270,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z1270,Z1270⟩,⟨Z2177,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z761,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u76 76) u78 78),Z761,Z761⟩,⟨Z1585,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1585,Z1585⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u64 (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u32 32) u62 62) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1097,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1097,Z1097⟩,⟨Z1881,(zp false [3,17,29] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,23,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z309,(m.conC 1 (by decide)),Z309,Z309⟩,⟨Z1178,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z1178,Z1178⟩,⟨Z2053,(zp false [5,23,29] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2787,(zp false [33,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z475,(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),Z475,Z475⟩,⟨Z1316,(R (zp true [26,38,55] [] 0 0 (by decide)) u91 91),Z1316,Z1316⟩,⟨Z2206,(zp false [9,23,39] [] 0 0 (by decide)),Z2206,Z2206⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90) u91 91),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1613,(zp false [3,29] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 38 4 (by decide)),Z141,Z141⟩,⟨Z1113,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1113,Z1113⟩,⟨Z1955,(zp false [3,29,53] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2628,(zp false [20,30,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z349,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),Z349,Z349⟩,⟨Z1196,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1196,Z1196⟩,⟨Z2076,(zp false [5,33,57] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [7,22,47] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,(zp true [28,41,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,33,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z936,(R (R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2476,(zp false [17,20,23] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1027 84),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨bk107.1.1.2.1.2.2,(zp false [29,53] [40] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 48 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1145,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1145,Z1145⟩,⟨Z1990,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨bk113.2.2.1.1.2.2,(zp false [23,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z382,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z382,Z382⟩,⟨(R u84 Z1240 84),(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2099,(zp false [6,29,53] [] 0 0 (by decide)),Z2099,Z2099⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1519,(zp true [37,47,55] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1071,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1071,Z1071⟩,⟨Z1856,(zp false [3,9,23] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z285,(zb 54 5 (by decide)),Z285,Z285⟩,⟨Z1161,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1161,Z1161⟩,⟨Z2029,(zp false [5,17,54] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2764,(zp false [29,33,54] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z406,Z406⟩,⟨Z1279,(R (zp true [26,28,35] [] 0 0 (by decide)) u91 91),Z1279,Z1279⟩,⟨Z2193,(zp false [9,17,23] [] 0 0 (by decide)),Z2193,Z2193⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨Z774,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),Z774,Z774⟩,⟨Z1590,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1590,Z1590⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 33 2 (by decide)),Z87,Z87⟩,⟨Z1101,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1887,(zp false [3,18,39] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z328,(zb 62 2 (by decide)),Z328,Z328⟩,⟨Z1184,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1184,Z1184⟩,⟨Z2057,(zp false [5,23,53] [] 0 0 (by decide)),Z2057,Z2057⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1326,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),Z1326,Z1326⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z883,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),Z883,Z883⟩,⟨(R u96 Z1654 96),(zp false [3,39] [46] 0 1 (by decide)),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 8 0 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 41 2 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1125,(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),Z1125,Z1125⟩,⟨Z1965,(zp false [3,33,39] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2652 u20 20),(zp false [20,53,57] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z353,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z353,Z353⟩,⟨Z1200,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u90 90) u91 91),Z1200,Z1200⟩,⟨Z2080,(zp false [6,9,29] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [7,25,26] [] 0 0 (by decide)) u90 90) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1494,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1494,Z1494⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z960 u20 20),(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1754,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨(R Z2484 u128 128),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u84 Z1016 84),(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1771,(zp false [17,29] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 42 3 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1130,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1130,Z1130⟩,⟨Z1976,(zp false [3,39,57] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u84 Z2664 84),(zp false [23,29,33] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z360,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z360,Z360⟩,⟨(R (R Z1222 u20 20) u32 32),(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2086,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2086,Z2086⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.2,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1503,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90) u91 91),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1833,(zp false [29,54] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 51 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1150,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1150,Z1150⟩,⟨Z1995,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1995,Z1995⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z390,(R (R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u90 90) u126 126),Z390,Z390⟩,⟨(R u96 (R u84 Z1245 84) 96),(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R u64 (zu 55 0 [53,63,23] (by decide)) 64)⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1540 u32 32),(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1089,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1089,Z1089⟩,⟨Z1866,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1866,Z1866⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1166,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z2044,(zp false [5,20,29] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2779,(zp false [29,39,57] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [47,55] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1304 u90 90) u91 91),(R (zp true [26,28,62] [] 0 0 (by decide)) u91 91),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2199,(zp false [9,17,57] [] 0 0 (by decide)),Z2199,Z2199⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u128 128)⟩,⟨⟨(R u96 Z813 96),(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 Z1600 96),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u109 Z2328 109),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1106,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1106,Z1106⟩,⟨bk109.1.1.2.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z333,(zp true [7,22] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1189,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1189,Z1189⟩,⟨Z2063,(zp false [5,29,33] [] 0 0 (by decide)),Z2063,Z2063⟩,(zl 54 0 [55,50,62,38,22] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1378,(R (R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u91 91) u124 124) u126 126),Z1378,Z1378⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,29,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z906 u20 20),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u96 (R u92 Z1663 92) 96),(zp false [5,29] [46] 0 1 (by decide)),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1777,(zp false [18,29] [46] 0 1 (by decide)),Z1777,Z1777⟩,⟨(R u49 Z2505 49),(zp false [17,23,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,(zb 47 0 (by decide)),Z194,Z194⟩,⟨Z1138,(zp true [14,41,47] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z1983,(zp false [5,6,29] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u84 Z2673 84),(zp false [23,29,54] [] 0 0 (by decide)),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z369,(zp true [14,37] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R (R Z1227 u20 20) u32 32),(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2090,(zp false [6,20,29] [] 0 0 (by decide)),Z2090,Z2090⟩,(R u64 (zu 55 0 [54,53,63] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1510,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1510,Z1510⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1044,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u78 78) u90 90),Z1044,Z1044⟩,⟨Z1841,(zp false [3,5,33] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2522,(zp false [17,53,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z263,(zb 53 1 (by decide)),Z263,Z263⟩,⟨Z1154,(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),Z1154,Z1154⟩,⟨Z2018,(zp false [5,17,23] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2744,(zp false [29,30,39] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z394,(R (R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u91 91) u126 126),Z394,Z394⟩,⟨Z1255,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨Z752,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z752,Z752⟩,⟨Z1572,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z1572,Z1572⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 30 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1094,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1094,Z1094⟩,⟨Z1876,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1876,Z1876⟩,⟨bk113.1.2.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(m.conC 8 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1175,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1175,Z1175⟩,⟨Z2050,(zp false [5,20,54] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2784 u126 126),(zp false [29,53,54] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z463,(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),Z463,Z463⟩,⟨Z1313,(R (zp true [26,37,55] [] 0 0 (by decide)) u91 91),Z1313,Z1313⟩,⟨Z2203,(zp false [9,20,29] [] 0 0 (by decide)),Z2203,Z2203⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u96 Z1607 96),(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1110,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨Z1939,(zp false [3,29,33] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z346,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z346,Z346⟩,⟨Z1193,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨Z2067,(zp false [5,29,54] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1466,(zp true [28,35,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,30,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R u84 Z922 84),(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [9,29] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u64 Z2449 64),(zp false [17,18,20] [] 0 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1784,(zp false [23,29] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 47 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1142,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1142,Z1142⟩,⟨Z1987,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1987,Z1987⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,51,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zp true [21,37] [16] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1236 96),(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2094,(zp false [6,29,33] [] 0 0 (by decide)),Z2094,Z2094⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Z688,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨Z1516,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1516,Z1516⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 25 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1065,(R (R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u91 91) u126 126),Z1065,Z1065⟩,⟨Z1850,(zp false [3,6,29] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.1.2.1.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z272,(zb 54 1 (by decide)),Z272,Z272⟩,⟨Z1158,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1158,Z1158⟩,⟨Z2025,(zp false [5,17,33] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R Z2759 u62 62),(zp false [29,33,39] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z403,(zp true [35,41] [32] 0 1 (by decide)),Z403,Z403⟩,⟨Z1275,(R (R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u90 90) u124 124) u126 126),Z1275,Z1275⟩,⟨Z2178,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨Z764,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u76 76) u78 78) u124 124),Z764,Z764⟩,⟨Z1586,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1586,Z1586⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 11 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1098,(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1098,Z1098⟩,⟨Z1884,(zp false [3,17,33] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.1.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z310,(m.conC 7 (by decide)),Z310,Z310⟩,⟨Z1179,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1179,Z1179⟩,⟨Z2054,(zp false [5,23,30] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2795,(zp false [51,53,57] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z478,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),Z478,Z478⟩,⟨Z1317,(R (R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1317,Z1317⟩,⟨bk43.1.2.2.2.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1614,(zp false [3,29] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 38 5 (by decide)),Z159,Z159⟩,⟨Z1114,(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),Z1114,Z1114⟩,⟨Z1956,(zp false [3,29,54] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2645,(zp false [20,39,53] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z350,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),Z350,Z350⟩,⟨Z1197,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1197,Z1197⟩,⟨Z2077,(zp false [5,51,53] [] 0 0 (by decide)),Z2077,Z2077⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [7,22,55] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1477,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk107.1.2.2.1.1,(zp false [9,51,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z957 u20 20),(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1731,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1731,Z1731⟩,⟨Z2479,(zp false [17,20,24] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨bk107.1.1.2.2.1.2,(zp false [29,53] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 48 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1146,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1146,Z1146⟩,⟨Z1991,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z1991,Z1991⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z383,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z383,Z383⟩,⟨(R u96 Z1241 96),(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2100,(zp false [6,29,54] [] 0 0 (by decide)),Z2100,Z2100⟩,(R u64 (zu 55 0 [53,51,63] (by decide)) 64)⟩,⟨⟨(R Z695 u16 16),(zp true [7,38,55] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1524,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1524,Z1524⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zu 62 1 [60,58,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1076,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1858,(zp false [3,9,29] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,23,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z286,(m.conC 9 (by decide)),Z286,Z286⟩,⟨Z1162,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1162,Z1162⟩,⟨Z2032,(zp false [5,17,57] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2770,(zp false [29,33,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1280,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z1280,Z1280⟩,⟨Z2194,(zp false [9,17,24] [] 0 0 (by decide)),Z2194,Z2194⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨Z775,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z775,Z775⟩,⟨Z1591,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1591,Z1591⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 33 4 (by decide)),Z88,Z88⟩,⟨Z1102,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1102,Z1102⟩,⟨Z1888,(zp false [3,20,29] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z329,(zb 63 2 (by decide)),Z329,Z329⟩,⟨Z1185,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1185,Z1185⟩,⟨Z2058,(zp false [5,23,57] [] 0 0 (by decide)),Z2058,Z2058⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1327,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u91 91) u124 124),Z1327,Z1327⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z900,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),Z900,Z900⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 41 4 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1126,(R (R (zp true [14,26,59] [] 0 0 (by decide)) u91 91) u124 124),Z1126,Z1126⟩,⟨Z1967,(zp false [3,33,51] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2653 u20 20),(zp false [23,24,29] [] 0 0 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z354,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z354,Z354⟩,⟨Z1201,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u90 90) u91 91),Z1201,Z1201⟩,⟨Z2081,(zp false [6,9,30] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z618,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z618,Z618⟩,⟨Z1497,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1497,Z1497⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z962,(R (R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),Z962,Z962⟩,⟨Z1755,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1755,Z1755⟩,⟨(R Z2485 u128 128),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u76 76) u124 124) u126 126),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1772,(zp false [17,29] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z183 84),(zb 42 5 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1131,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨Z1979,(zp false [3,51,53] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2666,(zp false [23,29,39] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z363,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z363,Z363⟩,⟨(R (R Z1223 u20 20) u32 32),(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2087,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2087,Z2087⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1506,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1506,Z1506⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1837,(zp false [29,57] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z247,(zb 51 4 (by decide)),Z247,Z247⟩,⟨Z1151,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1151,Z1151⟩,⟨Z1996,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,33,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z391,(R (R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u90 90) u126 126),Z391,Z391⟩,⟨(R u84 Z1246 84),(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1541 u32 32) u62 62),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1090,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨Z1870,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1870,Z1870⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z296,(zb 59 0 (by decide)),Z296,Z296⟩,⟨Z1167,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1167,Z1167⟩,⟨Z2046,(zp false [5,20,30] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2781 u126 126),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1305 u90 90),(R (zp true [26,35,55] [] 0 0 (by decide)) u91 91),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2200,(zp false [9,18,29] [] 0 0 (by decide)),Z2200,Z2200⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u128 128)⟩,⟨⟨(R u96 Z823 96),(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1601 96),(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1107,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1107,Z1107⟩,⟨bk109.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z334,(zp true [7,35] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1190,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1190,Z1190⟩,⟨Z2064,(zp false [5,29,39] [] 0 0 (by decide)),Z2064,Z2064⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1383 u28 28),(R (R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2225 43),(zp false [9,29,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z907 u20 20),(R (R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u76 76) u91 91) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u96 (R u92 Z1668 92) 96),(zp false [6,29] [40] 1 0 (by decide)),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 18 2 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u84 Z1021 84),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1780,(zp false [20,23] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 47 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1139,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨Z1984,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1984,Z1984⟩,⟨(R Z2675 u124 124),(zp false [23,29,57] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z372,(zp true [14,41] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1230,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1230,Z1230⟩,⟨Z2091,(zp false [6,23,29] [] 0 0 (by decide)),Z2091,Z2091⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,26,62] [] 0 0 (by decide)) u91 91),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1513,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z1513,Z1513⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk109.2.2.2.2.1⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1045,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90) u124 124),Z1045,Z1045⟩,⟨Z1844,(zp false [3,5,39] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z267,(zb 53 2 (by decide)),Z267,Z267⟩,⟨Z1155,(R (zp true [21,26,55] [] 0 0 (by decide)) u91 91),Z1155,Z1155⟩,⟨Z2020,(zp false [5,17,24] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2750,(zp false [29,30,51] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z397,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z397,Z397⟩,⟨Z1258,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1258,Z1258⟩,⟨Z2155,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64)⟩,⟨⟨Z755,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z755,Z755⟩,⟨Z1583,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1583,Z1583⟩,⟨(R u45 Z2312 45),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (zu 63 0 [62,55,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 30 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1095,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1877,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1877,Z1877⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(zb 59 5 (by decide)),Z300,Z300⟩,⟨Z1176,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1176,Z1176⟩,⟨Z2051,(zp false [5,20,57] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2785 u126 126),(zp false [29,53,57] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z471,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨Z1314,(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1314,Z1314⟩,⟨Z2204,(zp false [9,20,53] [] 0 0 (by decide)),Z2204,Z2204⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u96 Z1608 96),(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1111,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1111,Z1111⟩,⟨Z1943,(zp false [3,29,39] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z347,(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),Z347,Z347⟩,⟨Z1194,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1194,Z1194⟩,⟨Z2068,(zp false [5,29,57] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1467,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1467,Z1467⟩,⟨bk107.2.1.1.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u84 Z925 84),(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [9,29] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2457 u16 16),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u84 Z1025 84),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 48 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1143,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1143,Z1143⟩,⟨Z1988,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,⟨bk49.2.2.1.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z380,(zp true [21,37] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1237,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1237,Z1237⟩,⟨Z2095,(zp false [6,29,39] [] 0 0 (by decide)),Z2095,Z2095⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨(R Z692 u16 16),(zp true [7,37,55] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1517,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 25 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1068,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1068,Z1068⟩,⟨Z1852,(zp false [3,6,39] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk49.1.2.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z276,(zb 54 2 (by decide)),Z276,Z276⟩,⟨Z1159,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1159,Z1159⟩,⟨Z2026,(zp false [5,17,51] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2760 u62 62),(zp false [29,33,51] [] 0 0 (by decide)),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z404,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z404,Z404⟩,⟨Z1276,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),Z1276,Z1276⟩,⟨Z2179,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2179,Z2179⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z767,(R (R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u76 76) u78 78) u126 126),Z767,Z767⟩,⟨Z1588,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1588,Z1588⟩,⟨bk109.2.1.1.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1099,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1885,(zp false [3,17,39] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2574,(zp false [20,23,30] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z320,(zb 62 0 (by decide)),Z320,Z320⟩,⟨Z1180,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1180,Z1180⟩,⟨Z2055,(zp false [5,23,39] [] 0 0 (by decide)),Z2055,Z2055⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z484,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨Z1324,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),Z1324,Z1324⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,23,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1618,(zp false [3,30] [40] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 41 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1115,(R (zp true [14,26,35] [] 0 0 (by decide)) u91 91),Z1115,Z1115⟩,⟨Z1962,(zp false [3,29,57] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2650 u20 20),(zp false [20,51,53] [] 0 0 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z351,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z351,Z351⟩,⟨Z1198,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u90 90) u91 91),Z1198,Z1198⟩,⟨Z2078,(zp false [5,53,54] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1489,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R Z958 u20 20),(R (R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u76 76) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1742,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1742,Z1742⟩,⟨(R Z2482 u128 128),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨bk107.1.1.2.2.1.1,(zp false [29,53] [46] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 48 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1147,(zp true [21,22,37] [] 0 0 (by decide)),Z1147,Z1147⟩,⟨Z1992,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1992,Z1992⟩,⟨bk113.2.2.1.1.1,(zp false [24,29,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z384,(zp true [22,38] [16] 1 0 (by decide)),Z384,Z384⟩,⟨(R u96 Z1242 96),(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2101,(zp false [6,29,57] [] 0 0 (by decide)),Z2101,Z2101⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1525,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),Z1525,Z1525⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1077,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1859,(zp false [3,9,39] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z289,(zb 57 0 (by decide)),Z289,Z289⟩,⟨Z1163,(zp true [21,41,47] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2038,(zp false [5,18,29] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2772,(zp false [29,39,51] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z429,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z429,Z429⟩,⟨Z1299,(R (zp true [26,28,55] [] 0 0 (by decide)) u91 91),Z1299,Z1299⟩,⟨Z2195,(zp false [9,17,29] [] 0 0 (by decide)),Z2195,Z2195⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u128 128)⟩,⟨⟨Z776,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z776,Z776⟩,⟨Z1592,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1103,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1103,Z1103⟩,⟨Z1889,(zp false [3,20,39] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z330,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z330,Z330⟩,⟨Z1186,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1186,Z1186⟩,⟨Z2059,(zp false [5,24,29] [] 0 0 (by decide)),Z2059,Z2059⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1328 u28 28),(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk43.1.2.2.1.1,(zp false [9,29,30] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z901,(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u90 90) u124 124),Z901,Z901⟩,⟨(R u96 (R u92 Z1657 92) 96),(zp false [5,17] [46] 0 1 (by decide)),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 41 5 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1127,(R (R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1127,Z1127⟩,⟨Z1972,(zp false [3,39,51] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R Z2654 u20 20),(zp false [23,24,30] [] 0 0 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z356,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z356,Z356⟩,⟨Z1204,(R (R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u91 91) u124 124),Z1204,Z1204⟩,⟨Z2083,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2083,Z2083⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1499,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1499,Z1499⟩,⟨(R u107 Z2241 107),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u91 91) u124 124)⟩,⟨⟨(R u84 Z968 84),(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1756,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1756,Z1756⟩,⟨(R Z2486 u128 128),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 17 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
