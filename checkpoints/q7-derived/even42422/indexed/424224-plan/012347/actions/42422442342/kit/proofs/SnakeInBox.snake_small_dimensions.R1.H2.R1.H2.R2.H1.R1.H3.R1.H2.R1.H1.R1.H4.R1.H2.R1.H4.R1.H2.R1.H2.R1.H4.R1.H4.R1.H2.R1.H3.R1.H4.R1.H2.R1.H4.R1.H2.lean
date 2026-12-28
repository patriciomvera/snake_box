import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s36721 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205173) (lf 14318905096234) (lf 3589)) (node (lf 17064493) (lf 6766277536267288) (lf 17064493) (lf 17064493)) (node (lf 31329723081) (lf 7261747651579948) (lf 31329723081) (lf 31329723081)) (node (lf 28627537) (lf 15349185540144) (lf 28627537) (lf 28627537))) (node (node (lf 10884489743) (lf 23397948456) (lf 15968447265842) (lf 10884489743)) (node (lf 25549696662) (lf 7260782894543896) (lf 25549696662) (lf 25549696662)) (node (lf 10892382737) (lf 7895891256059950) (lf 10892382737) (lf 10892382737)) (node (lf 67499757) (lf 7331424369671176) (lf 67499757) (lf 67499757))) (node (node (lf 96917) (lf 33336389696) (lf 8601373730987116) (lf 96917)) (node (lf 8740170285) (lf 12803044304926) (lf 8740170285) (lf 8740170285)) (node (lf 23374409) (lf 7191380249055286) (lf 23374409) (lf 23374409)) (node (lf 211217) (lf 6697694961102868) (lf 211217) (lf 211217))) (node (node (lf 31186834056) (lf 6556269740055568) (lf 31186834056) (lf 31186834056)) (node (lf 17331158585) (lf 14591099693096) (lf 17331158585) (lf 17331158585)) (node (lf 28627557) (lf 7895344989902920) (lf 28627557) (lf 28627557)) (node (lf 217409) (lf 16243326221348) (lf 217409) (lf 217409)))) (node (node (node (lf 9808646661) (lf 217471) (lf 12668020745264) (lf 9808646661)) (node (lf 6767586187497616) (lf 7470652178059288) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 105037) (lf 8951422158153772) (lf 105037) (lf 105037)) (node (lf 16271074901) (lf 17623358165075) (lf 16271074901) (lf 16271074901))) (node (node (lf 14317311564936) (lf 27693980716) (lf 9020143246014520) (lf 14317311564936)) (node (lf 16255315481) (lf 8739488605966360) (lf 16255315481) (lf 16255315481)) (node (lf 30253883081) (lf 13768878748724) (lf 30253883081) (lf 30253883081)) (node (lf 6886012574028586078) (lf 15962004804622) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 17055249) (lf 10464701460496) (lf 17055249) (lf 17055249)) (node (lf 8740695599) (lf 6768202486936606) (lf 8740695599) (lf 8740695599)) (node (lf 65385161) (lf 7190831030108218) (lf 65385161) (lf 65385161)) (node (lf 220447) (lf 25248680996) (lf 220447) (lf 220447))) (node (node (lf 14642600485) (lf 17061789067280) (lf 14642600485) (lf 14642600485)) (node (lf 34544646833) (lf 7472303592996904) (lf 34544646833) (lf 34544646833)) (node (lf 31773285) (lf 8952251086848076) (lf 31773285) (lf 31773285)) (node (lf 215373) (lf 34393314342) (lf 215373) (lf 215373)))) (node (node (node (lf 13766483845257) (lf 30102568976) (lf 6697973597108272) (lf 13766483845257)) (node (lf 15718443571) (lf 6415533324393496) (lf 15718443571) (lf 15718443571)) (node (lf 54893253) (lf 7190142224722990) (lf 54893253) (lf 54893253)) (node (lf 34156441270) (lf 12937530985480) (lf 34156441270) (lf 34156441270))) (node (node (lf 14430743) (lf 47737908) (lf 8175856285416508) (lf 14430743)) (node (lf 33468804777) (lf 8953893374980120) (lf 33468804777) (lf 33468804777)) (node (lf 15725791765) (lf 14595394670644) (lf 15725791765) (lf 15725791765)) (node (lf 33881721) (lf 9020137608869902) (lf 33881721) (lf 33881721))) (node (node (lf 10280715588487684) (lf 6555170228419600) (lf 10280715588487684) (lf 10280715588487684)) (node (lf 25954186927) (lf 7472852006637598) (lf 25954186927) (lf 25954186927)) (node (lf 108187) (lf 8950874281383994) (lf 108187) (lf 108187)) (node (lf 199979) (lf 12668020744228) (lf 199979) (lf 199979))) (node (node (lf 14910510631) (lf 8949631693648912) (lf 14910510631) (lf 14910510631)) (node (lf 28507738309) (lf 8952246255009832) (lf 28507738309) (lf 28507738309)) (node (lf 28628557) (lf 28357186574) (lf 28628557) (lf 28628557)) (node (lf 213335) (lf 15968178829350) (lf 213335) (lf 213335)))) (node (node (node (lf 4866635143709728266) (lf 34131213336) (lf 9023440707180592) (lf 4866635143709728266)) (node (lf 15717386773) (lf 14588952209432) (lf 15717386773) (lf 15717386773)) (node (lf 28105870991) (lf 7894516866514990) (lf 28105870991) (lf 28105870991)) (node (lf 33484559065) (lf 9019312169836552) (lf 33484559065) (lf 33484559065))) (node (node (lf 24870464137) (lf 30112530486) (lf 8601229849581628) (lf 24870464137)) (node (lf 8471209515) (lf 7189452882466846) (lf 8471209515) (lf 8471209515)) (node (lf 6165082517612825622) (lf 17072526508084) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 67498689) (lf 19877352468) (lf 67498689) (lf 67498689))) (node (node (lf 14103629321) (lf 7470651104317456) (lf 14103629321) (lf 14103629321)) (node (lf 34275684015) (lf 8737566608087080) (lf 34275684015) (lf 34275684015)) (node (lf 115297) (lf 7262025213843520) (lf 115297) (lf 115297)) (node (lf 213303) (lf 34393318436) (lf 213303) (lf 213303))) (node (node (lf 31990046350) (lf 8739762410133520) (lf 31990046350) (lf 31990046350)) (node (lf 9816541705) (lf 17065547163692) (lf 9816541705) (lf 9816541705)) (node (lf 66707150) (lf 28369254438) (lf 66707150) (lf 66707150)) (node (lf 207203) (lf 16791205077034) (lf 207203) (lf 207203))))) (node (node (node (node (lf 9082105902926852) (lf 214393) (lf 16792815695914) (lf 9082105902926852)) (node (lf 17064465) (lf 7469964983286808) (lf 17064465) (lf 17064465)) (node (lf 7614145052117128) (lf 8950597524426796) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33870417) (lf 15971284734000) (lf 33870417) (lf 33870417))) (node (node (lf 21258769) (lf 25813876776) (lf 17620136927282) (lf 21258769)) (node (lf 16930540973718) (lf 8949632767390744) (lf 16930540973718) (lf 16930540973718)) (node (lf 13040392777) (lf 8952247060316206) (lf 13040392777) (lf 13040392777)) (node (lf 65919677) (lf 8177086256685064) (lf 65919677) (lf 65919677))) (node (node (lf 16530959) (lf 34144844876) (lf 16530959) (lf 16530959)) (node (lf 50690747) (lf 14177439082526) (lf 50690747) (lf 50690747)) (node (lf 31769177) (lf 8950598866604086) (lf 31769177) (lf 31769177)) (node (lf 205077) (lf 6697969839011860) (lf 205077) (lf 205077))) (node (node (lf 10488934797694474) (lf 7471063421180944) (lf 10488934797694474) (lf 10488934797694474)) (node (lf 17070641) (lf 6556822717099048) (lf 17070641) (lf 17070641)) (node (lf 28625477) (lf 8739907365280840) (lf 28625477) (lf 28625477)) (node (lf 200005) (lf 17620136927268) (lf 200005) (lf 200005)))) (node (node (node (lf 9808654857) (lf 21244165136) (lf 15966568211504) (lf 9808654857)) (node (lf 13217941770384) (lf 6133920906631192) (lf 13217941770384) (lf 13217941770384)) (node (lf 5984586550283113540) (lf 12530312833070) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16271059509) (lf 7328125834763272) (lf 16271059509) (lf 16271059509))) (node (node (lf 76309) (lf 34136456236) (lf 8598068216757304) (lf 76309)) (node (lf 7664325145) (lf 7895338547451928) (lf 7664325145) (lf 7664325145)) (node (lf 30253882001) (lf 15418152481844) (lf 30253882001) (lf 30253882001)) (node (lf 6885977045520137278) (lf 8174888038719502) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 25440785) (lf 7047339124469776) (lf 25440785) (lf 25440785)) (node (lf 17062723103) (lf 7471889933956126) (lf 17062723103) (lf 17062723103)) (node (lf 47691) (lf 8738943413551162) (lf 47691) (lf 47691)) (node (lf 202021) (lf 23634924580) (lf 202021) (lf 202021))) (node (node (lf 31859237549) (lf 7190138198191120) (lf 31859237549) (lf 31859237549)) (node (lf 17618139969720) (lf 7191378370007080) (lf 17618139969720) (lf 17618139969720)) (node (lf 16267907625) (lf 8951426721556558) (lf 16267907625) (lf 16267907625)) (node (lf 210255) (lf 15966568210470) (lf 210255) (lf 210255)))) (node (node (node (lf 105133) (lf 21246262296) (lf 8316454725253168) (lf 105133)) (node (lf 7126927893) (lf 7189589516114968) (lf 7126927893) (lf 7126927893)) (node (lf 106063) (lf 8738254608165934) (lf 106063) (lf 106063)) (node (lf 17345860153) (lf 17610473229320) (lf 17345860153) (lf 17345860153))) (node (node (lf 48053911) (lf 52465716) (lf 7331843665856572) (lf 48053911)) (node (lf 33470902937) (lf 6555859302240286) (lf 33470902937) (lf 33470902937)) (node (lf 6128982939130169364) (lf 14183613110324) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33881665) (lf 9023161265868814) (lf 33881665) (lf 33881665))) (node (node (lf 10351220965264902) (lf 7258857675439120) (lf 10351220965264902) (lf 10351220965264902)) (node (lf 25954184863) (lf 7895339352758302) (lf 25954184863) (lf 25954184863)) (node (lf 17209720673434) (lf 7895892866672698) (lf 17209720673434) (lf 17209720673434)) (node (lf 210223) (lf 15966568210468) (lf 210223) (lf 210223))) (node (node (lf 8468057615) (lf 7472300371771408) (lf 8468057615) (lf 8468057615)) (node (lf 55679173) (lf 6556273498151980) (lf 55679173) (lf 55679173)) (node (lf 62233261) (lf 14523470733332) (lf 62233261) (lf 62233261)) (node (lf 212315) (lf 15968447265830) (lf 212315) (lf 212315)))) (node (node (node (lf 27829019279) (lf 41445406) (lf 16242520911922) (lf 27829019279)) (node (lf 93751) (lf 6556820569615384) (lf 93751) (lf 93751)) (node (lf 32132402831) (lf 7261747920015406) (lf 32132402831) (lf 32132402831)) (node (lf 9024343486091480) (lf 6627324605788168) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 14863981684872) (lf 26892341306) (lf 7331843934292030) (lf 14863981684872)) (node (lf 5660817894048293914) (lf 8737565265909790) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126681) (lf 7190418176373814) (lf 126681) (lf 126681)) (node (lf 201987) (lf 12114505261076) (lf 201987) (lf 201987))) (node (node (lf 7661177353) (lf 6133919832889360) (lf 7661177353) (lf 7661177353)) (node (lf 8950050334534830) (lf 6767379195386920) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 34553049809) (lf 8950875086690368) (lf 34553049809) (lf 34553049809)) (node (lf 220471) (lf 16242520911908) (lf 220471) (lf 220471))) (node (node (lf 6589012521) (lf 8951006083193872) (lf 6589012521) (lf 6589012521)) (node (lf 14112033289) (lf 7190141956287532) (lf 14112033289) (lf 14112033289)) (node (lf 34154060974) (lf 28368203818) (lf 34154060974) (lf 34154060974)) (node (lf 212331) (lf 25517646890) (lf 212331) (lf 212331))))) (node (node (node (node (lf 18098693) (lf 221561) (lf 16380765699114) (lf 18098693)) (node (lf 23802501777) (lf 6133646028722200) (lf 23802501777) (lf 23802501777)) (node (lf 8177645701662856) (lf 8739766168229932) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12956659814027344) (lf 14525359225912) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 54862479) (lf 23398997036) (lf 17623895038002) (lf 54862479)) (node (lf 7664855593) (lf 7472301445513240) (lf 7664855593) (lf 7664855593)) (node (lf 21273105) (lf 13768341875764) (lf 21273105) (lf 21273105)) (node (lf 64346813) (lf 9021511193108488) (lf 64346813) (lf 64346813))) (node (node (lf 15277104901262) (lf 17483234322499) (lf 15277104901262) (lf 15277104901262)) (node (lf 50690733) (lf 17475986548766) (lf 50690733) (lf 50690733)) (node (lf 31765017) (lf 7473267544726582) (lf 31765017) (lf 31765017)) (node (lf 214297) (lf 8175850916707348) (lf 214297) (lf 214297))) (node (node (lf 88621) (lf 12526286301200) (lf 88621) (lf 88621)) (node (lf 5769115597764849712) (lf 6768203829113896) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 26511909) (lf 8951425916250184) (lf 26511909) (lf 26511909)) (node (lf 206151) (lf 16799258171428) (lf 206151) (lf 206151)))) (node (node (node (lf 4758337233296296964) (lf 23391656976) (lf 17615841944624) (lf 4758337233296296964)) (node (lf 7933290003) (lf 7048714587756568) (lf 7933290003) (lf 7933290003)) (node (lf 11688645606021700) (lf 14042147088430) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 65137364) (lf 12112894117896) (lf 65137364) (lf 65137364))) (node (node (lf 11422413333) (lf 25815449646) (lf 9021517635559480) (lf 11422413333)) (node (lf 16257413673) (lf 7895475986406424) (lf 16257413673) (lf 16257413673)) (node (lf 15421268400272) (lf 14044563013684) (lf 15421268400272) (lf 15421268400272)) (node (lf 34291441343) (lf 6627325411094542) (lf 34291441343) (lf 34291441343))) (node (node (lf 7125357093) (lf 7891764060893200) (lf 7125357093) (lf 7125357093)) (node (lf 8471207455) (lf 7050089782607902) (lf 8471207455) (lf 8471207455)) (node (lf 63051) (lf 7472855764734010) (lf 63051) (lf 63051)) (node (lf 197927) (lf 25517642788) (lf 197927) (lf 197927))) (node (node (lf 6589011495) (lf 8949356815739920) (lf 6589011495) (lf 6589011495)) (node (lf 35395) (lf 8950596987555880) (lf 35395) (lf 35395)) (node (lf 65131176) (lf 8741145926484052) (lf 65131176) (lf 65131176)) (node (lf 218447) (lf 25517646886) (lf 218447) (lf 218447)))) (node (node (node (lf 6316368399) (lf 39872536) (lf 6909217270168624) (lf 6316368399)) (node (lf 8202250773) (lf 8737701899557912) (lf 8202250773) (lf 8202250773)) (node (lf 6020685853485732934) (lf 7260785847333934) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6777679273082794040) (lf 14311925765128) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 6564361) (lf 55617588) (lf 8177093236006972) (lf 6564361)) (node (lf 17068248624280) (lf 7892865451577374) (lf 17068248624280) (lf 17068248624280)) (node (lf 16796599297172) (lf 17482160576564) (lf 16796599297172) (lf 16796599297172)) (node (lf 17345856065) (lf 12664262641684) (lf 17345856065) (lf 17345856065))) (node (node (lf 6587436581) (lf 6133644954980368) (lf 6587436581) (lf 6587436581)) (node (lf 34276212383) (lf 8739901728136222) (lf 34276212383) (lf 34276212383)) (node (lf 49759) (lf 8952248670928954) (lf 49759) (lf 49759)) (node (lf 197939) (lf 24710767652) (lf 197939) (lf 197939))) (node (node (lf 5444222897855681550) (lf 7191375148781584) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 19172871) (lf 7471067179277356) (lf 19172871) (lf 19172871)) (node (lf 29152847) (lf 55333924) (lf 29152847) (lf 29152847)) (node (lf 213345) (lf 23635451946) (lf 213345) (lf 213345)))) (node (node (node (lf 27694538895) (lf 26885001246) (lf 13081949796402) (lf 27694538895)) (node (lf 7395364375) (lf 7260508016634904) (lf 7395364375) (lf 7395364375)) (node (lf 8389164252630158) (lf 8950597792862254) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 9024343214502072) (lf 8316174478635016) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 79387) (lf 30113579066) (lf 9023580025183294) (lf 79387)) (node (lf 33604335803) (lf 6556271619103774) (lf 33604335803) (lf 33604335803)) (node (lf 108183) (lf 8949636793922614) (lf 108183) (lf 108183)) (node (lf 208131) (lf 8315626333429780) (lf 208131) (lf 208131))) (node (node (lf 5335924988247821320) (lf 7048713514014736) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8949980942916766) (lf 8737704047041576) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 34418834640) (lf 7895893671979072) (lf 34418834640) (lf 34418834640)) (node (lf 215355) (lf 13081949796388) (lf 215355) (lf 215355))) (node (node (lf 6589010449) (lf 8952243033784336) (lf 6589010449) (lf 6589010449)) (node (lf 5912387943877871624) (lf 8949360573836332) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29153841) (lf 28374507562) (lf 29153841) (lf 29153841)) (node (lf 209261) (lf 32779559978) (lf 209261) (lf 209261))))) (node (node (node (node (lf 10231303) (lf 210303) (lf 17623358165034) (lf 10231303)) (node (lf 25950509737) (lf 6766964731039768) (lf 25950509737) (lf 25950509737)) (node (lf 20223499) (lf 8739903607184428) (lf 20223499) (lf 20223499)) (node (lf 12956659812966448) (lf 17617452580412) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 46473865) (lf 12804925715500) (lf 8175718309591096) (lf 46473865)) (node (lf 8739122713) (lf 7191376222523416) (lf 8739122713) (lf 8739122713)) (node (lf 25469457) (lf 15417615608884) (lf 25469457) (lf 25469457)) (node (lf 33618516156) (lf 12938336290830) (lf 33618516156) (lf 33618516156))) (node (node (lf 7824008685366414) (lf 5569595485728784) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740697655) (lf 7471615056047134) (lf 8740697655) (lf 8740697655)) (node (lf 56994457) (lf 8741141899952182) (lf 56994457) (lf 56994457)) (node (lf 210207) (lf 11029540) (lf 210207) (lf 210207))) (node (node (lf 8199099941) (lf 14038120556560) (lf 8199099941) (lf 8199099941)) (node (lf 25954185905) (lf 7894103744345128) (lf 25954185905) (lf 25954185905)) (node (lf 31247911) (lf 8739907902151756) (lf 31247911) (lf 31247911)) (node (lf 214345) (lf 23634924582) (lf 214345) (lf 214345)))) (node (node (node (lf 27022144137) (lf 25807585296) (lf 8175442357940272) (lf 27022144137)) (node (lf 10774259677816338) (lf 7893139524179992) (lf 10774259677816338) (lf 10774259677816338)) (node (lf 31863445189) (lf 17065815599150) (lf 31863445189) (lf 31863445189)) (node (lf 33353271) (lf 16373517928456) (lf 33353271) (lf 33353271))) (node (node (lf 55915157) (lf 28499814446) (lf 9023441780922424) (lf 55915157)) (node (lf 25952612009) (lf 8740313239693336) (lf 25952612009) (lf 25952612009)) (node (lf 43603) (lf 17068231524404) (lf 43603) (lf 43603)) (node (lf 9024756338244798) (lf 7331287736023054) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 10277415978813956) (lf 6062589015505936) (lf 10277415978813956) (lf 10277415978813956)) (node (lf 17062194735) (lf 7894514719031326) (lf 17062194735) (lf 17062194735)) (node (lf 128735) (lf 7262024408537146) (lf 128735) (lf 128735)) (node (lf 207143) (lf 31972676644) (lf 207143) (lf 207143))) (node (node (lf 6589009423) (lf 7260781820802064) (lf 6589009423) (lf 6589009423)) (node (lf 5840188786643076100) (lf 7895478133890088) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29152811) (lf 55361066) (lf 29152811) (lf 29152811)) (node (lf 217429) (lf 13081412923430) (lf 217429) (lf 217429)))) (node (node (node (lf 10611334663) (lf 27420301336) (lf 8599304093605936) (lf 10611334663)) (node (lf 15718443541) (lf 13214557431832) (lf 15718443541) (lf 15718443541)) (node (lf 6020685853350202382) (lf 8949635720180782) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33485089465) (lf 6626774849970184) (lf 33485089465) (lf 33485089465))) (node (node (lf 23360025) (lf 25012237366) (lf 8319479992864828) (lf 23360025)) (node (lf 8471737907) (lf 11840970053662) (lf 8471737907) (lf 8471737907)) (node (lf 45591) (lf 17482429013044) (lf 45591) (lf 45591)) (node (lf 67501761) (lf 16787446974484) (lf 67501761) (lf 67501761))) (node (node (lf 6587436553) (lf 6766963657297936) (lf 6587436553) (lf 6587436553)) (node (lf 25684696735) (lf 8951420279105566) (lf 25684696735) (lf 25684696735)) (node (lf 115423) (lf 7472856570040384) (lf 115423) (lf 115423)) (node (lf 212277) (lf 31165801508) (lf 212277) (lf 212277))) (node (node (lf 32124526223) (lf 8739487532224528) (lf 32124526223) (lf 32124526223)) (node (lf 54366919) (lf 13766999697452) (lf 54366919) (lf 54366919)) (node (lf 33349167) (lf 29979867172) (lf 33349167) (lf 33349167)) (node (lf 220075) (lf 13492657610794) (lf 220075) (lf 220075)))) (node (node (node (lf 6581132809) (lf 30106239006) (lf 16380497262642) (lf 6581132809)) (node (lf 5588619561984091158) (lf 8949357889481752) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 13040393805) (lf 7473266470984750) (lf 13040393805) (lf 13040393805)) (node (lf 130811) (lf 8175711867140104) (lf 130811) (lf 130811))) (node (node (lf 49102491) (lf 27430787136) (lf 8601230923323460) (lf 49102491)) (node (lf 96829) (lf 7893277768440862) (lf 96829) (lf 96829)) (node (lf 126615) (lf 7472305472045110) (lf 126615) (lf 126615)) (node (lf 222127) (lf 13076581082132) (lf 222127) (lf 222127))) (node (node (lf 31321313929) (lf 8737563386861584) (lf 31321313929) (lf 31321313929)) (node (lf 17071677) (lf 13216704915496) (lf 17071677) (lf 17071677)) (node (lf 58981) (lf 8952249476235328) (lf 58981) (lf 58981)) (node (lf 209815) (lf 16243057784868) (lf 209815) (lf 209815))) (node (node (lf 12869137) (lf 6132958833949720) (lf 12869137) (lf 12869137)) (node (lf 31327621829) (lf 7894104281216044) (lf 31327621829) (lf 31327621829)) (node (lf 33873489) (lf 32804497450) (lf 33873489) (lf 33873489)) (node (lf 215409) (lf 16242520911914) (lf 215409) (lf 215409)))))) (node (node (node (node (node (lf 34309) (lf 203659) (lf 15968178829354) (lf 34309)) (node (lf 12868113) (lf 7047752515075096) (lf 12868113) (lf 12868113)) (node (lf 31327621769) (lf 7472853885685804) (lf 31327621769) (lf 31327621769)) (node (lf 28627505) (lf 14525088692272) (lf 28627505) (lf 28627505))) (node (node (lf 12853769) (lf 44066856) (lf 16243326221362) (lf 12853769)) (node (lf 33067462839) (lf 7471889128649752) (lf 33067462839) (lf 33067462839)) (node (lf 25469519) (lf 8740316192483374) (lf 25469519) (lf 25469519)) (node (lf 67499709) (lf 8316586795498504) (lf 67499709) (lf 67499709))) (node (node (lf 49362068) (lf 34141699136) (lf 9023998516062316) (lf 49362068)) (node (lf 21723960600620) (lf 13215362738206) (lf 21723960600620) (lf 21723960600620)) (node (lf 31765077) (lf 7472855227863094) (lf 31765077) (lf 31765077)) (node (lf 216337) (lf 8316176089247764) (lf 216337) (lf 216337))) (node (node (lf 15967660888712) (lf 6767375974161424) (lf 15967660888712) (lf 15967660888712)) (node (lf 17071665) (lf 15415736559656) (lf 17071665) (lf 17071665)) (node (lf 30724709) (lf 8739769926326344) (lf 30724709) (lf 30724709)) (node (lf 219457) (lf 17617720998948) (lf 219457) (lf 219457)))) (node (node (node (lf 5509489161) (lf 219519) (lf 12942899700784) (lf 5509489161)) (node (lf 13217941772456) (lf 7892864646271000) (lf 13217941772456) (lf 13217941772456)) (node (lf 10891859525) (lf 8741140557774892) (lf 10891859525) (lf 10891859525)) (node (lf 16271074869) (lf 17624163474515) (lf 16271074869) (lf 16271074869))) (node (node (lf 13380115) (lf 28499290156) (lf 7331430812122168) (lf 13380115)) (node (lf 8739121705) (lf 8950594840072216) (lf 8739121705) (lf 8739121705)) (node (lf 28105872017) (lf 14043757704244) (lf 28105872017) (lf 28105872017)) (node (lf 6886012574028577854) (lf 17611278537742) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 25443857) (lf 6414020422152208) (lf 25443857) (lf 25443857)) (node (lf 8740695583) (lf 7049677465744414) (lf 8740695583) (lf 8740695583)) (node (lf 56988313) (lf 7261199774810170) (lf 56988313) (lf 56988313)) (node (lf 206113) (lf 31165795364) (lf 206113) (lf 206113))) (node (node (lf 14645748269) (lf 17474107500560) (lf 14645748269) (lf 14645748269)) (node (lf 34544644785) (lf 7894516061208616) (lf 34544644785) (lf 34544644785)) (node (lf 31773257) (lf 8953900354302028) (lf 31773257) (lf 31773257)) (node (lf 216397) (lf 23635451942) (lf 216397) (lf 216397)))) (node (node (node (lf 11279883) (lf 15412515341840) (lf 6909079831214128) (lf 11279883)) (node (lf 8201201189) (lf 6556270813797400) (lf 8201201189) (lf 8201201189)) (node (lf 62235341) (lf 7260510969424942) (lf 62235341) (lf 62235341)) (node (lf 127609) (lf 14311925763080) (lf 127609) (lf 127609))) (node (node (lf 14433815) (lf 48788532) (lf 8316593774820412) (lf 14433815)) (node (lf 33468804761) (lf 6133646834028574) (lf 33468804761) (lf 33468804761)) (node (lf 6128983214411523140) (lf 15420031537204) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17347441249) (lf 8175850111400974) (lf 17347441249) (lf 17347441249))) (node (node (lf 7394316839) (lf 6766276462525456) (lf 7394316839) (lf 7394316839)) (node (lf 25954186911) (lf 7895064474849310) (lf 25954186911) (lf 25954186911)) (node (lf 128715) (lf 7473268081597498) (lf 128715) (lf 128715)) (node (lf 203051) (lf 12942899699748) (lf 203051) (lf 203051))) (node (node (lf 8468059663) (lf 7050087903559696) (lf 8468059663) (lf 8468059663)) (node (lf 28507738309) (lf 8953895522463784) (lf 28507738309) (lf 28507738309)) (node (lf 28625485) (lf 14525079779342) (lf 28625485) (lf 28625485)) (node (lf 214359) (lf 16243057784870) (lf 214359) (lf 214359)))) (node (node (node (lf 4866635143709728262) (lf 22590017566) (lf 12943973445682) (lf 4866635143709728262)) (node (lf 5550549658663143444) (lf 15413589075992) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 32132931215) (lf 8738941802938414) (lf 32132931215) (lf 32132931215)) (node (lf 33484559033) (lf 12662652036104) (lf 33484559033) (lf 33484559033))) (node (node (lf 29173822101) (lf 33333768246) (lf 9023442317793340) (lf 29173822101)) (node (lf 7932237339) (lf 7259821627168798) (lf 7932237339) (lf 7932237339)) (node (lf 111315) (lf 17484844941364) (lf 111315) (lf 111315)) (node (lf 67486401) (lf 12664262644756) (lf 67486401) (lf 67486401))) (node (node (lf 7663276581) (lf 7892863572529168) (lf 7663276581) (lf 7663276581)) (node (lf 34275683999) (lf 11979751185448) (lf 34275683999) (lf 34275683999)) (node (lf 33866333) (lf 7473131447949376) (lf 33866333) (lf 33866333)) (node (lf 214327) (lf 12943973445668) (lf 214327) (lf 214327))) (node (node (lf 16380783058574) (lf 8950868644239376) (lf 16380783058574) (lf 16380783058574)) (node (lf 14112034313) (lf 17477865596972) (lf 14112034313) (lf 14112034313)) (node (lf 66707118) (lf 29979867174) (lf 66707118) (lf 66707118)) (node (lf 209251) (lf 17615841943594) (lf 209251) (lf 209251))))) (node (node (node (node (lf 9703941) (lf 215971) (lf 17617452562474) (lf 9703941)) (node (lf 5478632320136138768) (lf 7892177451498520) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 8177095005538440) (lf 7262022529488940) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33870385) (lf 16383601597488) (lf 33870385) (lf 33870385))) (node (node (lf 9575653213215752) (lf 30108860456) (lf 16248963387442) (lf 9575653213215752)) (node (lf 33067462294) (lf 7050088977301528) (lf 33067462294) (lf 33067462294)) (node (lf 21273161) (lf 8953896327770158) (lf 21273161) (lf 21273161)) (node (lf 67496685) (lf 8317823746088968) (lf 67496685) (lf 67496685))) (node (node (lf 5155429569463331854) (lf 30118821966) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 49641133) (lf 14589757515806) (lf 49641133) (lf 49641133)) (node (lf 25473561) (lf 7895342573983798) (lf 25473561) (lf 25473561)) (node (lf 206101) (lf 8316450967156756) (lf 206101) (lf 206101))) (node (node (lf 10492234943715371) (lf 7893275889392656) (lf 10492234943715371) (lf 10492234943715371)) (node (lf 17068593) (lf 7471616398224424) (lf 17068593) (lf 17068593)) (node (lf 28625445) (lf 8951013599386696) (lf 28625445) (lf 28625445)) (node (lf 202053) (lf 16386402865188) (lf 202053) (lf 202053)))) (node (node (node (lf 4757210232804084740) (lf 22586347536) (lf 16241447167024) (lf 4757210232804084740)) (node (lf 13217941246096) (lf 11840164747288) (lf 13217941246096) (lf 13217941246096)) (node (lf 11687544482993220) (lf 12805191788590) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 13096848487663668) (lf 7328538151626760) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 11415071251) (lf 45639726) (lf 9020693001832504) (lf 11415071251)) (node (lf 16255314473) (lf 8739763483875352) (lf 16255314473) (lf 16255314473)) (node (lf 30253879953) (lf 17067426214964) (lf 30253879953) (lf 30253879953)) (node (lf 34560931575) (lf 9019312975142926) (lf 34560931575) (lf 34560931575))) (node (node (lf 25461273) (lf 7188076613873680) (lf 25461273) (lf 25461273)) (node (lf 8471211567) (lf 7894102402167838) (lf 8471211567) (lf 8471211567)) (node (lf 63069) (lf 8950049647657018) (lf 63069) (lf 63069)) (node (lf 204069) (lf 13128740) (lf 204069) (lf 204069))) (node (node (lf 62218925) (lf 7471613176998928) (lf 62218925) (lf 62218925)) (node (lf 17618139969712) (lf 7261747114709032) (lf 17618139969712) (lf 17618139969712)) (node (lf 6489412817325690920) (lf 8741145121177678) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 213327) (lf 17615841943590) (lf 213327) (lf 213327)))) (node (node (node (lf 53565584) (lf 23125317656) (lf 8386823469955120) (lf 53565584)) (node (lf 15717393957) (lf 7259958260816920) (lf 15717393957) (lf 15717393957)) (node (lf 14919441991) (lf 8949360842271790) (lf 14919441991) (lf 14919441991)) (node (lf 6777925770117435480) (lf 12112894120968) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 24469123223) (lf 26862454324) (lf 8176268602279996) (lf 24469123223)) (node (lf 33468797593) (lf 7048440515153950) (lf 33468797593) (lf 33468797593)) (node (lf 32939281045) (lf 14595931543604) (lf 32939281045) (lf 32939281045)) (node (lf 17347428929) (lf 19875252244) (lf 17347428929) (lf 17347428929))) (node (node (lf 10351222039006726) (lf 7892176377756688) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 34276212407) (lf 8739764289181726) (lf 34276212407) (lf 34276212407)) (node (lf 25475669) (lf 8740317803096122) (lf 25475669) (lf 25475669)) (node (lf 216367) (lf 16241447165988) (lf 216367) (lf 216367))) (node (node (lf 14914706983) (lf 7894512839983120) (lf 14914706983) (lf 14914706983)) (node (lf 101959) (lf 7048854711065644) (lf 101959) (lf 101959)) (node (lf 62232748) (lf 28358763540) (lf 62232748) (lf 62232748)) (node (lf 218459) (lf 16386402865190) (lf 218459) (lf 218459)))) (node (node (node (lf 27829026447) (lf 24469072926) (lf 16379960389682) (lf 27829026447)) (node (lf 7664854567) (lf 6767926803721240) (lf 7664854567) (lf 7664854567)) (node (lf 8389164252632262) (lf 7472854154121262) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 9024343486091448) (lf 6697693350490120) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 14868143221908) (lf 27429214266) (lf 8176268870715454) (lf 14868143221908)) (node (lf 5660817894048289818) (lf 8948671500015646) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 111255) (lf 7471893155181622) (lf 111255) (lf 111255)) (node (lf 203659) (lf 6486038971179028) (lf 203659) (lf 203659))) (node (node (lf 14107824677) (lf 11839091005456) (lf 14107824677) (lf 14107824677)) (node (lf 8950050334534814) (lf 7048854174194728) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 17622443339984) (lf 7473268886903872) (lf 17622443339984) (lf 17622443339984)) (node (lf 205113) (lf 16379960389668) (lf 205113) (lf 205113))) (node (node (lf 8737021485) (lf 7895887229528080) (lf 8737021485) (lf 8737021485)) (node (lf 14114132489) (lf 7260510700989484) (lf 14114132489) (lf 14114132489)) (node (lf 29153897) (lf 28369254442) (lf 29153897) (lf 29153897)) (node (lf 216427) (lf 31165801514) (lf 216427) (lf 216427))))) (node (node (node (node (lf 18106885) (lf 199555) (lf 17617720998954) (lf 18106885)) (node (lf 25950510761) (lf 11565286838296) (lf 25950510761) (lf 25950510761)) (node (lf 104011) (lf 8950872402335788) (lf 104011) (lf 104011)) (node (lf 12956659814027312) (lf 14527776202812) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 23794622089) (lf 45115436) (lf 17624968783922) (lf 23794622089)) (node (lf 7664855577) (lf 7894513913724952) (lf 7664855577) (lf 7664855577)) (node (lf 25469513) (lf 14043220831284) (lf 25469513) (lf 25469513)) (node (lf 34425399532) (lf 8389841758244872) (lf 34425399532) (lf 34425399532))) (node (node (lf 15281266963606) (lf 33344778336) (lf 15281266963606) (lf 15281266963606)) (node (lf 99005) (lf 6556821374921758) (lf 99005) (lf 99005)) (node (lf 59093717) (lf 8739904949361718) (lf 59093717) (lf 59093717)) (node (lf 217369) (lf 8316588406111252) (lf 217369) (lf 217369))) (node (node (lf 6588487205) (lf 12801165256720) (lf 6588487205) (lf 6588487205)) (node (lf 25954187961) (lf 7049678807921704) (lf 25954187961) (lf 25954187961)) (node (lf 27577927) (lf 8952250549977160) (lf 27577927) (lf 27577927)) (node (lf 209223) (lf 17623895037988) (lf 209223) (lf 209223)))) (node (node (node (lf 22722978441) (lf 37775376) (lf 6627329974497328) (lf 22722978441)) (node (lf 10770410850248210) (lf 7189452077160472) (lf 10770410850248210) (lf 10770410850248210)) (node (lf 28105348805) (lf 14179586566190) (lf 28105348805) (lf 28105348805)) (node (lf 126583) (lf 12937530984456) (lf 126583) (lf 126583))) (node (node (lf 9714463336047620) (lf 26889195566) (lf 8319479455993912) (lf 9714463336047620)) (node (lf 16257413657) (lf 8739900922829848) (lf 16257413657) (lf 16257413657)) (node (lf 15421268398224) (lf 14182002491444) (lf 15421268398224) (lf 15421268398224)) (node (lf 34290392767) (lf 7331012858114062) (lf 34290392767) (lf 34290392767))) (node (node (lf 6050564613) (lf 8736188997316624) (lf 6050564613) (lf 6050564613)) (node (lf 17062196783) (lf 7190827272011806) (lf 17062196783) (lf 17062196783)) (node (lf 38427) (lf 7895068232945722) (lf 38427) (lf 38427)) (node (lf 200999) (lf 27938280484) (lf 200999) (lf 200999))) (node (node (lf 6589011471) (lf 6768200607888400) (lf 6589011471) (lf 6589011471)) (node (lf 36419) (lf 7262021992618024) (lf 36419) (lf 36419)) (node (lf 61182120) (lf 8952252160589908) (lf 61182120) (lf 61182120)) (node (lf 221519) (lf 31165801510) (lf 221519) (lf 221519)))) (node (node (node (lf 10611335695) (lf 24467500056) (lf 7331429738380336) (lf 10611335695)) (node (lf 15719494197) (lf 8948808133663768) (lf 15719494197) (lf 15719494197)) (node (lf 6020121941324106766) (lf 7471892081439790) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6777925770114281528) (lf 17610473231368) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 14955029) (lf 58769460) (lf 8317830725410876) (lf 14955029)) (node (lf 17067308306584) (lf 8737290388000798) (lf 17067308306584) (lf 17067308306584)) (node (lf 48729) (lf 14596199980084) (lf 48729) (lf 48729)) (node (lf 33866305) (lf 12939141597204) (lf 33866305) (lf 33866305))) (node (node (lf 7661178405) (lf 11564213096464) (lf 7661178405) (lf 7661178405)) (node (lf 25684700847) (lf 8951007962242078) (lf 25684700847) (lf 25684700847)) (node (lf 48719) (lf 8953897938382906) (lf 48719) (lf 48719)) (node (lf 202035) (lf 25248687140) (lf 202035) (lf 202035))) (node (node (lf 5444222897855679502) (lf 7261743893483536) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 27041351) (lf 7893279647489068) (lf 27041351) (lf 27041351)) (node (lf 33349223) (lf 28366102564) (lf 33349223) (lf 33349223)) (node (lf 215393) (lf 12668020744234) (lf 215393) (lf 215393)))) (node (node (node (lf 14179607584911) (lf 27421874206) (lf 14318905096242) (lf 14179607584911)) (node (lf 15986353703) (lf 7471614250740760) (lf 15986353703) (lf 15986353703)) (node (lf 8389164117101710) (lf 7895341500241966) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 128635) (lf 8386543223336968) (lf 128635) (lf 128635))) (node (node (lf 15482395) (lf 33334816826) (lf 8317831799152708) (lf 15482395)) (node (lf 17205419931290) (lf 6767377853209630) (lf 17205419931290) (lf 17205419931290)) (node (lf 114327) (lf 7050093003833398) (lf 114327) (lf 114327)) (node (lf 209815) (lf 9019313780449300) (lf 209815) (lf 209815))) (node (node (lf 24876765833) (lf 7189451003418640) (lf 24876765833) (lf 24876765833)) (node (lf 98881) (lf 8948810281147432) (lf 98881) (lf 98881)) (node (lf 17622443339984) (lf 8740318608402496) (lf 17622443339984) (lf 17622443339984)) (node (lf 217403) (lf 13494268229668) (lf 217403) (lf 217403))) (node (node (lf 12869161) (lf 8953892301238288) (lf 12869161) (lf 12869161)) (node (lf 28104298181) (lf 7049679344792620) (lf 28104298181) (lf 28104298181)) (node (lf 33873513) (lf 31193878570) (lf 33873513) (lf 33873513)) (node (lf 205711) (lf 34393318442) (lf 205711) (lf 205711))))) (node (node (node (node (lf 18619911) (lf 211867) (lf 16799258171434) (lf 18619911)) (node (lf 23801975441) (lf 7048439709847576) (lf 23801975441) (lf 23801975441)) (node (lf 28089931) (lf 8951009841290284) (lf 28089931) (lf 28089931)) (node (lf 12956659544530992) (lf 17622165946428) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 54862473) (lf 25814925356) (lf 8316455798995000) (lf 54862473)) (node (lf 16257413687) (lf 7261744967225368) (lf 16257413687) (lf 16257413687)) (node (lf 28105874121) (lf 17066889342004) (lf 28105874121) (lf 28105874121)) (node (lf 34423822524) (lf 13075775768590) (lf 34423822524) (lf 34423822524))) (node (node (lf 8139281) (lf 5921439209238544) (lf 8139281) (lf 8139281)) (node (lf 8740697647) (lf 7893827524258846) (lf 8740697647) (lf 8740697647)) (node (lf 59093705) (lf 8952248134058038) (lf 59093705) (lf 59093705)) (node (lf 215327) (lf 23634922532) (lf 215327) (lf 215327))) (node (node (lf 14641550885) (lf 14175560034320) (lf 14641550885) (lf 14641550885)) (node (lf 34544647865) (lf 8949634914874408) (lf 34544647865) (lf 34544647865)) (node (lf 27037223) (lf 7895895282591820) (lf 27037223) (lf 27037223)) (node (lf 216393) (lf 13128742) (lf 216393) (lf 216393)))) (node (node (node (lf 22588498057) (lf 27418204176) (lf 8316179847344176) (lf 22588498057)) (node (lf 8202250803) (lf 8737564460603416) (lf 8202250803) (lf 8202250803)) (node (lf 53843653) (lf 17478134032430) (lf 53843653) (lf 53843653)) (node (lf 66974455) (lf 17610473228296) (lf 66974455) (lf 66974455))) (node (node (lf 55652501) (lf 30110433326) (lf 9023579219876920) (lf 55652501)) (node (lf 25952611993) (lf 8951419473799192) (lf 25952611993) (lf 25952611993)) (node (lf 42515) (lf 17480549957684) (lf 42515) (lf 42515)) (node (lf 9024755801373886) (lf 8175712672446478) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 10280715588489253) (lf 6132957760207888) (lf 10280715588489253) (lf 10280715588489253)) (node (lf 17062194719) (lf 8738939655454750) (lf 17062194719) (lf 17062194719)) (node (lf 114331) (lf 7473130642643002) (lf 114331) (lf 114331)) (node (lf 208167) (lf 32779555876) (lf 208167) (lf 208167))) (node (node (lf 14911036967) (lf 7471888054907920) (lf 14911036967) (lf 14911036967)) (node (lf 5840189336398889988) (lf 7895890450753576) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28087851) (lf 28355613704) (lf 28087851) (lf 28087851)) (node (lf 218453) (lf 17616915689510) (lf 218453) (lf 218453)))) (node (node (node (lf 10615537167) (lf 30104666136) (lf 8600953361059888) (lf 10615537167)) (node (lf 8201194005) (lf 13764315342872) (lf 8201194005) (lf 8201194005)) (node (lf 32132931275) (lf 7050091930091566) (lf 32132931275) (lf 32132931275)) (node (lf 33485083321) (lf 7330462296989704) (lf 33485083321) (lf 33485083321))) (node (node (lf 5047131659050690568) (lf 25817546806) (lf 8389848737566780) (lf 5047131659050690568)) (node (lf 8471737899) (lf 6415396690745374) (lf 8471737899) (lf 8471737899)) (node (lf 60999) (lf 15421642156084) (lf 60999) (lf 60999)) (node (lf 34560930497) (lf 17612083841044) (lf 34560930497) (lf 34560930497))) (node (node (lf 14105727527) (lf 7048438636105744) (lf 14105727527) (lf 14105727527)) (node (lf 34275686063) (lf 8741138678726686) (lf 34275686063) (lf 34275686063)) (node (lf 114383) (lf 7895069038252096) (lf 114383) (lf 114383)) (node (lf 214325) (lf 31703720996) (lf 214325) (lf 214325))) (node (node (lf 32128196239) (lf 8950593766330384) (lf 32128196239) (lf 32128196239)) (node (lf 54104263) (lf 14041878652972) (lf 54104263) (lf 54104263)) (node (lf 29138479) (lf 32804497444) (lf 29138479) (lf 29138479)) (node (lf 221537) (lf 14317294477354) (lf 221537) (lf 221537)))) (node (node (node (lf 10876100105) (lf 33327476766) (lf 16792815695922) (lf 10876100105)) (node (lf 5588619561984085014) (lf 6768201681630232) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 21274189) (lf 7895478939196462) (lf 21274189) (lf 21274189)) (node (lf 128699) (lf 8316449356544008) (lf 128699) (lf 128699))) (node (node (lf 79509) (lf 27699223616) (lf 9023170124238928) (lf 79509)) (node (lf 8740173365) (lf 8737702704864286) (lf 8740173365) (lf 8740173365)) (node (lf 8670640303869078) (lf 7894517940256822) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 206089) (lf 16787446981652) (lf 206089) (lf 206089))) (node (node (lf 24742285960) (lf 8948669620967440) (lf 24742285960) (lf 24742285960)) (node (lf 17331158589) (lf 13766462826536) (lf 17331158589) (lf 17331158589)) (node (lf 54887) (lf 8953898743689280) (lf 54887) (lf 54887)) (node (lf 211265) (lf 16380497262628) (lf 211265) (lf 211265))) (node (node (lf 8737020457) (lf 10878092065816) (lf 8737020457) (lf 8737020457)) (node (lf 28104297097) (lf 8738529217639468) (lf 28104297097) (lf 28104297097)) (node (lf 33873457) (lf 34415116330) (lf 33873457) (lf 33873457)) (node (lf 216433) (lf 17616915689514) (lf 216433) (lf 216433)))))) (node (node (node (node (node (lf 5639) (lf 211321) (lf 16243057784874) (lf 5639)) (node (lf 17064489) (lf 7188490004479000) (lf 17064489) (lf 17064489)) (node (lf 31329718921) (lf 7895066353897516) (lf 31329718921) (lf 31329718921)) (node (lf 33872465) (lf 15349722413104) (lf 33872465) (lf 33872465))) (node (node (lf 21242377) (lf 24471694376) (lf 17617720998962) (lf 21242377)) (node (lf 16930540973718) (lf 7894101596861464) (lf 16930540973718) (lf 16930540973718)) (node (lf 13040393745) (lf 8951422426589230) (lf 13040393745) (lf 13040393745)) (node (lf 65923821) (lf 7331836686534664) (lf 65923821) (lf 65923821))) (node (node (lf 81439) (lf 28507678796) (lf 9023998784497774) (lf 81439)) (node (lf 25953662637) (lf 13765120649246) (lf 25953662637) (lf 25953662637)) (node (lf 23374361) (lf 7895067696074806) (lf 23374361) (lf 23374361)) (node (lf 220433) (lf 8597651068055572) (lf 220433) (lf 220433))) (node (node (lf 15967660888712) (lf 7048850952969232) (lf 15967660888712) (lf 15967660888712)) (node (lf 17070649) (lf 17065010292776) (lf 17070649) (lf 17070649)) (node (lf 27576901) (lf 8950876160432200) (lf 27576901) (lf 27576901)) (node (lf 220481) (lf 16245742149668) (lf 220481) (lf 220481)))) (node (node (node (lf 9804456457) (lf 221567) (lf 13080339178544) (lf 9804456457)) (node (lf 12186746441872) (lf 8737289582694424) (lf 12186746441872) (lf 12186746441872)) (node (lf 14649955909) (lf 8952246791880748) (lf 14649955909) (lf 14649955909)) (node (lf 16271067733) (lf 6483700898339848) (lf 16271067733) (lf 16271067733))) (node (node (lf 13381139) (lf 30109909036) (lf 8175855748545592) (lf 13381139)) (node (lf 8739121689) (lf 7262019845134360) (lf 8739121689) (lf 8739121689)) (node (lf 30253883025) (lf 14181197182004) (lf 30253883025) (lf 30253883025)) (node (lf 6886012574026480702) (lf 6486038165872654) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 25461279) (lf 6554757911556112) (lf 25461279) (lf 25461279)) (node (lf 17062723127) (lf 7190414955148318) (lf 17062723127) (lf 17062723127)) (node (lf 65385113) (lf 7472306008916026) (lf 65385113) (lf 65385113)) (node (lf 198949) (lf 31972674596) (lf 198949) (lf 198949))) (node (node (lf 14645746213) (lf 6556819495873552) (lf 14645746213) (lf 14645746213)) (node (lf 13288409755824) (lf 8738940997632040) (lf 13288409755824) (lf 13288409755824)) (node (lf 31773225) (lf 7895895551027278) (lf 31773225) (lf 31773225)) (node (lf 218445) (lf 12942899699750) (lf 218445) (lf 218445)))) (node (node (node (lf 88721) (lf 33323806736) (lf 7331292299425840) (lf 88721)) (node (lf 8201201173) (lf 6767377047903256) (lf 8201201173) (lf 8201201173)) (node (lf 62233285) (lf 7471617203530798) (lf 62233285) (lf 62233285)) (node (lf 17345866345) (lf 15961199496200) (lf 17345866345) (lf 17345866345))) (node (node (lf 41759383) (lf 50364468) (lf 8386962519522364) (lf 41759383)) (node (lf 25952604825) (lf 11566092144670) (lf 25952604825) (lf 25952604825)) (node (lf 6128138514200037396) (lf 17069305270324) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17347441217) (lf 9020275047824398) (lf 17347441217) (lf 17347441217))) (node (node (lf 10347922430381574) (lf 7047751441333264) (lf 10347922430381574) (lf 10347922430381574)) (node (lf 34276212411) (lf 8739489411272734) (lf 34276212411) (lf 34276212411)) (node (lf 104091) (lf 7895480549809210) (lf 104091) (lf 104091)) (node (lf 204075) (lf 13080339177508) (lf 204075) (lf 204075))) (node (node (lf 14914706987) (lf 7190825392963600) (lf 14914706987) (lf 14914706987)) (node (lf 53579973) (lf 11980288056364) (lf 53579973) (lf 53579973)) (node (lf 28613165) (lf 28358756372) (lf 28613165) (lf 28613165)) (node (lf 217431) (lf 16380497262630) (lf 217431) (lf 217431)))) (node (node (node (lf 23529857679) (lf 23126890526) (lf 13081412923442) (lf 23529857679)) (node (lf 5552520258781471764) (lf 17062862809112) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 27836386959) (lf 8950048037044270) (lf 27836386959) (lf 27836386959)) (node (lf 34559349433) (lf 14311925769224) (lf 34559349433) (lf 34559349433))) (node (node (lf 29173822089) (lf 34139077686) (lf 9023579756747836) (lf 29173822089)) (node (lf 5658706694147429402) (lf 7470927861274654) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 114393) (lf 17488066179124) (lf 114393) (lf 114393)) (node (lf 34559345345) (lf 12939141600276) (lf 34559345345) (lf 34559345345))) (node (node (lf 6587435529) (lf 8737288508952592) (lf 6587435529) (lf 6587435529)) (node (lf 34275679903) (lf 6415535471877160) (lf 34275679903) (lf 34275679903)) (node (lf 33866321) (lf 7895343916161088) (lf 33866321) (lf 33866321)) (node (lf 217399) (lf 13081412923428) (lf 217399) (lf 217399))) (node (node (lf 31993716366) (lf 7473262444452880) (lf 31993716366) (lf 31993716366)) (node (lf 14114132549) (lf 6556823253969964) (lf 14114132549) (lf 14114132549)) (node (lf 62758062) (lf 28366102570) (lf 62758062) (lf 62758062)) (node (lf 199017) (lf 24710767658) (lf 199017) (lf 199017))))) (node (node (node (node (lf 18092549) (lf 217465) (lf 15968447265834) (lf 18092549)) (node (lf 23802501801) (lf 8736602387921944) (lf 23802501801) (lf 23802501801)) (node (lf 8177644761352328) (lf 7473128763594796) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 27566641) (lf 16795918460976) (lf 27566641) (lf 27566641))) (node (node (lf 38084233) (lf 33330098216) (lf 17623358165042) (lf 38084233)) (node (lf 94777) (lf 7190826466705432) (lf 94777) (lf 94777)) (node (lf 25469517) (lf 12806265531444) (lf 25469517) (lf 25469517)) (node (lf 67496637) (lf 8388192490790920) (lf 67496637) (lf 67496637))) (node (node (lf 25677346447) (lf 30120394836) (lf 25677346447) (lf 25677346447)) (node (lf 96955) (lf 15414394382366) (lf 96955) (lf 96955)) (node (lf 31765065) (lf 8739767510407222) (lf 31765065) (lf 31765065)) (node (lf 211225) (lf 8597925945964564) (lf 211225) (lf 211225))) (node (node (lf 10492233332577802) (lf 8737700825816080) (lf 10492233332577802) (lf 10492233332577802)) (node (lf 33849913) (lf 7893828866436136) (lf 33849913) (lf 33849913)) (node (lf 30722629) (lf 7895894745720904) (lf 30722629) (lf 30722629)) (node (lf 206149) (lf 17623358165028) (lf 206149) (lf 206149)))) (node (node (node (lf 4758336132710927364) (lf 23123220496) (lf 16378886644784) (lf 4758336132710927364)) (node (lf 7933291059) (lf 6415395885439000) (lf 7933291059) (lf 7933291059)) (node (lf 11688643994620996) (lf 13217510221870) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 13096641922902068) (lf 8313700577454088) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 11422411283) (lf 24473267246) (lf 8177092699136056) (lf 11422411283)) (node (lf 16255314457) (lf 8950869717981208) (lf 16255314457) (lf 16255314457)) (node (lf 15421268400328) (lf 17479744648244) (lf 15421268400328) (lf 15421268400328)) (node (lf 34560925375) (lf 12663457342478) (lf 34560925375) (lf 34560925375))) (node (node (lf 25461265) (lf 7258445358575632) (lf 25461265) (lf 25461265)) (node (lf 8471211551) (lf 8738527338591262) (lf 8471211551) (lf 8471211551)) (node (lf 42571) (lf 7191380785926202) (lf 42571) (lf 42571)) (node (lf 207141) (lf 24710763556) (lf 207141) (lf 207141))) (node (node (lf 31724757165) (lf 7893825645210640) (lf 31724757165) (lf 31724757165)) (node (lf 17618139967664) (lf 7472853348814888) (lf 17618139967664) (lf 17618139967664)) (node (lf 33481396905) (lf 8952251355283534) (lf 33481396905) (lf 33481396905)) (node (lf 215375) (lf 24710767654) (lf 215375) (lf 215375)))) (node (node (node (lf 73231) (lf 11840168679448) (lf 8597929704060976) (lf 73231)) (node (lf 15717393941) (lf 7471064494922776) (lf 15717393941) (lf 15717393941)) (node (lf 14919441935) (lf 7049679613228078) (lf 14919441935) (lf 14919441935)) (node (lf 6777925770117435448) (lf 18266739720) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 78361) (lf 53516340) (lf 8317006091683900) (lf 78361)) (node (lf 13219017609368) (lf 7189178004557854) (lf 13219017609368) (lf 13219017609368)) (node (lf 16796599297220) (lf 15420568410164) (lf 16796599297220) (lf 16796599297220)) (node (lf 33878625) (lf 12114504730644) (lf 33878625) (lf 33878625))) (node (node (lf 10351222040579590) (lf 8736601314180112) (lf 10351222040579590) (lf 10351222040579590)) (node (lf 25954180767) (lf 8950870523287582) (lf 25954180767) (lf 25954180767)) (node (lf 25475661) (lf 8951424037201978) (lf 25475661) (lf 25475661)) (node (lf 201009) (lf 16791205077028) (lf 201009) (lf 201009))) (node (node (lf 14910508559) (lf 8738937776406544) (lf 14910508559) (lf 14910508559)) (node (lf 20746823) (lf 7189592200469548) (lf 20746823) (lf 20746823)) (node (lf 122479) (lf 19889153044) (lf 122479) (lf 122479)) (node (lf 207763) (lf 17623358165030) (lf 207763) (lf 207763)))) (node (node (node (lf 23395377295) (lf 25005945886) (lf 16792278822962) (lf 23395377295)) (node (lf 8470687271) (lf 7049401782529048) (lf 8470687271) (lf 8470687271)) (node (lf 7825252091006094) (lf 7895066622332974) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 9024343486083256) (lf 7331012052807688) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 14868143221896) (lf 27697650746) (lf 9021518440865854) (lf 14868143221896)) (node (lf 5660817893911712794) (lf 11978409008158) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 108231) (lf 7894105623393334) (lf 108231) (lf 108231)) (node (lf 206083) (lf 6626776460582932) (lf 206083) (lf 206083))) (node (node (lf 14103628297) (lf 6415394811697168) (lf 14103628297) (lf 14103628297)) (node (lf 8950050334530718) (lf 7471066642406440) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 30257295568) (lf 8739906291539008) (lf 30257295568) (lf 30257295568)) (node (lf 210235) (lf 16792278822948) (lf 210235) (lf 210235))) (node (node (lf 6589012497) (lf 8951418400057360) (lf 6589012497) (lf 6589012497)) (node (lf 5912387943877872708) (lf 7893829403307052) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33873517) (lf 28369779754) (lf 33873517) (lf 33873517)) (node (lf 200045) (lf 31703721002) (lf 200045) (lf 200045))))) (node (node (node (node (lf 3936775) (lf 201607) (lf 17618526308394) (lf 3936775)) (node (lf 23802499729) (lf 6415121007530008) (lf 23802499729) (lf 23802499729)) (node (lf 20748875) (lf 7473266202549292) (lf 20748875) (lf 20748875)) (node (lf 12955422593949744) (lf 17617452574268) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 28089589385) (lf 24472742956) (lf 6697974670850104) (lf 28089589385)) (node (lf 16255315509) (lf 8738938850148376) (lf 16255315509) (lf 16255315509)) (node (lf 13040390673) (lf 14180660309044) (lf 13040390673) (lf 13040390673)) (node (lf 34425399484) (lf 9023160460562440) (lf 34425399484) (lf 34425399484))) (node (node (lf 15281266963598) (lf 34150087776) (lf 15281266963598) (lf 15281266963598)) (node (lf 96941) (lf 6767927609027614) (lf 96941) (lf 96941)) (node (lf 56994505) (lf 7895892329801782) (lf 56994505) (lf 56994505)) (node (lf 218393) (lf 9023162071175188) (lf 218393) (lf 218393))) (node (node (lf 8200149547) (lf 13213483690000) (lf 8200149547) (lf 8200149547)) (node (lf 25954187953) (lf 7190416297325608) (lf 25954187953) (lf 25954187953)) (node (lf 27577895) (lf 8953899817431112) (lf 27577895) (lf 27577895)) (node (lf 211273) (lf 17624163474468) (lf 211273) (lf 211273)))) (node (node (node (lf 27017945737) (lf 24465402896) (lf 6697698719199280) (lf 27017945737)) (node (lf 10774259678341171) (lf 7259820821862424) (lf 10774259678341171) (lf 10774259678341171)) (node (lf 31864494795) (lf 14591904999470) (lf 31864494795) (lf 31864494795)) (node (lf 33354359) (lf 14311925762056) (lf 33354359) (lf 33354359))) (node (node (lf 9716666117399556) (lf 27426068526) (lf 9023166903013432) (lf 9716666117399556)) (node (lf 16255308313) (lf 8951007156935704) (lf 16255308313) (lf 16255308313)) (node (lf 15421267873936) (lf 14594320924724) (lf 15421267873936) (lf 15421267873936)) (node (lf 9024756340350174) (lf 8316175283941390) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 13567808037) (lf 8947295231422480) (lf 13567808037) (lf 13567808037)) (node (lf 17062196767) (lf 7261196016713758) (lf 17062196767) (lf 17062196767)) (node (lf 63003) (lf 8739493169369146) (lf 63003) (lf 63003)) (node (lf 202023) (lf 31165797412) (lf 202023) (lf 202023))) (node (node (lf 14911036971) (lf 7049675586696208) (lf 14911036971) (lf 14911036971)) (node (lf 100933) (lf 7895340694935592) (lf 100933) (lf 100933)) (node (lf 33347178664) (lf 8953901428043860) (lf 33347178664) (lf 33347178664)) (node (lf 211285) (lf 34393318438) (lf 211285) (lf 211285)))) (node (node (node (lf 10615529999) (lf 25004373016) (lf 8175854674803760) (lf 10615529999)) (node (lf 7664323093) (lf 12527360043032) (lf 7664323093) (lf 7664323093)) (node (lf 6020685853485732878) (lf 7894104549651502) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6777925769845846072) (lf 12112894648328) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 7656974857) (lf 65073204) (lf 8388199470112828) (lf 7656974857)) (node (lf 17068248617112) (lf 8948396622106654) (lf 17068248617112) (lf 17068248617112)) (node (lf 45639) (lf 15420836846644) (lf 45639) (lf 45639)) (node (lf 67501817) (lf 13076581074964) (lf 67501817) (lf 67501817))) (node (node (lf 5513169417) (lf 6415119933788176) (lf 5513169417) (lf 5513169417)) (node (lf 25684700831) (lf 7895889108576286) (lf 25684700831) (lf 25684700831)) (node (lf 65119) (lf 7191381591232576) (lf 65119) (lf 65119)) (node (lf 205107) (lf 25517646884) (lf 205107) (lf 205107))) (node (node (lf 25682075279) (lf 7472850127589392) (lf 25682075279) (lf 25682075279)) (node (lf 20745735) (lf 8737704583912492) (lf 20745735) (lf 20745735)) (node (lf 29150799) (lf 55338020) (lf 29150799) (lf 29150799)) (node (lf 217441) (lf 12942899699754) (lf 217441) (lf 217441)))) (node (node (node (lf 74257) (lf 27690310686) (lf 15968178829362) (lf 74257)) (node (lf 5586648824694721558) (lf 7893826718952472) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 107089) (lf 8739766436665390) (lf 107089) (lf 107089)) (node (lf 33355371) (lf 9019861925654536) (lf 33355371) (lf 33355371))) (node (node (lf 81563) (lf 34140126266) (lf 9021519246172228) (lf 81563)) (node (lf 17205419931290) (lf 7048852832017438) (lf 17205419931290) (lf 17205419931290)) (node (lf 126663) (lf 7190830493237302) (lf 126663) (lf 126663)) (node (lf 218023) (lf 12664262648852) (lf 218023) (lf 218023))) (node (node (lf 31321318057) (lf 7259819748120592) (lf 31321318057) (lf 31321318057)) (node (lf 8740698681) (lf 12529507526696) (lf 8740698681) (lf 8740698681)) (node (lf 52837) (lf 8951424842508352) (lf 52837) (lf 52837)) (node (lf 220475) (lf 14318905096228) (lf 220475) (lf 220475))) (node (node (lf 8737021457) (lf 5921852599843864) (lf 8737021457) (lf 8737021457)) (node (lf 31327621831) (lf 7190416834196524) (lf 31327621831) (lf 31327621831)) (node (lf 29151825) (lf 31730751530) (lf 29151825) (lf 29151825)) (node (lf 211313) (lf 12943973445674) (lf 211313) (lf 211313))))) (node (node (node (node (lf 18632199) (lf 213375) (lf 17623895037994) (lf 18632199)) (node (lf 25950509713) (lf 7189177199251480) (lf 25950509713) (lf 25950509713)) (node (lf 54368971) (lf 7895890987624492) (lf 54368971) (lf 54368971)) (node (lf 30729779) (lf 15971289976900) (lf 30729779) (lf 30729779))) (node (node (lf 54878865) (lf 26888671276) (lf 8386824543696952) (lf 54878865)) (node (lf 7664849433) (lf 7472851201331224) (lf 7664849433) (lf 7664849433)) (node (lf 30253883085) (lf 17479207775284) (lf 30253883085) (lf 30253883085)) (node (lf 130687) (lf 12938336291854) (lf 130687) (lf 130687))) (node (node (lf 17055257) (lf 6062176698642448) (lf 17055257) (lf 17055257)) (node (lf 8740697631) (lf 8738252460682270) (lf 8740697631) (lf 8740697631)) (node (lf 65389273) (lf 8953897401511990) (lf 65389273) (lf 65389273)) (node (lf 217375) (lf 13126692) (lf 217375) (lf 217375))) (node (node (lf 14645746219) (lf 14587878467600) (lf 14645746219) (lf 14645746219)) (node (lf 34544647857) (lf 7050091124785192) (lf 34544647857) (lf 34544647857)) (node (lf 119401) (lf 8951426453121100) (lf 119401) (lf 119401)) (node (lf 211277) (lf 24710763558) (lf 211277) (lf 211277)))) (node (node (node (lf 26883465353) (lf 27686640656) (lf 8386548592046128) (lf 26883465353)) (node (lf 7664330277) (lf 8948670694709272) (lf 7664330277) (lf 7664330277)) (node (lf 62233291) (lf 6556823522405422) (lf 62233291) (lf 62233291)) (node (lf 65400503) (lf 12112894118920) (lf 65400503) (lf 65400503))) (node (node (lf 77335) (lf 33331671086) (lf 9023991536740408) (lf 77335)) (node (lf 33470902967) (lf 8741137873420312) (lf 33470902967) (lf 33470902967)) (node (lf 109267) (lf 14045636759604) (lf 109267) (lf 109267)) (node (lf 8989227831901374) (lf 8316450161850382) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 10280714513697284) (lf 10877018323984) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 17062190623) (lf 8950045889560606) (lf 17062190623) (lf 17062190623)) (node (lf 108235) (lf 7895343110854714) (lf 108235) (lf 108235)) (node (lf 220457) (lf 34393314340) (lf 220457) (lf 220457))) (node (node (lf 8468059687) (lf 7894100523119632) (lf 8468059687) (lf 8468059687)) (node (lf 5840189336935760900) (lf 8951421621282856) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 6525512327493358634) (lf 14527762571272) (lf 6525512327493358634) (lf 6525512327493358634)) (node (lf 221525) (lf 13081949796390) (lf 221525) (lf 221525)))) (node (node (node (lf 4865508142411944966) (lf 15413589083672) (lf 9023165829271600) (lf 4865508142411944966)) (node (lf 15719492133) (lf 14039194298392) (lf 15719492133) (lf 15719492133)) (node (lf 28105873039) (lf 7190829419495470) (lf 28105873039) (lf 28105873039)) (node (lf 34559355625) (lf 8174887233413128) (lf 34559355625) (lf 34559355625))) (node (node (lf 20574972553) (lf 26891292726) (lf 9023167439884348) (lf 20574972553)) (node (lf 8202774059) (lf 6556134180149278) (lf 8202774059) (lf 8202774059)) (node (lf 36375) (lf 17070915889204) (lf 36375) (lf 36375)) (node (lf 34560918209) (lf 19877350420) (lf 34560918209) (lf 34560918209))) (node (node (lf 7661178377) (lf 7189176125509648) (lf 7661178377) (lf 7661178377)) (node (lf 34275686047) (lf 8952244912832542) (lf 34275686047) (lf 34275686047)) (node (lf 130783) (lf 8739493974675520) (lf 130783) (lf 130783)) (node (lf 219445) (lf 31972680740) (lf 219445) (lf 219445))) (node (node (lf 25547595406) (lf 7262018771392528) (lf 25547595406) (lf 25547595406)) (node (lf 102985) (lf 14591636564012) (lf 102985) (lf 102985)) (node (lf 17074789935) (lf 55333926) (lf 17074789935) (lf 17074789935)) (node (lf 200035) (lf 16241447165994) (lf 200035) (lf 200035)))) (node (node (node (lf 12853775) (lf 34132786206) (lf 17617452562482) (lf 12853775)) (node (lf 25684176535) (lf 7049676660438040) (lf 25684176535) (lf 25684176535)) (node (lf 13040393801) (lf 8739903875619886) (lf 13040393801) (lf 13040393801)) (node (lf 66975419) (lf 8386818101245960) (lf 66975419) (lf 66975419))) (node (node (lf 49624725) (lf 28504533056) (lf 9023448223373416) (lf 49624725)) (node (lf 8740173357) (lf 8948808938970142) (lf 8740173357) (lf 8740173357)) (node (lf 111193) (lf 8738942876680246) (lf 111193) (lf 111193)) (node (lf 208137) (lf 17612083848212) (lf 208137) (lf 208137))) (node (node (lf 31186837673) (lf 11976529959952) (lf 31186837673) (lf 31186837673)) (node (lf 8740696625) (lf 14041341782056) (lf 8740696625) (lf 8740696625)) (node (lf 58983) (lf 7262026287585352) (lf 58983) (lf 58983)) (node (lf 213313) (lf 16792815695908) (lf 213313) (lf 213313))) (node (node (lf 12868137) (lf 6414433812757528) (lf 12868137) (lf 12868137)) (node (lf 31329718981) (lf 8949635451745324) (lf 31329718981) (lf 31329718981)) (node (lf 29139505) (lf 28366103600) (lf 29139505) (lf 29139505)) (node (lf 218023) (lf 13081949796394) (lf 218023) (lf 218023)))))) (node (node (node (node (node (lf 9735) (lf 213369) (lf 16380497262634) (lf 9735)) (node (lf 12866065) (lf 7258858749180952) (lf 12866065) (lf 12866065)) (node (lf 8177645701663940) (lf 8739491290320940) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28615217) (lf 14525357128752) (lf 28615217) (lf 28615217))) (node (node (lf 10884489737) (lf 25008567336) (lf 16795500060722) (lf 10884489737)) (node (lf 33065889430) (lf 8738526533284888) (lf 33065889430) (lf 33065889430)) (node (lf 21274129) (lf 8741140826210350) (lf 21274129) (lf 21274129)) (node (lf 65923773) (lf 8176261622958088) (lf 65923773) (lf 65923773))) (node (node (lf 8138255) (lf 30118297676) (lf 8138255) (lf 8138255)) (node (lf 50690747) (lf 14039999604766) (lf 50690747) (lf 50690747)) (node (lf 25473609) (lf 8739492632498230) (lf 25473609) (lf 25473609)) (node (lf 210195) (lf 9019863536267284) (lf 210195) (lf 210195))) (node (node (lf 7931189803) (lf 7189588442373136) (lf 7931189803) (lf 7931189803)) (node (lf 17331157561) (lf 17477328726056) (lf 17331157561) (lf 17331157561)) (node (lf 27576869) (lf 7473269960645704) (lf 27576869) (lf 27576869)) (node (lf 222127) (lf 16795500060708) (lf 222127) (lf 222127)))) (node (node (node (lf 9808650761) (lf 20438855696) (lf 14317294478384) (lf 9808650761)) (node (lf 13217941772432) (lf 8948395816800280) (lf 13217941772432) (lf 13217941772432)) (node (lf 14651005509) (lf 8953896059334700) (lf 14651005509) (lf 14651005509)) (node (lf 16271067701) (lf 6624438387743752) (lf 16271067701) (lf 16271067701))) (node (node (lf 4938833749578622995) (lf 33331146796) (lf 8316593237949496) (lf 4938833749578622995)) (node (lf 16257413685) (lf 7473126079240216) (lf 16257413685) (lf 16257413685)) (node (lf 30253882057) (lf 14593515615284) (lf 30253882057) (lf 30253882057)) (node (lf 6886012573489609790) (lf 6626775655276558) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 17052177) (lf 6765864145661968) (lf 17052177) (lf 17052177)) (node (lf 17062723119) (lf 7260783699850270) (lf 17062723119) (lf 17062723119)) (node (lf 48733) (lf 7894518477127738) (lf 48733) (lf 48733)) (node (lf 199973) (lf 34393312292) (lf 199973) (lf 199973))) (node (node (lf 49636013) (lf 6767925729979408) (lf 49636013) (lf 49636013)) (node (lf 9020487664496816) (lf 8950047231737896) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 27562537) (lf 8740320487450702) (lf 27562537) (lf 27562537)) (node (lf 221517) (lf 13080339177510) (lf 221517) (lf 221517)))) (node (node (node (lf 105105) (lf 34129116176) (lf 8175717235849264) (lf 105105)) (node (lf 15719492147) (lf 7048852026711064) (lf 15719492147) (lf 15719492147)) (node (lf 16245767640260) (lf 7893829671742510) (lf 16245767640260) (lf 16245767640260)) (node (lf 16271069753) (lf 16373517929480) (lf 16271069753) (lf 16271069753))) (node (node (lf 48050839) (lf 25787400244) (lf 9020281221839932) (lf 48050839)) (node (lf 33470902953) (lf 6415121812836382) (lf 33470902953) (lf 33470902953)) (node (lf 6128983214411523092) (lf 17481623703604) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33881697) (lf 8389842563551246) (lf 33881697) (lf 33881697))) (node (node (lf 10351222040580135) (lf 7188488930737168) (lf 10351222040580135) (lf 10351222040580135)) (node (lf 25954184879) (lf 8950595645378590) (lf 25954184879) (lf 25954184879)) (node (lf 128667) (lf 8739905486232634) (lf 128667) (lf 128667)) (node (lf 207147) (lf 14317294477348) (lf 207147) (lf 207147))) (node (node (lf 14910510607) (lf 7261194137665552) (lf 14910510607) (lf 14910510607)) (node (lf 55677125) (lf 6415536008748076) (lf 55677125) (lf 55677125)) (node (lf 12814616116631596) (lf 28358759444) (lf 12814616116631596) (lf 12814616116631596)) (node (lf 218455) (lf 17617452562470) (lf 218455) (lf 218455)))) (node (node (node (lf 27824824975) (lf 23395327006) (lf 14318368223282) (lf 27824824975)) (node (lf 5552519983500118036) (lf 17475181242392) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 32132404879) (lf 7191379175313454) (lf 32132404879) (lf 32132404879)) (node (lf 33481405113) (lf 15961199502344) (lf 33481405113) (lf 33481405113))) (node (node (lf 12664958429320) (lf 25818595386) (lf 9023992073611324) (lf 12664958429320)) (node (lf 5660817894048293930) (lf 7893140329486366) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 111303) (lf 6768205708162102) (lf 111303) (lf 111303)) (node (lf 17695061950656) (lf 16237689066516) (lf 17695061950656) (lf 17695061950656))) (node (node (lf 14105727525) (lf 8948394743058448) (lf 14105727525) (lf 14105727525)) (node (lf 6768549873409182) (lf 6556272961281064) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 6345578553394901072) (lf 8739768852584512) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 219447) (lf 15967641956388) (lf 219447) (lf 219447))) (node (node (lf 90673) (lf 7895474912664592) (lf 90673) (lf 90673)) (node (lf 10890807817) (lf 7049404466883628) (lf 10890807817) (lf 10890807817)) (node (lf 34154060974) (lf 55338026) (lf 34154060974) (lf 34154060974)) (node (lf 209257) (lf 25248687146) (lf 209257) (lf 209257))))) (node (node (node (node (lf 9710085) (lf 219513) (lf 16243326221354) (lf 9710085)) (node (lf 25950510765) (lf 8947708622027800) (lf 25950510765) (lf 25950510765)) (node (lf 8177645701663880) (lf 7895341231806508) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33858097) (lf 34415116338) (lf 33858097) (lf 33858097))) (node (node (lf 46473871) (lf 34135407656) (lf 16386939738162) (lf 46473871)) (node (lf 8739122741) (lf 7261195211407384) (lf 8739122741) (lf 8739122741)) (node (lf 13040392721) (lf 13218583964724) (lf 13040392721) (lf 13040392721)) (node (lf 67492541) (lf 8599298724896776) (lf 67492541) (lf 67492541))) (node (node (lf 25677344399) (lf 34146942036) (lf 25677344399) (lf 25677344399)) (node (lf 50690733) (lf 17063668115486) (lf 50690733) (lf 50690733)) (node (lf 23368217) (lf 8950873744513078) (lf 23368217) (lf 23368217)) (node (lf 213273) (lf 9020138414176276) (lf 213273) (lf 213273))) (node (node (lf 10492234943714826) (lf 8948807059921936) (lf 10492234943714826) (lf 10492234943714826)) (node (lf 33849905) (lf 8949360036965416) (lf 33849905) (lf 33849905)) (node (lf 30722597) (lf 8740319682144328) (lf 30722597) (lf 30722597)) (node (lf 209221) (lf 16386939738148) (lf 209221) (lf 209221)))) (node (node (node (lf 4758337232222555140) (lf 11839094937616) (lf 16791205078064) (lf 4758337232222555140)) (node (lf 7932765715) (lf 6556133374842904) (lf 7932765715) (lf 7932765715)) (node (lf 11688645606021706) (lf 13767268132910) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65399509) (lf 18263590920) (lf 65399509) (lf 65399509))) (node (node (lf 11415071237) (lf 25010140206) (lf 8317830188539960) (lf 11415071237)) (node (lf 8739115545) (lf 7473263518194712) (lf 8739115545) (lf 8739115545)) (node (lf 14390073069712) (lf 13769684058164) (lf 14390073069712) (lf 14390073069712)) (node (lf 34291445439) (lf 13075775775758) (lf 34291445439) (lf 34291445439))) (node (node (lf 19804110991376) (lf 7469551592681488) (lf 19804110991376) (lf 19804110991376)) (node (lf 17062196791) (lf 8949633572697118) (lf 17062196791) (lf 17062196791)) (node (lf 63059) (lf 7261749530628154) (lf 63059) (lf 63059)) (node (lf 208165) (lf 25248683044) (lf 208165) (lf 208165))) (node (node (lf 89647) (lf 8738250581634064) (lf 89647) (lf 89647)) (node (lf 17618139443376) (lf 7895065817026600) (lf 17618139443376) (lf 17618139443376)) (node (lf 65131208) (lf 8953900622737486) (lf 65131208) (lf 65131208)) (node (lf 216399) (lf 25248687142) (lf 216399) (lf 216399)))) (node (node (node (lf 10607664647) (lf 23393754136) (lf 9020142172272688) (lf 10607664647)) (node (lf 8202250789) (lf 7893276963134488) (lf 8202250789) (lf 8202250789)) (node (lf 14918913551) (lf 7190417102631982) (lf 14918913551) (lf 14918913551)) (node (lf 6777925770117427256) (lf 12937530987528) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 6565385) (lf 54041652) (lf 9020693538703420) (lf 6565385)) (node (lf 17068248624296) (lf 7470652983365662) (lf 17068248624296) (lf 17068248624296)) (node (lf 14872050501780) (lf 17069842143284) (lf 14872050501780) (lf 14872050501780)) (node (lf 33878593) (lf 19877349396) (lf 33878593) (lf 33878593))) (node (node (lf 86569) (lf 8947707548285968) (lf 86569) (lf 86569)) (node (lf 34276212399) (lf 7473264323501086) (lf 34276212399) (lf 34276212399)) (node (lf 24422989) (lf 8741142436823098) (lf 24422989) (lf 24422989)) (node (lf 203057) (lf 17615841943588) (lf 203057) (lf 203057))) (node (node (lf 5442533085787212814) (lf 8950044010512400) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 27038279) (lf 7259960945171500) (lf 27038279) (lf 27038279)) (node (lf 33349227) (lf 17620544847892) (lf 33349227) (lf 33349227)) (node (lf 211297) (lf 17624163474470) (lf 211297) (lf 211297)))) (node (node (node (lf 27690344591) (lf 25811255326) (lf 17616915689522) (lf 27690344591)) (node (lf 8470160935) (lf 7190139271932952) (lf 8470160935) (lf 8470160935)) (node (lf 8389164252632206) (lf 8739491558756398) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 9024343482937528) (lf 8175436989231112) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 14868143220872) (lf 28502960186) (lf 9023167708319806) (lf 14868143220872)) (node (lf 25550747290) (lf 6415534129699870) (lf 25550747290) (lf 25550747290)) (node (lf 126675) (lf 8738530559816758) (lf 126675) (lf 126675)) (node (lf 207763) (lf 8174888844025876) (lf 207763) (lf 207763))) (node (node (lf 14105727497) (lf 6556132301101072) (lf 14105727497) (lf 14105727497)) (node (lf 8950050333482142) (lf 7893279110618152) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 34418834648) (lf 8951012525644864) (lf 34418834648) (lf 34418834648)) (node (lf 212283) (lf 17616915689508) (lf 212283) (lf 212283))) (node (node (lf 12869165) (lf 8741136799678480) (lf 12869165) (lf 12869165)) (node (lf 5912387943877872648) (lf 8738254339730476) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29153873) (lf 28371355690) (lf 29153873) (lf 29153873)) (node (lf 203117) (lf 31972680746) (lf 203117) (lf 203117))))) (node (node (node (node (lf 10228231) (lf 213919) (lf 17620136927274) (lf 10228231)) (node (lf 25950510737) (lf 6555858496933912) (lf 25950510737) (lf 25950510737)) (node (lf 28088907) (lf 7895478670761004) (lf 28088907) (lf 28088907)) (node (lf 12956659814015024) (lf 17620555333692) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 28097979023) (lf 25009615916) (lf 7331293373167672) (lf 28097979023)) (node (lf 8739122729) (lf 8950045084254232) (lf 8739122729) (lf 8739122729)) (node (lf 21271057) (lf 14592978742324) (lf 21271057) (lf 21271057)) (node (lf 34425395388) (lf 10189554591758) (lf 34425395388) (lf 34425395388))) (node (node (lf 15281266961550) (lf 34156379256) (lf 15281266961550) (lf 15281266961550)) (node (lf 97855) (lf 7190140077239326) (lf 97855) (lf 97855)) (node (lf 65385173) (lf 8951423500331062) (lf 65385173) (lf 65385173)) (node (lf 220441) (lf 9023986704902164) (lf 220441) (lf 220441))) (node (node (lf 14642600491) (lf 13763241601040) (lf 14642600491) (lf 14642600491)) (node (lf 34544647869) (lf 7471891276133416) (lf 34544647869) (lf 34544647869)) (node (lf 29150759) (lf 7895482965728332) (lf 29150759) (lf 29150759)) (node (lf 213321) (lf 17624968783908) (lf 213321) (lf 213321)))) (node (node (node (lf 27022140041) (lf 25002275856) (lf 7331017421516848) (lf 27022140041)) (node (lf 10774259140945426) (lf 7470927055968280) (lf 10774259140945426) (lf 10774259140945426)) (node (lf 54893259) (lf 15416541866030) (lf 54893259) (lf 54893259)) (node (lf 31780407) (lf 15961199495176) (lf 31780407) (lf 31780407))) (node (node (lf 9716666118187524) (lf 27694505006) (lf 8601229312710712) (lf 9716666118187524)) (node (lf 5622748059043647512) (lf 7895888303269912) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 108115) (lf 15418957791284) (lf 108115) (lf 108115)) (node (lf 9024756340341950) (lf 6697969033705486) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 13569905189) (lf 5921851526102032) (lf 13569905189) (lf 13569905189)) (node (lf 8470158879) (lf 7472302250819614) (lf 8470158879) (lf 8470158879)) (node (lf 6237280849675981850) (lf 8950599403475002) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 204071) (lf 31703716900) (lf 204071) (lf 204071))) (node (node (lf 8468586023) (lf 7190413076100112) (lf 8468586023) (lf 8468586023)) (node (lf 11428729413) (lf 8950871865464872) (lf 11428729413) (lf 11428729413)) (node (lf 28628523) (lf 8953903038656608) (lf 28628523) (lf 28628523)) (node (lf 212309) (lf 12943973445670) (lf 212309) (lf 212309)))) (node (node (node (lf 10611334667) (lf 25809682456) (lf 8316592164207664) (lf 10611334667)) (node (lf 15718443557) (lf 12802238998552) (lf 15718443557) (lf 15718443557)) (node (lf 6020685853485730830) (lf 8738529486074926) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33485089513) (lf 6486037360566280) (lf 33485089513) (lf 33485089513))) (node (node (lf 14955017) (lf 66649140) (lf 9021518172430396) (lf 14955017)) (node (lf 95803) (lf 6133921711937566) (lf 95803) (lf 95803)) (node (lf 61017) (lf 17070110579764) (lf 61017) (lf 61017)) (node (lf 67501793) (lf 16237689063444) (lf 67501793) (lf 67501793))) (node (node (lf 14103629349) (lf 6555857423192080) (lf 14103629349) (lf 14103629349)) (node (lf 34275686071) (lf 8740314044999710) (lf 34275686071) (lf 34275686071)) (node (lf 48671) (lf 7261750335934528) (lf 48671) (lf 48671)) (node (lf 211253) (lf 27938284580) (lf 211253) (lf 211253))) (node (node (lf 32128197295) (lf 7895062595801104) (lf 32128197295) (lf 32128197295)) (node (lf 5876288089845695494) (lf 8948810818018348) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 33349199) (lf 28369254436) (lf 33349199) (lf 33349199)) (node (lf 218465) (lf 13080339177514) (lf 218465) (lf 218465)))) (node (node (node (lf 4464137) (lf 28495620126) (lf 16243057784882) (lf 4464137)) (node (lf 5588619561984091174) (lf 8738251655375896) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 10892384841) (lf 8950872670771246) (lf 10892384841) (lf 10892384841)) (node (lf 33355323) (lf 7331286930716680) (lf 33355323) (lf 33355323))) (node (node (lf 95899) (lf 26893914176) (lf 9023168513626180) (lf 95899)) (node (lf 33603810970) (lf 7471065300229150) (lf 33603810970) (lf 33603810970)) (node (lf 102039) (lf 7261199237939254) (lf 102039) (lf 102039)) (node (lf 220075) (lf 12939141604372) (lf 220075) (lf 220075))) (node (node (lf 31319216777) (lf 7893138450438160) (lf 31319216777) (lf 31319216777)) (node (lf 8740698673) (lf 12804386482216) (lf 8740698673) (lf 8740698673)) (node (lf 54885) (lf 8741143242129472) (lf 54885) (lf 54885)) (node (lf 207165) (lf 15968178829348) (lf 207165) (lf 207165))) (node (node (lf 17064495) (lf 6062590089247768) (lf 17064495) (lf 17064495)) (node (lf 31325523593) (lf 7260785578898476) (lf 31325523593) (lf 31325523593)) (node (lf 29151793) (lf 31999188010) (lf 29151793) (lf 29151793)) (node (lf 213361) (lf 13081412923434) (lf 213361) (lf 213361))))) (node (node (node (node (lf 70153) (lf 215423) (lf 17624163474474) (lf 70153)) (node (lf 25950507665) (lf 7259545943953432) (lf 25950507665) (lf 25950507665)) (node (lf 54106315) (lf 8740315924047916) (lf 54106315) (lf 54106315)) (node (lf 125557) (lf 17618526316100) (lf 125557) (lf 125557))) (node (node (lf 28097979017) (lf 27425544236) (lf 8597930777802808) (lf 28097979017)) (node (lf 16255315497) (lf 7895063669542936) (lf 16255315497) (lf 16255315497)) (node (lf 28105874065) (lf 13219120837684) (lf 28105874065) (lf 28105874065)) (node (lf 17347436095) (lf 12938336293902) (lf 17347436095) (lf 17347436095))) (node (node (lf 25443865) (lf 6132545443344400) (lf 25443865) (lf 25443865)) (node (lf 17062723131) (lf 8949358694788126) (lf 17062723131) (lf 17062723131)) (node (lf 59093657) (lf 7050093540704314) (lf 59093657) (lf 59093657)) (node (lf 218399) (lf 24710761508) (lf 218399) (lf 218399))) (node (node (lf 8200149541) (lf 15412515334160) (lf 8200149541) (lf 8200149541)) (node (lf 25953661617) (lf 7261197358891048) (lf 25953661617) (lf 25953661617)) (node (lf 31773287) (lf 8741144852742220) (lf 31773287) (lf 31773287)) (node (lf 212301) (lf 25248683046) (lf 212301) (lf 212301)))) (node (node (node (lf 26887659657) (lf 28491950096) (lf 9019867294363696) (lf 26887659657)) (node (lf 7664330261) (lf 11977603701784) (lf 7664330261) (lf 7664330261)) (node (lf 31864494789) (lf 7049404735319086) (lf 31864494789) (lf 31864494789)) (node (lf 66973367) (lf 18266737672) (lf 66973367) (lf 66973367))) (node (node (lf 8139287) (lf 34136980526) (lf 7331431348993084) (lf 8139287)) (node (lf 24878338713) (lf 8952244107526168) (lf 24878338713) (lf 24878338713)) (node (lf 109141) (lf 14183076237364) (lf 109141) (lf 109141)) (node (lf 131713) (lf 8386818906552334) (lf 131713) (lf 131713))) (node (node (lf 10280715587439108) (lf 6414432739015696) (lf 10280715587439108) (lf 10280715587439108)) (node (lf 25954186935) (lf 7191377027829790) (lf 25954186935) (lf 25954186935)) (node (lf 128723) (lf 8739768047278138) (lf 128723) (lf 128723)) (node (lf 197931) (lf 23635451940) (lf 197931) (lf 197931))) (node (node (lf 6319525391) (lf 8738525459543056) (lf 6319525391) (lf 6319525391)) (node (lf 28642218693) (lf 8741140020903976) (lf 28642218693) (lf 28642218693)) (node (lf 121453) (lf 16246152157192) (lf 121453) (lf 121453)) (node (lf 210263) (lf 14318905096230) (lf 210263) (lf 210263)))) (node (node (node (lf 4866635141830415366) (lf 33325903896) (lf 8601228238968880) (lf 4866635141830415366)) (node (lf 15719492117) (lf 14176633776152) (lf 15719492117) (lf 15719492117)) (node (lf 32132931271) (lf 7472304398303278) (lf 32132931271) (lf 32132931271)) (node (lf 34559355577) (lf 8315624722817032) (lf 34559355577) (lf 34559355577))) (node (node (lf 24870465161) (lf 28501911606) (lf 8390123615475772) (lf 24870465161)) (node (lf 16524801587) (lf 7048715393062942) (lf 16524801587) (lf 16524801587)) (node (lf 60951) (lf 17483234322484) (lf 60951) (lf 60951)) (node (lf 67498721) (lf 12114504733716) (lf 67498721) (lf 67498721))) (node (node (lf 14107824679) (lf 7259544870211600) (lf 14107824679) (lf 14107824679)) (node (lf 25683648159) (lf 8953894180286494) (lf 25683648159) (lf 25683648159)) (node (lf 114335) (lf 8950600208781376) (lf 114335) (lf 114335)) (node (lf 210231) (lf 32779559972) (lf 210231) (lf 210231))) (node (node (lf 31993716911) (lf 7895337473710096) (lf 31993716911) (lf 31993716911)) (node (lf 14112034373) (lf 15416273430572) (lf 14112034373) (lf 14112034373)) (node (lf 34288279215) (lf 28366102566) (lf 34288279215) (lf 34288279215)) (node (lf 202083) (lf 16378886643754) (lf 202083) (lf 202083)))) (node (node (node (lf 21242383) (lf 23129511976) (lf 14319173532722) (lf 21242383)) (node (lf 33201943223) (lf 7190414149841944) (lf 33201943223) (lf 33201943223)) (node (lf 21274185) (lf 8951010109725742) (lf 21274185) (lf 21274185)) (node (lf 67499765) (lf 9020136803563528) (lf 67499765) (lf 67499765))) (node (node (lf 96923) (lf 30115151936) (lf 9023585662327912) (lf 96923)) (node (lf 8202775085) (lf 12528165349406) (lf 8202775085) (lf 8202775085)) (node (lf 25473621) (lf 8950049110786102) (lf 25473621) (lf 25473621)) (node (lf 206095) (lf 6627326216400916) (lf 206095) (lf 206095))) (node (node (lf 31184736904) (lf 6415532250651664) (lf 31184736904) (lf 31184736904)) (node (lf 17071673) (lf 14178781259816) (lf 17071673) (lf 17071673)) (node (lf 12463115993663554) (lf 7473132521691208) (lf 12463115993663554) (lf 12463115993663554)) (node (lf 215361) (lf 17617452562468) (lf 215361) (lf 215361))) (node (node (lf 8737020433) (lf 6555171302161432) (lf 8737020433) (lf 8737020433)) (node (lf 31325522569) (lf 7191378906877996) (lf 31325522569) (lf 31325522569)) (node (lf 33872489) (lf 14524551819312) (lf 33872489) (lf 33872489)) (node (lf 219505) (lf 13494268229674) (lf 219505) (lf 219505)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ec8e29099dcca71a84868a89ced001c00a72d9c6a0a89cca0019d0213782660d7827239290263988ea20a2800e11940bb02180b9099c0067408266732400b0019d02732800a099c5c2728400b7219ca273282667478c3a71a84960019d020d784de11a8eaa3f98e6e3a2826a71483b27468b722cb800909ac08600ca2fe0c7426709a82660019d020d79cca71a9ca21709c860c484de3a1900609b43130019d0273285c271a826a0998b16745835e0c4426f2bc8aea39a8ea60a3826e11a426b0019d020d79cca2bd9c86137826a74683b21189ca27149d1617080320a68e6640a8e820c4c3128a3426b2dc9ca1099c0067409cca099826a1379c8509ac006740835e7329c6a09a9d1a0ec9ca27219c521708b2a00c8086744831e3a1900639a828a0a782a63388b6109acb2e72142670999d16118826a74644630019d020d79cca71a83b27289c86714846213780323a18dd60a6426b0999d160019d020d79cca71a826a40a8e82728846317083368a4426b0999d1609a8bda748426b39980067409c6a09a9d121189cda8839c85118ccba0ba8b6109ac2662f59d15099e2da71a8d2273b82660cc9ca1099dcca71a84860019d0216c835e0a08e4a4098e7e0c59ca1002c29a002831d001c35e71a8aee0a79ca200183260cd833209a9cb67459cee0ea83ae1ca9c867149d1a0a982ae00c80862dc8b2e7369d12099831e3a1900639a8fbe0a684d28b29cca747847230e8afd099dc6a72880060cd9d160c99cb62bb9c860ab9d120eb9d1a2cb8b720ea9c5202180320cc9cee09a82660d79cca3489d1e30e84722bf8fc63bc8e76378829a118801111cdb7a1d89d0a222878a1e487fa08089a1001caee71a80064018e868ad9c55001caee0a7835e7329c6a3948e6a3ef84728a683aa0eb9c867149d1a0a982ae00c8b722cb9cda744829a1cc84d2001a2ca74740071258c3a00182818b2ccc6167629b2bb9c6a715dcb60a89c8511ccea62bb9cca71a8af22c58b1e09b9d16747a29a715814611c85ba8a3629b71a8b1e7478b167458b228b59d092bbdc867329c6a7288aee73ba29a74583368b2629b2bba29a73b4aef7289cca71a84860cc8aed8a6dcca71aa29a8b2caee8a8c4928a84aef7289c6a09c8aee3929c5240983b68b29d198a6dca27329c6a0c99cb60ea83ae7149d1a2dc8b2e1c38e62399902640a8e4a3eea29a3489d1e2c78c3a09f80070018afd8a6dcca71a84968a6620f1368b2e88362b70eba2b60d783aa0c68086714427371aa2f609ca2de73b62cb2dca2c98c3cd825b9630b2dc838e02183198bde30a71a4aef00c837e2bb82922ba8af609da2f68c04aef3988e66409902a3928e8209d8aee8c0630b09da2d209c8b16747a2da745630709497058c0c0860df83198b2c3822cba2c9883c2a60e5828d0c4dc6a0cca20e0c49d1a02183b271462ff2bd82998beccf617a62f78828e493c6cf9a3c662f38a98e498bbc87a2a462eb21d8a918b9c7320ea84518b8c7622608775883cb7288362df71a801e8a862db71a80260079d0a715a2d7265a2a98b4cb1e12e82758b3ca2a27d4ce33319cd9335ccd62748ce18b2ce6239fa2c70a4800a0c662c340d90098afce86375870d8aeccf617b62b72dc9d198acc4d611a62af08780d93f7d0063f762ab222879121cc8722a44e2f4098ea137ccdf238b50033f990013f8cafe399902a3ee4de73798fe18a9d02639862a30809c55375cdd639a629f2bf8de63f1629b3489d1d8a5c8d21ed62932db83158a3cd2273b4e173568dcd377cdde385620b4098e7d876d0063c553bb4018e514e9cdd63ef8afd38cca262b6470f00c837e0a4470340d8e311bdc6f624b89164ee46f71bd93ba23d93a51bdc9222439af91bac6ea851a12e1bda1611bac70286b86ea87647031c0870e85f53bb4ee88fe4e8620700b8b2a0a456c35b08b4e60362038808bfe2f5a209880e2022f9a2058a2d2664908c5249762876ae9542152998989cd0124058efd37be2725658b4a5a24deb406901e37a8dee3cd8e2a1f789ba06d62833fe8f3589fcab228d89562b6627b5018b4650662775828b4658762732d38b465695c6f0ad82a271b626f07a8221208c8223068c0e859482381c8c0281d481720889ce205626b2658791899ca4607662633e8a25f40b8f6d896c82a2154d5f2ae89f63578a913d8cdee3d862572ad87b220e8936236625333da24f18585e9892ccfa35c4ad72ac894e2b5624733d8d31890c83a22345e3164858a56941df1618a4a07641cf07789d607345df1788a8e177623f023a23b0228b9588dc1f20896233147863288bc45a13c622b11685f613262272888542327622305ca21f07481d6019859d884e21288796b609093dd887c24a0969299884d6766bb82464e64a4f29396766bb823e54a4a4f88496b608e9579269c9722698a4e263621b07a822583fc45a83f6217886a21667e852665c621b54a94ee14794c9885c54a14c9935884c2560929419883c38a16d8315) (ReplayFast.packedGroup 6 0x2b6643307b861a081642f10a81418dfcace898898d8adccf235c4ddb366a2b52bfcdda2bf637b33b8d4588ac0d223847af1eb8afd40bcdae40b62232f588a1881d0163255c6f2d187e140dcc3e889502f31f902b33c8d6d405c9b61f6501333c8d69401c82a2284ffb3d488a13f9cbb219c8d4d3f6cbae2284fd72d688153f2cfca2d54fd32e688e13f3c8522288f523ce4fc328ca2213eecd828de4deb2878de93eccc728df4f9b147a229099cb220994f970ac9c6d3c3c2c288147731d887711ddc7621dd477b1d88779264c97226448a72a988a5263c972263498725c89852b3caa22b34d472aa8d45085caae0854d4b2aa8d49350caaa3504d532aa8d5122ccaa622c48af2a988ad228caa622848ab2a988a93bacf0e3ba4e7b3c38e7929bcfb229b4f233ec8f21004d0060044f8740a8f853c4d02a3c44e4f40a8e4d3e4d02a3f64b7b3fe8b793d1cffa3d14e073fe8e053c9d0163c94f8b40590113add0163ad4f8340b8f893cfd02e3e04ef340b8f3d3acd02e3ac414f40d814d3b6d0363b64e9340d8e91374cef23744f8f3bc8fcd3c7cef23c747af3e687ad391cf9a3914dff3e68dfd37dcf9a37d4ed73f98ed5384cfe63844b7b3f58b793e2cfd22de4aff3f08afd3e1cfba2bf4a6f3e58a6d3e0cf9229b49c33e289c13c9cf862704f233e389c1383cf8227047af3c887ad374cf261eb414f383814d004cdd2004642b2ca82958a4caa28a4499b28a8999909c1ea908c18a0894d4f2aa8d4d889cc6e8895d1b2ac9d198f0ca4a8f063d3291a3d11fec5861fe62d72aea2d58b7cab28b7626f2afa26d892caba8924ae32ac8ae12b6cab22b6499f25e899d236cab62364ae72ac8ae5237cab623748d72ad88d5238cab623848e72ad88e535ecaba35e4d6b2ae8d6935ccaba35c41df06381dd08bcabe08b42232af8221089cabe0894d6f2ae8d6d35dcaba35d639f28da39d8d8ccf28d863471a5a3452b5ca362b54adf2ac8a362b7641f35fa28d906c1ea06486be08ccabe08c641718ba21b2afa219904c7b2251881d903c82a214640b032a40707c86b208acabe08a64038c78c9d8ffcaba06486c688663fb33c80098fdc9f207563f32ad87b227d63e31fb89f58e7cab28f84fdf1038c313c5cfde3c54f338e78f313d2cfb23d263ef0a19f8d8face1e1f64f373fe89b63cd87dd8f9e33632863e32538ad989ce2721c863df2498c318f6c3121c863d74058f318ede3b61f663d3062806a07463cf23b981d8f2cca6402903340d8aaa40c8d458f1ccee2aa865e31c8d458f0cc7a1618cdd8efc53e8eecc6e329400b2af86c600263b73d48f29262c9722625c8f2af9c8d8ecc99a2e563af2ac8add8eac76e87b63a71e687dd3a5cffa3a583a58e8cc36404a39f4058ff1268ca2e2684ddb0048f9a376639b30f8ca98e5c1ce8e4c1d2063859d8e3e282389638b3298bae8dbe36e4064f773ec8f758e1cab2723ca3e2b74e0b3c38e0971cdd2671c82ae7234f5340d8f518e0c04601394618decaaa31aa3798dfc6728d7637b2ec8c32353a3773a08fe9268c97a268637326c89ae13d499b25e89998dbcc323fdcffa3fd636b27589f233663672d28ca58d8caba36a8c7635b42731ae8aba09c49a331789a188dcabe88d635f0a184f58d6d0428d5cffa3a563538cd8c9d8d3cb461f7634b30f8d35141c83a2a4450314089f2141634731f8fc58d0c1720638a320754fc72ae8db23f14de32af8de18cfc8c6039633b01aa2658cde25e40363333148c9d8cbc1e613ca32b1748ec23b7d02e3b74ebf40d8ebd8c9c45a8326323327a2c38b08ebd8c7ce824024f7f40d8f7e270631b33ca3172e58d2d8c4caba72886a227c8d6d3c2cf0e3c262ff4108f5f3fe8f5d8bdcc6e14aa22d8b7cdc62b762db2af86ba88d62d736b8add8b2ca1a8adcb463294ed32aa867a3b462a319f860e1d2629b07a8ea58a4ca0e2498acd8a3cab228e8add883cc7a3365cdb1849cd9748cabe1a1a235747c0d28954e433c38e41746c9522b65d172a38d29744c4ba7b05d0b13c8ec74058ec5388d0163885d0333d861a34a5cdb33d8d29118ca4a2ac8461732d032104903673243130c49031732cef61c85cb72ae86a235b8a8e0895ca32ae86a28865c8725e89a1266c77e2665c6b25e89993ebcfb23eb4af32ae8af1715cb9a30c5c53116a0f96dec3ee827502731d8aba36d86a23f1ccf235b4fbf116a0e13dbca4a0754ed32ec8d493aac52613c4ea72af869206482251feca4a1fe4ea33c38ed1338cce23db4e332ac8a3a38c4e8b3e78e8340d903139fcaaa31c864a3514e6f05c820539acaaa31c86763514e63195a109394cab22bc4e3f11684c938ccdca2b74e2b1f88e1f3db902e3cb4de31aa819288d4ce340b903932ecf6e40b8e1d2bcca3a1184aef06281d51fec18e07544733ec8e3d118cdbe2b7431f3eb8fb2407431340d8ef509cc18a88d426f2ac8e31099c02609e400b31f8d6d001c00a72d9c6a001832672840070998006721426b)) (q (ReplayFast.packedGroup 6 0x3b08ece3af9dd23aca25e09a900a133a672264a4d695a8b0e005a5d69cee56e1dc6737162a6be99d85721469656676a6322ab817e31b843e1ef808e6999a7a01b8a9e8f98b3a0bf673302297d99cbe6169c6672b162a6be42d67270c9a0459c8c65a061a6b20798ece11c82159c7e61690c671b1898ebb07a820538fc98e3ae8e3d9c5c43e1d5671323189619c3c82a22a670b360957d9c1cd824f867032a18d7191cc91620a8fdb1e68fd9888c91620aa22291c66ff03282298cac45a196a32a9ac66fb10c87559bdc94a2b866f31cc9daa784848677c66ef2818a1a54e5cb736e9cb5386cc6e38666db33ca6d99badb522ed99099b9c69a032822d72de3ae27489d672d654f9538ca59b8cb9a35a66df28d89562b964972a9879a92563e7281a3e626366db34a87263f166d72548ae19b4c0d608a66b3061a6b19b3c79a6a166cb3718ae1969e5a608566c718987559b0c1ee18382059afe6161638626371a6bd956ca9e1dba5599afc2062a3a6bb3188d299adcb4632a66b3196a2f59abcc521ef60270c3a025132c98e3ae84c97f4c6560c39fd19aac3260d0833e80266a70cc833682466a39a8867a19996259a8d5de19a98799a4e6921978676578669f3608bb2878669b2d18fb99a5e6966779a3a19998919a5e69262b865a57d669319b865619c965d9a3d57e5ae82364f8668b318a57d981e6065ac6677284a6751efc9721ef8f6a3dea25e3df8df240381b61f18ca19a1daa208f965d9a0c35a025667f0348141997e65e68c65cb2a7882a8fa8bfe91c64431e6a441386cd8297249a735387c38c78ca51efc97226989921f081b63868df23df90221ef47c31f087d23df900a32864af241a4ad99ecec640fa3c53a2cd4e3a28acd99dca06288956d99cca9e26347eb20087ea27d666f2f083c199aca962634e3f17f8e3d999c91638a66632a7a3378cd898d924ccee924646f2a7885e91b898d997d63a08f94ed996c23e51d66573609a35994e62a36399c9993c45a4d6664b361a619991c24608f9241989e6264cf65d70c98265873c3320cf9fc5744e1ce9759d1283e65d712384967bf61cf7cba5d6873658f96381b5990ca9624c903198fd34609494cd98ecc7240cd0322b3663753a963608d935998cd65654282364de662f0fca04d98acd9a36099c5989c23653166232af8aba1b8661f31a8c6e4d8661b2a5a4d9978c1828bd65df978a5dd985c58a05d65db532a5da5876613281a60f3148a9e936660b1db8989981c23e55d660355c9b6208f96ad97fe40235165fb539823e58c65f731a8c6e68b65f3327a5ef0c78acd97acc6a31b94f1979cc6a31b9a35978e5e2506824655e65e309482365ad65df499929a08f93dd976c2364d065d7121a1253ddc68217a4ea33a890493aecf763ae65d3197a2f5973e31e8f15d0b742903d972e4028f165c701c857e063a26540cd0323e765c33a0a37996fcc8e309620f15ea20d96eca0291c65b714aa4d996ccbb235365af0fc8bb230c65ab2d68969969e4b222b65a333b8666351659f11f85d1966c03e0c165973af8e19964c62633c81ee1a285e9963c03e20547bf1ef8ca1962c9f208c64ab199a4a9961cd8261242e315a8b4a10380460b8658331a8c9d95fcdb233c862634a657b109874d95dc56a2d28ca995ccb5a337656f3c78e5d95acc6e14a8ca1959cb462868c6a2aa882a1e68bae2288f5a3d7a5464108a5e35065630268221957c7b627d655b261a46e21865572a7a25a91b8985954c9868cd8c95927cf5a40fa49d951cf8a8f58f2632987de05e851a951654f3c8901d952c52a327654700f81d9950c7b2235653f06381d994ecb4a1558ca994dca6221765333e2a3d6881652f01a81cd94ac9d227c81d1949c79a401645f2a589fe244876e91765232d4a3bd947cc76337651b01981cd945c03e045651336a8cf2943cc7635a5c5702680f271588e5942c76e8796507062a26d940c9f207664ff3d78fa993ec18a07664f71ec896193cc76a30f9c6993bc9ea23964eb1b18225939c97a2a4899e21d8095938cf5e4108d4d937dc86346820538ac76e2a78e2a26264db8d4898d935c18214981b5934cef221864cf2aa818231c8f224118d41932c8a28bf8d41931d03a897898d930cc7e1b18d7992fc61a33da315929cc6a92964bb1aea4b733e8d6d92ccf5e38e64af28581628df64ab2ec8d49929cbae35064a327a8cdd927c8a2926ca623506497270a2821f7649339aa31e889648f07c8231387ce1e261648b33b8c6a3618d45233c8ce20f63bb150a3b9921c7b223664831e688a5898e262261647f3448a9191ec06e2908b5a90464778bf88a191cc76e262885291bcf463dc637f2a58c528df646b35a88b62a4646722ba2fe35264631b2a361917c98a8978fa22b363eb2a7876e8fa898929bca6e411645b289a2d5915c8a23088f633d88ffd914ca261e2899d913c79a8d3644b08881f21b46447275a26d910cf2640f8d5190fe336261643b20e88d590dca3a) (ReplayFast.packedGroup 6 0x76185c216ca005761e18216ea01935ccdb233c86268d88d728d1a3127619182449a72a434865a1d591aa10784324558b6244182867e45d878d1a36236c8cf21898d72177a3129dca7769de91c646c906a43587561078432036915a2d8910a02886622d29d859decdb21898cf28d18d72177a3629dda31211690da1d591e610784324578b62443828619b9f932d29f919ddd12a116912d9dcc62636ca76f9db843a1d5676f36c8cf21898d2e9d8c08e2e54d731898fc627a8db233c8d720c88d2e997875610b8b962f2893e20e811e236665f9daa76198ce632997825208f92819dacdb21898cf234ba3629a28fc627789d22ae888a8bba76707d899d9d8c322025675f4c9960209199519d6c4ce1695e9b1f185a50f4c30e0f45e7779d9f220cb9e9978bc49678b65ef97b8ca59d5c2c278d43d30f49e519d4e0627b08342848672f079a6b2196a72d815e7529d5a0560c99eb59d5c32e0cd9e7d9d4dfda7e88342795674f9d3854214a947d9d3d48215698519d2c5227a8674309196599cfe73e9d09ebe12c9d9d9d0c4ae12a9df59cfe0da77a84c27a8672f3b08ede172671f289a3ad8dec932246925570fc80e0bc88111f1c58a428858e9c791a61f1899336691a91f1c572460a71e469a72e70f825249e808e9cb858e70f961e9c791a628587c6133825249ea7423e98f8a8ee8b3a3e88ef21da960e2a6a37a582a73e01ba4125848992896637b8de87c59d0e72e9c7a7424695c3f16391aa9c791a60949c3e023906570fc7c670fa37b1ee878970fe71e469825231b87c61da8a16146906610f9c3e2ce82f2329878a40387f23bc8142033919a4678a9a246a25970fc43e0bf806e46447c79c791a609487c5279cc6a8de47c741984ce1f19c6a26781529c791a625e858e1628572146843e70f862646a89e606567472a68acd279c9e605e8c3e28581ea023a746327900a4078e823eb826a06d803e9d2862e1a8821e05088ea2b38a562a68d46668674b1d5822a033883e33f8a919d1cc6e4605c3f15c84ce9cb91821f19c6a30fa71e4698a1616391aa889900a4078e823eb9c3e9d0c08e583a4772a6891a2b35c3f7289d2246ba3c646147c716391aa15c84ce9cb89d64608a2a9c791a62858aa21469c3e49e932e88681ea7289d221c9873608193464c981528f187c640f5c3f31b84ce28a89d69c791a6285a72e163a73e91d9c3e3e98f8a89da3b970fc08e5838a9a2448acd1f1cc6e0608f8a388a3ba06d87d21f19c3e3c964778869ca2748a26e9b9862e033808e46b9156461919a4678cee244a4759cfca2a46467372cea5f99cbe71e469858a08f90a19cac5de4614e3738e8f5e38d8aae029879a3c98a5a229671f133a717289a2dd9bcca6222866bf08b8a8a27b88e59a1cf8a8b2664b4108f5e91c6617327a31e350656b19ca475955cf8a32964772ee879a20aa47635449c33d789c13d0c76e1e68a96955a25a3d08ef28f58fa21f68c8a2b344cf162a6be16384ce95a94ca99d857252a94c6985a43252ba71a4fd865a5328c6e99194ca36694c22a5808e52ea68a24694ce981ccee40c656b133a6be95a91a597fc2364cf65fb27589ee206656b133a61608fa71a434499358388f258444cf97f84ce95a851a2648c52058825215ca616162a6be99da64a9818d7e08fa5fa16386269a2a71a9c5929d981cc522a58162263a25e403a5fa889a61a319823e3f1a60597fc4ce95a8a962648c52162a6be99da61615c851a9c7a6f235f8db297a8c9e4078fae2b3a72a9a1a5fe53ca71a19a93f99cac91a24c94fe02392499bce71e99284ce95a8992314858a9afa676985858e15c851a189a68a9c6a7161d58426366a65e9a1a5fe9a894f1997d3fe0919249992e71e1cc87361c9862e133a56a2648c52162a6be99da61615c851a992a65e97aa5fe3668c9e9a1900a54487023a08d4e3518b9a29aa71a1b893fe061821602683c19a1e5ea3148c9e4028ebe3a0a6b28f1a71a50765ff97a94f25348d8633ba5fd997c58e9a2664b18b823e99286a2094823e058a65e589927e3669e1e17f808a56d665f3148a96058898e897900e366a225992cc52058a5fa2a5898e3da8ebe98181828bda71a9a166079c6963d97ecc6a992656b26484ce985858e162857290ca71a9a2a5fa9818d8695a9412541a6030619b9995acd8608f81825949b9b8f18ea297449931638992162a6169afa71a9804993985a432133a6be985858e1628572264858e162a6169c6a6be9778572189858e16294ee543845a10f808a51d85fe8119ea60c99fcd264c9929c6a65d264e71a18981622649dee08f845a596499308f965a17f95d2022a5dd133e6be985858e16285721339a3255e9b62058a71a90c9a9e116a5de189808a61185fe77b44cf9af921a985a432314a72a058a72e15ca6be162a676189a73698584ce98d899217f9da6772832610f9dd9133c16211684ce77049939cca635133c51a31b816231481821169b9a1ef9dee0a785b68bda6f2))) (q (q (ReplayFast.packedGroup 6 0x2c9803a2c18cee2aa8b4a0a48e663e18b822e7882e3e085c63cf691333c86ca35b68ff245a8fda43c83e2a4690b251a485a41cc6a33b8bae93269032ab882a1e687da3ca8f523df820e22968ff2a7876e288a2ca2d1900e406a25e8a0898a06887e1a3ec5faa3dc4021c862fb186a2f9a3cca362508ad9a3bc1ee17a68eb288816298368e71868cf607b86a617968e32758ad9a37c9ce2b668db058a3e9a35c1921afa219a34cbae23d8c2da33d23a09093eda32c82a2eb8d4e40f90423e28ec63d78ff62288c3230b89ba26a87a61ea8b4a2d08b8213c84f63278fe330e8fe20a468c70ffa8c317e8721a2fcaaa3a08f7e297a899a2ec94a2b689ce27588da2a28221a2dca9e98268b32f083bda2bcb4a2d19435a03c63218f963d9fbe7ee090824a49867ef505825a48c615b2868f8a8f58ca632a89b630f8c521f695761da9cb9208c822856672f116a72d8cac1e68ca66db36ca6d9999ca029996577288a575376ca0e376637f284a37d38aca0238a63eb280a3e99a9c13ea034fe7192a7ed13bcc723f944b312c84ed9a8c3269a966939a8a3bb34ea69125dca228ee414f25d814d374c76637468a3362a8a1a14ca96a1466ef288a6ed93ac19293a68ab0629d21a29ca3e8b768a333b863ea26689f2eba6f2352689b31a8d45a25e2922498faa3fd8c358b3c97a8b363538d48985a24c8fa1e688a1a23c8ce2a44fcf20a8fcd7d4c1f22af9f51a22c1f208867af20aa7a19bfc1ea9bf61c307aa7ad7c8df2287084a612e9ed1870e13687084ae7bc601b274850d7e5c6821d25f2385b9f22127a1c1792c0662d95cbb2899c6971cdcba71c82c20b69e4936dc59231d8db69ee5d8f2d19d8d7c5e73e782847a76c5e479c78c61763cbae0299d8d749ca8e34b5cbb7499f960aa9f15722ca9a8064f977179cba3e59e460b29c89a21c3561d76883188843a1d7687fa1e9ff20d09fa5a1ec3260cda075a1dc68e1d5687333d8d2d9c9e7267a9686f163875d7d4ccf62a45ccf28c9ccd72edc5e72e9e920aa9f51a1ac1f62a4674b06289f584ec1fe2a460d7116a7497b5cbb27aedeba8359ed6121a139835c47a11d9ef57aedeba835849e83c68671a08755a18ddd276782a276e685f0f79fb9a16e2c29ac68570cd9fe93ccc8fe8e98f3230d685327f8acda13c6a61444997265878d173c6b692d45cb1738a6a172684b28fa2d5a11d34665d8242588684351ca83f08d92ed973ca22973a3b9a0ec67619a97c9a0dc24649368332eb95c5a0be8224a7682b091823e49a68274e0865a4d86823094941da07c2464b75faf2ad8ab27eb5bc76f18d8e360990da06e81a4fb8256573681b08e824a51c4f432868f41a05c05ea04cdf6396680f0bb8455a02c80601f67579d5a635a01c68e1d2680359b876e59867ff18e93819fec66a6735c0b2db83196f1d91636699116ecdbb270282a26f167f700a805d19be7f656a866e5c767f719e867256367db8bca7d9315cb1e30e8c559fcc652192863e58967ef19d865e59067eb00ba7c99f9c02e0a567e39f0926d9f7cb720c667db00c839a9f267d75b396e619a95859f4cab62ae8bc19f3c1ae01567cb2cb82919f1e7c256893ea094926d9f0e7c208f824648d67c351182364b167bf16ea6319eeca4a33744ef12884aa7be44eb13b89be13a41bb06e81959edc01609e67b39ec9dea12d9ea19ecc48a1219da19ebc69a9bf67ab28f9d199e9cbba35267a31e688fa229679f31a8d82350679b10b87499e5c8d6239812a25a679328b8c5e71a678f1db8916879678b1ff878d956ca02956678728388fa2b364ab33ba4a99e0d0424118f5e3eb88a226a8acd9decbae91c8c72938676f283892640c615f1ff8789856e15e81b8c06856676b2d28b465d7675749182464fe66fb9be852214994499bed4ca14e9709997c28619c9f718c4c55614a855a50a6053814957a1499a31814c52a15694e97d9cc6a9855f371078bc5733c1722674fc73fd8fa935cc62636ca76e8d88d722d89f363f14d7335c9cce7cdc62636ca6f9733c62633c8db29daa31535ce65e35c4fc79da809535cc62635c9f661778cf236ca3463f19cce442910e8c48c16431865a8425ccf0b382b678e4fc71898d721778fc67339e7e7959ea67aa9e3a0dea776457841e44b4fc718985de35ca346442910e43f8fc61959f36440841e8114fc78d8911a35c8fc62748db28428d9a8b791157cdc65616d91021079fa1733df660ab9cce0b59f367d89f5e01d9f5a16d81c29dea7297d9c5de7ac9f6683aa1027f5833216d837a44b910e45782a2107a0513d0c9123d05c7b2d196f5717dc7a0b382b60b79c5d71ee7560b682ae71e67579d59c619dfc2a67c6677b12d9db95b0d0fe2d296c1733dcce0b682ae71f5ccf7d982aa73367777aa85b6795601b284891a80667730ab82b67a160af33c8d2d7ebc8862585e8b7eb9e8a0cca0817c0e0ae9dc9f020d19ee19dcc33e0d0a18582bde8a82b834a820601b366a5f17e4e7764495d87) (ReplayFast.packedGroup 6 0x830a1c60cf9f2581dcb8a84da0760cf9ed1aceca222eca615acdc626210a23a02290b6469855aacd914a47885fe4696b3784d8b8a4526b33321875ea20843e2d8aa8a85a9ede7fda1422d2833243f6b2f19e8676623503798da6321169036aaca061216c85a2948861ac5eb16082a63219aa68dacae5e6aca8ceea26903e3e28ec6327a6b228894e9acac20a55f903668d6b2765497f25cc8b8a09883fa7a5609319a984a67197822e285fe8246b23ac79f02924d7f251c984a92497d9ac7eb1e19a865a68d6b1f6a886766766b1b4de866a4f86b17082a6329a3a7c233b8b4aa26a31e3266b132108b95781dc5a7816b0f36ca0adac2c48a8376b07122ab0316e99519efe12a832a7be7fb6aff819848a8106afb10c8359abdc8420256acf51c97be43f984a33b8a2294ea31ea265717ab3856a1509715abcc3f23ee6aef2d29759abae31e8b2635f31ba35d71ecb4a71e47f31fc8789ab9c4261d26ae3a3c883dab7d2ce08d944dab6c8ba2a46ad710c875dab4c41ea016acf510853e539601b275a019ab2d576513a97e5516ac72ac81f62a48096252883da09e82619a86764d26ac355d876e5516abf8599ed20b69ce1716c1a606b9c5975ae14e0849d69aaed33e1039705aa2ea8a53185565116053321a052aa894c5aabc916aab6ab7150a635aacd2620fc949d272c9ca2a46aaf24893adaaaeaaa53a853e5116aab150856a5c66aa77fca631781de060689ce197fc55a97f60930fea091aa8c54264c6a9f2818a1a6c6678320a88f22eea7823536a9b1cca141aa5c1ee17b659b2cea599aa4e34698d690b209a909aa3ea8e19a867a62a6a8f6a886626446a8b156856a5c16a878059fc60cf9e7940dc65a061a2f63af90369a36a832ad87b28b36a7f156a8e9a9ed33ea3a93d590fcb522a7876e90f468b1a2a249963c76a260a58da9dca122a68c528986a730c3a015a9bcc6aa3a6a6b0989efda99c162314a671a98c66640c6a5f32781a699c6a5b4fc825249d6a5719a89e5a94ea4a49faa4f08f9245a92c24609493f992dc68a92d6a470609b99a90c0ce89b6a3f189a9a5a8ec6a2033822993de5c68e44817206a4f6205654b31ba549898c9121dba2622b36a3723788e61ec8969a8ccc6a3a0a5a1931c66a31a8cee314a4c635163f7063a3f61436a2f05c8c618c8c52a8c86987291a33a01a89eea5ba98604e82f5a8ac52a9846a2730f8b0728c8b05a88cc522636a1f1a3a799a86e2c28bd6a171a78d71a84c5fe8ecc30e175415f28aa3b1055c98a0578156a528f26261882e20c87a21e78c4a3108afd40de57e4029035a83c626a716a0b19aa605a81c626a80c67e17769ff15c843e8a869fb2dfa9f730f8d31a7cc3ee18d8bb61c88c323fd8f01a7bc54e15994b5a7ae9ee194a9e9a7bc3ee1009451a7acc6a3ee94522e2a53630d69e753e943617e843651869e32d1a545a77da9a69b995aa4ccc52a4c69db2d18b4a4ad680f191863a67867f39fca80e59769d72eda70da74e3a232969cf102840243f69cb18aa9c707ba2b994dcfea3fb8e823bc8d46295a5351a9c1ee1a9a251a70cb862e08f85a6fca221598ca53ffc6c240b4f4b2488b8a2188c363d28ffda6ecb46954ca1a2a7876e314a55140acdae40a69b720a879aa4169b32b689ce23869af4e19516a6ac23659869a705d8205893de969a89fb97fce1367fc85ba834601f1ad8cfa807610731b8c6a67f601f07ba24d7f6dfda807a10616ea1857f6e9a680285b27f669a717085b683b69a34e3a99f547823659a699b2e28c2da65d4f659082364d9699359e952e08d939da63cb5e0bf643f281a43d80dc24a4325fc327189e20745e7779d9fc20d0832680d5fc382f83367f0698b27189e207563f7274a3f58e4ca4601aa39294b698701a87922d8a5f9a60ca82957697f1db8b5287b697b2eb997da5dca8e3418205a5cc9de143606b063a01a07647071c1870a1c5a09d1c1e07e1c4a1411bcc6f21c286fe1c5a0811bcc6f281a871284a46f31c186f2819680f18ea80da5bc792204696b05c9219a59ca4607481d601c859da58e02e84485ba86b6333281a331a57e95e090825a586695f4cf824a49e695b2919cce05c87f60746957248891a23d93cda54e8a233b85f6116a94f40e8ede174694b25c8a9e3cf4ffb2eba38a30c89aa3fe8fe98e2cc6a8e24e1f38787d9326cc9a26b8ca9a51c9162d18e29a50cc6aa4fcbae353a93b8bfa70da4cca9e281a931a4dcc52281840a2d2a36f8dba539a4ccb461dba43f90f8ca98c8cc6e8c8a6b19adcc522a78a06263a60e8978c6e403a6b6684692f063806615f81d99cdc76a9cd692b1b08c7e063857e144692718e86464d269235aca91f09093d98d4ca1a2a7876e314a351a45e916090a91b2eb9371a45cbae59369134da82425914f831e29ccd2e7ca3e04d8ad92c9d68209093a92c1c172721403b31a8a063278c4213d803a13c47678eb89d2a4445c71aca23500ecc6a2aa89722818a9e3c88ca63278766)) (q (ReplayFast.packedGroup 6 0x19fa051421c56a34ea676aa3a5be81d84325cc503720b830a0c183ce16f9036109841e1eb81ee1a0a2f91ebcc6a99da8422e290ba1eb90864de50bb31a8d3aac6866a421c9225cc8b4aa74503720b830a0c185be18988423238cf6177873a34b83568c54c8f34ea676082aa8e421482f0c2882e150820aaa4a091309ea169a3482f0c285be08282369a3a3464d68c6ea9e430b0c1843e0c2aa8a0c1842e10f843a189884220b8cf640d482f31a8d3a0c183ce16fa676aa38c261ce9ff620b98aa5fc97322ec8b8a2d29dc5309cc867fb882e5cc8b4a2d8a14920bcc6a33ba89a40f8f8a3298b4a43f830e5b7430b0c1843e0c2856aaaaa3465e0430b16f862637c830610e8626210830a36ca3190c2c42e10e984a6449aa2aa3830e7fb873a7fd430716f862699d830a55b8c26498882e7c1957e0c190ba31a89222a789722ab81e633b866aa26903a40f9042411a25ea528ff611c882620a9562a0194ea06182163c9809a03e87962398b9a30c8c2e323884a261430731a9262248949eaac80a22ec867a3ee8d4e2ce8b4a4109446381a5160c1482f0c28c26498892216f956e189a6762109f0255f9d4a20b90bb7e5950920bc35e31a90ba2ab81e633b866aa26903a40fa94a3e2882e3298c9e2d28b3e2d08c428a78e7600e94ea0a3868e7dc403b19a8ceea26903e3b18f8a411903a0618039752d262527aab20288bb281ba07a9c49d497c0cdb235c869eaaca07d309c5be0c2956e189a6761d2875e36c957e31a9fb2022a6c28a8868251c815253a949e2e283de13b8bb240e903e410a25e3e28ff699c8c263239f017ecc30a16f86261d78db255f8c6a1d2862e55b8aae54281e633ba89a40e903e410a94a3e28ff67c09fb2a87a0517ecd50a36c957e5278bb2022947277a83de0c3a99a8aa88467ec5f038cc94c50c2df02964830a16f820a8a8aab69798236a9e65ff4f883f26445fbb2018b697c0c30a16f820a189875e36c9f02150a63616f820a189830a1d78db27c0874a18ba6761a39fba98ca5bf2ab81e633ba89a08d81a640e90424f59316897a94a3fd8a9e2eca6722628c8e2128846308607799d820aa10a6322e28ceea268236069903a41093d64c5a25e3fd8bb20f7a5be99c5fbb08286260c2875e36ca68d7c0c74a18ba676082a68e421e6321ebcc6a05f8aae0798ceea26823640e903e41193d6421a25ea528f8a11c897220a882ea9782163c98c4a31080361eb5dc7353a3763094ed3251a67d1ebe8fe3298b3e1eb430b02285be08286261d78db21d2862e05f8df20c28ed281486e20d79dc6671993266d99528f1903a40f90463e28ec600e5dc73149b666a49d6b6e69a293b4c842a878ed2314986e5ef99520c383de2e58b8a7ee4ed366d983a6a4990215685fe0f7a06537cc1eea69430b16f86261d78db21d2862e99d830aac48d32339a9760548df2a87a05275aaaf137cdf0299c8f6a3b68e82a269aa2671984a64481e6a84430b16f86261d78db299d8d160c2aa1e814a076abc430b7c09dc6054a6723daa25e3a0900e95d830a671986e6548cee3b4430b99ca25e4038f7a37c855aa3aa75232a8c6a00f8b3a0c29781771ca9e771986e5ef995277ac30e2e2a85d771c162156a4da77f9dc677a8c6a16e9aa17c0db6666d9a926408c6a33b8bb2156a61575acb8a85b45bf9c585be30f86267c09d6a07b8cf6740873a17a5d6b7c085be30fa57e189820aac58d361d1873a75aa5feaa9a7be2e2aa8e107a84175ac43a10f842e047aa8aaa39d6a832a12a2e2848e5ef6b172109f02ac8843a2e56093082a68d7c0df02ac85f23028949d7c0c626a719f0216f8c3e95fab157c0c6267c8851a16f8c3e95f857288f808a34d8d321cd8ce6ac9a0927c0947261290fe288aacf31aaacea265f237c8ab2342d82364205f230229f21abcd7be51c97f25f6aaf26126b1742d922a46991e2470aaf305f9b997c8c5be30f86267c86acf2d287c17c8c8422e591a64528b8a7c845bf9c585bda3bcb46abc66271fd878916fea0e16f5037a3b873a8c545bf21085be989862635c873236ca34635c869e3219e9a34eaace0829035ab3cdb2022a319989c5be08286269898db28d1a052850a0de98c85ba7fd5f071899f05989cdb2acc5f0736c875d16fc5beab39f0615c851aac55f0716faace1899f0697faaf698965ff0f3aa8a10c8426a10aa8e97f8b8a498957e527892231a8bb294de536a666627837a1427b784869896af71ce8501ab3c20a814ab1eab3823698cab2a4cf6acfac7a052531ab2a5426753288817e06d5f0718985be7c1835aabd649318987497c1c6261d78d1616f8b7e189874a18b820a98ca68e8068c6a33ba89a71a903a40f876a3bc8f8a21689224988a2297f8c9d16fc626acd851a92487461cc842eaa39f06863a10a121995267194c661b85be31aab39924eb361898842321aace7a6a23a022ab221cda4922e2a75287184867c96acfacd8626210857288e808aac9a092ab38b8a7c08736) (ReplayFast.packedGroup 6 0x9ac9a294f5c82218983062108c8690c93d61628b6278a8b4a4455e2b78aa1ba846ab0680c5d6b48a91a6478a6024705d0b20886260c1884215da346a81875218b93d675a9d09788c1527fb85568509ede121a0dd75ac84215d86261d7a34210fa5c625a8782aaba1ea86ba16281a847684453d7189875e073820604c8a8e025835634b4823a838db20c1882215da5e6162851a7718b4a4f5815205c89a67648c2626c8a0675a99b5764d9529849a914f5c6e636c8306208858a15d9dc62d2ab1e1cd8746189819a3218b6282a9e22840a1820fe840e12286060978e463bb403b00e99b5269c9a667148234f58306764882181ad9b61db99854f5eaf64f55fef5e097765cc8a062a7a4c54f5c30620893d6764cdb27645dc75cc971a0619dc54f5d3d60c186261d2862e2088db28a89d0b0549d0aa5a91a62818a9e2638f6a8978e82403a53a5e089e65cc5dc75c197826e69719764e5e676453d736c93d697983062089d930549d0aa5a91a64708a062a7a5b54f5c30620893d6742e96a31491a54f5c3062089d92971aa9e189874a1a3a2a218b815236ca06a00f80667429b664f59b1a6408922a3b5d0b2a7898ea518f6a6c99a66a8c98d900ed932654853e00e48230c18626073a9762109d92321882204c80960d58c6234c48230c18626073a97690c884236c8c86771a3f62088d3288e807e2919d0a07548230c186263219dc62108d169a081ce321a52e04d91162da91a61558821771c1ce01c8b5e0be5d9336c8a3205ca342075a6c2742c17a48a91a64789b9a470571714f9931421ca069364f4b0619d09269e5e66d9aa2a68d45bf05c858a07380723e043072108c8616f830626986268b78dc627489fa28d8ae21e088ea3d2a34695f8cf230f8d2e35a8b7e2e68b96715a8ae2da8c223fc8f8a3268c965c58c6e7fb94d93d2c842371a2de28d87822b88c86421895e3d2a8ae2da8082ab29d2a771925203b9d9204188c682ea1fe2ec948e0ea841e877a4be19a94f9771dfee510804e4974f4b3718ae223aa2de28d86261339c561eb87520f3842618b8f4a52395465188bb231a8b8a94d4f4b2d19dc681d8a9e1db8f4a5148fba51e60775268fba55d5dc749a8fba48f50872108dc68b78a361e089fa3219d4aa2b8b6aab290861469f0230995067fb94f9421c8421898dc68b78a361e09d4a3218b6aab2a8ae2b8894a23a87aea2087520f3842e92f862e3ee9086526a97e5235d4b133843e1eb5c57133aad55d5c4063d250370139d0d323c76e2458b462818aae0798ceea26903a40f9042411a94a8f58ff611c88261f687e21e589ba7158215269c84232190368b78dc628d87825d5851a1339f020209dc608d8c862da8a22a76a1ee269a052309876e4da49a732389a64ed57578b78a363718ae223a8c861eb9d4a0208b6a5d58236a765d4b189875218b83ce210878210c842692fa31a08d8a22752a0764c49fb24b8930a4da8bb292aa376a6653134eaa69a4c460778559ff6814876e4b8930a0c39369814d3aa4dd9f072d18c25752d3b64bd931e4f6943e4e05c432d2a38940ddf0640d575785a81ae74a503789f8a222108c861898dc61eb87862b887569bd851a1339f0223a862e2da9dc671089722a79fee40d8b4a752998e309994140dcaae5c9975640d9761710cc862da8a227109b22698975a809cb4a3095c4305f8b4682e9c42809817e2888aae31a8c269b3a54d809cb46288977a6d480520f9a496642868e97d5fef2d1a3a97ecc1a606ba9457e5cc6aa9f5f73156a9317c1cdc604e8ae150fc76e0c3a02942ec76e54150872ab944250b943e51389722a790370798cee20a8a6ea264c8f08d92cd269cb520149d29055ccee19aa89a40e903e89781551ebc626371875d0c1c5be99d830614684ce1eb94467c08b4a5428c2655f8d721cc89a5309cc6a33b866a8f249a799d851a1339f0254289a6527957e7c18d71269d4462d28c860f989a655f87c331a87c292a49a736c90b91ebc5be7c089a60c190860f385be133851a0828c8e10787ae3094c8f269830614685be3239f71269c30642187321d1817e16f84ce146a67610e842e7c08d7226990366129aa280999117dcc5be0c184ce14690369f0a0928d1a57e30fa5764028ebe05f820a08da6368d79315421c5be4219f031838df1421c5be0c1851a99d908631a9f026a4a8ea6545f0331a84ce1468cee19aa89a40f8f8a3298b4a5dda8ea5c149a731a8d3aaa39f0262a97322ec8b4a2695f0331a8aae0798ceea26903a40f90463e2847232982162d2a76a02696de5dd80b6a52a90a5dc50870c185be99d90867c09f07321868e9d65f031338d726d997826719d4b3148162998a539421c30616f84ce40d90861cd8c867529dc78d1a759752cc865e099122d283e642ecb6282e50873218d725e099122d283e62d8a0a940dc62e35caa8d0c1c30642d482f2e28c350c2c43202543070c1830a40d856a20b84269f0482f40d882e0c2830616f862642185de)))) (q (q (q (ReplayFast.packedGroup 6 0x52fc15642b484731a81e619a8cee309a89a40e903e3b78f8a32584a612085d11bfc03a3d99dfe05586fe211904d29bc61aa7149a72ab81e629b4847055884289f884633c8dae8b5a71e2b889d227e88ea40a8d6a18b8b9a52f953654e94b6530a9ee26994f9530c08a8fd49a72699fee401948e26d8ffe8cca85a53649a70798f5a2698ec602da6b25238ffe53654bf2d194e215394be20a879a2288f5a8f587da1db94c1538cb46538882a1e68c222288b7e3d68d263e2a399538d55ea4c94bd211c15689f8846551953631a865223d8bae35390423fd808a518918f100a999211c1562d18916211918e022a4320549cba14d956aa7aa8e65389f72539556b55d956a7dcc79a8fa5cbb2458b462869f728d7955e51b925f100a389463d18e15394ce24594aea6d94bd463cb46286918e7dc4847055884225e826e211808a33daac690c4847245884615394be52ba9b653348472458b462868846463cc6a309a2ca4639501211cb4654494ce18ea15a3bfa8fa02294791c5c78a72e46ff05586fe21181561bf8716497926a31aa8f24948b4695492411c5c1561bf87164928cf625e884290c826ea72aac51c5c71649a884736b8cf2321a8f28b5a71e2b8925227489fa49788ea2d1876e35a8b9a2ef923e0fba06a3fca28a94c471731aa8a240f8f8aa3c92528b2854e49046ff055a6f636b894a860a27e2108c86211861a1e1a0a21c5870a1bfa9ee2d18916868a1928228b6a1db842a81d60a390c815202281569bd8dae89fa1829bba0a22d189168d7957651b8c6a829cb8a100a9d1828e43205481569bd8dae89fa18254e954631aa61252d4847055a6f636ba18289f884653e95065448b4631aa55252b4847055a27e082863a2118716828a9ee2528ada273a6f636ba27e860a0a603488e22e6a06a0228fea3fb8e82a289576ab0947a2a78b8a93460a72d188421b6a0761db878287460a3245a9ed211c63a07981562528ada273a6f636ba27e860a6ee2ab820a211a0a254e954625c8a9ea288c2629b904aa2b88263c288daa3e80d2518948e1b684360fba0a5828e6f636ba27e860a6ee2d18c267dcd576a4c94cd211c63a079a6ee2ab820a210891654e954625c8a9ea288c2629b904a2d28c1a20988463c28722236a9e603487861b6a0a177fc03a3d981564939dfe94b951d77fe27e54589162d1882a1e69dfe54b8cf236ba2d67dc89d29b8a45577fe27e545879a20a89162d18bae77fa45594bc15689f95162d1a1829bd952236b952e31aa55252c651728d89422b964f3248a4c7029a93d92ccb7e21762072618f72897a282403a205916cb4a32663f736b8cfa186a3158eacb4625d63772899c8539dc55a150991d374c2923748e75216c76a216635f2a78b46982a3ea89789b6403a2c98c6c15290c4157055a9c6186815708e8155852d00a8b25d935ec97ba2d189168b2876e40541570559d92156993d764c156082993e8529a56764a995852c1560828c6aa3a9a4a289a996632cc6a89f9a3e2b6894a8b29a46463d00a3d4a471055d8ca1568542079817e647815636b8ffe616a14a463a29f08d9329463e6f67889965055d18e65d8cee19a8236a26932a410a27e3d7995e91c8156659a18265a58cb6328dae764a45a08d8ade4ca9392a4c9385764ccf236b8a2289fa6f68eba71e2b889d223a8d6a2e69f728a7a31a20a9d923088b46657631b659a9326ab629f6ac9ad62d1882a3085f732df8b8a34b862a44d58cb63281e605f8a220828236a64932a31a8cee19a8c26a3aa89a2ce939240e903e4108a2609b8ef23e28ff623a8c9e30f8b462d29c6aa6b92b21daa8f21fda9a22eb9e224c19f72a66913610682fd7dccc0621658cb89f98ca7dc995e6acaa6e6af5f732888b4630999767dc9ae9632e27e079817e2888a2609b894a6329abe6ab8c6a33b866a3098baea269e222ce8b4a985903e62d973a30f8e2210a9c8605482fe00fa751632c26e25288ea2898a222d18c266b7882a1e6a1fe3d68ff27fb88a2229809a6329dfe30d58cb2e683ce0f098c987fcf8a8f58caa93c87d93cdcc7e1b08d79055c76e2a78972079817e2888aae31a8155389cf3638961eb31f8d69860c94a09b61630c99efd852d93e1989859844cc6e14d8c9d01bc06e2d7610320aa94982ac6521919a354f5c63a4f546af1ab85e9824c23a47f606b2d1891630c4a6f33b8a6ea284f673d99e297fbc8f602da9d53d9c23a42d49a73d68f663e28e42269a33178ac03a47f5e2323d80b6085a4b2a754c23308a4563fc89b69555dff2e29dc70229135764c82a288a8ea314816226da6722289d0b3d78f71653d94e69386526a8594f18e866a6bc53d719199d9269c9be08543079ec9ec6831849277f403b0c1a8a600e482366f99826538a1a309403b189a9c60c193d605c9d0a2088626321a68a054a5e6ac789a600e851a1629d927718cee2d2a89a309903e2818ec678a99b500ec152269820a1d4875e1b8835e1099dc6788803978ae612) (ReplayFast.packedGroup 6 0x17985361538f6615886a632a99221bf84c628f8ada2698c6a23a88424c8895e3238b46218991932ac6fe1318a3e2b68f66179856214d854e1a989a623a8caa252a92e5bfa5665bd4cab1bf84c6179851a28f818e076803e07581523d9856214d854e1a9a946090932d269c51a28f993a663818e07581da054803ea5146a713186fe89fa8f21a98c6a19489a6971932293c9929269d6fe93c92a51a9d70e9719939179ca061bf84c628f8ada23a89a625285e632a8c521a9a5662d1a35e30981523dfe43265246a71bf84c61a98a3e2b689a6255894a1798caa314865231a8a0625f88ea465992265fa97aa4f8d4e02d903ea328f8a8f5808a1009d9132ac5e61948c6a1bf84c628f8ada269894a2558a9e28188ea1ab93d1179c6fe1318f6628f8ada269894a25586a628189722ab85e6a4c8b463df993a66c817a31b9219179ca0625f89726c5998e684a6b631b86460618152022a43260485e6a7749a728186fe1318a3e2b688ea32a8c52269977609094bd5ddccaa3148f660909345269ccaa3148c3e3d98a9e25c86fe1318a3e2b688ea00ea8f25dd8c6a19482424cd882a2eb89a6353932640e861a33d8ef260ee4b234c5777082a84532acf662a78a061bf84c628f8ada23a820a32a86ae5dd8c6a9368c9e054900a90c8e82a28a9115ddc2424ed4cab2a78a06131820aa3c8caa31a86529368c9e054900a90c8e82353a8a2a454cab3d986a62a78a06090936298793469368c9e054900a90c8ebe9ac93811a9cf6628186fe1318a3e2b688ea06386a6255894aa4b8caa3149c7a3df8c6a1948c26329900a3a08d4e2eba97a652886318688613dfca3e2b6895628188ea3df998d32ac6fe1318f6628f8ada1a98956a4b894a2a78a0623a86ae32a8c6a19493d39368c9e054900a90c8e82353a8a22eb9a5d32ac6ae281976232a8b8a02298111a9cf6628186fe1318a3e2b688ea09086a631493464f494bf4cb8b468d78c26054a4324c953d328f8ada23aa5c6a3c92a64cd840a71046a709086fe1318f662a78a0628f8ada23a86ae1a993b631aa4da3278152402a4323a0a8a24da46a709086fe1318f662a78a0628f8ada23aa5c6a3c86a631a86529368c9e054900a90c8e82353a8a2a4646a728193464f492ce1028caaa4da53a2e28bb640892f64c78f0a1a9938218e85f61c853d74ca852a4d3521b1e6a54d3dfe35e0548b9e0744cab1028b4a32a4f67131a84a1bf46af2a7876e2d186ad131c4c60909e29261ca062a7898532ae3a232a4eb32d2840e8db489f14a8c6a2818a9e8c6a4d91adc5f6116a0c6346a0dd131c4c642046af286a205131cf6613191a5179c1e623d8aaea3e84023bd8f021c08f7e3fd8216227a999131c6fe131803a2108c86179a39205c86ae167a9851abc6fe321803a13185e68e4815278a854e33c86ae2818a9e314898e897900e1ad8eb217bc1ee18685ed1adc08a1ad4eb394e97311adca9e2638f7a3c2863a17da9ce1c846af1bf8842131806a321803a179a39205c8a466c99e2a33c9b4a02286b66a481ee18686ad1add776153983a0fd9cba3c08ff62d288f620b45e778a854e1bf84c600ea5c617986b6054921a281a60e31b91c11adc03a1bf9e2a131a5c6179854e01a8a46022a4320749dfe4f5817a1ad8c6e8cca61240290223af8f0a8bd84f25fc848aa3d46b797191c1179c54e32181723f0808a90c817a4f591e24709d6a45244c746984c678a854e1bf94be05caa9e05485e62a78c52263a25e403a76a32645e71319e2a1bf94be05c808a6c697762d48c8660ea0a218082621868b6a7bb44c778a854e1bf94be05caa9e054a0a6131a60e31b9f71131db1a68a84c60229839131c64631b854e33c86021319a9207b861a8b290223c287220f585e61ad9901131c6020618646153a2f6116a72e3b08ebe3ac8ef613183261c860a71bf818e31fa07715f850d52fde2a1bfa07652f88421bf8f82aa7a07690c808a78a99865ef995266d876e829955e5c18b520fd9cba3bf8f8a8f58ca626d89161f660a764c8c6e2d1891682960771bfa4320229e2a210854e3e0aa9e81d955e8288c52856a43e6029a660fd9cba3bf8f8a94e615b153a9325d760a31539b1a60e9a925dd8b520fd9cba3c08ff6245882d81dc54e4f59dfe7dc8c6e061a3528ccaa1a6995f73a4c9a0977fd3d6153983a6a49a2a0619d6b8bd8ebe3bda8f9536cebe5365cbb18ea8c13d9cf664695b271ec8946a5b556ba28953b0c4a8f952fc51a158a51a5c14f6778a908215386fe00e884252f953a48a8c6a55a8c8690c8f6555ac152984921954ec84200e86fe52f854e54e8c6a55a9b1a8cca61240281523a0a432a289a6555ac6fe210803a52f953a31a854e8d49219557c57e946553b1539b66a4c9b2552fcc8605ca4323e08f6793d9d691bfc03a3d994be1bf54e78d683a1538cf8a8cc54db402a33152fc24252f4f472b79515218ccf61db8a9e281a432054a60a3dca25e3d1900e218a9fa3254c8f19a8c8d)) (q (ReplayFast.packedGroup 6 0x92803aa12808e2ea57235c88ac208e99d200e808e50e59d308e95321ee8c865c88b6a2b08b52158803a022808e16a94ba51982627b3577b00e808e55650bb42e94fd5d4c54e1588566509553354c99d228f975289fa84a9ea8ac229ba92e5de803a6969b0a68081e6a5499795d4d9d254c8a3e2b6894a23aa27ea12a7aa2b0808a00e8f825ff9afe5d48ba26c29afa0fd8a06158a389688c5361539921536cc6e536a6b1674c24a00e99d1684ca06314a321681cc525bf59d3023920d673c08e69e5983194a80d64bcfc630c577b18e865269b55335c8a27e2b0823a00e808e54c575b3148c6a900a8a140ae2d627490295c0c03a5c0573f0aca7e95c8c24a00e823a5c0c08e55456ff1028b4a311554f2d2840a30c553700f815207354e31468ca54f6c94a2b653d78a0a3a54ced95e5bc933a64746af2ed86ad4f4c1b68e3a3a54ddc8fe1e680b64dd53cb288854231ba54d4eac9262419a5d4e4d03e3e28c954ddc6622eda5a54d5c9168d7533b286a5214c4c8821e152c3254826d488c042674521b010954d32ac76e32a919723ba5253d9c4120fb923d3acd9a2a1199c69ea94cd323c24a08e9551313e3861684c4789c8c992eac24a4834ba32d28b465d44b2724ea8de90e487721d9ccd2bfc93a2b649a728f8ad9227ca1297c46ff25c8c6e06192191abcc323d888ad179c5e6243892e54d45e749488fe49644c72d18a1a3e2a1fe26da2c9117c9161ab420f054a96502cc536153856652a403b210803a1bf84c628f8ada01080b2733817298981d205e818ea12a43248191ce46d9b9a46240b301085e613186fe00e996a29b9a4aa129aea31a866a02c9ab2286814f2d1884502ce27ea3c939293c9ad502bc556916404317986fe1318a3e2b688ea2108042053a84a0838f8297d80b22528a6e11780ae22799be660a566669489f061a6b26e68ebe8529b2102bda9a02b9a61117da2e681a56668840b321086fe1318a3e2b685e6010814e0838f82a12820a02c420f1bf84c628f8042a12a38689f820e05ca4de90c81e211788230909065117c24241a908ea49a95241b420f1bf84c6a3ca27e28f8ada1798042a1288ea082a5f608381863ac8a6e090a9226e69375083da2e6889356194a4c5053c51a14d854e64b9cce05c8f821fd81cd010c5e61bf84c628f88422698f8222786fe131a84a2108a3e2698f82179820a010a92e02cca6e2c98a1a090a0524f640431bf84c6a12884228f818e2698f821798ada23a8c8e3d9894a29b882246580b25de840a01040b32868c2602be5666a14043286977a6d492226a6882a1e681e618e85f61c88ef63bf8f523e2a3d62299006326a3a602c820e02b8ba22ea8c4e311803e0108afe074845e054814d465cc8e6c3975a6c8882a1028ff93d9cf66a3982424f693aa286a0513d9c2424f692c2194840a4c4489f153889ea4b8eb30909339323cb46abb49a71bf818e17984c628f8ada23aa27ea3ca5c6a56889e32382424b089a64f24c8f1bf84c6a1285e6a47489f158854e5c0486319da7f9179c5e63d986fe1318a3e2b688ea00e91968418eb24f493d6538991e65786762d188629de993e659894a323889d538c52aa6e99e54f5c03a3d985e64658eb24f486fe131a1062818a3e2b688ea5bf815290c972233b866a3098d462d1903e538995d4f4e10665da9ba6af4eb300e84c63d985e6465a10689fa8f23ac93d64f49a1214a99ee93c862e19a99ce52fc1ee8be53d365d852a67f4eb31bf84c6a3ca27e00e8f6617991968418a0628f93d22279a123ac8c52984a33201c815240381d290ca25e261876a97e8b3a30999ce5cf9a45227d32a4d38c520619b9a22793653acc03a1bf84c63d985e6465a1062818a3e2b688ea684a612054a4323ac94bd684d91e659973f19da4f14f4c4c6a3ca27e00e8f661799196841997667f939e6b7a61202981529c8a432695519717986fe1318a3e2b6803a06393d214681d6076815200f9196255a92e68451971bf84c60638a3e4f4851a076803e07581521798a9e2818ada23a803a5cf9196a51995e314898e3da8f723a08e0668aaa5668f5a2b4e1a8e662d80a20fc8115684e946632573f1bf84c628f93d21798f662b688ea00ea8f29719a1229b973e3ac932a15592b15cfd73e1559965684d976155974d632d95e15597394f4c5e628186fe1318a3e2b688ea00e919631a93d2255a92e5bf815290c9a1263253d34658c6a1bf818e1798a061318a3e2b688ea00e93d25bf815290c81d615f9722684cc265ddcb4a2d197395c8da3ea4c993d5bfca06983a35e65753d300e84c61bf8a3e2b685e64658a0623aa8f297193d252f8eb24aca0264d94eb32eb8c6a281a4f219a993e5c88c523ac54bf691a0265cf53d300e85e64658c6a281a432a398152983932a659985a19ea4f1465cf6600e85e64814cab7428985269c82a1028b4a3fe46a70909361179cf661bf84c628f8ada23a85e6158853615386a62698caa6489196252a56664a5197) (ReplayFast.packedGroup 5 0x722577b0108fda20b97423f681723f68a32010a51a721851a30f9c8a31b91b55d0e5c6a4b955e6578a32054977a8df9ab120bca9a0109a2e6978a122a6891a2b38faa3fd8c863f68a468e5815201097428df882e5bc5743010974220bcb4a20b5a5f284995e5ce9ab25de8c522b3831e02b5a2f3f68c8628c81728e55a2b33b99d1687c9d294054e300f89b653881cd681cb4a8ef58b7246aa095d9dfee6798ffe62d554b7eca8fd530c91691c8bae20a879a3d6a4ca2978f253f6d4c2023804242b80422ab817e288954a89f81566aa9ad22d18c6a5d99a4233da43207b8152658855a8b2900a3d48fda9ab9ac53f6e27e6aa8ab225e826e8608a9223a9ac22098fd95d9c042288884665854c30238cf201097662b0a27e36ba2d640a94c200ea71e2b8a6f6274862e658951a6b19aaa6909ac223a8d6a156817e079879a2e694da96999ea02d8ffe62e554b0109549649d9626598a9a2e2a40d5dec9262469aa95dbcede1755767010972254c482f77183fa20b572308f90ad50cd72250c855652c5723156856a5bc554b08f953300e9ac9488c15294a4c8f252a2292eac53615994e91bfc3ee3ee40432ea8c8e092803a0108536153808e5c8404329b824a3238baa54c80425528b46023803a28687ba5d98a3ea4b8ada3e0894a1bf884668794da6ce46ff2868aae4889a761bf9a715d9db423099a79552c0420928c8e2ea9532a12808e00e87ba69e8b4618e85f65529a1631ba6b28b0a2c9552e92a3e098e66cd83ee68a4043092803a323819a54c8a1a08280423ac954a9ea9f06654554b2868b465524043a1280415c8d99a649970328fa92d552d94630999a1323d532323854e092823a00e808e52e4c8f092823a00e8c8e022977a023946631a865252e8602100a2728b2521b31484023114c8f08e824a00e8c8e5c8970202394c1323cb46023824a00e823a32394ba36b85f69c78ae29bd921a23a954a536a9f25378ffe524572354294fe36ba6d5010c08e0109999497cb468f74bab2ea972254c8a1a1ee824a681a7aa28fa84a2b688ea252803a49796fb15396f9497c08a00e90fe2e8976e497976568acc523115a0700e808e5da59cf00e97692eaca6e2ea99ce5c85a031dba901673c24a15895322d48a1a00e9a0231a86523098ca64028e8235399ce9ea8a3e2b68bae2529a71680c24a00e856254c87ba68aa7aa6809a826688f8217d9a066ce5a2b0929229680c63a194803a6a059d331aa3c92ead722))) (q (q (ReplayFast.packedGroup 4 0xfe913630889aa401a906932a4563d69a3e3398b7e3e28616a7d80ad308d73a6328b4a3fe83fa44d83ce2eb8c263089a3e2df86160d6533b28c996e658a84a89f826e65d995e23a894a95999651f6c04228499261f6933a53899ea6b18c6e14a94d9538d33a1f699262b0876a28480422448a9aa9d8ace67c8fa631b852a9a1533b1f699262b0876a1ee8a123f68042658996a64789122a6a45e31b8ace0548fa63e2933a946851a8b247db01091f22b0876a64980423f687daa9d91f91f6ca12658996a2448a9a917876e2b381523e9955e3e2a3d65bc8b521f694e21f859272b0876a3f6977b1ee8f815d0cbae938900554ccc6a98491f9261ca9a9e0476b01095320108fda1da806a47b476b1da8985536cc52536a61a8c69a41261c04247c482f2848a96314a33602b476b3f6804220b97425de9a2e2a68a12010891a2b38f9e3af876a0548986649a37e462592765aa6b229b9a49261d91e8df99f11daca122a6891a2b38fa63e28fa23bc8f9e3af8fda0108c86946a966146898631b8ca62cea5fa1da8fda2918a1231b8ca62cea4120108a6e0229136649a6b28cc9a49261cfa63e28fa2897991e67c8c52261a7363265a2f65799e66ac8c6e14a8c52) (ReplayFast.packedGroup 2 0xe9aa902bc7da3f6804228c933a02b8c223ee9aca67aa84a09b852a6b488ea25286761319ac23d6903e1e6a89d3eec7da00e4c233f6876a89f8f8102bcfda5de80ad185c3e63ee40af3f68a32a4b80421f6933a1daa84a89f826e6af9aaa5ce98ca23a894a31a8b4a6ab8bae20a8ffa)) (q (ReplayFast.packedGroup 1 0x238fda0108aae1f680ae1da8a1a3ee9aca6b18a3ea128ada25c9ad223a894a31a9ac21e68baea78a49d117cc52117476b1f680421daa27e) (ReplayFast.packedGroup 0 0x7db2d1a8951dad76e40e40af)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,17626477194911),(4,13972733623274500),(14,8812358572575),(16,6765380976804383),(27,17073747337865),(43,13213634720287),(44,12527377613369),(46,4865509037644455430),(83,1182883712694265604639),(85,2078722829643056168473),(87,16799417864876),(110,12528190827145),(115,24736245896),(119,33468265096),(131,4474656107748731925),(133,10066995192540174),(136,21381065870),(137,25543128214),(138,25543128206),(139,25543126158),(140,13078081645710),(153,20075359784997),(154,219929),(155,59091664),(156,34274623129),(184,10422894707880465),(193,12943996514357),(194,14044723761808),(196,196417),(199,193377),(244,6196510256812580),(279,4511926112784949),(280,65389209),(284,219935),(300,16792800225813),(305,3886938240677518021176),(306,548644650502140644844564),(307,28504847017),(314,10911423485731878),(315,26268053302831),(320,49901751),(321,8811376986135194),(367,14664679641753),(369,25144671894),(370,11052161512006698),(371,17626476148399),(375,49903803),(376,3483298899410571294),(377,7261744984531480),(379,128187),(389,2292093077306236457),(411,4582072343223623208),(418,17626474054331),(425,4582070689661742111),(427,1182467938350411046414),(429,2263045306429491670581),(442,4619017449803653185),(444,13081981837377),(445,14183645126737),(447,2292093077307030575),(448,211743),(449,9020143258632257),(451,10351220562611727),(453,16797807253704),(473,17626470637215),(474,6903811391202546714),(476,11406618723912196),(477,11406619797654020),(478,11406619798702596),(491,30249676976),(495,150076599910057312855724928020),(496,1182883713795790499887),(497,25952604724),(502,2310107752983204400),(506,4439755275993715350),(508,31327623365),(510,33468265108),(517,2143865151686605611144),(520,19344418847),(523,2310106995448107540),(529,1182883713795790498335),(534,22841335521357),(536,3465321331036290591),(540,4511953607518947994),(541,28642219673),(551,1182775522677467684920),(552,11759150178276422),(553,11757088458443790),(554,11759150178276366),(555,11759150178274318),(556,11759150042745870),(563,32131618447),(565,16383207118022),(566,14321487285390),(567,16383207117966),(568,16383207115918),(569,16383071587470),(605,13238136266059289),(609,1182883607760434658351),(610,11969020535539732),(611,11970670340647444),(612,33319862836),(613,32935873173),(614,32805067465),(615,29046966420),(616,65383060),(617,59089049),(624,6038981728046451734),(626,17209049584794),(633,13449243308358715),(659,8741143252119672),(667,187),(691,12393708111573072),(693,34418825929),(694,59093200),(695,67224265),(696,67224272),(697,34418831568),(699,14868144796308),(700,66974433),(703,30255718093),(705,64072345),(713,32002907853),(734,7660419433590723626),(743,30239171209),(744,7191378381820492),(746,4041639283470139961),(777,1182883713795790499871),(785,605581031157650915618864),(787,9024271934386870),(789,13096848471385637),(803,8389370274471569),(806,13238136269230136),(810,2183831177381321289),(814,174873),(821,17625670340792),(824,196437),(848,13449243308649582),(849,13449243308649534),(850,13449243308645438),(851,13449243307596862),(852,13449173917031486),(855,2355858382102114153622),(858,17626477227246),(859,17626477227198),(860,66945726),(861,17626476174526),(862,17557085609150),(877,17556947698329),(884,942191609002984492550),(885,203559),(886,13237654825243192),(887,207637),(888,49114783),(889,208749),(890,3479087575113048270856),(891,8739490763428382),(892,28503537304),(893,207625),(895,207631),(897,217873),(898,221969),(899,7498148007314492438),(900,204565),(901,9059458193916095),(902,2292093903012917303),(903,548755403131451269745732),(904,215833),(905,5066240080100758024),(906,1876493624525727752),(907,199475),(908,65389249),(909,1356409126571194286091281),(911,280906061057060826057562644),(912,221983),(913,207649),(915,201509),(916,127713),(920,4618379853150577711),(922,13449243308617247),(923,28637738137),(925,6767922642973209),(926,221993),(927,13449243308622391),(928,211839),(930,605636407631978352910398),(932,211759),(933,7659993914521963534),(936,196407),(937,25952075418),(938,2861373215666866762262),(940,2346200829677282551832),(941,215861),(942,49364628),(943,211767),(945,215863),(948,7297001305481864),(949,204601),(950,211771),(951,213819),(954,222011),(956,213837),(962,222017),(963,20217631100425),(964,201541),(965,187205),(966,207685),(967,208709),(968,7732335187937758230),(969,7588219999861902358),(972,1182540840989068910600),(973,17557083483823),(975,7516303143849202714),(976,4263986241247817),(977,4619615716706910232),(978,6903670653176275999),(980,211791),(983,217935),(984,189263),(985,6132545448337944),(987,17135885954196),(989,8809381163261594),(991,14176096908340),(992,28641955993),(993,13835306505128002),(994,215929),(995,208745),(996,201581),(997,31184719913),(998,5552520602782034452),(1003,220001),(1004,5588935808879710742),(1007,3429354647430393397),(1008,4475078320213798033),(1009,189281),(1010,6993815975591186472),(1011,1016519721563463126084),(1012,14321486208111),(1013,8775229330510472),(1015,6633809824238817809),(1016,283390155224720698844925446),(1017,6768202503454263),(1021,217969),(1022,605636461462897669206064),(1023,34284596911),(1024,204661),(1025,11759150178277958),(1028,34426711278),(1029,5912916810046411332),(1033,34290893471),(1034,66962110),(1035,34284600503),(1036,605636479971047367548990),(1037,2143357926889411858961),(1057,1182775522676794748948),(1070,1959036363857531794456),(1123,6633809821016818221),(1125,22967089928777),(1158,310057376929979254859393581),(1160,33191956501),(1175,6633810580962841136),(1200,30254930577),(1220,28509049029),(1237,1182774465013311893524),(1245,1425710002177061910),(1252,6904026559683809368),(1257,13976043993483330),(1258,7261749535613498),(1262,203557),(1266,605580814634194384466454),(1268,251872878025808138563233800),(1269,7659784599299199496),(1270,30255718033),(1292,6766964745994297),(1295,1210735909372834765102637),(1327,97467),(1328,605636407068408176480790),(1337,6903389177123722254),(1356,513492424765025679099062804),(1357,24736180745),(1358,6904022703861952557),(1362,2310108438563426841),(1363,6633810580958380585),(1370,1182883711112241246253),(1456,8739491302920748),(1470,3680856595719549480),(1471,1182775448799324172329),(1472,15486488490641),(1477,4041637149800687657),(1480,13214566088735),(1487,10351839844781577),(1488,1182883606592203557950),(1492,11565304939065),(1493,2309508516455406097),(1494,605636460900289430188085),(1497,414089589669915075116831632415),(1501,7050091137651264),(1550,3066671713781576407626),(1581,605636407174237378606623),(1611,12428894231633968),(1619,4583551739885551135),(1632,8949636777934367),(1651,2069716193338273583135),(1652,1182883750150548782136),(1664,285798432734124671551967775),(1665,13238136261865001),(1668,2310106167325256223),(1671,33200091784),(1672,7049397621785145),(1674,1182883713795791287864),(1737,3898583417295807112),(1758,4618312792204933167),(1766,2310319747458951702),(1772,15349722413097),(1777,8953903051244078),(1794,10492439491008010),(1807,3898442266683994793),(1812,4618309484541668917),(1813,9021793737202345),(1814,8313700577473049),(1815,23658025513),(1818,32805857988),(1819,5912986078203381768),(1820,16386409684009),(1826,4265433515727416),(1827,34418802329),(1832,34276195990),(1837,34284602015),(1842,6904022703862214673),(1843,55937177),(1846,34423800507),(1856,67233979),(1860,17624984518709),(1861,34423797915),(1862,30255717009),(1863,14252499099281),(1864,25953123990),(1865,34421700763),(1874,15490387104401),(1889,8175856285414963),(1891,1126065607756855149608465),(1914,8315616791125549),(1921,8316176096614425),(1928,1425850945823847446),(1931,2365583970761425308180),(1937,34424875745),(1938,16038521807497),(1949,16799273904173),(1954,6697973597102125),(1958,8739012015108148),(1966,16380516686901),(1973,8386824548149807),(1984,28504848024),(1989,8597651068054036),(1992,2069175196221913965071),(1997,17486875812525),(2004,28238771871),(2009,1182883750152165175352),(2020,12806295414316),(2021,2310319750954379801),(2027,31868166800),(2030,17073757835401),(2032,28360124552),(2036,6689092541111853),(2038,16243347216443),(2044,8316455798994488),(2054,56979639),(2055,34274631341),(2061,11840981860908),(2069,31721546797),(2074,6633810580957598256),(2077,16929597502102),(2084,15418957774361),(2090,4583551040603061791),(2091,34426706108),(2101,6477986309362212),(2111,3753685426564263477),(2112,7516303142908893722),(2116,6777925769841639991),(2126,17209720673469),(2135,31326309001),(2136,4618309484539042347),(2144,30254931601),(2160,25949978257),(2163,9019311078529573),(2166,203589),(2170,17626477223095),(2176,9023998812809321),(2178,199467),(2179,9024343210295991),(2180,8741143252115576),(2181,8738942885097529),(2182,49888918),(2183,2291294143144993040529),(2184,808059146121764171745102868),(2185,13238136269205017),(2187,2861373215942148647446),(2188,5588619768545176086),(2189,25550470806),(2190,62232721),(2191,121489),(2192,16245768166084),(2193,32811088059),(2194,17626474052795),(2195,8316454725247021),(2196,25550477978),(2197,27836912270),(2198,11687544483519044),(2199,213845),(2200,1182684710162629171785),(2201,13837351070856),(2202,32936921749),(2203,41757838),(2204,6795936312805322800),(2205,8739489407330334),(2206,4474618582875257880),(2207,59085457),(2208,217929),(2209,4474620919341420601),(2211,67236577),(2212,24206461155401),(2213,32130567823),(2214,50687647),(2215,6765303649287705),(2216,13288006053552),(2217,199463),(2218,62236869),(2219,13148813598863),(2220,5516420955713332775),(2221,34426707134),(2222,49378970),(2223,10527142423055887),(2225,1409978796392204548722727),(2226,13238136269738552),(2227,8670639898856598),(2228,10281885027553317),(2229,66962136),(2230,34274623126),(2231,59093185),(2232,5840788570236004868),(2233,6732951972814991),(2234,8811376985606810),(2235,8812409389685402),(2236,151333),(2239,196431),(2240,10492233063878159),(2241,7892851209810449),(2242,20493313791503),(2243,4581790864369802280),(2244,6415121025102389),(2245,17625794050220),(2247,196473),(2249,3429213909807033909),(2250,2202018058281445919),(2251,295535712162958065967578646),(2252,6777925770109284405),(2254,13837351070865),(2255,8423450695245967),(2256,28636704409),(2257,66945719),(2258,34421700725),(2259,5912986078203382792),(2260,1182775520544474558517),(2261,217903),(2262,196399),(2264,66974398),(2265,6777925770110070825),(2266,17625670316183),(2268,10913279717174822),(2269,32808217236),(2270,7188076619407896),(2271,2310106995455191572),(2272,3608941865172476425),(2273,67224217),(2274,605636461463447560548400),(2277,4475183871451015304),(2279,59087561),(2281,5912387943879447048),(2282,13238136257932825),(2283,67224280),(2284,2898338761752725707290),(2285,6038488733444246596),(2286,6556271637200439),(2288,17625667169945),(2289,26268053304887),(2291,2069716331871365534252),(2292,13833995626641),(2293,215881),(2294,6904022703862214704),(2296,2273154701721233337481),(2297,1118157804029904973844),(2298,1876493624525753364),(2299,4618309484540616233),(2300,8670227180917398),(2302,34426678943),(2303,66940575),(2305,25144671886),(2306,25144671889),(2307,5984586550283639364),(2309,41757759),(2310,24607800974),(2311,65389185),(2312,25543128217),(2313,49888921),(2314,10351428197436934),(2315,7330398023785608),(2316,95892),(2317,65389264),(2318,16383207119558),(2320,157513921144741622433232223254),(2321,56966798),(2322,2346201994620342971534),(2323,5912986078204957192),(2324,15490524221588),(2328,34290884255),(2329,605636479688402410175502),(2330,1211282291754294011338394),(2331,1071859813390835029012),(2332,22969371630153),(2333,24206461153357),(2334,17138985554577),(2335,8353980147661466),(2336,11757088458445326),(2337,14321487286926),(2338,13449173777284155),(2339,13081841052814),(2340,25953923248),(2341,558200063828146558086152),(2342,13449243307596875),(2344,9024341599686328),(2345,13449243308651087),(2346,26268053304879),(2347,2310106995454929433),(2349,17626476151483),(2350,17626476148383),(2351,34413311660),(2352,17557083483807),(2354,605636479971939107771462),(2355,605636479688952568639001),(2357,5047131594090096648),(2359,17689952466068),(2361,2309849820167544580240),(2362,34273574554),(2363,17005708940430),(2366,14868144796296),(2367,181071),(2369,41759374),(2370,2180469699157761759817),(2371,17626477228782),(2372,66974446),(2373,34418826953),(2374,12667106699409),(2375,9024756202451128),(2378,33191962760),(2383,14868151087752),(2384,16383207118025),(2385,136759407069905817814735867137266246),(2386,6777925769841634869),(2387,310057506400483478959845398),(2388,1182775521851219415605),(2390,4088820295309897),(2391,4439367835583090838),(2392,21381065743),(2393,1021444646541232430684745),(2394,600867923232154303360559),(2395,166693),(2396,4620463861112598697),(2398,4618489684222369449),(2399,66971841),(2400,6777926182836940856),(2401,4583550357852176428),(2402,16999253881998),(2403,347185136688444667903617282582),(2404,66945723),(2405,159513),(2406,12668050395657),(2407,1483949446017396906406933),(2408,13449243307570735),(2409,520199608483262426000398),(2410,4493798608825569936),(2411,6633810992469925393),(2412,13449243307572271),(2414,997784500822728020500),(2416,14539958842326075),(2417,27025822361),(2418,609998467073489718512660),(2419,2310319753499799065),(2420,5588940276184672790),(2421,10278584881795109),(2422,8736602394259508),(2423,8741138687139960),(2424,5588725115503012377),(2425,8952248132759136),(2426,8949357888204312),(2427,605581067188650991722552),(2431,4583550497305706545),(2432,2310319747458951711),(2433,605636407174237379394619),(2436,1182775520544470100500),(2438,605581067610862919118868),(2439,8949356814462480),(2440,15350127750318),(2442,17484845740596),(2443,7330454772932113),(2444,7894102416891962),(2445,4041639699960348726),(2446,605636479231831417322551),(2447,8947295231459892),(2448,605636479971046829882385),(2449,10464713271327),(2450,26336625990217),(2451,2069319029938778826256),(2452,8953903039431220),(2453,4583551045046943798),(2454,4473633003842852895),(2455,3429218376170102313),(2457,3665026206672904),(2458,11970671011736084),(2459,17482442169998),(2460,11970669802986004),(2462,21388970456631),(2463,7332597994431112),(2464,16245226299536),(2465,14821433013735992),(2467,4583549398872554592),(2468,6556823548657215),(2469,2347210625015013240895),(2470,2292091427099271215),(2471,4620072972762512431),(2472,8316454708729381),(2473,8212346883627145),(2474,16243042310693),(2476,10915478337514015),(2478,17625805596860),(2479,8388131031955086),(2480,50689684),(2481,34410429616),(2482,59089089),(2484,14250479009434),(2485,34418825873),(2486,17556548190905),(2487,34418823825),(2489,13286388870289),(2490,4583130487890435668),(2491,14595412521561),(2492,11760047558270534),(2493,34418826897),(2494,8737289582703159),(2495,25547325073),(2496,17626474059454),(2497,4583548433706827792),(2498,4583548983462641688),(2499,11759150178277902),(2500,8424486197076111),(2501,59091649),(2502,50675348),(2503,67224277),(2504,4261370867760654),(2505,6626764646799915),(2506,25550681140),(2508,7893825779428396),(2510,10315903189158404),(2511,16792287210034),(2512,4474125997368964113),(2513,12393708110520397),(2514,4439367835580972697),(2515,6415533341962798),(2516,5048292744135714824),(2517,4041639699960327192),(2518,8740318759709848),(2519,7894102414750772),(2520,62216337),(2521,29046966427),(2523,1182883749943451882046),(2524,6626770689217063),(2525,13064903353380),(2526,2310316863661571127),(2527,4619857602818626087),(2529,12393708111568457),(2530,31328406153),(2531,4258729881167501897),(2532,65383108),(2533,2199205067248520760457),(2534,6803665794981521),(2535,26267917808238),(2536,11758256689549838),(2537,6886012574018337839),(2538,30252806801),(2539,11758256690336270),(2541,10280714513697289),(2542,9024343482921113),(2545,7892865466310696),(2546,10351839440555526),(2547,4757809466641222660),(2548,122591),(2549,2346093309130715192360),(2550,20149715357199),(2551,10492576929961482),(2552,4041147118751076368),(2553,10351222039006729),(2554,10351839440555529),(2555,7892177464099352),(2556,4582214042785185310),(2557,4758337232224129540),(2559,2346092250700852248080),(2560,1958964517782580133918),(2562,16039733698697),(2564,150281),(2565,5280754788997532676),(2566,7893140344177196),(2567,3356739743401924639),(2568,4581226814495800337),(2569,4582214040905596432),(2570,8947295231459871),(2571,4581226816919355934),(2572,3717028679704664094),(2573,3464122447018606104),(2574,3357093515296004127),(2575,4041286886624345625),(2578,66962073),(2579,8668230820126358),(2580,24206461151824),(2581,3393188342737689125),(2584,12114505257492),(2585,9020487395795119),(2586,17209720673429),(2587,9024336357843113),(2588,34421700795),(2589,9020487394746543),(2590,4257884074858010149),(2591,8316179833707045),(2592,17618138389137),(2593,9023511724126381),(2594,25140472974),(2595,4512023976262841487),(2596,11759152459977801),(2597,2309650081268142640),(2598,13449243308651070),(2599,3529349439518450420798),(2600,26267917517371),(2601,59081369),(2602,25953123993),(2603,7048439722725912),(2604,17482445840559),(2605,11968745252885012),(2606,15489707090574),(2607,1951520241139921339317270),(2609,2953787186055468833297),(2611,3104046139125815320),(2612,6633810993006549552),(2613,48062111),(2614,960764735757185739289),(2616,59089047),(2617,49114799),(2619,2292091427099270673),(2620,59088585),(2622,5769115597764587565),(2627,8811376985872538),(2638,13483184410630670),(2639,1182883606592203553806),(2640,1182883712145319820302),(2641,4263160532183048),(2642,7516303142908367898),(2643,6903811391202550810),(2645,15420849431117),(2646,14665352819350),(2647,15414406971956),(2648,9021518172430395),(2649,4474656107748732052),(2651,3898583486015310984),(2652,28368268950),(2655,1211069177261213453947433),(2656,4439367835044624022),(2658,28368253588),(2659,17069320000136),(2663,3717732370493243409),(2665,28503520408),(2666,3609645968695243281),(2668,16385489084046),(2669,1182883712145319825979),(2671,6777925770114269721),(2672,13835306907769410),(2673,96443),(2674,95917),(2675,23129522737),(2678,7048438648984080),(2683,7047336037483065),(2684,605423584435068472160303),(2687,13288005784209),(2688,25953400503),(2689,50689719),(2690,605636407174237379393055),(2691,99003),(2692,2898338761683200924186),(2693,66945711),(2696,6129159136271952404),(2697,55915125),(2698,1182775520544469838356),(2699,33350300309),(2701,4295322396969738382),(2702,8986265760117905),(2703,28504831128),(2704,27824827537),(2705,2310319747458951705),(2706,6414433824042001),(2707,3283978461921164816),(2708,6414433836384822),(2709,13449243308357151),(2710,3140074936153168926),(2712,310085877745176252185081391),(2713,6129158860989295129),(2714,4618309484540090921),(2716,4618309484541664813),(2719,2310108438563416601),(2720,16933634019990),(2721,9020142172265002),(2723,4583551325958077983),(2725,65632443),(2726,2364666753505273346104),(2728,4041637149800687641),(2732,4041357811580428824),(2734,7892863572535345),(2735,4259573485228027945),(2736,2346562597181833120280),(2739,1182883750148394479657),(2740,6803527818895021),(2742,4511425017170179215),(2743,4581578660640215071),(2744,30252570313),(2745,6803665794981545),(2746,13484426874360376),(2750,16243749903017),(2751,3393192946404974613),(2752,4041776164603192875),(2754,4618168747186743829),(2755,34287485628),(2759,4583551327031819807),(2760,15413601681439),(2763,4041640796103933471)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36721,get4 s36721 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36721 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90980dd200ccce2008b698c2c01a915805d3a3c0868c280be37f8e8d96dcb0e09f657b0a9827d95dc69a9b4656b28da2dd959c6729de65573a08f522eba36e0849af9951c0d690665433bc885594ec1729b0653723da93d94cc726168652f33ca88e35a6527a33824e08e9271948e52212a84928376523783847a77e65030aa82ca7d564f7a5796064ca824665b64f3531924209694b193be4b22058969938d37a993933d936e7ee500a83654964d3934a4da76d848a7b064db12d848677e64d37bf9e1e124a0f9931dcfe1f4a19d92cca4228e89696a4da923648da66db5a936a49aed5d0c8f65d064a323da941927d5a25df971a5c1a45f9c89731182c682182645b2a6a43d915e812099644b31a9c8990fca1297b64138a98e2e9f98afa11b593b31a8c6e64e431f2848b468a4831e32564030629ca18fde6e645563df90986a298a63bf0a197057cedf6e7ce833278f48571db88558e6c1e6061865a085613f2c28f0e845c772836cf123995cb7a23a58936ddcb636d97ad736d136736824e4b4808e5305cdb44d82565e94db725597a22818d82371a3ae2b789d65e58b46748979233ba29a886978e18b8542674495709ba71e371913636d979625592d2090824e56b9452062a95936de71e371913609b88ea289897a3608ab231a8db6514978a15384c640fa8a25e48cf673695ae01082424b45cdb06281f27fba88a2a48d4e22e8bae5e74db709b88ea2898d8231a856608e84c656b903ea289792378978e1928d4e2eb979e2528cdb09392d1335ccd67afa0f6127a0d9335ccd67be847a84f4cd711d84867b649972658cd6342862635f85921d48a4a3368aba36da50e1a79cda2f25ed743482464195cdb35f875e0d58b9620e9cda0bb81ce07689e2a1a5cdb0238449687c5fe0c39fcd336c6262658cd6342aa9635f85921d4875e8e1a16633691e2687841e1a3842645291c28ef9115687d22a2f19ed645d4cdb35f8cd61898996342aa96164875e3638cda809a3f68454cdb35f87521d7869a10ba3dd335c9961898d7e16487521d78a4a8e1a57e7368cda3359a1e8e68b5a01a83561128b960eb869a6a0a1667aea3de48a8bae48563df36390fa091908d8e6ca4a1648b6610982ee93ea3a1845c3568e649971898d7e16487521d78a4a8e18d3634ba22a29f8cf2265841e10e84328e8818a89b81da76480e28fc8cae2f1a1158edc5220a1845a7d66117845a1674698d8e46b61177ae8bda2f9a1b28598476845499735f8626164875e34d8d2e2a382061d4a22a33c8a86292a3868eda3de8a6818a1a6a26e076811e11280960388072265888e231a3f636391767b591a58fdd1ca45f91ae47a830e17f845a7f363df35f85921d4875e8e883ae1a3842e109a3f6900a4128f7965f59782464e063df7ae8bda17fa3de7e1971e84d84d683b64134d1824658864036a897828f799c58fdc592363a3f665499da5cc9eba09885222f69ed18fdc5928fd971a5c1845a7ae85fe2f6a0ed8fdc592469a3df7ae85fe0988bda7bc60d7098a0d58f2c5fe11682627a963bf09885fe1489ec58edcd7e1898d2e33ca3998e8e0261b8639b35fa3868e4d14a8e3cd8e454636f3d48e828554c9f2888566327635f36ea71d8cdc5768d04aef9098eba1c98aed8c8c2860e948df03688dd8c6ca4a33662fb00c83720a45da3768849a7b662f707a82298b0ccf236b8d2902cc6e602ca2158a2cc7213d622b33d861a34b460b107860a1d2622331c8d9640c620733c8d2587feac255661d3193a5b1828c18a912a0a1856c6e636280ad7a6de9a168615722b88aa26da499852c0cea2e610715da339829cd4e8bf88b1828c18a08b60771219f455dbc0ea5db892e6ad60533179cd9809c5920638c7a14354c380997ae3608c6a5e6a27e5e5a05251494c25e7894a09b954a5e854c328689163608c6a2aaa9b61e694c25e4974205e817e18ba23656b605389f97963608a3e72e8ada252979d809d79a36ba84a8b58cf29c7a6de9bb89d22b897a25e58d6a23a894a2d1876e2e6979e465879a8ed4cab2e68ca97fbc62e18fa2365e45fb308f94517dcc6a235c5f070639ecf31e85861435e2b9d685a11d9cdae1d95983660a7f177fc9fe99a5dc7280a8b5764c11a01f5d6b286a545742c79a88847bf28787bd72ec8f69595c8723fa5c971ecd8e9db4e372408e3571bcc7295a5c43281a6196d2e4ee35d5b3b26d8d5128bca2e3708c5e8835b37273a4a16c6cda64e65b0f3698d8e4e75b0b05c89a16bfcb4ea255afb35389b6a275ac72eb98f96a4cd8e6bd4fb314e8fb16a1cd8e5605a8389583b23f6577b27f9779536ca125365a7731f86c21454e7739d94b214a94d569bc54e15994b9697c54e15994cd68be1561f4a169649c76e71b4fd30268fd1632ca468fc577b30fa6695dbc92624c93855cec18e81d56f315fa84d557e22695294b1538cc5295254db2a5aa21141cab6141533b221887a2354fdb20e89369504fbb1a3857295e4c230c383a1) (ReplayFast.packedGroup 6 0xa24979e03288364d16893062a26e24a80e29e1c18a29281d2937c11a89b592b1fea42634e992a6886373096933564ad18a3e4818a89b80ca64a4f931bf91a524ac6fe4698f9224a8d9636191aa2659189688e4329c686d1308cec68dc492b6888f92062a26e03380d6026a42618b90664559182096918aa2a91868f19042411a3563eb8aee468a85224a891e04491924668fda0248b9a30891252bbc17228c8aed688c18a89b80ce1bf9a2264a91a57d4cd9636299c1705c25a4cb5a239098692462594b0629ca246b5943096934564ac25a4195923291851a14b81da01c91053e4c18a89b80ce1bfa42646b91a641986a209691893dbc25a4d048ab062a26e2928f6e0748596764483709699751bfe84a46b89a68e1818a89ba4261bf88aa3e4986624ea5ca20d99a5619e38628f81ea05ca4dd3e4c8aa1bf8f8246848ab1bf8e5246aa38635f89a6062a26e026a42618ba39ea3ca95a665a4a266946ff1bfa39e466818a39486fea3c91aa8e18d7e89b809a909862e928919d1bfce5246a89a61bf893aa24a78640e8152897a8951bfce5246a8a0626988ea8e18d7e909862e062a26ea29a5ca20d997e6598b461bf9866a3586b264a994a14d9a2920de8a639491aa31a89a623aa38635fa84a062a26e026a42618ba89e40f90424128ec63d7a3563fd8f0a9288bae22b88aa26e879a1ea882620d995e65e954e9ea932e1048c2e30c8f921ac80927d4844e7054f932c0995e026862e650992261786d20e983a2134a42a0c38e663e48b8d648c62ea3583aa6489a227ef84f216e8721a27cc6a18b8bae353689724e89424669dc64646893062a26e035a38635fa84aa2991ae462915631aa1d19e1e14a07a820618a8095926e7862ee8f9e3d48e82926a89121cc97a317a79234988721e267033da8f524655b4b9c09b49a13cb5aa13688b365864e261686b111808a114685f080a375a16cd7e8e1684f290881da11c8c62f36843a10866219995a9a10d59219e9735a0dd2ce3608d8e4468e524b168134a896de0918252561a426508680fa03866619e8672564a29a5c4680f5b992ce5e09736091865656aa29a5c768072be82958b1cb2e2dc83828b14af78a9a20a1c38af68c067fb0bb87ee2d967f30ba8b659fbe0067e0837e75d67db3628c6a35367c3872a0160e09f8d08cc6ca0358d7a2a18a8e23989ee08c50871538c6a3628c52421626701ca2659efcc5215690853f7cb4a3f7638b243a3899eccb4631165c3582876e58560a307482e60755fef2a79085736c18a08846af02a86ad6c1ce3608557a746291ee48091f23e0845e47e57a30fe84064ac579f1b2a4255e5d28600e9389016cf1e37e80595e2c1ea43754c32d393b1403dae61db9ab93fccba24468b4e6c14dcb07a80dd36dc8b620f4cdb31aa331255c21aab648575e986ab1aa94522558cda9b5a3ae4b48a3a21597a9336c9561aa945236d97aa28e8dca7468cda44d4db71aa94523719cd9255c6aa5148e525ea94c24b48857093823644d8db656b46ab1aa8e525ea46ab21586aa4b448579ea94c11aac6aa5e38a3e8eba8a644d8dae5eb864a14d8d7e2b68c6e2159796250a39e090979e5e695ae928809a828485710489565e88a0623a8b468b2a38a674900e5e78a562988ef224e88565e646ab39497aa28fa8a644d86aa8e79d1a3fc97964b4978a01390fd1aace525ea94c24b48a3e8eb8d7e39497aa0638dae8b797ae44d8c6a255978a5e890fe2818b4a158824232995ae1aa900a7fba5c25e44ff328fa3ae35f8ada23a8e525eaa39e746893a5e592d25e78a1a2d1879a1f7a3d63fc8dae8b797ae44d8bae1048c315e2d78aa1297ad5e2e5c65e58a1a0638a3e15f81d605481da00f92d23628412255892e2d197a2a51979a2b6893a5e7978a153a38921fc87e1e2678304782219a8e7829aaa6a27ea67837a19ef20cb9e5d9dbc53a01181b59dae1427bf82a67e3539331a9392a9542bb0b482ba790675b1238cd59cdc4ba7a8672f9cb848212b9ea59cbdec6125a0c5969c79a24080a6969655f01a81be957412707081259b8c0169f9a2f209e41270b9812601d431f3638c6a0c7450b06385098a8c5768a866d337087519b3c5428b266c30d884f59adc69a1d266af107875d9a2c1eaa8f6677116a94e8f148b326d88b199ac8ea2b86663026a4a1993c1ea2aca2d636b89c627489d694ba26d989c3ee9a6661b8db8f9d1aac6aa9096617064a219982ccf607ba60954ec63e364851e54ea3c5983cdc283e9efe11e8592850660b8bba22997ee1c67bfa5f70cda015962e58a35e65f3064822597bc13a0ec88c603862bf8afa30135dcc7635d65cb35683b62f365bf21387ce1dc5efb0c88b951fac7ea2da5ebf25f8c616a4da923678d9a3609af1786e7da09f5df71cc84510d4c3521155a0325c9a0176cddb296f9e1a12e848677d5db376c848a7be849a7a9448b12284be7af5db37679da61239db1786e5be77b849678665bf13084b6124a0f5915c076)) (q (ReplayFast.packedGroup 6 0x8b88cba28899aa368a29a8d18c4e43f851a35f8ae266d88ea31499be2ab817e36098122d480521ef8e269d459bf28895d656f8c6a2d4805237a8ca166dcd7e9c78d8261059ab368a34632e8d7e2b79f51368cc4e16a8cba44d8da235fa3864524cbb35f8cba44d99aa51da38666d984633c800a66f59ab3138cba06685a932ecd7e15d947632e984608f99a932ec57651d8cba60ca6f67054cbb51d97c28d1984e8ba8bae32e62eb7059475728c2364bc4cbb9b7a71e9b5980e60f9ca260841b732e81b5705d2f208d99ab8a695d140be3869494c4f3139c168ba8572160913666a902e8dc8d8a98595d58dce61657459ab3139c168ba857215f858244d99aa40b823a51e59ab44d8d8a66a62eb8baa85a7054fbf18c8fbd8bae2ea9079c158cbc45a8cb62eb7058d7e9c79e29717cd9e8ba5c174529c163138d7e33c8d6e31fa362717913636885a290999bd705dc5e44d99b61659c164255c5f313858e35ca2e1313cd7e7178c4e16299a68b886a28c6d096432823e45262e37d4984e36398457d4cd9a9614c4f7d49c5e35f8c4e44d9c5e15f8d9e44d94768b8a2eb364984d8b8c6c6665613b66594757d4dc5e44d914a368914d717c596425858e3949c5d740cda64525ca30588929717d136705c256452580b60288fa8f3580b60288f25ff5b07095947966fc24a57459b766d984e368984966dcd8a365984566ac23a51d59a79c784cd665c23a574597f37f8e71237c8de03947f322087f165ee2ea025405b00a801a2c487ce96f80f6016592b025886e84e4fdb04c9d920ec992a3f68095008c0228b8594b06f807564ac3aa91559230d796f304e844d0d4c73e0ba8351464c06620d4fc306396f13dbc5fa8ec4f4336aa51d3c1ca4231e858295c47772c8877695b82653a4cd9e02b4aa31e6839d283cc5ea69492b9c09dc5242e4ea2a3a4c1240c0ca9064897367803920dca4a28345870618c7219d9b05139c6fe09c91a5138c79a24088ad0e7cbba91942731619192242979e455890a5e7a3fe09c8fc23db8f422a8883605c892a062a26e026a42618b918a46880e2461918225c89fe648808a44983d60c385fa1c88ef63bf8f063a48eda3eb839e0e885caa14889613984e23c9490b24291ad3f0c90a6524f6f242818a3db9ca23f04f6f3699189242c92a062a26e909890a3db80ea64a5953986a851650ccee98e592b4628f7f1a680e13dbc90a16186fe062a4263df89fe419918a464a33a01aa3f6a2a851a16487c61cc918646a91068f79c5e1f0490b3d08f6e23c890a4198f93023919922cca6222c4f6f3658f42062a26e026a4263dfa8523e7a36e2ee8f6e4554f7f20d81724684f6f1b9862e1ac8a9627f8d3a3db8cee4614f4324a919d161c92a161919d283c5960764587062a26e026a42618b8a0e3df8d963d08586462a4261a6899661c45872838f7e3658f9235f88fa1e68836054818a89b809a2ee858622b8ce633b8f568979dfe30f9d0234a862664f4f7f3df91ad3f0c6fe265a3de67245873e48a0e23e879a20d8152062a26e026a42618b8d963d08bba22b8f563d7a25e4109dfe3548c3e3198c7216199728a69935161cd7e265a31a161991d3e4ca0e3df883605c818a89b809a909862e66f8d963d0996a26599b9283c8fa20d8172283a8524684a0f3df818a89b809a909862e3e78f523a0a7a22988a0e9e991ad283e426062a26e3df8f920268f9e3d4a7a22948a6223e8a0e18b91561b98f6d3e4c09a3e78f529e88a52298879a23e88ae283862e2ed8f921a68f6d3e4ca52298985a61da29a40c8c726144f7f23e879a20d8172062a26e026a4261a8979e3df8f9265a985aa148f9e3d48bb622b4f933df979e8ff827223e883605c818a89b809a909862e3e4808a455918246191a2449a85217e83d60c38f9e3ed8e923b68f0a0e785ca13587213e4d79e3f04f7f369a4261a891893dbe8d646091ae888918920de71a20d91893d0cd8628488fa3e4a7a23d48f5e3e790422b38a56a26483720d892a1bf818a89b809a909862e3d0979ea3586b2032a9663db99426714f6f7d48f7e3dba37270588fa3e4a7a23d79042096a8a24c94f932848c6a2988a5240c4f7f7d499aa670933e661993265489021e685368f190424128f5e3c288a6a31882a5ef80926664f4320d892a1bf818a89b809a909862e3d09f523e48fc20238f7e66a99c261b99866668c6a2ee879a20aa0a53dfe42618b86fe24a9f523e0992a062a26e02689fe3df99ae66799966624f7f2a589fe24a818a89b809a909862e31a997a664997e244903233b8f7d65ed97a618985e665c8f29eba4fe9d1597b926a88a65e592b66599ba66d99a661a8c6a2614fc324a818a038a26d3e4c92a0628fc289b4f433e48f4224a818a89b81ea3f0998e096932e023811a7f099293f0e3d20384f439098f421b191ad3d0cf9224a818a89b80e207a818a89b883624a808e0468fc27f0992a66c99ca6688f4266f592b2af8cf2a4348373e4992a062a26e) (ReplayFast.packedGroup 6 0x5718bae5d08fde26e90fe97195b697495b11bfcc6a181818a619a26e02686fe94d854e3369829327c6064b992de4bd92f24ba889618fa4a249c809a9414b8340f8f8a1bf854e3364b4303286d113dc18a171409f027946236891362d0809e13d97fe5188da244d8606746a6d64b089d628e980660385663a495be852980236b98122eb8b8240f8f8a33697b12e0e7daa28862e88d97e52dec6ca9bf44f70279462368913613d8b4309392e11e9c0d690144f70278e5260388422b0860600e95be993981231a94623689136159a14a60097b213d88560fb864e874a4a240f9042412809a3e28ff63c2a26e8bd8c9ea3487220648c3e2df85f289186d113dc09e518860690289025f9aa465f3409f3688b7a8e78a3644da27ea3c946a48e84122b688ea42694662b08606394a2d651d947a00e8c6a2eb93ee13d903e4108f8a3b18f5e3fda70e4018c32a34954e02680aa02789ba26a87a62d08b8289ba2f6064862e5168536844a28a3f884f12dee39e28d8da244d8ac289fa8f22b688ea394a2d609380b91eac3b20eba2f513dc6063508d4e8748cee18b864a21594be5f2a8d656e40bb18192e64ba92f24bd803a31a8bae49c80ba3a0a36e353809a18ba2f502ed2f631a9136159882a1818ef64028f3a3faa9be3278c3e02e8a563398cee4b7861a60e40bb30f8b422cf91364bd8bae181954e49c8c6a20a905e9e7a4ca40f904226e87aa3b18f5e9c3809a89ba2f6064862e4b684f613c8c3a02e8b7e301a9c21c88e6617c8292891835e1b440bb2eb882aa3483ee8be8e6639c8f8637f80ba2de4e038bca7b5368e56a44e4b532b086065198e3200e9475181ceee3688b5240b8d7e2b78605368ceee35fa71e3808b5240ba3862b88e2666a984260d894a24e92f6368804aa5181625f159ab3608b51389cb5240b8e25380dc5e66a8e01717ceee35fa66966acb523608eee35f99aa9c7879a2d4902e4bd98429b58da22d1a8da5f159ab08d804a1e68b5228699aa3d6a3d68d359ab1e68b5240b99aa36095d566acd7e3bba3ae2758b52321902e2b0a21a89b809a22b8bb6215869a7179135380cb5240b9fb23894da32d4902e3684b537888eee35f9c8e66a902e7179e2266a94763bb8d7e40b984e44da3ae7d48ade27588ea6039d225fd8cee71b92f2012902e78899aa6138d7e3bba3ae2759d225fd8cee2b08b528a6a21a89b87ae5f7862e1a6809a0f38c72380885571bc8ea2b0a14a254a6e660c98222159c6e8a697dd380cbb20458d523a08e01788d9aa78845870298585788d5d240b984e3bb8d9244da8a651d9f527889ca360889527285e2340b984e35f8eee3649136a2994762d48842189a4be1d497f618b81e6728902e6138d9244d8b523bb87aea29947605f8ac235fa6f610b9832788885538dce368e660cf5f5854251a5fb3a168eed7d4ceee35f8ae140bceee40b9136a858cf235fa3ae18989d22b88d2e4048b9624e8bc9705d5d22d195bd40bceee66a8d7e8e1902e8eba27e274902a4049c163ff83ae02c8b522d782fa2d496c21c7a071705e6f62f2502f3bb8d7e33c8ab240ba3ae99381ea2718a9221b8ae140bceee35f902d66ae41e3bb4e1f280876e23b879a3874eef3bb99aa4529c162659f5244d5f5b03a809578fc80625a5d5b0a185229979e3e7d6872a1219f6d1d6c68e1d64fb30608fb13bbceee4525b073afa2313bbceee44d9c163659b053bbc6263bb52ef19c865e5e44eef705a38e2d48d7e1d4875e3bb9c1661294725ef92ee215869a10ba83e57352ef51c85260608c7218b8bb27568fb213c90fe116843e5fc92ee1a1a319756c62e3b1903e3548ceea7197f13bbceee7059d5a36397e13bbdd5a3bb9c167ec8d8e5755fb32d486921405d5b3bb97da8a695cd3bbd14a705823e3bb5d0309192d5705dd0244d9c1626599a9705d14a74091369649f72a85a3462d48d7e70595ae56c95b656e93ee11685261898aca094875e833927204ba3727565c174529d0244daa16705a3927ec5c178d19c158e4dd0244d914a9648b5235f86261d7823e091945e48e843e515a3b643f638309190598dcdfca0df9f598c6c23657362eb0ae9c817d8c45a148a0cd7d1e52644d5f337d29d4e0df9fa96efd7be6ef945566dc28666d50270a18c4f7cc9f4a16e9f452d4cb52313859244d9f62a129d01313cd7e2d49f623948cf2313857a002a81a44d4c4f3138b527d8859a4098e528c662e34259c1308f90c96efc23e56c5ba77049ba60ab9bbd7d8cd7e8e4a28e2d45f533659151705c23e5164eef363947907cccf61a181f218485e92d4ceee2d4914966fc2464bc59b71959f6166ad14a3bbcd9a4534e4751681864fb4b5335f8b52313a3861694da33609825181cd82604425f43f876e86586063bb8e46368a382014825d368c76e74381360204cbb1db9d0d2d4cda215da34632e8b52389cd8251e4b53368a34632e8b5236097c52d4ccba35f8da2189a3462d481520818a8e34a9e467d44b53368a346))) (q (q (ReplayFast.packedGroup 6 0x39186061d985c638d824e51e945e2d1864a68a4e4714c853651d4e37093947537ccc7231b984d323caa244a4b5336ba6d699346ff2efa511191cc5e34a425f1bf8e522a88ac2181825e56d97de02b8dc69b5803a5f4425f1bf8e520278aa21818b52323825e51da8a6a128a3e9ea91366138ada6088646252a77a60c425f02787ba3948ac2066823a44d8dc69bd86269c78ae29b598321e1983e75288ea608879a2da96c2a36825d323c09e2b0860602b8dc6a29a6f69c78ae29b588ea31b8a1a2d18c8e51a946e6809465323cb460618aae1818c8e605981a1e68e71323c60600e4b53394809e18195d231b8b5244d8dc6a29a71e9b58df24fb4b5339495d231b809e18185368b2900a2d493ee32395d636ba71e9b58df3572954a5704c8f060860631b85368b2900a3a08f52286864a3bb8e6e874a8be2e695c656b87963234b533a08f5239495d2027a84a28f95d62b68e6e25295c51bfc09e1ee8e522a886062d4a8a6a128a3e44d8ada1bf824257495b65759c16286853619299d233b8a6e56e46ff23a8ac218192f249c92da4bda61e14da2ca1bf900a24ea5564ba4b532a88e520278ac2181a52644d8dc68eba71e2b889fa2d492f249c923a1bf92da41f8c6e1508aae05f893a2d18972953879a4ba4b53371a3ae27e89c62b88e520278ab237c94764fb945a3918c6e2d4893a982946a51780a638d4df32b8a3ae27ea71e027804a08d95d257295b631b818225c95d223a87ba1819c16552a496570893a571464719186525f84aa32a8915236b8cf2002a34644d8df22b08f3a2158606401a6d69bd809e01095c236895c5401caa2454a84a36b8cf2002a3467d14fe332187ba2d18b5e82e4df33f8a3fe37c4fe337ca346a129136394a1393cecffea358df23ce91363ff8606575804209092f53cecffe1818dc6a298e32189868e51e809e95a8fba1d596c243f8b6a10b80520209d2937cce526134aa337c8aa139bc79a23f8bae9bca79d37cce6e1818df23ce8fe244d8dc638c86268eb868e2d48ae202794761d589fa1d4a6d624e8b460f3851a48ea38a51a4fe339b8f3a37c820a9498e5285694753cecfe23948df208d823a44d8dc6189a6d63ce92f13f8ce5237c8ac208d823a1bf913610b8dc6189a87537ce8d639b8fe22898df256e8cee5728e5257493ee02787ba70595b231a809e28786061568c529549f665708b9a2eb8b265714df31868df13f8e8d639495d231a8e6e4fb809e181a2de44d85668b2900a3a0a8a2a3995b939bc606a2991362698e52a35809e3f895b2574854e31a8a1a8b2900a3a0a8a256e861a07ba43239b815257290864d58c5229595c27d9893aa0c4fe3394a8a63f8900602787ba3948a3e5b0a8a644d86520638606146902e90c81d241780ae2868c2609092dd417d1362e782424bc502f02787ba5b089a62da88ea0638a3e2ac86060548172070905e02ba7aa1e1902d417d0fe1158f9540bd83e608876e8fa9c3a875879613f89f5401c09e1ee96c20638a3e181a34207581da054803e01f80ae9ea983e99998213f8ca3e063857e07697020278e522698ac2a5c973a3198fe240b893a401502f372914e1ee8d3a2d791424168bc27634fe32698e52a298fe1401c606453803a44f4fe344d86520278ab22b086063e18ce6351903e8f58fe209086fd3f8c03e23a893a4539142286a44d3e1ca9221b80952a8caa23e18e524534f872b088563e19136371a8a68a693ee0278ae219e8b5223a8952a3b92393e1cac22158f863f8923a3d8809d3f8cac221589a623a8eaa0274f8719386e6321860689f809e02b8f865c089a643f96c223a86153e1d3ee3aaa14a23f94693d8c92e3aa4aa33d88e522a899960278ac2215864e1818bb23bb4f632a88ac22159136371819a181809e394a71e2b8862637c8f6257497f660f97c2058a4aa40ea25e7719ca13d8e71e3ce8c6a18195b257295ba1568cda8c7a5a13cecc6a2b8a71e0278aaa2b0860605f823600e8f620548f863ce907e9b598193e1d2d69b597b53d8c6060818a8e34b888693497b53cecc5215687bd2a8c19289b8ac22158aa223aa4362ec86060278ae224b88fe37191361938eee4bca14a60c4eef31a8566abaa7d92a8c09a2b088562ec8d3a1818de23948aa244d8dc61a48ae2a11a1e280f837a7e74aa30278606093864e3aa97f64bc8cee8528aa260c4eab193a6253a8cea23894e7325c93c9389c1821168ea937fcc5231b852a7104da31e688ee0fb8bb681a8f624014c9f3a08f522eb890e6be4b8301c883526ec3b2113409f29b809d1bfc6064b9803a4bc409f027a8a644e809ea12a27e44da39e2b08606394a8f232782421bf97ea57098226099866a288b8260646ffa3c8e5218186fe5fe97f656e97ee062a42689b862e99846ff2b0a39e44d8e52a3c8c9e28f8ada23aa8f2394913618186fe61395d260c863e33b818a2eba26e352809aa4e46ff44d915228f8ada23aa8f21818c6aa28863e40f90423e28ec63fd86fe) (ReplayFast.packedGroup 6 0x3518d821a4987ea29948e1e9985d351c69a06d8e3295a98dd06dc69a1a8917e1a686923518d823f88c7235f850633b8aaa3df8a0225ca71618b8e52a2994a22b8818206d893a6b1a44263e41b71a68d821aa931a528804a0608d7e63aa71a18980960549c569be81b53f8ce526244d473df85061aa86921a6862e3f892fe24b8a021ee8e52a298dc662494822b889e62d1804a40f8f8a8f599268e9988224e8d453f8c5068f1903e3e28c7218b8fe21e9a6ce38c869a61c4fe3141a3c640f8f8a31c86921a68fe28b2a8a69d34fe3a298e525284f7f9c5869a45c4f3b2bb94a1141cdc61a186921a6987a1a898b21aa930218ba71e629a3ae25c8c7227189fa28f8a3a28d948662b989a060804a36085422d1892e92599d255298a2339989e07a850506dca0206d9dc53bbdcb23aac0fa7134ea39c7a9a539cd8a6391c69a1a1869261ea71a0548dfe6154e0f3188d35270c9c25204a17285931d323c2525214a1709494a5270c2524bf48fb1e982524be48ef1a691751aac8fa1aa86921a686a2270989632399120608c6e288a14a8b78dc663f8a36289a6d62a998e264288ee63b49c31aa869a270917523bc8ee1e689722a7876e3838ef289649c32858d7e9b5a6de9c7a14a23e86921a68e528b789fa2aa8d8262498de63a98fa641818231c879a91c89722704a1723e86aa1a186921a68a1661e98aa31c8e528b78dc662b8a36289a6d662698a6552989d285c8fa1aa86921a6862e2858e323914a1723e86aa1a4869a18b8a16391d88e37cc7a661b4a178528cee23e86921a686a22f38a161a8869a2f3869262498fa6b1a2de3719c4627e8a36933879a6374a1718ba89a40f90423e28f5e371a6de9b58d4628598828ea98cd351d8868ea98d1285ca222eba47261f8542681a17666996d523ec6aa23e86861a686a252194a6527a14a5258e528b78dc65288a369b58ae25238d8252488eaa6d46ab23e869a4278df21a1869a1a88a161aa8d4661d98568f1808e41198623eba475351c6a21a6917e1a6868637c86aa18b87a645746ab1898d7e37c86aa1d78d9a363869a1a899161638d451aacdf210f843a1aa4df31a4869a45648fb37c86861a4869a1a8917e456915e45588fa45e8a0639148fb1a691561a1915e1a4915a062825e1648a4a44088fa7d881da04aa26d391cd828f1a31e5384e370ad9f8d37cc69a2bb9171351c08a1aa4c8f6458e5264448fb062a33a1a68b52a2988fa63698f623b808e63948fb062869a8ce8b5245988fa45b4b53062aa411c9dc660ac9e411aac6861a686aa440915e1c9a3ca45547271c9a0d64554b270989ea12a8c9fe40c49872d2890690f46ab7dc80b9171e11a85a84d67e6425f062919102ed15202e9136027860629ba29a870808e097912a31c85c6062914a44b913e4258cee2a6891a2859031171cc72027aa424508606452913e2619121097d2ee44a40bb02e862e18f864e29ba6fe5e440bb29b808e26a80ba09786aa33b85c62a6891a2a882565164aa38888a1642546ab095945d171c6065ed94661e997d1097ca6e240819289baa4202686aa171825d02eca6e1b9818a89ba426a90809a03286d21348b262a880ba31a97ea5fba88a5e44b270629ecd2a8d822171983126ac09e45248f32418bae65448a719787a731c8ea28f146ab0959465171c60623c85c63d48f5e3e790429d189ae2618d4633b9791171c82a23c8a9a181a70e2298bba26a89b6981979102ec60633ba89a4118fae284913e181a74623c80ba450425f095946902eea420649129027caa20978c8e02e808e3948b5237c809e8528ac21aa8dc644d87a6171864a61347a718185368b2900a3a087a62158e4687488fe60d47a790280ca181a2ca4028ebe941a6fe18b87a651e97fa38997c51aacb52394809e852a3868eb8ae227589fa38d8b261aa80ca89b4e3790585c52c9c8ea39191367488b2638d9151391c6063aa9212368983538dcb4618187c28338542a6d94652c9c6065fb97fa95997e91e9ca1a181a2ca2d1900a6748f523a08cee39b97ed1d9d0423d79195171c60661398329de982113dcb4667440bb0978c8e1718e5236b80ba41691524538dc644d84e6147818a89b864a0278a1a18184122d18f628e299d21aa8cee13d80d65fb40bb0278dc644d8dae394860602e876609392f24bd864a3bb8b9a2eb8b264ba4767391809e181923a51d947a286864a1048b463d8a38a1d940bb3948dc644d8e460278dae2b0860602e923a51d947a5198a1a1928b463d8a77a1d9d9d21aa946a33b80d6901945d02ed1363918606287824e4bc92f64b9864a2d18eee24599d22ec80ba33b92d21e992dd171caa20978c8e17191360258ae224ea2de275a26e3dfa219171dc8e39486061b985c648e92f2060809e9c78ae241f89722d1876624e92ea2a9879a4f247678eb89d6886a26e2b88ade257a64e92f80d61b445c77238e52171824e51d8ac221583ea02786e6181844e3f845c78eb89fa275809e3949c8e)) (q (ReplayFast.packedGroup 6 0x6f842971ee87d21f59bde4c49be10a3c02a03c805d003c6063469bf5000c46600084d66f340030a5846a6f780263968df63928e2e8a980020a9851a1449bd616c870a0039b7600ba7e60a28b2e6fb846e6e083726f2872a0d3844e03a813a0a3446f6dd9bde11b866215b9bc9198db762a083ce0bd86628cf88c62f3a4ea04192a9198db766f789da2719be220487ce04392b511bc0ea048828f01787ce6f8400f1c286626f2800e0dc8aea0469b81003c28e0a28afa003846e6f34aeb27789e20dc83766e09bee03888c61439be204490691c2c35e0a3828a2cb80326fb83b66e046631ca834e04c82ee110835e0eb828e2cb9bed16cc9de2789be62caa42a9f9828e00c9b760d79b82046850e44282fa15bc72a0d3844d144c2963958ed60a9897a1c2851215b9b8e0668175144c70a355446b3968df60a9897a1449be211a9be69e2878e6dd87ba005802e06b8061144c97a220879111ac97a0dbe2aa3009be90a5c2a625e829625e836d000c97a000836f2c88b166f7a2aa6fa40030008e6639384660a9897a0a5e57a09d80260079bde6e3a2aa60482026f540031199bda13682a625e836e38b8e4a000a42a0a59be62baa57a00980166f7a78a6dd40030a9897a000802e95ea5b66dd8b226f9a78a6f7446711e9bcd0dbdbda13682a62a08a7e29e836e0a3a7e60d783926dd9b824d58b190dbc4666f59bda13689de14689e214482a62a08a7e29e8afa6f3846e8ac800e0a2836e19986361989bca11a874235b935658f446b2a089e20899629119dbda13682a61279bce16c846611a800ea0158130d283326fa49cb27189c9015c23a0155807158854e56257fb15797095fbc97a2a448fb0549dc513ec4fa13f88f9335ccd6248891a4eb4cd74e889326c048cb2ad89da2328a91129c4a69cb8cd5129e75a12957eb2cba6e12dccb720e083155f8c06224b80555f4cc7a31d86dd5f3c4120fb93155f1c7ca51b57b706da4253a3c38e3a3401b006a13d20bcd9a20b56c336796c1572cd8257254bf1e694bd51bc02651b577b360a4a5387ca9e387477700987753a4c6e63a4448b12d8489315c4963155753364a1d1391ca9a391548f2c8948d516c32e516573b1cd99a52c6c11a03640232c680215bfcdc281443db0fa83da44d4a7729da981557e11255753d328793d13fecd823fe56db2a79d095b5cd8272e56c315896fd572c8f6a6d554f31aa8bd538c34aa1554bf2809c851f6cd9a1f654a7278a971526ca9e96e549728194e150cd75250c48631948861523c0261de4d43350a2fe138548735c869e455548300e962151ec5761d2546f2c8a73a099546b2c58279516c3660219c094f2c4921269f2d4dddcea7388bda73953572af8a9227882254bbe37a498892255452eb2c5a7b54b9d4268c192a5355c1a615b42331b28bbe0359b4a08c8d5696252c31648a4a93e5193a1680ad45bc9d240451673d6903e39b514b2ee864e353514392e89f28b6513f2eb8d92353460f1a0860e9e6513b15e867e184a6d1426cb4e8e945cf31d85cd421cc6a41750331979031417ca1233b8d86a98502f1a8a421401e0027ed833e79947a736087a53f8c18a8ce4ddb3648dd93dfc1824f24f6f0329cd93cec6363db4e730799375391c9fe898499b266a73e12084967684b438868b4289b475b15e875938ee09616ea059129ccd6129a7369cb44a733584a69cb4e237a8a0420c99fc937ccfae9d148af390904a38e8f5e2eb866a6ce88ad376c63e29c4c8f026839d29cccee2eb8d49285c6c68d849c307b86d5266e73e7c5847e1249ed923eca7e29c89f523bd91218d9aa11e9cd9a5e046ab85c847684845072e6aa3506dc50606d88ee1aa86861a4869a1a8862e2bb88fa62398aa644986e5278d821e948fb3668a169d389c223e8c8e4c048fb2848cee2798e1a674904630f8b463eba47623e9492266948d23bc50606d86aa1a688ee643931a0948f3923bc1b61a686a23708c5e189917e45d8d8e7449155141c5061a686a245f450714188ee36386aa1a186921a6862e3769856614986a4be8cee31c89fe9904ddb1a686aa4188dda1a686921898d8e9c6815237c8f9e3e88e82897a3c6622989277f8c3e3709d1137cc932a149171376c69a1a486861aa8626363862e4c0987a62998ae24c8c7227f8a96370a85240c8fa2339a25e9c68d2a351c1525de48ef06d88ed141c1b61a186921a6862e3608d461418dda6238df262a4ddb1aa8dda094907d376cc6a36086aa1a4869a18b8a963918cee279903271e903a40f88ea24c930a8978f8a38892fe889897606085429c68b3a054a58e26245071a681b63518d821a1850639c98a9351ca122819901141c62e36089e640f8f8a31a81b61a4869a1419902622949a681818a5b6858a89998d6139852a376450718b8d82279903e3e286aa1a4869a14192fe53892f9141c62e36089e64118fae40f8f8a06d86921a68d46a148505351c932141d88e538986d06de56a18b850606d86a21a698e2) (ReplayFast.packedGroup 6 0xc8801e0529be62c384c20a08e5a3c6805605b82966f780221f281366f8416f05a8132015416b01580026f4816a6f782960b9816d0a5c14a6f9805625e9bca1e387f63069be105bc0560529be625e807e1fd836e6f8416b0038322007814a6f98b0e13082823958e12260816a0519bcd052c05600383220009bd225e82f29e29bde0098b2205282966e385b26fc898213082823968f1a37780221ee8082066816d0a5c05625e800211b9bd109dca82081414b022800d015c0566f89b760529b8203d802a00582761ee834ea05866109dc00e0159be26dd814a6e080f600a832209d9bde1f382968c2427725e878d052c7d26f2811e6dd814a1f49bca6ee82aa09d80161988e4a8a985120009bd20ba845109dc0566f887d26f280026f4814a0ba9b760038a7e27787321d1843a6fd8d6e042a835015c7d26f280026f4814a0ba82766dd80162a08a7e277805604ba2e66ee9bda0aa8662392a2a614484521d1873e35b85eaa03a811015c7d26f282766dd800e0009bd22a08a7e27789e26e080561cc874610e82226f69bf635b80ee084929e3639295015db7605287d26f280026f482ea0d484520d380550d4c7d204e9bc9052db766f9814a6f987d26f2800e2069be21c49bee2f58351206c7d26f2896e00347136f987126dd881a03b9b81206dbe61c480ea6dd82da09d881a9c447136dd80160b686623968df61c4814a6dd47d36dd87d26dd80160b28662395900227687ba0528afa6f949db6dd82ca00586623968df60a39b8209d8122206a7126dd80160b28662392a2a62ba481b00383222cc42776dd82762c79be605282fe6dd82766f287d200582ca1988e5a37d828e6e0881a04881064ad481b09d9bca6dd8b1e1f4897a27689c625387922064b1f6f28b1e2cd4aeb2ba9bed2cdc2ca00586623968df66ee802e041805d2ccc842220946e6f74b1f1ee9bca00582ca1988e564008afb0009bd22d78c863319bce3159bf12badbba0ddc3765cf47d325e9be21f487ba1f3878e6f747d304380160b286623968df61c4c05e00b9bb909ddb7600380026f4871209d829e0ba841a10d9be66ee802e1f49be225bcc020d447d31f480161988e5a37d800e0d59bea0528a8229f8a7a0178bd603b9bee6e088c6972935603947d30039bf62ff83511c4c9c61d1a3ad09ddb7609d84520a580570058a8227886623928e5a8a98df61449b82088802a03b926e01592b1198c00e0c880026f4827a2c78b0e6fc85b26f945130d783b26fba7ea6ee43530d59be90d3db760a5c2aa6ee4277271813a2b6414b25e8295003c0026f4800e0d49bba0ba9be61c49b760528b1e005866209d827e392a2a63c3835e3968df600b85120d3844d0d4c7126dd801619885120528b1e30f800e29f897a0d49bd634c84ba8aa827e1159bde39680ea04e811e37d9be26e087ce9fd43530d486621c49b7600585120528b1e00380026f48d1e09d9bea09f8e4a396a2a637d87d26ee434f03a813a0d3805d1f4c02e1f49be63328b6a11587ba03a805d1f4cc023c399226f84713144800e0009bd20b9870b04c8455198c29e144800e1159bba0aa81326dd456f0ab9bb911bc1c205d43530528c3e29f8d2611b870a198856e6f59bf6144814a30f800e0009bd227789c66a48cd20ba835211187126fb87d204f812e6dd9b820528b1e6f39bba12582aa78647d36fb9bf62fc9be11c4cb969fc9d1e2f0470b6fd85120528b1e30f800e0009bd229f89de35a8d6e0eb9bce1258d2611b84460a782ea09f9be63958c8a4008c55198c9c68eb401b1f4801915bc14a30f8a7e17c8d29144c14a30f800e0009bd229f87461cf8d29052dbf225e8c6239480026f49bf225e8c622a0814a164aa3d052c00e05280026f49bf216c9be625e8c6232f9bf6348a2aa144856e0b9845515bdbde6f989da2719b7620687d215b9986369995d15bc56e6f5451304e8c126f8414b6fc800e0009bd227689e2271814a6049bd61cf82026e3851216c9be66f38492198813a04c9be22079b7607487d606894b5198ca82278a4f608984e689ba4f20ea81a211082e66dd45b325e8cc631845132718d1a8eb414b6fc80026f486066fd8cbe25e8c61003dbca144814a6fc8d226fa8342003414b6f2814a0d09bea16c827611b8b1e144827e395900225ea2aa6f782026e389823168c3a6f3414b0009bd21819bf609d870a0528cca6f942771259bcd052dbca16c90fe0009bd22c7827639286621c29be60bc9b766ee814a6f489e227181d27a6470b6f286066fd851234786ef3019be9198c20214445b30a89bb9144c5126f982ce6f5833e25e80026f490fe133871244d456f1219bcd144dbd60cf86066fd80026f4897a3329bba0a890fe0bc84ce6dd91361bb9bda1449bee0dd973e3998e4e8b48c626fc4513356809e373414b8a990fe1819bd26dc896e25e84d215fa7e651597ba5f09bce2cd8b32282a412052a54d000c0026ee446f25e80268aa9bdd11ac0ee017446704b84510d3c7d6)))) (q (q (q (ReplayFast.packedGroup 6 0xc9a0654b9d2e67e9833e79652e70cc832a7a04913602982e605891260052a34a8aa8e57c86665ae52b72a9a101417d2b64179dd54adeafe417d05e128847e811505f77684767744f173c59d990dcc3727cf43d309883d1390d05e39052b32eca0214a8ea8e595516f3149505390ce427a0510b363a4751daccee0c386661daa5a10cbc3260cb9f25417e87e796832e7b44f1738b832e76b45b394885b276d42df3c582de77c4f1711e847e76a4f0f0cd9de1390e87a7e94e2f7739dbe0d09d95332c82a52647a700787491cac01e43f469745ba3ad19bc04a56545e300e9119007ea0e007436f1e99119007c43210e905610c843a178873a1ca83ce107801e38b836e19b824610c911519bc4321ca90c50dbc66e8e193ea38c8ade4468dee2da9596020855a0db466f18b82368e1942e5088e322b780a244694369c8892e9a6866e1a58cc938bd2a6562823609194268e19705384e71e8e181751cac5e21ce8e2e8e18e2e38485e206d86a21a486861ce862e10e84320f38f0e1ca97360248ade38c972a5c9911a248a6991cac5e21ce8e2e9c78e1206d86a21a4872a007841e10e84320248ade8eb8e321e18b6a02089d62b8911a89ba8460d5a3127ae9ff24dd8bb22f69a2e5d84e2f38485e206d86a21a486861ca873a107843a10c83ce39080923c3905e38b9782094944d38bd2b238b892218b8bb233b8c72354903e41090463b18ff63eb8e265118d8e30b8b7e3c5505f5cc825250b4f1731c88a65119a2234d8a9aa14a26a41794429e491193c3e8364ab92ce4aa88a648d4e4317886a210c8e421e989964464e4310784321788692062a26e2bb8e1206d86a21ca873a007835634b8d3629f8c624b08a4a9839d921aa89da8fc8cae2f19eba2ec8bd6171971d384c43a10c8e1213992e5384c43217886a25c3873a1a1869206d8e122ec96ee33b862e5ba8c72354903e3e28e52a29970a2b794269b396f5384cd823638e1244647433fa8c2d178c5e23c587421774e2f5da825250e4dbb24c891a4ae45e33c5801e107843a10c85e24a996c65bb85025ba8dba5628dc690992e536ecd7e0288dba8e6970e390904a13b4dbb36e82465c145e310c843a107801e3c5910a4a88f0e14085e236ea8124ad86564aa45e31788e2e5b252b7a04a42619592b350a82525c64f0f35c8f0d4a8d6ce1408d72178510b3c5874200784324008dc24468502442971214a9eca121a0c9442d10a14aa325400e12a7b8847a8384f17007861e1d4473f8c396e1007c01e38c8f161cf8746007a71e9ae4f171cf8746007a3869c78a8ea694f0fa10a7d538bc65e5b945e31788666195971d178d71219c9735007c73210c843a1078746178801e164a7c61cf8e61007e81238b85a69098d720074e2f15da7c63788ea6a038a8e00245e310c843a10787461cc85e215d857a8a68d724468cca3608e2d332eade56a45e31cf87461788cca10c85a6398c1eaa8f8c5e395c35634d4ccb1cca426178c732146841e10e84323959586562926e39893ea16485e23c395a23ba893235c95aa2ec8cca30f8c522c1959d3c3ce5610c843a39893ea1d1a3853bacf0e5df8d8e35c9785395c7321d1843a10c8e56164911a3baa3863c3cd721e94eeb10c843a395859244687468e18eea091803a02497693bac74610c843a395859244687324a992aa0618d724b39b9a4ab8ed70d5a229398c19a395c5a638ca7c538bce5638b942208d92a1395e7c62b78b6a37ba1dd38be7c62b08e2e00e80924ae4e2f9f18236028944e762a69e8cf8ae119bd2aa50a8236563401f19b801e5b24e133949705358d43a1db94410e7ca8635888e502ac0aa0e74ddf3ba8f79356c5921d74d575c1971a91795a1332cc6a284889e32fca567d94c5b33c8daa34b4c5706281d130ec93a2b84c073c58b8d120c47a1209f2d2cdc1665c14afb9368afa2cd825208d96712cde4da0938af92ccc9de72d4b1f813a06e120a0b12bee4da2be825608e92952bed39608f92852bad3b66c580a65a342db231895d09ecb0e0b68279276c11e03847d31f498c2367990d26ecda645d498309493f125be2ae27d481b0d5844d1f4cd9a36998c51c4c11e26e46ef0d6a6a21814663863a0fa170a01517adf0647045b37b7847e7b0456f83ea0462fda0f1008c02272045131168e610dbc04a73743532d2a1b90d3c55a0588c5278242df12a9ea90a5c18e841427718ca18d05bc2de73f416b11f9e1d059d71a1169731008c0227e0414b761a0e9051c37e0e39f89015c5ca3b68ef5008c2da790401f5b98676561400f0daa7dd000dba225e80026f48056003846e6e3400f0529be6007800e6e081466f282ce1988e4a8a980226ee414701581326ee80026f480560b9800e6e0801e0529be60ab8b2a00c8662392a2a60a4835e0e49df66f640232caa2f9003c14a6f9856e0039bf2054814a6f980560009bd200882e66f2827634886ed008c0560468076066801e1988e563849bce0518492059400f05a800e) (ReplayFast.packedGroup 6 0x5b699c16d2e8a66db9a9e19aa18e1b8990e15da3362eca4aa850a8821d79c5641093de0f3801e2d8a356028a1ba0af83a50d4db7aa298352164a0261d4875e1b884269da95a10d4e8a65a496b66e09b4a0d4875e15d961a5959c5258d43535ad84262d883525685b83a2996ba5958cee6e0841e1d5875e586862e1a3851a16296365689b9a2d289b26745b83a2996ba59592a257ca18e2798bb21b8904215d8ff6a20875e4a5801e2488fdd6dee8a68d19b726de8592850a0fa7e384d647058236a798226435b7ba29920e6ddc03a4895b73a2990f16d2d5f25959b3ba9c95cd6c9db264ef9b4269e9a466cfaa5619a904686384726ce86e215da5c6850976a15599996cec68e1079a1682780fa8e65b27164875e1d4841e8e85b178b19f8d6c1d3be0909ac96bed3be08d95516b1c96a86b5a8b4ef89626cb890e86b5a474ef896a6c0892e86b5a2f8679a2b50294121db9405689cafa9c79a26665cade1e19995689da26403e71e2b787862bca19e00e900d689d51a08d9389686c6f6257a1ad683e6de9c7a3ae1e18a3a8679542555876e55c5a039b7a71e8eb878628ea19e6ae9ace1db9ae566ac6529ff5997640a19d654cdee86e593370b9c361fa8ff286e4e379c584ce9b7a3ae38c8ae2200a1ba37b8ff200e8e364465923715a7c6648a09e10792a286399271cca769648c11203e8be286b9917760a71287256431b692a28634f1769480ae5904f0f3538d4a31a8cee6944e2f3c58e2e0c98f0d641c0ae5005903a00966563fda5268f9a4663dc40639b4a7333b92b640e8a7163ce3c65f7aa5656d58ef97da1c50acc2b279358eb2eb98f5624d9320fe98928278dc2670589319d853e0fe989263aa0821cda09d624e142624a12963ac7321d1a18e10bab2d638c47a83b58db4e6938e2969385635d67659a8a5a59853372e28cc94cbd32e296933550dd4366b958d356896ba57c83e62ec8bc682558cf06d87368279f8e0d8a01562cc66619c99d91d9c6661d9490b659890a65758af0f9a321629cb46286892e31a8d42459879a39ba3d603c87dd296cc6a2eb98a61e68a59629cc6a2aa8b46459879a75a58a31a6a576035a6bd627c09a04558971cd98931cea065622c40257557db31aa5b28c79a055efd7da5ef96da5fc443710d9b7926bc9ae40244c724b84c55b5d6465b596493fec82a3fe588723f8e6f2d18e6d61dcda261d588314da27284456d75b5964d3fecb4a1028ff95d4c3ee5d4864e8f64e6f2eb8c323fa8f523a08e6d61fc3ee5d48bb25394f633d8947d61ec2aa9b856db33b96d9151c6e6151586b04ba711618e716752469736b869509ec01609e585f0ec812e8cf58572a7a5411adc51e1ad584f196a32d2adcaba94b48af33b88ad255cab625556db197a675055c19a055514b28096d923bd14a23b4da33678da1611c1629ef40431b98041610c54e15993f560fd51218e941d60ec53615395fd60dda1a6899a0e68e982e677583336493e560be64a376582b5a8879a5a25827062a21d608c30e611455f152993114bc55e14b429b65f8299606c08273f47672ee87669e9455f14c855e5c65813587854a506580b192863e6774a63298a0a55ebc63e1949659391cc3e39143eb60283ea0ff97ad602d2f60f5931d600da365e0828664457fb8689eea0ab9f7d452c64e18f98a922cc64e2ee914a22ca7a5232c8ca27d57c3192863e4d257bb591876e5924fc3970960d327cc7a3f047432438bae32787415e1c6be97c49af3af8eda26b47e32d387e15d8c40210492f15cfc76e5a246fb86386fa8504d7b27c8cf235e57371aea2495c7e4ba1ae89f292353ab531851e53a452f53a852e5114eaf104840a4b149af13a836217244cb1168f9a1328eae26c89ae6c14a8f8ef99312a0d3aa69993aa23f9a89242c92e459a3d6288804a91346af1e686ad002c6c60648c7e2ae894e93a890a08b8a822a3a2960028ad227d570f0a89ee901aca4601a9b25185cb4a185450702685055c2c53e67456f73eb91095bbc3e682e56cf9ba8bae2ec98f15b2ea3625856c741f8246594475b10b8759350cbae35046af0fc86ad39fc16a85043130c48e7d57ec06a792475b3708759565c6222e4ab0d12fc4a212fa581563c08273a5587133aae552dc3561124a5f091907d296ca5e29654439a1916550dc0ae41f4d633589435296ca5a93253d74f5901929cc66a29c543b7c7a1be121a11d315ca3e31548cb23280e1401dfea0df9d61151c5464015433192851e7809eca124a0c9151d4321528546512535709590c1401d43253297fa65c432b401832a0cc93550cac32a7ba542f072a55d120c4828379ec212ba12550adb8a6ea849a6ed542757ea3ba5775377162a51905ad37611d81694dde0fa1289df9120c4827b7849685e432b401832a7a3535780083268225313aa19312858a09d4c4e1ce0ca9e9d0d1e6a24c493560ca834679b53577a5833a79453139a8a6aa0d2a24d184c612a1c50bb42e94f94b9d2e67b19fea)) (q (ReplayFast.packedGroup 6 0x62a50640b869a496aa422f3a1ca04ba1ae23d9b422ee9b2d23dc8f62ec9b5904bc95a04b98ce3f8525b483925a4ebe1ae2489081496c1ea40ba5065eda7128728bb248a466f19b940601393e902dd23e02d925919bc04619b500f6d0803a6db4ff36b2803a6bb4b3767391191b0d3ae01492c5149c04a5d74353498804e54f416f4f780c300e93bd02fc35205b80be394835205b80be14980c21b0823a2cd46c331682361b09a024e646c300e80ae4e240c31b0a3ae9c78ade03089fa1e0a19e1da900e51c85663fc54735a5973e5ab500f5ee96513fcc63ea288cee674903e2d18f8a5a08cda5824e3759aa51659846c39c79995149c35205b80be14986c208e835205b80be149900e68980ae6b346c302f86c21494c5b546803a54a46c31b08b370908a4e02b9a0d293d26600e92551b0d00e54645270308cf234ba71e2b78b961e08b5e867a1ba640824e02284374a28b464a640c39c78ade1e09a2d02fc43614980c282480bd0a6c162282a67102fc0c2653a18e1b584d25908afa03a952655f86c20d783ae0eaa1ca8059d827e38ba62eb8032021829a02f46c38278706102858251140c35908afa03a941659c96565ae863e86386d613480c2827840a5688582586854a85040c30d783ae0eaa1ca8059d827e38ba62eb8032021829a030452710d8afa88e8c5910dcafa10d8526505967259596ba5ad863ea2885664128f0aa3e808a57344372be8436149c0ae293443733c8d2e34a8c3e2be96725ad852631f8d6e2e5862e1b096c257c8436568452759c94165ad83fb15981a7168a14105bc1a639481a62cd83522b7a3ae289878686785260fe8ff238d8fba51c816e08d97f13fccade8eb8a261e1a19e5a1a6f66188bce2daa1ca86e96ce3fc803a1db98de2ec9b295a1d7be08d8ade8eb8a261e196865fccb6a020a1ba9318ff200e93b15efcade8eb8a261e1a19e42e97be5fc9c562daa1ba3fc803a55c876e55057f3a9c809d5efd49200e94a10fecade8eb8a261e1a19e9b283fa85087ae68a81ae73f813e020968771580951dad69a5ac876e5a345272b7a3ae2898786867a6ca149876a38d947205b8236a09a18e5a18ade85087ae06b842660656875ce8802020a1ba9318d63a7693b105bcade8eb8a261e1a19e9b289d62749c2e70d90ba19aa18e05ba1421eb84261fa9f8e35882be86e416f28987325ce88028278082358816e86e547387f82363f74e3710b87ae38da09d3f7d3e6290c03a4f1476b8eb89d62748ade1b8a18e1d4a696669803a64c45279b2a3ae27589d22b79c2e70d83fa1d487ae1b884261fa99510fee3ae2b799a62009951069cb360d481a506cd57e68d852667141a71da81a606ca63210ba09e1d7858e5cc83fa175c08a5fc41b31da81a606c85d6ac781e62908fde10ba09e1d7858e5a1971a0fe94715a1c1e65b69706624947302297bd3f7ccee079a6368f196da40e8ede17494c608da4e1290e68e10ba09e1d7858e5e083fa0229849175d41659596ba3f7963506cc68e15e8751069c76a4a8a18e1b88a2e15ea1421d7917606981b210e843e2e59efe9da98ee43f41b30f3a68e98c8cee2eca4aa079903a41090463b78ff611c85d60c381b205f82160df9f8d06cd2624bb94726488c2d069d41659596925ae96aa06981b292a903a897a6727718c3e5a18a42883581f63983f24ef55fb57c83f24a5476b1da95fa632842e1d5875e1a3981e55e98236db9a9e68c88a6670581f00e9b4269e955268588a697387c62d2976957ed41659596ba3f796361a38fba1d595a2107961aa9a95cd3f7c8a6586476b4a8a18e1b88fde632876a608990ea20843a15ca09e0f9977d1dac03a6d09a7a55498e633b8c6a27981e605f903a411876a3b7847260785d6085843a0d9a09d3f7d2a286386e259596925ae95f25ad89e64108ff66ce96ba57c8bb25ad8fde4a5a88210e85726344fdf24883f23f7801e8274b372cdab0e35c8ade38ca35e2d7a1ba2e59c567e38ff237b803a44682b60afaa9a8274b370d4a57eac390f257e8c5e2e5a34683e90f2a859c567e38b36022a4e298d9afb08d828652755fb95f8c3e35ca346a859b765549b3e6399a1657ea015632dafa00ea5dd57ec18218b85428898c6e850900a1cc8ebe9b0a09d0d4e3866c983526c195fa653a18e7c186d557edb0659c96565ae863e86386d60638c7a8f098ca57e81dd6c1db4a6c192256d2d64259c96565ae96b618fa8a24128f0a6d2808a5738402a3ea09e158842a5685b4b4a584121c8854ea5758cb5a49c2e4a5892286b896a63289616c9e84a6c99f0647891c271491a56c9c35233c8d2e2e590f26c99b0700e80ae6c15b27022a2110d4db7a0d48592a29a0261d4875e1b8842683ea76a2cd43530d49b7aa299b266d2803a6d09a7a607999a31a81e633b866a8ca876a8639a161a398e56d2db6e6a7982267081e619a96da863868e68c5823608a0156c9e8a66d2803a0229b256d2e8a66db9a9e079866a8639b4a1a39a32) (ReplayFast.packedGroup 6 0x18e19e86b813a2b09cfe25a87ba0998e5a37d8016018855e8c240637e3802e094806105bdefe73f852e867816e73f80164ba8e5a37d893273f878a1ee805e157c02e7e3452f7bf9cfe1f3884e05b946d149d86a7609f8e0ab840b2bd8e4a09943fb1f287710d4c91a0d4439f04f89690d4c9264e842db73f82337bf816f0aa9f8d031d84260440bf02f816e0314213a7ba28505be38607b8ea1031c0c602f8de205b41a72ca987905bc0be92f80c6022aa0e069823205b82120628b820b6421392f8322a8381a608c816e32183525f3a09e084829e0b982ea73f9efe86e9f8e09e8b0e2ca8e5e3e38b561ee87d66b141a71ac85dd05bea0e92f832208c83525f3a09e05b819a13981a6850851e1539a31069c29e0b982ea73f9efe86e9f8e00b801609e8e5a37d80625f887ba6b1416f05b81a50d4ea0e4e599f663088ee0fca1ae0d49af22ec84ee4108ff630b8b7e88a43535cda7125c74233114836a8274213850816f4ea853215740c702f816e03141b36b29ae21db9ab505bc08a92f40c702fa4be031a01e06ca09e0d48afa0da839e05ba18e0848c9e15f86fa3fc416f827836a02fa4be805832216b816e76083b68729f8e2dc8e8637583762fe823105be09e0da83fa05b939616587050fec10203c82310e7d29610496710dac36a104840e5d1436b3ab93950d4c1b2a1980c506ce4be03181ee06ca251084e0aa6bc867667d41b306c83aa0ebaa362a1aa95031c0c6084a09e5f393960fc98c10b6c96a2cfa1ad084c2120369d81084c0c61148afa084a18e0b6929605b97d2165a7ba85082ee07793964d6851e93d42db03f80ee08ce1ae73f807225a40c706ca4be08c80c6827875e57eaab2632823616393160f992c5031dc3610c801e03187b20b6a18e1d48212760807673f83529a3836a15e98ca4a58046505436b98dab2e19c95f10d4c1ee92d868a33e89d261788ce5fba96d084c21257c838680542db19f91768fba63508ce4be94e9c5608ca09e1d795fa164816e1038b3508ce4be007992617740c7031808273f86c20118525031c082511835273f40bf02f81ea031a3ae2b8a3862758a2628da21a0888786048a19e01e9a1a0b6809673f80d68728322993a01608c86d2134836a82784520d5829e7bfa1c62c597ea7e3436b041836a4c3907e1db930908ce7c206d412f392a2a68829b15031c0be03181b204ba1ae08c88f6032a6fe760839e0eba1ca22692150e7c0ca99b423306c8b7a45d8bca9f0412f03180be06c812e23d80ca05ec13a99b412f03181b202f8b7a04b813a82783ee45d412f04b91fd031c0be08caa4203389ee05e80c6236417b2a1808a8c540c702f823203381ea08a862e760aa42064818a05e80ea224812e0829c2a70c89460e783fa0d791fe48a90b61958a1e14b813a8278402102a7321758c728f1903e3b18f268a2879e1e8a2fa65f80c514bc51a14b842a1c146576829a6622999850e7c9f227b9c2e70d839e91a4233230a546195a1ae2cf88c204b88ee08c97ce82784523c1a5c64bb88e23ec824e15993e231a97512cfcbaa69148c308c812e195a1ae23b81ea0fe80d694188c2760822203f89d64ef8b3e2eac91633548c308c812e195a1ae23b83fa035a5060d7889207a9d8223080fe24593bd23bdaca2489395195c23204b81ea25a8656035a50695188ee2eaa4b22cfc22a088862e27c8bb62cf824e4964bb7146a57214b4bab04b823225a87ba19588ee035a506951835e22481ea230dd8270a9c3208a82223ec862e05ea5e62ea8b3e0938a224de93e24d6a8a240f8f8a3b18f2600d88c12cfd50a53a926255f9cca8f148ef035a5069519a4e67d95266bc88a665b48c3060854225d9a068a28b3e374465708c812e07a83fa064865608888e29c4a1ca2ec9af255f824e4f8465704b82320fe819225a9c2e909a506291a712971a3f211484fe9f0870663043fb1b4a18e23b865662c98c108cc1ea08c812e23083fa2eda1ae4bba3fa3f8a1ae24889164e5935a33597ce14c87b2827a14211482e6a134bb70fe8c7625a9c2e92ca3f22eda2f69c48d752edc21e2ed43fb230812e35ea1ae4bba3fa0fe8fe36b2824e4ef43fb86b92ee24893960fe93dd35ecfe28bda21a9c48d793f8dc2e2ed895733c89553ecd3de09395792edc96a1ec81ea70b9c36088839e27ca469238d8c24c5824e52748c348393ae062a42607aa50670b896a23088ba2918d5d04bc12e87088e27dc88f72f3a1ca23d8bb263a48f76d68bb664448e304b81ea033aa3a8bd88e24fa9229238c1eaa8ea1c2033aa4227b8bc6238412f04b81b3258a1aea559a8904bc12e8a681ea95d9f7223da1ae4bb81b23f89a7a6079a16639a4aa40fa09e3b180963ec801d3f8d2ee06c89223f8937923ddf7207aa57604ba29a06c93ea86398b223d53eb06d8bb287288c67609f8e0dfa01506ce5fe195a09e863873206ca141496d37a4f88fe34d688a64cf48f762a865e62346576a89a36195991104bc1ea90997b6))) (q (q (ReplayFast.packedGroup 6 0x12a9ea611f9da512ac47a12a9ded1cadd6e7de837e7fe47277979e420df9d310afc2be0e5446f11ba1a51bed17e45d8d9645846ef0aa9ef11b0dec6538a1351a2c0ee03f800514bdffa7b8833686142bf0af82ae7b1402314b80210fec3fa7e1467f7bb8336801452f14b82ae0b09c65195c5929f145d775e9d320cd9d3d157c382720452f7bb9cf20aa9f81149c286470438b149838a7e2837a80345277fea18a0e09f790e6ca462be43977e09e420b59f6d0e2c3960e29f3d0e3caca45d40f77df9c8203d9d39051c1467e29f3e0e39d39051c39a051838275f439b803839a74f44d77b983367ff446f80083367ba43fb79083367cf439f25786f682243730aa9cb10d9c95a02389650d0e0667d284d6811431b0429cb10c5c0f675342cf0b382a20ad9eed0b3de420b39f810b1c0722be42931b28af90a0e0020d89f7d09dc5962be41030409d3e0d89d3908cc3b61d541030d98371005c01673b8102713416f2778a7e35a415b82b9a91043c18661340f31a78d7502fd94a1d740874b292ce36192c5018e3862b7808100cc1063aa402f1bb800d00ac7260b282a2720401704380f275c40133318d35003c02a70b9c367bf800e0a7a76a08c9cfe7e382ae86ea7fa2d98b622028cb627d8132652400f004806200a800e0059cfe00ca0167e39efe21e835604c802e760808686e8b2a056a0da1c340870bb84569fe844aa85805f2368bc100bdefe222a19e2c8802604c835670b9c360ec8b1a11281ea0bba2ee86e815a3c68e5a09f8d0a74440177bf80120039f8e00ca1ae00b8016210888a8678b221f387723c78dfa042805d00cc16e004c06200aa1c6004a1ba7bf9f8e0ab9f8e2caa0160cd8b6e8af9d820ec89da2318c0286b4013018802a0039f8e87188427bfa0162db833602f829e9da82aa73f82827608032021a3023a1801209da19d004c02600442830ec9d920d489da1ffa24102fdefe80583362c580be7608af639292ea0999cfe86782ee09dc7fe2d940bf7bf83b2047a5ee86b828285080be73f82ee09d40bf005a7b63968df602f42830ba82771ca845102fc02e042a7cd018c062872800e02fa1ba2218bea86b415b2c38842221888a86ba19e00983f902fdefe02f8062872802a00388427e3a7c2221888a86ba19e09d9cfe9fe82ee04ca43a04b844a9da8fda760889a2b8815909dcb2200982aa00b87ce845a7c9056d77224c808e4af412f04c844a1158fda1cc83c9004e1da4ee87622c8948e004828225f815a11b9e1d02fc0620d58029018e5fa871806214ba1b9018e1c6872802a0189cfe0bb83522f7a1ad018defe2c5a1ca7e3a7c200b82aa2cb8e020a4402b4c49efe827802a86e82ce02fa1ae018800e210827500adefe4c4800e00a806204b80be805a09e7e383620a8a1ae2109c2e70d888a867826651b8e4a39387ba2bd8e9a2d98b5e76082f2046a29601e8a4a2b9828a0ed874e1be976e105428b2928bc62c68c769d2412f4c4812d09dc88a5f1a19d04bdefe827a1ca018800e7e382a2222a19e04ba01502fc16e018e1c682780620038842220a19e7bf8026871a09e0d09f8e0a8946a02fa01505bc88600340bf2db8b123978de62e3402b73f800e00aa09e7bf82ca2108886222a1ae86787ce4c4946d00ae09e87180620038842827a1c67bf8b160d09cfe00582ca51a8be28728e5a3c68e4a8828882867877252387ba25f802a02f9d82516a01502fdefe827834273f82ca43f801651a8e4a882a2a604888c680589667e382f62db8ac200b83621338316215828a44d83b609d402b024800f02f802a05b8356003828f04c809505be23a025800e0c6a1ae7bfa09e0a3832270b9c3605b87ee20285260a782c62d8a14232d839d149c16e1eea15e867891a51b439f65289f504bc12e975431b7bfa09e04d80962b0813678fa1ba0b388ea2df8322805839e872a71225a9d821ee87f60d98086867a5d61dd946e3928a96a14a20a3e8831a3bc8b76217439f78f8bee86e400f09e800d0b6cc2e3f1a47509ec3562e5400f88e9cfe00382790a3cc1a86e427b827a1ae043891a41d400f73fa09e7bf8ac2003a1ba25a87ba0a3931209e428f0b280163968df60a38bee645400f7bfa09e7be87f28678b222b0896a1ee88ea0b280162dfa7b61dd946e3928e5a2a5a8528828df63e8828e3bc9d82217a71220ca1ca003a01500ac0be00a82da8719efe0e785262b09efe157a1ae80583362c58b6e857a19e009884e17587ba3018771175c13205b455f11a852786e82ae7e3439f87181322b0839e86b8526300a1b9149c2ee36e439f805833611aa1ba0e787f6867852614bcbd6872446b201839d0d4c136a0242db871a09e00aa68204d806105bc9320d4402b73f80be00a816e8719efe82783420b292ea392a20a805835a5169d82048809505be09e8718063303a1ad00adefe871a5f67bf9cfe0058ac205ba1ae04e82da4ba806239687f237da1ba14b87ba2f5a1ca61a9d8200a846914be1ae2b08969) (ReplayFast.packedGroup 6 0x2ae84261f3a2ee07da0a22be40f30bb88122d740872228095001c12e03c8086001831604086c20488c1e1fb400702180ea03c812e17586e60d783c2048811a1e786a21058e9e3758c1e0019f7e0dda1a91a8c6a2822479f0d983291a8cbf2825408703c812e17580860c581020e286c20c5879e1a880d91e7c3f21df47936eb9c060c980011dfc77e4b146573568075021c5d604b80f20ef83c2026835e06d869e1a3868202186561d74087021911a355824636195a903cc12e17580f210b83161e3c11e05143175b78d9a36396e294496e50a3c31611240f300483561de812e004835611285d60a380f21e3879286a873285f8d3e4474793175812e0a383170d783151e3c78e4b1890e248892e5dc976a6a0975d1e3c9321dfcd8e4b343171d481b6265a7c50a3c28e0db412f04b802a0c581360b383672fc8c1e825431704b802a0aa9bb20c5877e0ae83666f082a26eb477f2d882a90c5c5d61d7812f0c5812d1cacd9a6a1446f3638d9a4f9412f004835604b85d62d8846e00483561f58bf21ca877b2218b9504bc02204b82bd1dce7064f745d7175802e9448159175c5d61d8802a04682aa0d48b611d8c1020f086f90d4c2aa00a83521d3c2ce30782bb0aa802a6ec9c067d29e860d982b91b0df4a7ea838282542cf822970e7df42ab0b39f4a9dca08d00ac2aa00a9f49175c6c204785d51b0c1461b086fb1f4a5121be473f1dc9d391b0c6c200b8126056c15a3678da65df402f00b8da636497811c3c13200846c3175831704c87d62fc831519fccc634a45d7004852f0d584550c5c13a04c8729005c0160c59cb1136c1b649d44d71df8b5d11ac2f21d7403300c8eed0c5c316822403300c80ee75343fb2bd8e490dcd316363931d040c1027cc407f32b8cc201f436732d8cce652807f8f8807d0aec2a60a8a0650abcaca04493950aac02a0dc9e850a3c01e3ba869e112427f31da50e0eb8d6d06ac3865b98d8e5b7415b5d18d9a5d2412794483ae8d8402f5d18d8e5d34013049800e0048092181808e00ba0ae056844a09f858e26581aa19f83021f28be62ffa1be2f3893601e41ab0038012024860600b808e056844a049827e16386c234d8c5e265a0ae0bb81aa1d3427f00b80120238092056844a0a7800e18183fa34da0ae049884209f867e1d88b2a1e88be62ff88827bca00a86f84d6a118026175870e3998f127af877909fc02e004808e024815a112a0ae049800e18182ee1d382aa1e8827e175814603b830909fcb5e24d80e1056c00e004809218183fa049808e210802e0d78426056899601d874e09f867e00687ca22084d509fc1260568d3609f8cc61d4427f049802e1cc8126003815a265802e1098012023869a11b82ba9f1415b049802e109800e004809218183fa056867e2f98bfe7bca1be0ab83ae3ba415b049802e1098b61049c00e0048092181802e023844e0fe835e115829e05688420498882135828e19f87622ca8be62ff801a7bca00a86f874e00983b20b985d61b0870e3998e4e638827d0a3c012003815a34d8c5e82ba22a00b8092023844e11586062d6879e9a983661d381aa7c1846a94186d60a3446b0ea80d60a3c52e66084da46d41ab05d879206a90c236390b5049cd2e2a18d36317800e024808e115888e1e38b5a1f24013004846a00b828e10c808a049800e11bc99601d42ab82b8bc5004c46a00b828e049801e0ae8012008428f00b828e00386061cf846a00b8096047813a10f83fa11b874e1758c0a2b29ef280282aa0df96dd1e4ddca7698336785473f00b846a10b87911cac72a73b430b4c68d9a4c5412711a800e00ba0ae1e8813a0c2802e003846a82b8d2e1e8813a74988322a1880a1cf8b6200882be08181262f196c91e8c7a21f28b62213c4262f1480b04e800e2d8880920cc13a1e4480b11287fe3ba8386008807690980d91ffc7320af801d1e4c41e025446b00b846aa1a879204e896a003815a3c1a22a82b86d22f1838a1be47ef7dfa0020e0a1a91e4c46a003a0ae2f187a1157c92e335446b00b855e04e87ce00b855e04e896a258846a1fba4b20038d3634b8c5e29f879293b80761ff82be1fc47ff06f8cb28fc446b00b846a1fb800e34d8cc60ae87f34458da644442bb0aea2ea7db42bb1fc82aa0ae9ec51fcdc660a99cd11fbc15a00347d77e29ef60aa9cf9157c02e157842a1f3c41a02547cb1f2a1a62ffa1a11f2cc0a304a1b1157c55e00ba0ae34b8a861f283b29218bc11f2c00e1e8c7a286a8bda86947a32fc8c0a86f479f003a0ae34d9a9233186c1157cb66157808a82b879e01f80211e7c00e4448d9244746ef94186d60f2455f003802e18184560fe846e04c874e2b2855e1e284d5157c7ce6c0975e21386ed0e5dc9e1579cf90afc3960afa1320a99eed1cadeea0aa9f7d135c4d686643870e187291ddd0067db477375d82ae74c47632c08b0e7bc467f19fa1b10e4c0026e1837e6f043870e19d3a0de9d3d0e1c3920e19f3d1d3dc6673d8336727447f)) (q (ReplayFast.packedGroup 6 0xbf402701780f600ba86e0048006050805e00b802606a888688e41ab0bc8bc699f8bc1009c142017802e0bd813602286064b9832a1c68025050c0062f1805e03d802ea1b81aa01780f600b801200181422e4a71208b828e9c483b60878b5a0bca15e2f0a792035855e1baa19206c8246640422f00181aa01780f600b82f61658bc20358af9050c21e017802e00486060508096221832a08b831506ac21e01780f6321802e0a7801206a82320c88b9209e82f20a4896a1ee87f60998c167d29d4e8219faa2ca8af62c28fc9099df8275da0060fe82650a4c02e03d805e087801206a82322e4822e09ec2fe96a801508cc0121de801200b805e08781ba06a822f0bc828d06ec77a00541ab01780f600b82fa2d681420ee82f601ea5067c1a9ca1b54143004802e01782fa2e588860bd80f6181821e017802e2d6832a01e840624b89327c18342682405f00181aa0018bc600b842603d841a10a821e00183ae0d78012050805e0b985961de8b96222887a0068fd608b88da27b81b908bd76e09385e5017c0121069b362e5887a221805d06ec22e2be414300482ee2e58bc221e888623689ee08b88362be40f70018bc605080f66a48232001414303d81420409bc5050da9200b80f609e82fa1338572050800600482922e483ba1a6808a0a389627eb88be25a8a2a1fd8c8226781ba8b3429303d827a0048b96221828d09ec14203d9a9211a802d050c0f600b80060bf8bc62f08b5e00c8ed20e240f7001802e2139a9102fe62a6728d8e670402f00b80be03d800608c8bc500bc0be03d8292001802e2f18bc2034835102fc14209e80be03d81360a34143050808a02f414302f80f60048b9622181410a3c28e3078c12823428f8228c16868427b02f80120018bc62d98bc2747a23902fc0be03d82aa03d877e0a4827a195803102fc27a03d8292001a7d22d98bc21eca25602f802a001829203d827a9f48bc22d987b289580be00c877d02fde3e2368a7a2a18d2a02f807d09ec0f600b82aa0018bc22d9a25600b80f60a4802a78f874d03dc00603d81ab0ec8bc503dc0060d9831a0a4827a0d982be03d87fe10781a903dc29209e836600182be11280f616487aa9f140f70a4827a0d982be0a3401b210888a221a19273b801a03d42bf0af802216480750d9c27a004852e1c3802d09ec0120018bc62d98bc26a082790a4c0120018b620db82aa6a482920c6c42e2f142930db8b620e2835611283b21cf80fe1de97f9099deee099a19509dc1ea270421f6c3939636493e105be70a55e4147023812d001c006023800604be23a00440272b291fd001c146944812e087812e051816e0c69f7203681464048c6633c812e05b831a00181020c2803200982fa1468d2a30f916a45e9c8a45d40270a782f2009416f051816e2ae812e00487628ad8cf240489ea09da2ee4ce821a0374277051901227a8cf287aa2b604b876200182760be82fe0d980de0a48a8a0b1a7950a4c2fe0a482f90d9c21a0a4c20607085a109dc1468ad80062d782760bc80720a483761be4277051901227a89f2274a2b604b876205b827625888ba2558d5e07da52a2be431b1a783bd0c5c1120c6414704b8006051a86e0c540278579e3e0d980250c5c31604b9bc61b083f20e2c46e1dc4317051812e001a86e051812e0ef869a1a080063ee831616287c6977a63215b8d82366845a68d4317051812e1d742770d98275051c12e00187626a4831605186fa0e2837616086de1b4821a8ae437704b86c200182f60be9e3e1fb82af1c782ad0c5c12e087c0122e488861e78605051c12e0ef87626a48006051859608782f22be80d6258831609de08a2fda1a9087c5960bf8cce2d68cb625a8afa2af80d608786f61ed9c2627d4147001812e6a4876202583be0bd82fa2d6807a7c1a9ca1b580d6139839e2fd9eb904bc00604b843e10a878e1be412f04b80120d5844e0518276025887a2219f72237427704b80120d5844e0518372221888a8ad80060a782750dcc27a00442771cc838e0094147001812e051801209d837210c8096222a792265a68a036437310c83766f187ee2b2877204283960bb8315051c00604b827610c80121de800604b82760519bc6163829e00483c22228026051837224c91750e3c1460e340277df9eea86a9d72864a12e0098b22786847a83943c3004800610c8b9509dc81a004412f04b83aa8ad8006106801209d837722180950c5cc122fca1b509dc12e00184266a483aa10680120c58376025887a09d9b3623580dd0ddda920048b96222a7920dd401b006a1a10ddc1ea909a9a50c5c41a1099a920ea82ee0ba831602580de90e89ce27b81da2be431707aa21a909831504bc12e049800604b84260dd8afa0f0a3c229b86ed0f0c4260bb82ea07781ce1bb81f68ae4377001812e10983760f286b21af86ee89b81ea27589f22838cd10ddc4260ba83ca1ac86be1bba26e07a8317283a36904bc3ca00184266a486ca1099a92004901227c89d233c816e) (ReplayFast.packedGroup 4 0x9c48bbe03dc10226e916101bc282822403300c8d9a6c640334e58d9e4f7402f01b803200b801252d8032004802635c87327dc8cf201b802e2ae8b7e10c819606a83022c68b9603d83921dd87269fba2ee32481f612a91a903dc7320c0830a45d825203d824601c93f106ac19600c843200480260019f7201b802e2e58bca2d780da89541970099f7200b806e004803210c8d721cc80869e48996036817606587761c984aa41991a609190d1065d06245d824643340f70f3830a45d82462b195f61f695e901bc032004843a9d8405f0be806e0bd403300c805e03d8b620a340f700c828e009800635c8d6600b9f728d1805e2d78bca1d7858a1338196aa0405f00c80260a38c761d78cc69b64033004888606a8142001802e01780329c480f506ac0122218142001802600b805e00c896225a88b61d784ce28a82fe1fd8aba33ca7665fb4143004888604b40f70aa81025b88d9a5b740332d78bca20188c625180320408309017c02e0018bcaa1b805e00188c600b82aa03d405f009802e0018bca231805ea1b8b662019f7200a875e16480329f840f70409101017c006004802e2f2894624f8b662e5858ea20402fa85802701780260a3814204d802e009805e))))) (q (ReplayFast.packedGroup 2 0x378dca2cc41ab00b802600183ba065c2fa0bf8bbe1b28d662be807207081ca06f8a76081401700180262ef812e004802e33c81422e5832200583b635b89f288680dd005c29e0ee86ca0658b5a00c82c600541971e286f67dfa1927ba9d72102a001050c012221802e00980060508962) (ReplayFast.packedGroup 1 0x6f0c5806d06ac02633c8aba0018b5a19f82f601e828a70182ae70940f7005802e03d401704b80060098cf22ae8bbe00581aa0ed8d6e)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,108074),(1,9023584604324412),(2,8987504870256287),(3,34409087036),(4,17623920244796),(5,1210995536514960691888700),(6,574128321704339998950579217),(7,25950509608),(8,15968187217961),(9,9024684115952188),(10,12942919628841),(11,9022618370900540),(12,8741143248437776),(16,9981535748639),(21,11298452116628522),(22,3840672102620681),(23,17067172516497),(24,17622429147273),(26,7473339247702673),(27,3753621664822222353),(31,1178133185563808069394569),(33,31861332112),(39,59070508),(42,605636478632801317969425),(44,17066897736249),(45,1903154502857062883343),(46,17477874295340),(47,17488091873844),(48,2069715348913343446544),(49,8736602373517854),(60,2291601234137342632617),(61,1210995536514959879504444),(64,12942921201711),(67,1127379202644706617887),(73,34290885295),(75,9022619847303740),(80,4619581705425060412),(81,17622300172860),(82,8175856285415483),(85,4060003876428070425),(86,8741143254729256),(89,2069392429491724510760),(90,9020138414174773),(91,4584398359284203544),(94,8951220576002702),(101,316253674218072622529765003920),(105,1895033997472057865),(106,21819519459366707978416601125452093653564),(109,25954172462),(110,2189332083942696712209),(124,50689695),(132,4474620919328834105),(151,17133874262673),(156,21380776500),(157,17480567057563),(159,9024756341105327),(163,8177093254906428),(165,13838566896273),(166,11970669398223385),(170,15968197703721),(172,9016001935198217),(174,2300012548110324621353),(179,7331292299425833),(182,1182577011143261329968),(183,13076581085749),(196,11302996611203639),(199,4476745906698313),(202,14318930272301),(203,9023434243988011),(209,31724757037),(211,4401997347523160601),(218,7894516073807921),(219,8953903049671208),(220,9022619847320124),(225,13081970767919),(226,8953903043379728),(230,7896238502526096),(244,6196511062645289),(246,13217237851665),(250,4581791141262295601),(269,4474618581801516048),(281,7366751708336271),(287,12939141607989),(288,17624983470133),(290,32765143573),(297,32798502965),(298,6624840503290405),(303,3470298205608748542485),(305,3886938240677516177425),(306,280906033026692135968860692),(309,17073758902981),(310,3483511103927368720),(312,11759150042456590),(313,41759284),(317,1182883750148397366328),(318,8846147426546359),(321,4042522477069393423),(322,16930540973721),(324,4618379853150579247),(329,7893819189908007),(337,17065018688057),(353,1172956300338697876497),(364,17616920969269),(369,9023166903013431),(371,17626476934831),(376,4473490613860585503),(378,17141254635574),(385,45154860),(386,13288006049453),(387,13288006049425),(388,34421703355),(389,4476741065661993),(401,17625805859516),(408,9020281221838907),(411,3608801554493612553),(418,14317174923791),(421,66968801),(426,4620002191832283701),(427,2309507692091432465),(429,4420010364120100405),(447,34290900655),(450,13217941246089),(452,16449771231375),(458,8953893375754776),(464,2310318856791941137),(470,17137101790865),(473,1182883747260702946863),(474,2346562741222164171294),(478,62235308),(484,14525088692269),(489,6803665794980392),(495,293118359199224309131521044),(500,8741143256302126),(502,4264743769510448),(504,5911824443227787784),(506,2291836020415978098838),(508,15418976698920),(512,16040818209448),(523,4263986234413588),(525,17133872688264),(536,6768205724679711),(540,4620499252451578010),(543,31864492229),(549,8327961805343),(553,4512334934207001),(554,17138035012244),(555,5174606295653432846),(556,3529349439518312521230),(562,605626663449203475920527503),(572,4512340042358286),(574,23384642853449),(576,24607800977),(578,974655633119770605269521),(580,4042487292436193836),(586,3876132708717076),(603,1163753641890542807228559),(608,3140074929831558161),(609,1182775521371123118121),(613,33470886529),(614,32797435957),(618,45137964),(619,1780905096051785449628207),(626,33611420826),(630,27695340687),(645,34290888351),(651,33476149943),(656,1201365253130068170915344),(659,1173031198911122395377680),(662,1995009075275844591177),(663,14587881891871),(664,605636497986337480670222),(668,1182882445438931975706),(672,7895482452451898),(675,4041640379614780967),(680,605636479971047366762558),(685,4620674966540596367),(698,2346454511205521854479),(699,28639051417),(702,15418974089360),(710,23395376777),(711,4402844253735119408),(713,6477779881712169),(717,2291438679580091633695),(720,4582425427141536913),(724,27824829073),(734,34271477393),(736,17138171851414),(776,14818745019035174),(782,34418826957),(787,12942899437606),(789,15483263068296),(790,1173031919768537760022040),(803,676481290797688955632687),(810,4309706535677499977),(814,2143357926891024847368),(815,1182883714623385940024),(818,1948551218833166868),(821,7895345002488392),(822,6777926182828798005),(848,1182883749941030953486),(849,23397544542805),(856,4474619268996304912),(872,4262748215345711),(877,32132929739),(878,7189176131035688),(882,27689558159),(886,26267906507323),(887,174907),(892,15102904761360461),(895,2310106995448637972),(899,17625534015676),(900,67224213),(903,4088545417140809),(904,12668020745261),(905,5588619562386745881),(907,16241457650196),(909,2365243247367062323230),(910,4294053616616759339),(912,16242538737709),(913,8628980296227401),(917,17624984543917),(920,2365675630190560362136),(923,2310319750283825712),(924,2784589848002070),(925,6767926818668601),(927,4618313344661616693),(931,2002345645007969798),(932,19493323295),(949,34408850093),(963,1806234858038964652638270),(965,2290861584824185946170),(974,5660818100069358106),(976,17556947710136),(984,823096012659865179664401),(987,12047289496209),(991,1182775028582410907161),(993,4511425017161004176),(996,38049844),(1007,3429354853588823605),(1008,3826243861036165150),(1012,14321486192143),(1015,1201772162926688413433360),(1022,1173550811089161449513),(1024,6697974670850101),(1027,2347211963526798688287),(1033,3392903431113956905),(1035,17549412349081),(1036,310085877745176252185081399),(1047,6627329997564464),(1057,2292092597885236783),(1062,5911824444034404872),(1070,1959036858785806447640),(1090,24206326935629),(1102,33470903991),(1103,13449173369913918),(1104,34426680991),(1106,6020509313015255572),(1113,28879257640521),(1115,1958710906291309013528),(1124,7929698432905759),(1192,4583551325974347839),(1196,8386954319650346),(1197,14680278366460442),(1200,17137095488136),(1209,12944003854381),(1211,7895338560037400),(1220,17617465180205),(1227,267894071810394447894640879632),(1229,1534044062265661972),(1237,17475181265473),(1245,13285581990033),(1252,1182883714622579308063),(1266,9023984000853525),(1268,491865409691184547768328),(1269,6795093470844064264),(1289,2346093591018008763422),(1290,16795911088676),(1291,2272956120434601173641),(1292,3429219828811198005),(1293,2291222081830819741200),(1294,8390123615475765),(1296,2310319755384099384),(1308,2291222509001033943582),(1310,6803665794719897),(1312,2345587284600158198324),(1313,34276141102),(1317,13238136261078581),(1318,1948551218563944980),(1321,55406775),(1327,4544635778404884),(1328,4474617616507621904),(1334,11971014608316948),(1358,4472889954560557),(1363,3811562970972377611286),(1367,3471452007208137568311),(1377,7472375292583593),(1379,1210773814592765106876424),(1381,34279359149),(1394,4476740935389755),(1431,4582212391654703674),(1456,4265289222486057),(1457,3825607654248851514),(1461,267894091134116527161479558174),(1462,2310315555570870810),(1467,4619860904587058729),(1468,14388186930348),(1469,29497726644301),(1471,33476149947),(1474,605636480077080976453161),(1486,15487836451497),(1488,2310319543990651966),(1492,2310319542107140143),(1496,8737563386872369),(1499,7895069034315793),(1502,26267917808207),(1505,24607800986),(1506,25810468894),(1509,965136501286810178060304),(1511,34271477401),(1512,6766963657302573),(1513,4474762211962978368),(1515,4474125998314521151),(1517,25945780782),(1520,3357091591151189520),(1526,1182883712692788157993),(1531,17209721459866),(1536,2346778138162727796775),(1537,5921848445661726),(1538,4474127647581962815),(1540,4473140422625227294),(1544,1201772524696113357307929),(1545,2291294143145799133329),(1546,4474832576135073310),(1547,4473854447878715),(1548,4584392858636681744),(1549,615307366948609861481431606),(1550,6414429654905374),(1551,2346092745076955708952),(1552,5569592407912990),(1553,2310108439505037849),(1557,14677735074206793),(1561,30254907033),(1565,1201088227460263025345076),(1567,2291984841710523406),(1568,605581030594700962197040),(1569,4512343262007856),(1570,4581719808013525534),(1573,4636504151418761264),(1575,9579986843345416),(1576,16383069216415),(1577,2310319824506229265),(1579,5444222898795205134),(1586,1173216603594818928558111),(1589,157456568500470804824181134360606),(1590,157456568500470714435529238151184),(1596,1806234677404460071548460),(1597,1182883712145318763025),(1599,157444174555133302200647801133585),(1601,1773739064046708359192),(1610,4511425017165469840),(1614,17479206497844),(1616,605636028695670863459895),(1630,4511425015550391440),(1632,8949636802314815),(1642,4582211418962279952),(1645,6689092541111849),(1647,4473632454087039007),(1671,6618723528498733),(1672,8949980403941012),(1687,8947292814213689),(1691,7188073526886969),(1693,34273582742),(1726,1059417700467271505034769),(1727,2309649599555723305),(1730,65383065),(1756,13284105568286),(1769,15971284705321),(1775,7893140344170540),(1796,11840981850137),(1822,2292129226040578622),(1856,6061620636702751),(1878,1783431688807345577513),(1900,32798484533),(1905,23376050819604),(1919,23380216818196),(1930,17070932978840),(1935,8213379964543113),(1958,17067308298292),(1973,21244199476),(1985,65367705),(1998,12943972391462),(2006,53565457),(2012,66945695),(2043,1182775522675853127700),(2057,33470901913),(2077,6196648501857317),(2088,7612010441550996),(2130,30253334161),(2133,3529349439522477219342),(2134,9981401530911),(2137,34150089268),(2175,2346562741221358864920),(2177,34426710252),(2201,13837355266710),(2216,13288005787801),(2224,34289599164),(2232,11840996295212),(2237,49888910),(2253,28639063705),(2272,11839102801951),(2278,19661703626254),(2285,6477986309365289),(2304,34276195993),(2319,1182775521852833964088),(2322,4476745906690616),(2326,1182775521852830816824),(2343,1173216280181172070273038),(2356,17617457840181),(2359,21380014729),(2365,15418974085172),(2368,9019311073282569),(2380,8738875113827480),(2382,28639065753),(2385,27831131807),(2389,14539958832373279),(2409,1015996634260212034577),(2430,9023442317768749),(2435,4492388752504682549),(2437,49901215),(2451,34284607647),(2475,9020487395008173),(2477,6803527817059999),(2522,9020143246014505),(2523,2584131375349496293393),(2528,12184728448145),(2529,17132530509969),(2540,605581030066935380865072),(2573,8948394743844880),(2577,17486880005263),(2583,32808217277)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a08f8a0aba3c6596965252596010abd626a28963909ec202073421b10087223bd8efe3a08f8a086a3c6090937e4c9949641f421b086827a090935d09ec1aa31aa332675421b646a8a264d415b0638202074406f05686e635f821a3418dbe36b861a18a809e01b840209ea27e85282ae152a21608499ca65599ae064a8d618f8cee23f879a89b8c8e61c42af18685f20aa9aa60ab872218b86329859a390abe27e6caa14a6d788fe3bd8efa3d482ae6d1882a61580f66da42af07a9d1a25489ca00b8826026a4810aae14a89f808e0a38ef61c8862e98598090a3cf523a08292064a8d689b809a0a3429360d980a31ca3c644f9a8d0a3c28e92a8dda63e428f6a39a6a2eb88fe855427b09e854a093934109ec24e4f9937e4d0863e229a8fa4d78ef6a358e8292a931901bcdbe01b823a604406f35f8dbe186806e89f840236b823a59696be5a2863ea3e808e3bd8f020878f523a08ff62e2a472245a4aa5a88c3657d894a99f842a37b406f36f806d08bcafe20e81fe272421f08e9695086c15a35f8dbe36b861a18a958254394ca027863e100953a53b821a064a8d689b94a20268bb20c394e692a421b36f840236b9582186950e18f94ca35f941a00a926689f954202395562e289160868ef63faa8fa463a8d21518bb255994a2034894a90b421b0798cee3b68e82955aa1235295665288b9a034894aa6c41bb31a9441056c15a35f8d1a3478dae186862a027821e02c856604ba27e85281ba03d8b8a852a27e159840232186e617c821aa35a61618b87223be8efe8978f8a08b827a0a29b526428da26c8428b288aa6509ed9b261d998d08bcc6a5d481aa8b29899086c5a20809e0506ec40248481aa696988669c412f02c8566100862a1868c861b9824e06e8b8a04b821a314822d086d34606a932506ed21206a936d02cc61a17c821a2e280b20a2a27e03d821a2e2827a06e878606a90ba87c40b3321854e69780b252b8c6a064a8d618fa26e51f809a0c3987d0a2c40218a861a32186e604ba85e09e412f82fa16e04b844d09ec27a06a916e52b427b5338c5255d422fa17907d087c61a36b86e635f8ac2099a27e02b821e08b80f6610827a0a0d6225ac845e5a3427b31a81aa591954a59442671868dae35f8ac2087856608b803a09382334a781aa4a0422f159921206a823a592421f086803a507984206a93fd086d21253f9a6e06a415b36b8159072cc6e060a22d056cd7e17c861a18a809e051815a697a39e06e824e06f808e4e0934641f93b61008c522d18c4618b8632985936106fc08e06c41bb697957654494ce55184023148b46311862e60f863298594f106cc23a4a7415b18685f28e7814e159824e056808e065d07e06581ab18f9569065cc6a4c9936a3148b4610097523119302a3597c1056c14e093823a159a39e9bb808e4a0928a18f8cee13d414f8e785f205381960238159065e39e32183fe065863ea28904a3c28722153a9ee02ca8d63d8419754194ae53e854e3148b466218c46540862e24e805d056d24a41f9242494840218f81571538c529ec414f9bb814e0238149053cc8609083fe610941289e93f64ff8c5218f8c45052d24a48c92420539251051cd063468ab22899c6a8dd8ada21981fa5fb414319a936504be8d6168410306381d103dc20291440f359e803a6b44087316940101bc02a008405fa38a21900cd52e08d967900be4462b64027009802b09382425064027499802308e9299006d51e59a81566b0401700580460139541005d3b20149265004ca4e48c400f0038007005802e00480062d8815a0aa80220d58709001c05e0048006009802e005801a051802a1fc82ce0ae8aca0da402b221a7122589e3e2ef802a00c405f00b8016004802600682aa1fc403304096de36996d1006c3560498445005c02e001801200583561c48012001802600b8016017835633c8aba00682ee04c808611383ae35b89d227c89de27a880e025a2ee07da0a201e401b0048006009802e005805e0d58cf201b8086113835e2ef81260eb803235b89d227a80f22078b96177801a2a08c12052406f005808e0dc405f0d5813a22189622ef844d005c1420a380160098aba33c80122e48606001802e01787928bb81420ca8bca34a887a01b88d202380f62d787d200c83da7d29faa0dea082359a2ae086839a8fc40f72ae8c768d88cc225b406f0018bca0098cf234a802e89581022368b5e27b89ea3078cc6819850e458915a1479155017c0120058b9218180060098cf22ae8bbe1e4a2ee01782fe01b811a372406f001802e009805e00583ba0238195017c01600480262ae8cf22e4860600187928bb8bbe222814201b83b68d88d6e2d789d227a9c3e0178dc901bc01600980122e4860600b81420ca83ba1b2806e2be8aca03d8b5e00c807206e40f72be8cf234a8cc617a92e693d851e47f406f0238017050828e00180162f2812e00b802633c81422ae80f623481aa1f4803201b8b1a07aa88e6f09c060d88001) (ReplayFast.packedGroup 6 0x53854e093823308e823104bc03235f85f2186812e269a42694184e618b812a18a986602783760e5e39e02543771538c6a06583fe1c88ef63bf8e823e2a8a2336a2ca698412f1868d3a04b836705e834f00c805e37186d2064a4dd04bc03235f807a8e78d1a347862a04b809d0c6ca2231a98463148cbd0c0cdbe59d41db4f58c9906bd8d659e405f8bd812a01740ab076969501bc1e629c403302aa27e189803201b8d7e3468d1e3418dbe36b861a18a91360c0871689f851a0c681ae252a14a06e83420d48b8a02ba2866b987869e341af146831a89f8ab20d383622e29c5a06b81faa434363658855a6b3434f54a952e546951654795ca53d431b0d381023c5430302380a909ec36249340ab18a80a906bc1ae6df40ab00c851a09e834e189806e02a924e4ca855a36f939902ac61a01b862644d840600c851a09e834e02a8d1e36f836aa35844e0c0837606b8b8a7259a420c398b90c0d4f65469dea522427b02a862600c851a01b8d7e2b08dbe0c6827a0d9839602140ab36f80a90b1d52e0b1924e54b94f633b830102ac62a02aa39e1898032146806e35f91363418dae08b839a0d3839e156932a24299750e6d136146827a0d9839a0e7d24e54b951654785e663d427b146827a0da439b156a29e0d440ab186862601b99724e6a39e6ae892e00c8d7e17c9a523418dae08b9af66b68cee2eb879a0e6862e3c380aa41098c63d784e222880a629996765b6a8d667e439b4e6851a09e836a54aa6160e5c2360d44393507803a556438f4cc803a49e43770809c590dcd37e4d788a64d0436b39da2150bdc2f62d9436728fa53d0d8d32a15693990d4d67615696050d3ca3e93e403336b803106ed90654a410b33b876500ccdbe00c81ea042862601b8d7e3468d1e06ea27e080808e03d8c5678a85aa064a782a6341bb18a809e1868202315a37616885aaa35844e38b9e7681582fe1268b3a65a997665c993e52c985a28287c100cc10a189806e35f8ac23478dbe186862a027803289f8f160d3810216a820202380860d080f22e281ba10aa98d06ec6da06e9d060689e250d3c03289f82f334681461c541bb19a866657941032b0a7aa04080f303c9af5040e7aa0d089a625288ea28fa27e03a98d602b94360798a726b6403335f806e189810a3468d0636f861a18a809e0bc8ac2080a376050810200c83628e7822ea67890e63f8cee0d4900a0d381ba54a43630218236581966e59d9f9659943533a0a5565de9675040ca3e040434f08d960659b8cda59d414305083150bcc5a228f82f289f9d1a5e942f316889a62ac820207f9fc23e142af8e795150a4d96a64f991e657996628081e6161410b189806e0a4810a07a82ae3468d1e36f862a0278202315a3760bc817a68881929e08e4105ee14a032817a00b43174e793664ca939a41f89e68c78cd90abc10a07a82921898ab203a8d0618a809e0ab844e2ac81ea03a83aa00ba26e2788f850abc40603a83160ab410b186829218986d61b6862a0278dbe3418d1e346862601b8d7e2b0810a0d489a609b82020bc808e0d343533478d0636f862a027810a346862601b8d7e2b08ad294f82028dd82f2254834f0219e062e283436b380ae599431b5e59399042c40607f831a1a282ae0ea9d660429c490c6cab203a94a63e143176ff8f850c0d402545951e0c080a60c2c9be350430353d94020799402545951e2eba5a50a4c2928bda21a278805e07a8ab2341862a0488f850bcd39a41f924e0d39329050c1424e742931868d1aa17862a0278dbe3418d1e346862601b8d7e0bc8292853a1522e283020239ace4828c5265843038549cd67088ab20be810a64aa1450bed39a41f8c524ca42f36bd9a5659e99766ba9a1214099fd0a4c5020a442cf07988ae085414305092850a4c8620a442c753d866a50042bf810810673142bb33b865eab341bb54b951606e951d0abdcae042a06d0a4cfe658a4283159969e5a088fe2d18f32a7c805257b842a56741db5a8947290341cf59280ae69f415b056927a09393f5056c23a090924101bc06e35f8d1a3418dbe186862a027815a0808c55056cb06a1285f20768402056a7aa89f92122e281ce086c2825af41cfa1286e69ea9212269894a89f88ea02b9b6a6a99b2a6d78a9e18e876e20a88525268f4e0548f0a073851a1c8415ba128b06076840228f85f208696be58896b22818c520569982620963d086cb060768a3e056a84a10085f2660827a14687223bd8efe3e2821a09093e5086c7022b0803a484a39e08b821a1a98c6e8e6a2ca2ba421b678995a5259a99076cb0626988eaa128a3e17c8402086a7aa89f894a0a4818e5c081d2076815214682ba37b82ae5ab982a5a5a3ea5a242bb89f86e602b86521c88ef63be8f523a0a25e0ae8dda6c49b4e7719b310aeda8e69fa47269a429310099820a4804260e82af06a96d50a4d8360a4903a412a25e3c28722146851e07399ba66788fa662421b056840217c998209e851a1c8821a3bd8efe)) (q (ReplayFast.packedGroup 6 0x8ad62d7840208e928a4a484362a9879a3dfa0ba49f8ffe113402b0128027002802a00981b23628021009c62a027861a009856608c402b00280028eb81ea01c89d6089a26e18a82f2027840200a8d9e60c402b73081a20809de5002c0028a380022b5803e00a951654a8b46021800a500809654780a6186862a2d794f652c91369c894d63ff948a039830e750400b02180022b5803e00a951654a8b462b8a3ae07a800a275822689b86ca52283f218a8b5e0da85a20bca071021c02a00f952a0008ad654b8d82021861a02582c5021cc6a3608ad65458ae28eb81ea24e89d6089951e89b862e1e68bae629809a298402b39480022b5803e02585e60218b5e01280f2367802903cc242501a27a50380c61aba16a4fc8ffe16840870008ad600f8096179841204b808603c824203d940d021c62a02784120008ab22b8a3ae07a89c62758226021a26e0bc812904bcd9e364958104adfc683083367a740f75078e6e50640f30909405012ccf20008ae28eb81ea21b89c900fc00209380f2025805e03d8e5224b804a08d8a1e59d966a0d4960659b8b46314816200f40b33ca8f2e3d4a25e02c41036af8d826ae40f72b5a9a903cc24e0008ab22b8a3ae07a807227189d6088822603c804a18a808644d82f21019c9672f833671840f3000a3ae27581ea088822628e8a262b8893a01c824e2b59aba6ab9ab203c9abe00291426799a3e150862a6579e2a0bc845a0af40f300c995d02cc0f622840970008c39021c86a91f405f000a71d00fd3d237a89be32840331568bae3608319000cdbe025a27e0008032371803e02c805e3e089a625288ea04aa84a28f8d7e06b80ae1868102694405f36fa27e545951a35f8ac2021952a017a14a18b951e1e68dae852951e35f952e31a9741025c62a0008095037cb4a211400302c803e3718d7e000a7aa746895228e815606e400336b8dbe02c803e371803235f8d1a186862a051800203c8a3e2698afe23a894e037939a6bd9aba6949ada33b866a029830a0b340df23a913617c812e08080dd04bc12e6959aea65d9a1267f412f63698fe0a48cee8ca99ee62999e5037c20a44d818e05381d65e884567ee977614680de7779e9282d9d5205084c2029996503dca5226340f354a952e52c94f65488a0631493922d182ad000c03e371862a44d8d06346803235f8ab201c8a3e2698afe23a894e06b81ea139822e0808f86000832650a40b302c812e89f80f689f803e371862a44d861a36b8dbe3478d7e2b087860d9834203c8f162e2813e02b9ae66ae876e01b89166b6894a879413f35f83025819662117966d04bc19a07340b3023819a00c80738e7807900fcdbe00c8dc604b807200fa27e35f8ac202c81bea1289a6019a7aa056813e4848d1e18a81da027a9ce07f8b8a7a58042098911906fcd7e36b958202b941d02ccdae00c807204a834e00f812e35f95823468d1e18a80b2027403f36f823a01ca27e04b803200f8d7e0dd8dae18a96be5a3988a588809e2888b4606f969a07f8b8a8608f325a941bf36b80ea06f437701c836736b83650d3c072254815700b80ca36b861a0d3407336b812e371803200f8d7e2b085f2073819a28f89a623a861a0e58d1a3478dbe18a809e2c184020559212076807225081fe0908fdd07fd68e5af845e5ac40734848b8a100895e01c81fe0908375076d62222599c9055cac2210a39e2bf8eb2076824266a93e641f81564ed41db5a396a65af96b21538a1a2d18c5207643970738396104822d0e5c62a073812e4bd840208b41ff4bd845607f92cd0ddd5d611595aa07fc2627a5412f00c81fe2e7837607fa27e04b83961868d1e36f862a027839e860894a1e183ae08e954255595722458b8a94243af5a2969651c89162e2a1e50e7c39a08e950e550956660b95550e6d65a5a296a260b96950e5c08e07f412b269812a941437734e81fe0d9c61a0d941ff04b8dc600c8ab23418dbe186862a5d881ce28f89a608b837611582e608081fea628f850ddd7ae5d88d3a0dd86d608081fe3e1814e7ee9ba64464377703992908bc62a371a426941822e0bcc3aa113422f18a84e634181ea2698d1a2ac82023e19b926fe849a70641cf18a80320e58079053c18e15f81d504bc03205389a6056813604b415b3468b0504bc61a053812e00c8d7e2b085f218a809e05681ce0bc803a194920a100822e15382420e342f332182f2153927a585960e3f0a2762a797550bccc6a099c1aa5809646592a35259441cf26988ea2b08072a3ca9ce073803a194920a08b85625be422f1c88ef63bf8e823e2a8a23369945073d80606a964e5928ffa564415b18a809e341861a05389a623a8a3e04b8d7e08b894e05681ce15382424cb41cf06a82424da8a5a4dc415b07381aa153927a582815a58441cf4a09646593815b0ff9885053c14e89f82f2371812e053861a18a809e35f80ae6108c6a02381aa02ba27e321960259196528d481cd053c12e34e8d7e186862a0278266051815a) (ReplayFast.packedGroup 6 0x58e82464d742ab4bf867a49f4293507824649a428f08d95810a2d27e00e93510a0ca424a7427b5ad8d825ae42673a38d5108cc53e08bc2867dd42273638d9a5af42233669419087c40e06a406b8958069086cd8e4a742133779dfd07fcd9a59641e32d2853e85a4103040a141076cb4a5bb41cf338a4a9072c04e42641bf01387e106ecbb23a240b302c84ed06cc18aa5941af3189db106ae2922498b4e64b419fa7694c1039d3024bf80e64c641972d88f95056cd8e3669a39055cd8e3669aa5053cac2994414b2498b4690f414705193e502dc3f202d41474dfa3c64d7414336081a904fcd9a497412f36388f104ac49e12a41031cb989503dc0028b040f317d8fbd039c53e0ae40c719c97d902dc40e50840b38d698ad001c00682740ab35f8005027c9067ed40973669201021c30e33b86360f58bb292a903a4108ede8d58f3a0e881e29584073197866a58d405f44c93a5012c18a2d0403f15aa36500ce81e56e40270919071008c2860c39f41006c23e437400b39e9021000c626000a71e008862a027861a00680020028e52009402b049844d009e386009951a52c952a5488c5200a924e89fa6f61a5951632a951d00acb8a8e189229568f45009e64e00a803200f8ade009804a4e69ae66aea6f605889162e28cca6b6404b05f8ade009855a012a6f62b8902a1a588ea18b8b9a0179ad66ac9a4a39c919662f8f5a3ff8ec607299f1017c55a288817e2ab8162314828a3da8f723d4a282017876e2d190161ef405f2a79a3e6ab8e3e5d9404b156938641f82fa2458b462a78162a3689b68f940274ca995e65aa6f62458b8a1a599662e6802500fd286581967659ba27e9bd8c52598966a2d18e1d00ce64e658938a5999ace4828362690a27e9bd8aae05f81623149aaa6b087be39c8c6e62e8ffe67a402b993802a08d960659d966e2488b8a2888162314a46e956882a38d402b08d9665008c0029c7862a027801a000800a00c80228a3a64e8e18ac200a803e012a27e9bd8ae21a588ea2e68b8a22595725508026559404b225926500fd23289f803d00ad5565028e92495402300c8e52006800a99380028e1802a008824200fd41a504940601793f500cc24e00a8e5208e80020068b5e17c800a186862a0278032993803e41f96ae5a096529bd8a223678b461008b8a0a0a0b900fc002002801a993862a02785f200c8b5e00fa38603181622b8902a1a588ea18b8b9a01ca6f62e2804a3be8f563fb84021c88c2a367968a45296a101cd29a4a2805f367845d012ca9e3bca25e0a280a900fd61e5828fc289d8d9e2e2891687da1ee21fa1f900ce64e8e1920a100a28e40a862e08e80c65a5967e5838c52367a7b100ac0022b740271db8a9e00c401b000a28e00640230909409006c00a000801a8e1802218a8626027802689fa6f69c78ae223a807200f92126da99ca00a9b2900fc03e3649ae500fc03e89f805e012407304b9529017c03e89f8162364810252f9ad900fcd926b34027009801a189802260c939900ac16252f9b5d008c00217c800a006a386008a27e9bda71e2b888ea186862a189809e00a92125609b6a6729b5e6ca81624cd402b89f802a00f9ae66c79b4e60b9a9500fc02a89f8a9e017956600f9541017e27e00a804a0588b8a0179dc65268f6a20a9ada08e828e0e6405f89f9aba084840208e82aa0e6404b2a7998a66b803f1db8bae2e280331e68fcd00ad5566b3999e087854a10082a9008c0020028026006a3864f093e6499861a18a86264df8372027939a08e929a8eb81ea5e18a2628d87864c6907e50f93b1006c626009800a000a386008861a18a809e006802a89fa6f69c78d824848d9e6ba9abe54b9ade65d816252f402b000800a0098022186862a027801a9c7a38600a929e49a823a4e7402b41fa3862aa8c6a362932a4a1924e0be827a2b7817e05887be4e1401b8e1802a89fa6f69c780ae006821a484401b00f801a581966e00c940100fcc6a031826500ae3862b0838e00497969c78a22156907e06c81623148c6a7fb8029008c0022b8a3ae07a89d60888122000a3ae27581ea089862e28d800a28989fa8e1802617c907e186862a0278022484926a4e793464e09a5e2a781620a28c521328f7a4d88f0aa3583ea3678721008cd82008827a0c5402331a907e00a803e4908022494403f159819500ad3324db9a6e5d64027002862a7d64023153a351002c0028e180029b58626000a28e002802249380022b59386287939a18680964d9932a09e938e2a9879a009805e41f82fa05888fe2d186962e680b21f7819e1ef8c6e4d3a3fe3ff928639c9305009cad64e1939e31a9166360a685008c0028a3800a00085f20089266186862a025809e4929242009802a49a805e41f8d9e48c9a124918ffe3d980e611380b6755402b2b592522868d8a05240271538ad6494a3ae07a89d6289822641f862e3678b464864023002802a0098d9e008402700a800a008800a009805e41f897218a809e00a8096))) (q (q (ReplayFast.packedGroup 6 0x74a9d0e1da8d8251c421b4a7926e4a6928e41f83764a24157037809202d8072a83851a055821a59596ba5ad94165a495a209e8cee31a840e2d28a22011892232987c2674900a40695f218b8e82381841e9e78b9a62783c5086c51a02d8092037815601ca7c6089851a97781c724c8b4a094940a5078a9a31aa43d055d2964a7926e4a6928e0868c6a2d2891a91640df02480b601caa0e14680de0558ac29c5a2de9b28dc627e8a36200806207182ae4468236513a8ae0be8c250abc78214682ae0aec01608d82b355595725508b4e32e42af2d282ae08d82210abcd82309422387f903655141c707183c254341c70888d82071422308d9511071c03a08d94fd055c07202d80de0248246101814708d816d037c0b601caa0e14680de2b0a7168b7a6ca371809241f89fa28d880223a80621e0814605592baa0d85e1056d07e055c15600583c9055c19e05582b236093464f193b6058805238a41573098281051d3824df83964db40df02d8072a838092044a6320e2a5de037a7c5044c0c24f740df284a646037a82902dc072187aa0e8d18d72a858732044858e38c8146055815a0f690f29f182524fc80b6409415b10693fd055d27e4a0926e0559275051c1128d18072a85858ea83861e38c8d721cc814698c815aa92a635056c2469f183026be8c4d051c146056aa4e4d6415b420823e48d923e055c3e64094147492823e4de4113a85aa0e95f8c3e35c873218b959636ca34601c85a67a6973a98c8112470908243ca5de9c882367c84113a94a5de116814609181120948221044ca12952a062094901e0448df2502414728481463af900a366a549051e5e29ac923101cc61ea838576a29858a164851a07180721cc8746107801e02481560ae81460e692a2116a10a66d9bc5051c15a9a582ae116a10a0d88145056ca120d3815a0d98b4a091963e1f095dd0d3c45a0d382261449426842434f116865a091838a8424073071861ea2985761628592a83851a024815601c82bb0ae961a670999a98a80390aec14e0d382ba57f82464c842bb64e8a1207f96220ae958907fc65a09193324d180ef246843501cc5921628576a29815614681fe01c81520708172489839a116a5e603083ae09ea72203b80fa72a43af0c5969298496a901cc0720e6d63668d9a326858397360803901cc51a11680725ad93de6db977e1038396043407311680c201c80aa09ea72203e839779f84b6774407311682be93487360c596ba10380728124317980900d030c38a030929507fc5921628576a29815614681fe05481720c5815a0ab8a120d989328df824658c436749f936203792a90c5c45a0c581460d882465af96965ab8cee31c865e2468a9a2a843170b883160d8c246089431731b8dfe0ec959e48289322d2a4590b8c38a37f907d07fc51a76c8c3e07f815a0ab8a120b8824658fa44a58b42e349f93624aa8b4a4e441ff146845a07f911a051824608996be934865e103873681241470e293e6051929a31c865e3d241ff2848c6e07f8246089a54a4028e828f19c8a5a641ff0e2a54a4028ebe3a0a6b28f1929d055c1da05583b5076c3960ff415705581da05481720eb839a5c4882e67541db1469db230f965e0768c7231a99dd076c1da091965a7229649076d37e722936d071c61ea838576a29858a1648d7236caa1695f8b621cc81c6a8b81fe076986e2a3aaba31341db1cc857616285920b896ea614993636681d90b8c73216285920c58362164858a1cc831618b89920b8824657643174be93424a98d9a0fe41ffa85858a35c87321648db22d88576a29819a93480aa07f831658d8366623935a68c8b4a10380a20369d510c5c45a0b1831656896de028a49d0c5e8620c084b679f42c74c583164b141ff36ca4d215d859207f8d9a0ab41ff1628d721cc859236caa16a29a4d202a82c60918d9a56995f60f881fd0b1c5923669089071e8a6a83a75ea85861ea83ab0e2df858a95f8d721cc859236c8b6215d9596a2981c65cc99da62a830200381ff0a182c5071cc3e07f81c6070817289a8f965cb88165ca8dba956972507fe4d207f8246366937d10dca9a981437342a843642942e30a182e20f8837110dc65e430441b0949655102ca12507940a4fea5ea2479031101c2360b343ff6a7965600e9a790d0ccee1168c720d08e250fec3e60a19f550faca9a42143dba9296350f2d07e4f093b20678cb90f0c2364df434f0d393410edd32609196010ecda1229743af9d0937d0e7e4764db439b37f96c50e5da9e0e3cd826a84377360a97d0dcc7367d5436b99e84f1043ccee31c810d0d9c36615c858a53a436751185765c6436309195890d4c0aa83e434f091961d0d0cec23b785d90b8c3e20a19f4d002c00a0b8431b34587550c5c2860f982c50c2d63603195f10c0c3e6103931505bc72a05b42fb5128d8251342b336092690a8c2a20bea5020ac42a30be9c760a89c910bedcc29409e9d0b3d57a505803a55442c781d9e350afcb3656842af) (ReplayFast.packedGroup 6 0x26c811654d898903fc2466dba8a60a340fb0148012037862200daad20fe931a4f9937e2eca4aa41090463fd8fae03e93de1eba6ca3718ade0f3843200788ea0678c3103ec23e499a33641f809227f910a4f040530048036188aad203e80fe014803a044809208d9491044c20a03e8112014867a02980926324053a298051044c0fe03e803a0fe81120fe820a08d80920e44113a2980926d040ff03e803a1888036004aad207f820a0fe80fa03f867a029809204440ff0fe820a024828103ec24600480de1888036ab483fa03e823e2b0923e02482f903ec0fa00480de00d8622ab4a33641f8a9631a8a1203f9302a82891a07fc0924c340ff2a58c6a2848ac219e8bb296c8e8a40f89263e280fe07f809233541ff971905503fc91a2848b4a0248c96314933103ec3fa42340df188aa01029c6229b28dc623a86160d840130fe820a188803600487ae371841e1d48ed61b8401307f80de00483fa2ab820a00d862268c9b6e06186760a49a9e079a3c633ba5de40e90424118ff611c821603e80a202980fe6439b5610780920aa817241799c10aadb3e0269b62a528826a8d8b9a30b8b7e0d6429300d820a024860a6cf990e24880a20fc84ee02c904200782be3818ff6045a59a96b40df00d80de2b087aea298dc62b7803a10c801e0248b6a2e8831685a41ff0918011037c012091805300e8092483401308286220148ac2a298dc69c58ade0248011014c05242240c341f89fe44240530fea61e00d80521828092082811228481fe08f80c203741ff4d8934a4d48a9a62d40c307f80c1037e82608280de98c41ff0fea61ea0982920618a120aa9b9a07f42ab28492ae0e783023e9907e3e294964c9429328481862d2853e6818c26674900a29a8a561c08e82553898690f821635387964dc88ea3f440c3284823e0fe820a0a493820309a064b383020ec9345030d00a3afa6b24d140530fe820a014a61e4d692fe4d88a122ec82aa35390463eb910a0249351014c3fa082805202480c1014c3fa188908e0ff836602480510ffc20a0fe86220a2e9c61b840532849a06031901e5bd930d004c012014828a4d743fb36c8036188875e0fac356ac343e705992690f8e85250443db23a89169218cd50f1d6f641143c37c1904d0edc0360fc80c6007a0790ebd36e22993310e6c046737823637b439752099a10acc0160ac40530d8853a7158b6a00d8052358a1690ddca2609b9c6a23a8859060c1829db437318296550dbca9a2468e8906ec93206e436700d87a5014c0360d89c5614e8052563436300d801e1d7434f156aaa10d0c61e00d841e9ad431715aa31214f94a90c0c09216f42d3685999a52592090b3c2ce155852258e42cf57f853e587414705199c21489a310b1eb0a7834107041927619c82a90abe516020426b15a853a4d74267527815653a41db7c6a16a0b49d29059d24a48f92661998615055c53e0a184ee19c80c6308903d02cc6722ec80b1051c5565c5410719d82a900dc08a00d407307682ce0ab900e5ae403701c858e18780368a68dc20518d360d5a6c61a681b6a838e3204181560fc800605991e21498c4d059d7060598341055d33e4d682c6003414716481ea317aa3d041c072187803637085927dc8106099825205190a1041c07200da29aa8385927dc90664238d8e065407300da71a054861e7dca29aa83851a01c84ce1f1858a10ca716055a6c618b83020c590b64898a220418c3e47891c23869229041dd1202a8a22995838e978845a3b3826a93581060d0de7e12ea05d0c5ea0e18780368a680927dc807213387c6162a7160558302146825205b9d1242f90b230fa5ea72243030e281950bed2ee49a925649283ea4994157a8380368a684ce9c5858a1f181ea7dc80922af8d7e1cda2f60558d025fb883e22e81960be825247891c222992290bed2ee42990aa0dca0fd065d04e41a908e229906d055c61eabe407300da29a01c85a502de06216e9fc501cc0367dca71a187a4262bba8a613981c21cd87323189d12065836d018ca9a2a5920900dc0720188e3200d90f24248252414403701880923708e3215e80b601c861ea83851a0c88036317ab220918155099c252430415708f924249a81473639d1100dc036091a632051823633b81e6ac78aae554956e9d594c60618c7211684f23b08ece3b192b6a52847240f9562209a39a1418d51051c23655f40372ab907ea09897205193be4de93e2498935a4cf81e633b817e2828c720d08e263b08ece3b192b611c8f2240fa39a00d8265051e82627f8a9698c823e49a92ee9d58d8e650406302d8072a83806213385721f180929c5814605596be596941a5ad963a086cd8e2294157055a63208696ba505827a0abc8a60e6421b089a82233b82525028a9a10241574a0929e48c838a229927d051e5de0558246076839a0518315055c38a044a826987a632284823e037d26a4bb8436495406302d807202480de055a7168b7a6ca3718a3620080621e08dee086866e)) (q (ReplayFast.packedGroup 6 0x2af9f7206292c29da84e60d58052120406339490f100fc00a80980361888dc21d784321078752a83a62200f9f725ed818a4b082720d58482983805334b86aa29f807e7cd9eba2ec8bd617191c900fc0361888dc21d7aa0e8098752107801f0fa86e1002c01200d8062002803e0148ab21eba2de9b28dc62b7843200789c627489d61fa80820059cea74a82d671d405300f96b655ea29a7dc81f2608403fa299225002c062014801200d806e0028ab21eba2de9b28dc62b7843200789c627489d61fa80822d281d9002c012014806201b862200fa29a7dc834207ca5e645d83f20028366007862e48aa5b240f8f8a42d8a220d3862200d81029609fa6810848eac0400b0028266288856a02c400b2d2829e68d957e600800a25d403f01b862200d941601ca346ab480de5ae95f24a8965631a83f22eca5b233b903e3e2803e0d9801e5ae9416288961a15680a67d9403f288803d01cc06e5058a22188803658d85420318366007836236c80e6182809201c9619039d6ba58d803657c86e20fc8bb207b809233d9c026ff83b65a48a922488db681b40c758d8a2200d8b4a03196ba97383720c2406f00d8622a299b728a680929c69f720d081f290997b69418aee054a5e618b83f202684e601b801e0398bb296c903e4108f8a8d582d20e889224788e3aa118c622c740e79799a366d0aa2a6d9406f979806e0519b429849b65031c29e36c8b6207840b32d281561f099d901bd17605591c1018c01201b834243d862200d8012014806ea85841eab48342182874a02480b224c862e01880c62a6962e502964a229960d031cc6a2848ac2981a631018cc6a2848932031806298190d9018ca9a018830256640c72d282ce31a8a1290f8a5667440b324c963e5a696be2a68a122b38fa63e29a0656aa82258f83025ac9496588406f01b862201481f203b80c602c825242f40b30148932188803601b81f203b80c60248ac25ed818a0fc84e602c801e446a26625aa06e822847681340b3941809a5eda29a02c91c5031c0c65ed825242740c731a8a12024a29a00d83f203e80c60d9801e18b81ba96c8a9a40f8f8a09494ba03994dd031c93228480c6185825219994d103ecc6a284a4262bb862e01881b903bc06e7dc805248b9f7245f80929c69f72188893203ba29a00d80fa0d9801e09483f29c69f7224c80ee284a29a53c955a91d8fa63e280e698f40fb24c8b4a09494f297a955a14fa45903bc1522bb84e68df921d01bc05200480ee43d80fa037862201b80fe0d9862e094809204140ff2608932185825219993fd01bc9320378c6a28486228cd809201880fe0d9862e06e806d03fc9322848ace3ea8ff631a8b4a90fa5ae15595d903ec0fa34e862202480fe0d9862e094810731a8a124fc940a2a681b903fc1c615a853e4fe40fb24c8d3a18880fa0a2836503ecc6a2848b4a03e809294e82ce018a43d03ecb4a9a4861657895de33b970903bc01243d801203ba34643e40ef014801200d862203b80fa03f86e236c875e0d884322d28b627e6a77e85a40ff964a82103ecd72a0840ef004803618880ee03e86e236c875e0d884322d28b620b3a16903ee432964a53a054963e5888dfe5ac40ef0048d7243e40e714aa54a029c102123a04101be60657840530048036014806e10783421eb929501bd08a0048052029806e07ca29a00d90821eba2de9b2a8a600789fa23a816604180e5014c052004803618880fa107aad20d0860a1d2809249f929a4a7928218b928e31b8a1203b40fb42280fa07ca29a02980121888a1203f84da039836503fc0a631a8a1203e81f22b080929c6a29a18880522ec80fe0be81060d9862e96c90463eb910a0eb9351041cb4a031826a1f0934903fcc6a28481522b081ea8a6a4222bb862e01884e63a282e2246935103ec0a6004929a49d8a1231a80fa4a0a4aa4118fae44280924a340fb00492762ec8092037928e041836d029c052423406f00d86224a6929649d8dc6029862e1d44053004862200d9f728d18db24a68362a85927e08c9275004c036188820a0fe80123948dc21d783621d483ce107862e0148092a8386e2809806e09191762ec80a2082823698c92ee92a9042381a3563fd83a630c82c2045406f08282469a3405308283fa004862200d8dc21d4875e107805218b83ce3948aae41f8972024aa0e1b8a02603e80fe45d93be4de92622ec8a9e079a4aa33b806e05f8a0a40e90424118f3e4f3a25e3fd8472209821602683da30b933e212816226240ff27f823e48f820a08fa63249583c692a40fb0048dc200d86221d7841e1d483fa082aa0e1b8a026394a82a4f840535bf8a2e1b8401300d8622004aad201480fa09180fe643a8a608d94a103fc0360fe801201480fa03f8246044809206787ae9b28dc69c58ade10c801e25787820ab8b6a0ae419f082a5dd044cbb20fc867a02880de00d8aaea29a3366a79b6202481e692a8cee6cf903a41090462488a9ea52a25e3818ff611c8c2e085884a) (ReplayFast.packedGroup 6 0xc9136004914694ea33605c86064dd90fe4499f9244b85220da403326a8256096824a34e8032017d0ca004914605c8b0628c8d3a2af81ea02080ba343a4e5013d13626a8256096923900cd3ee02e9239004c032432801244d89aa09680fd00cc01244d824a26a401300c80125ec8012017803226a804e09192e1013c01200c804e01a9461013c032004804e26a8a96181806205493761fe90fe60385560238c6a314889e24697fd018c0120138032030980e01881dd030c012017804e00c89aa181882e03990fea7f97e5018c032004804e26a806643f882e809980d004c012013a02615d8a4606381d6054a5c643f829601789aa74089aa20b99bd004c04e181806215e806a51580c205486263708011030c05e26a824648e804e25f89aa18186267c080c21d6945e30f94520739dfd018c05e26a823e018805e26a897e18194560399f0251740e731a89fe33b81e619aaa5640e903e3b7a25e3e294da8cc84be967406b039805d018c112017c04e8a6803226a89fe2a5860656f806a49c89322b38fa289780628a689aa27f8a9615d818e29180ea07595d2054805e56c40eb8a689aa15d818e29181d605494da56c406b013a29a01a90463eb860626a89fe91d808e570406b013a29a00c95be0a593ee25f86067c095ba92a95ae1d6808e57495c231aaa7e56c406309493ed013ea0e013405f03b898d013d12a44b8c7200c89aa27f8a9634e86068f1865e411a60611c8932246890641680ba013808e605404f26a897e02397fe570823e8e69466026806900cc62601390fea83803201789aa2a586068a48f9e3a0897e01884ee8f197924b7958606d80e9018c9aa18192da5f2824692a95b65e381b6561404fa83803201789aa2a586068a48faa3fd8fa68f5892627f8b4e01392da96b821e07282465e38b9a5f598a256d404f26a8a96181a2923e78e8203e4033a81a29a01789aa2a586068a48f9e25f803204a95ae1a3804e43f84ce018404f49c89aa2a586068a48fb63828fa68f5892627f840e2d381be072821e013876e5718b9a1f795c21e5883a62788e504ac9aa2a586068a48f9e017a29a00c8e8224989fe04a824608faa56a8292d248e92f2319868e164850904ae81e26a40333a089aa181a4aa00c40eb09195b9017c05e26a8a96181a2923e78e8225f8d3a18980ba03a812a574813e05197f692a823e5ea94761a39479051e2a27c0413f34e80ba574862618197de63c84ee39a97f65ea8ce607b8f7504ac6263e8a25e26a8ac21818dc21d785926ef81177448d4693440eb18989aa2a586060f3843e10b90fe06a9afe2ec8b7e5ea8dc20238d363919799017c9aa2a586068a48faa3fd8c6a052851a189805e9e6874a0f3813e2ec9121017c9aa2a586068a48fa63e28c6a189814a146831e3108c4a30f80ea3e78e8224986e627f862e71ea5b29818e8a3398cea4488ba634c868e183805e2df97ca3a787da6818415044e65a26a41078e089a903fd05a34e80b903ee3c644b40ef1648c3e18984a5039c23e26a40df22992dd031dc1e33c88c9030cdc29d88d3502fc3460d6913502ce5fa02c9f260ce9e7902cc3320d2a039029c25a0929051020c1723ae407f4818bae47d4073345a4d101bd95e65d99662969971018c42692440370f78bb20c3a4aa19994e5002c08a00240173178175002c01638c800a265803641991a609490a100dc622002801638c80aa26580361298c5e05d80530c1803f04a84a211d9d9d007cb920d64017188800a35f809200d806e018803e2b0a8a62b8a3ae9c58ade1eb836223a89d627e9c562da808225787861078072005a29a89b83562319c72007856a9be855264d401f2f6aabd005c0822da801e00580520e6855297640532da83c9007c0822da856a0e6801e056805101cc0822da83e60aca8ae360822100fc6220028d7e00da6ae018800a01c816e00f9bc602f838a35f862200d875e0d8a5de094a29a6db9d5a68c40730028d7e18880361d78e5601c8aee318403f002806202f838a01b8d7e188803601f816e288803e8a6a71a0d88752054862e094838e995a5e2965818100fc00a018807e05b838a08d803d01fc00a01880be188803601c8aee31884a501cc00a35f8036188875e1d4806201b86e28cd83563834063188ab0e0028d7e018406f0028d7e1848622018c036a214053360929d00fc22609e401f4e08d824df401339f816a0b1400b1888036004800a3948dc21d787520f3841e00f801e45d805244e8a2e8d1869259596aa5ae9296505a4aa2ec903a410a25e3fd80925a4892230b961a2dfa34a0a6405300d86220028dc21d7841e394801e45d803e0d88012398941658d853a08b401f00f8036188800a370875e398803e00d86220028dc21d7841e004aa5a002801200f801e44ea34628b8092394a632a0ba4aa4118fae014893209483e1014c0c24a3401f00d86220028dc21d7841e1d4aa0e007403f00d86220028dc21d7843210783623948012809803e45d8062)))) (q (q (q (ReplayFast.packedGroup 6 0x3391fe48aa2ba4788d921ad40cf0028276031c206027cd1638440770d68346004406f3948c61018c04600291a6462806214c8536428846246a4063000800a13482764b980120229066018a2ba461406300284d246285ae1b584e609390a1011c00a01191a646280021bc4047011800247f922a0809431011c6f217791ce481845a1979002832849e7aa400b189800900ddec27f9832681840230cb9e79002c022002806200d806e17f807603b804501dc00a018873a027834501bc03600880760f3873a1cc84a602c804601b80c612784767b0406f01d873a01ba872ac391e236391e901bc0761cc873a011805201baa0e07d906e47882520918d8e42a90da40b91e902cce52791407700280620d18b96221832a9b2808e01d409f1cd80dd01de9c601d4047002806202a9efe83ea0164c4847a0c98732040403735c85de008800a018803647a8046027833a0cc80ce123847603b91e236380d202ca76241b40ef0088dc638ca71638481ad034c00a24c8d8e034877a02cc00a018834602c87467b440d37c29f0e3459f11033c00a7ad8b96221808e9b29eae01dc07641b409f002806203380d2795833e098809e7e840d311d84867969e6278c84de46c857215e910e4798b622d29e69033d1ea2f1915e2ec9e721219fdd011c5de35c91ea0118bc645780ee2eca00d011c5de35c800a0188046a2c83ba0ef80d2231906e0caa6ca01dc932478404703385de002806210b842641b910e0989ee279084de46c850215d90aa01d804671940ef17791ea2f1915e2eca18a0de9f89033c5de00280628389fce7d79ea60dea726098915e027c4264434037008800a01885fe00d809e0339ea60cd9fda2e588869b280aa1988746037cd1612940cf0278022002806217f85c24009ee21d184920378e12784409f008800a01885fe7f39e5e11e84927fa9dca1d1866238480a900dc022002806217f834600d9fce79784960c6a01100de7261709e8a0c99ee1008c00a0188036008a72a35c809e10ba8b203483b9027d1ae4558bc60c386664ac402300d800a01880fa02791ae8d19182a85915600d8022428800a018843e1cc91060a1853a7ce409f00d8022428800a018809e0338dc6370873a1cd91a646a92e608f8542434869246040cf34e803600280624c483ce10b843e1cc91562f191060318bb27ca82a67e7409f34ea1663608e5246a403741980364348246027403700d81b6419a426428a71a09481769c591a500dc0ce00d91861a1a72900dc0ce0d78035033d0664349ed6027d1a608da8a64284037455800a018830e13990a207a83de9c681769c59f7285991ae2f180362ec9fbe80f873a08a40370c383de026803667182524d180ce048811e02799b103ac0023ae40c32ae8cf200c8c5e881887218a815d01bc00a9d8402301b802203a800a9d8800a0188626ac3814e03040eb008800a018862601b91aa36680ea36c91ae03b915610b80fb9d8834503bd1aa31a8d9a28484e6434867a96c90463eba4763e440eb46a800a01886261d7aa0e10f842e2d8918644191560c38b4a80c4023139800a018862637085928098996a8387521d7843e10b86e25219186460802244140e70228011037c0aa863406f469a38635fa84a28f8e52a298ada252a27e23a806e9ea84e63e080de05480ea03b80e62eb8a5a667892a66e40ef0e599c903ae27e582919266240e766499ae2259611037e27e28f8ada394a8a604d813aa63a395031c00a0189ede04083327fd40c30d1874602c40bb15f84a501ace2e815849a79d405f18a8011013c202129403f2218ae5004c60626a8012449803e0178abe07a806244d804e096a426941818a4bd86ba1b186ca4b792da116806a4bc8a4a31d8daa031406b26a806244d825a00f805e00492f6013a4261b292d21b192da1ae92de18b81ea2af91261818a1233c806a451817228ca4e501ac51e11685f6314949626b9881018c0124549f72017d0ca041803f00f805e00f89aa02e9f7244d8256425403f44989aa18180620548172451803e07aa50602e8f6e93a80ce44a8dfe4538bca944403f26a803e80d9135018c0624498c3e2c1914631489aa00f913609290ca9e1914d018c9aa00f9136092801201a80626c28b0628c8d1a45490ca8fe9825018e43226a803e44d824a2b0806243281ea941a3d222aa4ea02380ce0488c627e48912843406b26a803e44d824a3ae90c900fc012454a4029648db28d1aa16449862601a914600f8f6a1c0860644b9f92432912a4489f6a7f9837e8e6406b1899126004860605ca4d236c9151018c012454405f8b889a900fc9aa1818db2045403333c8daa191401300c8d3a02e89aa704801100cc9aa004825208f803244d860649c92d607a8ea607c80de4b64013425803244d801245189aa2bb803e09190c900fc012451803244da33644a803244d8012451a53a8cd805ea0e818601892de07986064b7a3c640f8ec631c801245181724b5845a5b684f217c803d018cc72) (ReplayFast.packedGroup 6 0x469800201d806236a802e42d85ea116835218a8012014911616580ce00f9fc9014c3f60989e7e795803f049830e45d402f0058daa00891a60008076066802e02a803205da4d100bc00a005800200891a60668daa33c85ee478806218a801208e90f207aa462285917647083d60c3845a7f29fa216682e672681a2030817677040230058dae02c80f5000c00a000907247f8016a1290ae08d800a43780ea36b8e11000c00a47f800200890de00ba23e02f4023002918a47f8016023802247c8af235f80dd008c0029c7806e3849db1005c03e000801635fa3869c78052a6940170028016008803e01a807201e918a000a9c602840470118305028d0de0f391ce02880ba41c80c647c8e52480823642b8a3e2698afe25391f662191ed031c03a394920102ec002023842210a91f20048b9644485fe0988b8a7bc40a347390de00091621b680a2023a27e02b91f247b92020428a3a4f691f5028d162437907203680a20e19d361219d5d01ec00a462800203a802e3848d7e03180ba473807aa3580e101ec0ea3848d7e002918a00091b601e88a602090ad038d0724588bc6114844e92a8bb20c880920d590427ae943a7e2a0f27bd91f23fd82e62e1845a248a5ae0699cf9031c0ea3848d7e00b800a4628002394a9c648091ce27985fe40f801202480c6941a4265e983aaa3c80e1031c0ea3848d7e002802e41c918a42b817615688a628984c646d91eea358192a3c89da89b4017008803e01a807203180020f380fa03f8016424a38636f8101005c0020f3819a364a9c643680d243d8dbe9348016744410343da9c603490d903fc23a00f8e5203e807201a803e00080220f380fe26990be034a9c642a40ff03e803e01c806a00883ce090813a000908a034a9c641b40fb008803e01c80c600290d239491aa36280ef02b8821031c0c613990a200b824e41940d336285f6153a3daa2840c700081ea00b80c601ba9a601e84a6941a42615fa2e5031c02e031826e000808228980ea38481ea2ac800a39480d25fb8cfe1299c6a168888298584fa1f98789034c26e000808221b883e22ea26e064906a09390a5031c00200284d200b80ea07a8e1235f807a0208e528ae85a206584a61ad824e42a407b07a8002002a9a6941a4260eaa2ba1b4402f047813a00b407300f8002008800a46b807a03181ea01ca2ba47a407348191ca00085ae03c86d20ea817a9418071031d1ca002920646b800202e91ea1b580f102ec002a71407b002803e008807a43e920608e90c28e19f0635f922e02b8242423407b002920646b8002a35819207aa78289b80722698082119806e02e4073423824e430406b00f8002002862e177806a46b920647a80f218e91ca98590f901ac03e000862e177800a01a91ce197866619a91b6458a8d6437406b000862e177864e194864a18f915e436a8d646c403f00291fe48a803e469800a47f806248a80220f3807201d806a01e83121c8406b469800a47f80220f3922a01d8d9201a409f2ee9e7101dc5f217da9c6478406b01c80621c88ef63d48e8201a40733398cee17b91e101ad1c2a26922617a90b6093823a42090f2240819289b9176a90809a22c9215018c51e01891c100fc652192863e43c91c237891e1008c03e008806a080807501ac00a47f91a608081f68ae91e217d807234580d201a8402004407302a9312001801201ac08a1049081008c03e469800a47fa43247885f601c862a004922a008806a0278d1e00d93ca78b9db5027c03e002807b47f8d9248a40233488d1a8158e2e1248d920089e9d01cc07676c80aa01c403f000807601e81f63848d0200f888621e89ca2b6403f000807600f807a384a23e3408d7e07da2ba0318e52054851a002809e03e817613980ee48191f254c920103ecab25fbaae21c540ef000807688f8e5203b908a479841217d80d103bc00201da23e2df80ee41b908e41d8c6aa28a61240e907e3bc837503bc002093841203485f647a90aa4758c6a619a61247740d38119e86125a099027c03e146800a02780d243e90da437905243d85f618f9ccaa2840d303491f2037c03a48040d309090762259089027c00a46291aa4348896466407b000807600280ea39482060148d1676c91ae46291aa434a15a0028822462405300080b2745403f034800201d803e1298d1602c4047014847d00fc0d2027800201d804646091ae806807a2e5800a462803e2218dbe26991aa15990a101ec50218ba01a002918a00080762df8b92022919a4198d92104874246780de46a8dbe31e9f069458cde01e82f5037c00a462856622590a213990d1027c00201d800a4b9801202791ae462808a3649066104a066810a07e7e98d0216eaa96461409f0008076129809e0c140d3011800a46991fe48a91c201880d218a84a601d8d163648705034c0124b98e420808d222664063153854a4899f0642d40470028062011800247f851e033c00218a861a00491e21168e21011c07601884a601184d20028276)) (q (ReplayFast.packedGroup 6 0x949072022801200691b6168845a1209ea27f283368348d1e129401b0028006462a3fe06480225e19206a90916247d8bd20c38bba7f7849679c4017001800a29b91ce00390ae0008c3e005801a008c00a001918a00390ae1568002284a3fe4818c6a33ba5827d9900a3a0a5a2458a54601f401730f800a001918a00390ae15680022848c8646d85a2557845a7f2900a8378ebe346a5e216da0c5003cc8600280064628002005802e008800e31840232c191fa909862e29b91ce008920631a89e640e903e8978f8a536a33205484b21468029008ca6e4738b0647e8c528ff979e46d916237f845a122a0f67f8862a008402f00280060078001005c0060028002005801f3218095005c00a00190de00080ae00940070078016001806a000805200b824a09580a643e909200e904a3c2803e147854e00d403fa3e80e500ee48a8f1803743d9f06435402f18e863e43e402b2668d1a16c401f01080170078006000800a29b91ea005825642aa426941800e1b4809a03591de04b91d9005c01e0018a6e00a806a000802e339803a0008ac2002800e7c18c62373801500bc01e0018a6e47a802a01a80022b0800a09590aa909800e7c1a8d618b8c624778dce4798bc60059d1227f8c521538d1288099d100aca6e461401f000802e007800601a8002002802a00d81ea095825a413808a004953a42981925e18086427403700a800e941a42607a818a06685ae0968036012808a3db9f06004808645e4037026908a41f83c204b86d2035907900ac5ae48b82564309f06012825a423401f001800200793561538256096904e05080e5007c18a0008ac2001800a3218dce15385ae2af806a909a50618b800e3188482744862a004801629f825a007804a032aa4213f857e50ba9ce11182a2034911d007c1424234017744862a004a50690981ea2af8d262e5808e0bc80364f282026e7a2ed003e50607a818a2af897a28c9cce2c181720208d0e074862a0469979001c01e000802a005800e007800601a8002002803e01380560959091015c0ae08e825a413404f001801e003801600f85f60009cce2c18c3e092804e31f818e143851615f862e5b090c5013c00201a801e0058c3e09285f6153800e284800600290d631b86321ad9c8a62080a616790e60f3806613582fd00fccf22ae800a8ff81ea5fb804e015803e000404f01a800a01585a21ad804e2664057062817221da9663e0401700380020078a1234e806a0028a6e46180564368016096906e2de808a45780120fb86421808256620aa2642a405702b825a41b400f00780060038d3a01a80020028a6e46191de1538a9609290da8ff801631b8dfe095814a05490aa06c91d1003c0060078002003802b00a802e434402b002806a03b400f17d854e318800201a825a00aa3fe017805a46f907e1168b7a022805645c80120038721017c62e18c863641aa6fe456405b314a3fe1538002284806a002825601587226208c463be90a62d1a25e06291ba08394d9015c4020fb801207a862a022a9a65e7906100ac5f60928a1233c90ee314802a4358632116988283d8402017402b31485f6153824a00a90ce0fb86365b08c4609590c62d1909297190e100acf3669d8bbe06390ea92b9091007c00601a800246a806229b91e617da3fe471851e18c845a096908a2de808a45e8012a3e800f0c38055001c00294480062f2800e29b825a092825641b90da2d490a9003c01e94480062e68daa01a8002002803200aa0ae2df805a004809201b85f6003406f01a8002468919a0fb89fe24682d9016c30e17ea01500ae5122f28daa18a80120f5830e7f1802a111a47a023878a2e5a02a80e96f2047813280b9d467298256016403336a89a201b8031007e5120018bca007800101bc1fa030401f096824a09590624338b52427400f36a80022b0800d001cdaa33c806a0008ac21bf827e173806e001862a007808a104896241e906e241a961001c06a0008ac201c862a00140737a7a06202d8486461406f36a8cf209fa46201a800200480364c482021009e9e779824a12490d101acda6000406309290f5014c24a43440430008a6e09290d900fc256429403b09590a900bc4e609590a1008c30e004401747aa3fe46c40030088002005802e489803a470a3fe43c8d9e0108242420403b008802e489800a0058cf217b91e2469800201d8062134845a00f801218a809202a9fce7d7a0fa83180f24838e16168803a83c90f20e0979e45d403f00891a6002801633c85ee478845a134802e0008062014803e445859e2c9405300891a6002801633c85ee478845a134802e000806238885a201491760f5830e7e84053116a0560c8979e43c82429d8908100fd22631b91e218c806200f8d9ea3e8ef63af8e269ac90b65e790f100fc3ce478863211684d2489807601891760c39a1e7f49fca172a5321b382ea0b98ee23b98ede9419fd63ada3563be809a1c883a235f8c8a2e68f9a4888d6900bc0220058cf217b91e2) (ReplayFast.packedGroup 4 0x48026444859620d825e2e08bca3d090725db88c60bba62d009c45a148a3b60a181c278e84ea71f82ca3a58ec9004d1620628eba22a862a8f48b82004911211083d1008c002002800600791fa00590de5e2801a46d918a29b91ce116800e48090ae05d81627709dba6e5802231d8daa91891620df830e74b80120248ab5008d1b600891cd007c00a001800229b91ce00691b600392024629b0a42b801e008c21a481401f002800600380324804017001800a29b801a0039202462800200591fa6c29721005d1ce00581e608291b61168022009801e48186d633b810e7aa85d212b8211009d1ce17f80120228025008c20a46d91ce116815205890ae00885f212284b60118cc69dd9e3a7ac85961b386d644481260ad9e7d008d1ce005820a46d845a00792061b582de043401f0828ac28d88daa1b38352049862a0048246815a76241c401b00280060068a6e473401b001800a00392027c190ae31e918a000801a437a3fe064850e14585821af9112007825241c401f4589206022aa4200491f62f4830e098809d006c002001800a00392027c19721005c62e19aa362481400f001800a000801e001800a000918a00390ae005823e5e290de29b91ce1568c86))) (q (ReplayFast.packedGroup 1 0x8ac200691b629b91ce00590de00791fa008a426941809a00492061b480d604b91f5004e506026a42618b818a292845a5e7a5124588b9a) (ReplayFast.packedGroup 0 0xa001800e480918a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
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
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3515:=zb 19 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3577:=zb 26 3 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3803:=zb 52 1 (by decide)
  have Z3806:=zb 52 3 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3817:=zb 53 5 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3828:=zb 55 2 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  intro h16 h56 h70 h78 h81 h90 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u66 := (R u81 (R u65 (zu 0 1 [1,16] (by decide)) 65) 81)
  have u67 := (R u81 (R u65 (zu 0 1 [2,16] (by decide)) 65) 81)
  have u69 := (R u81 (R u65 (zu 0 1 [4,16] (by decide)) 65) 81)
  have u73 := (R u81 (R u65 (zu 0 1 [8,16] (by decide)) 65) 81)
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u17 := (R u81 (m.sepC 16 (by decide)) 81)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u114 := (R u113 (R u81 (zu 48 1 [49,16] (by decide)) 81) 113)
  have u115 := (R u113 (R u81 (zu 48 1 [50,16] (by decide)) 81) 113)
  have u117 := (R u113 (R u81 (zu 48 1 [52,16] (by decide)) 81) 113)
  have u121 := (R u113 (R u81 (zu 48 1 [56,16] (by decide)) 81) 113)
  have u97 := (R u113 (R u81 (zu 48 1 [32,16] (by decide)) 81) 113)
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u82 := (R u113 (R u81 (R u65 (zu 16 1 [17,0,48] (by decide)) 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 (zu 16 1 [18,0,48] (by decide)) 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 (zu 16 1 [20,0,48] (by decide)) 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 (zu 16 1 [24,0,48] (by decide)) 65) 81) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have good : Claims4 f s36721 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 3 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u85 85),bk1.1.1.1.1.2.1⟩,⟨(R u56 Z1216 56),(zp true [11,14,31] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1880,(zp true [21,35,38] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2852 56),(zp false [23,27] [46] 0 1 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z363,(R u81 (zp true [19,22] [16] 1 0 (by decide)) 81),(R (zp false [24,30,51] [] 0 0 (by decide)) u89 89),Z363⟩,⟨(R (R Z1407 u83 83) u89 89),(zp true [11,28,38] [] 0 0 (by decide)),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2056,(zp true [22,41,47] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u126 Z3186 126),(zp false [3,30,39] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R u81 (zp true [31,59] [16] 1 0 (by decide)) 81),(zp false [53,54,57] [] 0 0 (by decide)),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1530,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1530,Z1530⟩,⟨bk43.2.1.2.1.2.1,(zp true [26,35,37] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3392,(zp false [9,27,30] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(zp true [7,22,28] [] 0 0 (by decide)),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1632,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1632,Z1632⟩,⟨bk49.1.2.1.2.2.2,(zp true [35,37,47] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3617,(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z157,(zb 62 3 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u89 89),Z157⟩,⟨Z1248,(zp true [11,19,41] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨Z1943,(zp true [21,41,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2949,(zp false [51,63] [40] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z404 u80 80),(R u81 (zp true [21,38] [16] 1 0 (by decide)) 81),(zp false [27,29,63] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨Z1423,(zp true [11,35,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨Z2080,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z2080,Z2080⟩,⟨Z3232,(R (zp false [6,20,51] [] 0 0 (by decide)) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1577,(zp true [14,28,31] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk107.2.1.1.2.2.2,(zp true [28,31,37] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3467,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨Z1108,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z1108,Z1108⟩,⟨Z1666,(zp true [19,31,41] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨(R u56 Z2639 56),(zp true [37,47,62] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3674,(R (R (zp false [18,20,63] [] 0 0 (by decide)) u83 83) u85 85),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R u81 (zp true [7,47] [16] 1 0 (by decide)) 81),(zp false [23,29,30] [] 0 0 (by decide)),(R Z192 u67 67)⟩,⟨Z1311,(zp true [11,22,26] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u70 Z1982 70),(zp true [22,26,37] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (zp false [3,18,29] [] 0 0 (by decide)) u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R u81 (zp true [25,26] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,30,51] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1448,(zp true [11,59,62] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨Z2175,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z2175,Z2175⟩,⟨(R u56 Z3269 56),(zp false [6,29,63] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R Z908 u17 17),(zp true [7,14,28] [] 0 0 (by decide)),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1600,(zp true [14,35,41] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk109.1.2.1.2.2.1,(zp true [28,37,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3519,(R (zp false [17,23,27] [] 0 0 (by decide)) u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1161,(zp true [7,28,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R (R Z1778 u97 97) u114 114),(zp true [19,47,62] [] 0 0 (by decide)),(R (R Z1778 u97 97) u114 114),(R (R Z1778 u97 97) u114 114)⟩,⟨(R u56 Z2737 56),(R (zp false [6,20] [40] 1 0 (by decide)) u85 85),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3718,(R (zp false [18,29,51] [] 0 0 (by decide)) u83 83),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z324,(R u81 (zp true [11,62] [16] 1 0 (by decide)) 81),(zp false [23,53,63] [] 0 0 (by decide)),Z324⟩,⟨Z1327,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1327,Z1327⟩,⟨Z2029,(zp true [22,31,47] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z3092,(zp false [3,23,63] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z605,(R u81 (zp true [26,47] [16] 1 0 (by decide)) 81),(zp false [29,53,57] [] 0 0 (by decide)),Z605⟩,⟨Z1477,(zp true [14,21,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u43 Z2225 43),(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3303 126),(R (R (zp false [9,20,24] [] 0 0 (by decide)) u85 85) u89 89),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z999,(zp true [7,19,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1616,(zp true [19,21,59] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2435,(zp true [31,37,38] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3574,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u82 82) u89 89),Z3574,Z3574⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(zp true [7,37,59] [] 0 0 (by decide)),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1841,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),Z1841,Z1841⟩,⟨(R (R (R Z2834 u115 115) u117 117) u120 120),(R (zp false [18,29] [40] 1 0 (by decide)) u83 83),(R (R (R Z2834 u115 115) u117 117) u120 120),(R (R (R Z2834 u115 115) u117 117) u120 120)⟩,⟨Z3773,(R (zp false [20,23,57] [] 0 0 (by decide)) u85 85),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(zb 59 2 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u85 85),(R (R u1 Z18 1) u17 17)⟩,⟨(R u56 Z1221 56),(zp true [11,14,41] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1885,(zp true [21,35,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2857 56),(zp false [23,51] [40] 1 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 Z373 16),(R u81 (zp true [19,31] [16] 1 0 (by decide)) 81),(R (zp false [24,39,63] [] 0 0 (by decide)) u89 89),(R u16 Z373 16)⟩,⟨(R Z1411 u83 83),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2060,(zp true [22,47,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u126 Z3193 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u16 Z732 16),(R u81 (zp true [37,62] [16] 1 0 (by decide)) 81),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u126 Z1549 126),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk43.2.1.2.2.2.2,(zp true [26,35,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3417,(zp false [9,29,30] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R Z1063 u17 17),(zp true [7,22,41] [] 0 0 (by decide)),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u16 Z1639 16),(zp true [19,26,28] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.2.1.2.2,(zp true [35,38,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3633,(R (zp false [17,39,63] [] 0 0 (by decide)) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,(R u81 (zp true [7,14] [16] 1 0 (by decide)) 81),(R (zp false [23,24,51] [] 0 0 (by decide)) u89 89),Z161⟩,⟨(R Z1252 u120 120),(zp true [11,21,22] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1964,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1964,Z1964⟩,⟨Z2962,(zp false [3,6,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z459,(R u81 (zp true [21,62] [16] 1 0 (by decide)) 81),(zp false [27,30,57] [] 0 0 (by decide)),Z459⟩,⟨Z1427,(zp true [11,37,47] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨Z2090,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z2090,Z2090⟩,⟨Z3237,(zp false [6,23,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,11,35] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1582,(zp true [14,28,41] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.1.2.2.2.1,(zp true [28,31,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3491,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u82 82) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z1136,(zp true [7,26,37] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨(R Z1674 u80 80),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2648,(zp true [38,41,62] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3680,(R (zp false [18,23,51] [] 0 0 (by decide)) u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(R u81 (zp true [11,14] [16] 1 0 (by decide)) 81),(zp false [23,29,53] [] 0 0 (by decide)),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1315,(zp true [11,22,37] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z1996,(zp true [22,26,59] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z3070,(R (zp false [3,18,63] [] 0 0 (by decide)) u83 83),Z3070,Z3070⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R u81 (zp true [25,35] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,33,39] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1458,(zp true [14,19,28] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨Z2179,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z2179,Z2179⟩,⟨(R u56 Z3273 56),(zp false [6,51,63] [] 0 0 (by decide)),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z959 u17 17),(zp true [7,14,38] [] 0 0 (by decide)),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1604,(zp true [14,37,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R (R u109 Z2328 109) u110 110),(zp true [28,41,47] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3536,(R (zp false [17,23,51] [] 0 0 (by decide)) u82 82),Z3536,Z3536⟩⟩,⟨⟨Z1165,(zp true [7,31,41] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(zp true [21,22,28] [] 0 0 (by decide)),(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,⟨(R u126 Z2780 126),(zp false [9,23] [40] 1 0 (by decide)),(R u126 Z2780 126),(R u126 Z2780 126)⟩,⟨Z3735,(R (zp false [18,30,51] [] 0 0 (by decide)) u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z336,(R (R u81 (zp true [14,25] [16] 1 0 (by decide)) 81) u90 90),(R (zp false [24,27,53] [] 0 0 (by decide)) u89 89),Z336⟩,⟨Z1360,(zp true [11,26,28] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2041,(zp true [22,35,38] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z3099,(zp false [3,27,29] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R Z613 u80 80),(R u81 (zp true [28,35] [16] 1 0 (by decide)) 81),(zp false [30,33,39] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨Z1489,(zp true [14,21,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.1.1.1,(zp true [26,28,37] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3321,(R (zp false [9,23,24] [] 0 0 (by decide)) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z1003,(zp true [7,21,22] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1620,(zp true [19,22,31] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨Z2478,(zp true [31,37,62] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3579,(R (zp false [17,27,53] [] 0 0 (by decide)) u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1202,(zp true [7,38,62] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1853,(zp true [21,26,37] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2839 u115 115) u117 117),(R (zp false [20,27] [40] 1 0 (by decide)) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3803,(R (R (zp false [20,24,30] [] 0 0 (by decide)) u85 85) u89 89),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(zb 59 5 (by decide)),(R (zp false [20,30,54] [] 0 0 (by decide)) u85 85),bk1.1.2.2.2.1.1⟩,⟨Z1230,(zp true [11,19,22] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z1889,(zp true [21,37,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2861 56),(zp false [27,30] [40] 1 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u70 Z383 70),(R u81 (zp true [21,22] [16] 1 0 (by decide)) 81),(R (zp false [24,53,63] [] 0 0 (by decide)) u89 89),(R u70 Z383 70)⟩,⟨Z1415,(zp true [11,31,41] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R u56 Z2065 56),(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z3202 126),(zp false [3,39,63] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [41,62] [32] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 Z1560 126),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk43.2.2.1.1.1,(zp true [26,38,41] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3434,(zp false [9,30,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z1095,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z1095,Z1095⟩,⟨Z1647,(zp true [19,28,31] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.1.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3649,(R (zp false [17,53,57] [] 0 0 (by decide)) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z165,(R u81 (zp true [7,22] [16] 1 0 (by decide)) 81),(R (zp false [23,24,63] [] 0 0 (by decide)) u89 89),Z165⟩,⟨Z1266,(zp true [11,21,35] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨(R Z1969 u6 6),(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R (R Z2996 u90 90) u114 114) u121 121),(R (zp false [3,17,23] [] 0 0 (by decide)) u82 82),(R (R (R Z2996 u90 90) u114 114) u121 121),(R (R (R Z2996 u90 90) u114 114) u121 121)⟩⟩,⟨⟨Z475,(R u81 (zp true [22,31] [16] 1 0 (by decide)) 81),(zp false [27,39,63] [] 0 0 (by decide)),Z475⟩,⟨Z1431,(zp true [11,38,47] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R Z2099 u120 120),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3252,(zp false [6,27,29] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z894,(zp true [7,11,47] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1586,(zp true [14,31,35] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk45.1.2.1.2.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3498,(R (R (zp false [17,20,30] [] 0 0 (by decide)) u82 82) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z1149,(zp true [7,26,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R (R Z2676 u114 114) u115 115) u120 120),(zp true [41,47,59] [] 0 0 (by decide)),(R (R (R Z2676 u114 114) u115 115) u120 120),(R (R (R Z2676 u114 114) u115 115) u120 120)⟩,⟨Z3686,(R (R (zp false [18,24,30] [] 0 0 (by decide)) u83 83) u89 89),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z308,(R (R u81 (zp true [11,25] [16] 1 0 (by decide)) 81) u90 90),(zp false [23,30,33] [] 0 0 (by decide)),Z308⟩,⟨Z1319,(zp true [11,22,59] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2017,(zp true [22,28,38] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z3076,(R (zp false [3,20,39] [] 0 0 (by decide)) u85 85),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z576 16),(R (R u81 (zp true [25,41] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,39,51] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨(R Z1462 u90 90),(zp true [14,19,47] [] 0 0 (by decide)),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R Z2204 u110 110),(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3283,(R (zp false [9,17,27] [] 0 0 (by decide)) u82 82),Z3283,Z3283⟩⟩,⟨⟨Z990,(zp true [7,19,22] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1608,(zp true [14,38,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [28,47,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3553,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u82 82) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z1172,(zp true [7,35,37] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨bk43.1.1.2.2.1.1,(zp true [21,22,41] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u56 Z2790 56),(R (R (zp false [17,20] [40] 1 0 (by decide)) u82 82) u85 85),(R u56 Z2790 56),(R u56 Z2790 56)⟩,⟨Z3759,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u85 85) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u81 (zp true [14,35] [16] 1 0 (by decide)) 81),(R (zp false [24,29,30] [] 0 0 (by decide)) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨Z1374,(zp true [11,26,38] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨Z2047,(zp true [22,35,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z3104,(zp false [3,27,53] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨Z618,(R u81 (zp true [28,47] [16] 1 0 (by decide)) 81),(zp false [30,54,63] [] 0 0 (by decide)),Z618⟩,⟨(R (R Z1514 u85 85) u89 89),(zp true [14,22,28] [] 0 0 (by decide)),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨bk107.1.2.2.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3327,(zp false [9,23,53] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z1014,(zp true [7,21,35] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1624,(zp true [19,22,59] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R (R Z2485 u80 80) u110 110),(zp true [31,41,47] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3593,(R (zp false [17,29,30] [] 0 0 (by decide)) u82 82),Z3593,Z3593⟩⟩,⟨⟨Z1207,(zp true [7,47,62] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1863,(zp true [21,26,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2844 56),(R (zp false [20,39] [40] 1 0 (by decide)) u85 85),(R u56 Z2844 56),(R u56 Z2844 56)⟩,⟨Z3817,(R (R (zp false [20,24,57] [] 0 0 (by decide)) u85 85) u89 89),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 0 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u85 85),bk1.2.1.1.2.1.2⟩,⟨Z1238,(zp true [11,19,31] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨bk45.1.1.2.2.2.1,(zp true [21,38,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u56 Z2865 56),(zp false [29,63] [46] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u70 Z391 70),(zp true [21,28] [32] 0 0 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),(R u70 Z391 70)⟩,⟨Z1419,(zp true [11,35,37] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u56 Z2069 56),(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R Z3209 u110 110) 126),(R (zp false [6,17,29] [] 0 0 (by decide)) u82 82),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z776,(zp true [7,11,14] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1573,(zp true [14,26,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk107.2.1.2.1.1,(zp true [26,47,59] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3460,(R (R (R (zp false [17,18,20] [] 0 0 (by decide)) u82 82) u83 83) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z1100,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1100,Z1100⟩,⟨Z1656,(zp true [19,28,47] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.2.1.1.2.2.1,(zp true [37,38,59] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3654,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u83 83) u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z187,(R u81 (zp true [7,31] [16] 1 0 (by decide)) 81),(zp false [23,27,51] [] 0 0 (by decide)),Z187⟩,⟨(R Z1279 u17 17),(zp true [11,21,47] [] 0 0 (by decide)),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1975,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z1975,Z1975⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [3,17,54] [] 0 0 (by decide)) u82 82),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z498 78),(R u81 (zp true [22,41] [16] 1 0 (by decide)) 81),(zp false [27,53,63] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1444,(zp true [11,41,59] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3261,(zp false [6,29,39] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R Z904 u17 17),(zp true [7,14,21] [] 0 0 (by decide)),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1590,(zp true [14,31,47] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk109.2.1.1.2.2.2,(zp true [28,37,38] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3505,(R (R (zp false [17,20,54] [] 0 0 (by decide)) u82 82) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z1154,(zp true [7,28,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1754,(zp true [19,38,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.2.1.2.1,(R (zp false [20] [40,46] 1 0 (by decide)) u85 85),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3712,(R (zp false [18,27,30] [] 0 0 (by decide)) u83 83),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z318,(R u81 (zp true [11,37] [16] 1 0 (by decide)) 81),(zp false [23,39,57] [] 0 0 (by decide)),Z318⟩,⟨Z1323,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1323,Z1323⟩,⟨Z2022,(zp true [22,28,62] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z3082,(zp false [3,23,29] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨(R u16 Z584 16),(R u81 (zp true [26,28] [16] 1 0 (by decide)) 81),(zp false [29,51,53] [] 0 0 (by decide)),(R u16 Z584 16)⟩,⟨Z1467,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z3294 126),(R (zp false [9,17,57] [] 0 0 (by decide)) u82 82),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z995,(zp true [7,19,31] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1612,(zp true [14,41,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [31,35,41] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3564,(R (R (zp false [17,24,51] [] 0 0 (by decide)) u82 82) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1184,(zp true [7,35,59] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2796 56),(R (zp false [17,29] [46] 0 1 (by decide)) u82 82),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3763,(R (zp false [20,23,33] [] 0 0 (by decide)) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z359,(R u81 (zp true [14,47] [16] 1 0 (by decide)) 81),(R (zp false [24,29,54] [] 0 0 (by decide)) u89 89),Z359⟩,⟨Z1383,(zp true [11,26,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2051,(zp true [22,38,41] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [3,29,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R u81 (zp true [31,37] [16] 1 0 (by decide)) 81),(zp false [33,53,57] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1519,(zp true [14,22,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.2.1.1.2.1.2,(zp true [26,31,41] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3339,(R (zp false [9,24,30] [] 0 0 (by decide)) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z1035,(zp true [7,21,59] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u16 Z1628 16),(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.1.1.2.2.1,(zp true [31,47,62] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3613,(R (zp false [17,29,53] [] 0 0 (by decide)) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u56 Z1211 56),(zp true [11,14,22] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1875,(zp true [21,28,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2848 56),(R (zp false [20,57] [40] 1 0 (by decide)) u85 85),(R u56 Z2848 56),(R u56 Z2848 56)⟩,⟨Z3828,(R (zp false [20,27,53] [] 0 0 (by decide)) u85 85),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(m.conC 2 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u85 85),bk1.1.1.1.1.2.2⟩,⟨(R u56 Z1217 56),(zp true [11,14,35] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1882,(zp true [21,35,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2853 56),(zp false [23,29] [40] 1 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z370 16),(R (R u81 (zp true [19,25] [16] 1 0 (by decide)) 81) u90 90),(R (zp false [24,30,53] [] 0 0 (by decide)) u89 89),(R u16 Z370 16)⟩,⟨(R (R Z1408 u83 83) u89 89),(zp true [11,28,41] [] 0 0 (by decide)),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u56 Z2057 56),(zp true [22,41,59] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 Z3188 126),(zp false [3,30,53] [] 0 0 (by decide)),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u81 (zp true [31,62] [16] 1 0 (by decide)) 81),(zp false [53,57,63] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R Z1545 u14 14) u62 62),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk43.2.1.2.2.1.1,(zp true [26,35,41] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3395,(zp false [9,27,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R Z1040 u83 83),(zp true [7,22,31] [] 0 0 (by decide)),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u16 Z1633 16),(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.2.1.1,(zp true [35,37,59] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3618,(R (zp false [17,30,63] [] 0 0 (by decide)) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,(zb 62 4 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u89 89),Z158⟩,⟨(R Z1249 u120 120),(zp true [11,19,47] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1944,(zp true [21,47,59] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2950,(zp false [54,63] [40] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R u81 (zp true [21,41] [16] 1 0 (by decide)) 81),(zp false [27,30,39] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1424,(zp true [11,35,62] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨Z2082,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z2082,Z2082⟩,⟨Z3234,(R (zp false [6,20,63] [] 0 0 (by decide)) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z786 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1578,(zp true [14,28,35] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk107.2.1.1.2.2.1,(zp true [28,31,38] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3473,(R (R (zp false [17,18,51] [] 0 0 (by decide)) u82 82) u83 83),Z3473,Z3473⟩⟩,⟨⟨Z1110,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨Z1669,(zp true [19,31,47] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨(R u56 Z2645 56),(zp true [37,59,62] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3675,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u83 83) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [7,47] [32] 0 0 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1312,(zp true [11,22,28] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u70 Z1985 70),(zp true [22,26,38] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z3052,(R (zp false [3,18,39] [] 0 0 (by decide)) u83 83),Z3052,Z3052⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R u81 (zp true [25,28] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,30,53] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1449,(zp true [14,19,22] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨Z2176,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z2176,Z2176⟩,⟨Z3270,(zp false [6,30,51] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z941,(zp true [7,14,31] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1601,(zp true [14,35,47] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.1.2.1.2.1,(zp true [28,38,41] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3521,(R (zp false [17,23,29] [] 0 0 (by decide)) u82 82),Z3521,Z3521⟩⟩,⟨⟨Z1162,(zp true [7,31,35] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R (R Z1779 u66 66) u97 97),(zp true [19,59,62] [] 0 0 (by decide)),(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,⟨(R u56 Z2746 56),(zp false [6,29] [40] 1 0 (by decide)),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3719,(R (zp false [18,29,53] [] 0 0 (by decide)) u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z325,(R u81 (zp true [14,19] [16] 1 0 (by decide)) 81),(R (zp false [24,27,29] [] 0 0 (by decide)) u89 89),Z325⟩,⟨Z1328,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1328,Z1328⟩,⟨Z2032,(zp true [22,31,59] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z3093,(R (zp false [3,24,27] [] 0 0 (by decide)) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z607,(R u81 (zp true [26,59] [16] 1 0 (by decide)) 81),(zp false [29,53,63] [] 0 0 (by decide)),Z607⟩,⟨Z1483,(zp true [14,21,38] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 Z3306 126),(R (zp false [9,20,27] [] 0 0 (by decide)) u85 85),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1000,(zp true [7,19,47] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1617,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1617,Z1617⟩,⟨(R u16 Z2451 16),(zp true [31,37,41] [] 0 0 (by decide)),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3575,(R (zp false [17,27,29] [] 0 0 (by decide)) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R Z1199 u83 83),(zp true [7,37,62] [] 0 0 (by decide)),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1847,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1847,Z1847⟩,⟨(R (R (R Z2835 u115 115) u117 117) u120 120),(R (zp false [18,29] [46] 0 1 (by decide)) u83 83),(R (R (R Z2835 u115 115) u117 117) u120 120),(R (R (R Z2835 u115 115) u117 117) u120 120)⟩,⟨Z3774,(R (zp false [20,23,63] [] 0 0 (by decide)) u85 85),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 8 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u85 85),bk1.1.2.1.1.2.2⟩,⟨Z1222,(zp true [11,14,47] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1886,(zp true [21,37,38] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2858 56),(zp false [23,54] [40] 1 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z376 u6 6),(R u81 (zp true [19,47] [16] 1 0 (by decide)) 81),(R (zp false [24,51,53] [] 0 0 (by decide)) u89 89),(R Z376 u6 6)⟩,⟨(R (R Z1412 u83 83) u89 89),(zp true [11,31,35] [] 0 0 (by decide)),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u56 Z2061 56),(zp true [22,59,62] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z3195 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z750,(R u81 (zp true [38,47] [16] 1 0 (by decide)) 81),Z750,Z750⟩,⟨(R u126 Z1554 126),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk43.2.1.2.2.1.2,(zp true [26,37,47] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3418,(zp false [9,29,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R Z1064 u17 17),(zp true [7,22,47] [] 0 0 (by decide)),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u16 Z1642 16),(zp true [19,26,41] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.1.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3635,(R (zp false [17,51,54] [] 0 0 (by decide)) u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z162,(R u81 (zp true [7,19] [16] 1 0 (by decide)) 81),(R (zp false [23,24,53] [] 0 0 (by decide)) u89 89),Z162⟩,⟨(R Z1253 u120 120),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z1965 u6 6),(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2968 u62 62),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z463,(R (R u81 (zp true [22,25] [16] 1 0 (by decide)) 81) u90 90),(zp false [27,33,63] [] 0 0 (by decide)),Z463⟩,⟨Z1428,(zp true [11,37,59] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨Z2093,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),Z2093,Z2093⟩,⟨Z3238,(zp false [6,23,63] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R u16 Z796 16),(zp true [7,11,37] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1583,(zp true [14,28,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk45.2.1.1.1.1,(zp true [28,31,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3493,(R (R (R (zp false [17,20,24] [] 0 0 (by decide)) u82 82) u85 85) u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u70 Z1137 70),(zp true [7,26,41] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1675 u80 80),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2652,(zp true [38,47,59] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3682,(R (zp false [18,23,63] [] 0 0 (by decide)) u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(R u81 (zp true [11,21] [16] 1 0 (by decide)) 81),(zp false [23,29,54] [] 0 0 (by decide)),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1316,(zp true [11,22,38] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2002,(zp true [22,26,62] [] 0 0 (by decide)),Z2002,Z2002⟩,⟨Z3073,(R (zp false [3,20,23] [] 0 0 (by decide)) u85 85),Z3073,Z3073⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (zp true [25,35] [32] 0 0 (by decide)) u90 90),(zp false [29,33,51] [] 0 0 (by decide)),(R (R Z559 u67 67) u73 73)⟩,⟨Z1459,(zp true [14,19,35] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨Z2201,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z2201,Z2201⟩,⟨Z3274,(R (R (zp false [9,17,20] [] 0 0 (by decide)) u82 82) u85 85),Z3274,Z3274⟩⟩,⟨⟨(R Z960 u17 17),(zp true [7,14,47] [] 0 0 (by decide)),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1605,(zp true [14,37,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk45.2.2.1.1.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3540,(R (zp false [17,23,53] [] 0 0 (by decide)) u82 82),Z3540,Z3540⟩⟩,⟨⟨Z1166,(zp true [7,31,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1784,(zp true [21,22,35] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R (R (R Z2783 u114 114) u117 117) u120 120),(R (zp false [9,24] [40] 1 0 (by decide)) u89 89),(R (R (R Z2783 u114 114) u117 117) u120 120),(R (R (R Z2783 u114 114) u117 117) u120 120)⟩,⟨Z3739,(R (zp false [18,51,54] [] 0 0 (by decide)) u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z346,(R u81 (zp true [14,26] [16] 1 0 (by decide)) 81),(R (zp false [24,27,54] [] 0 0 (by decide)) u89 89),Z346⟩,⟨Z1362,(zp true [11,26,31] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2043,(zp true [22,35,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z3100,(zp false [3,27,30] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨(R Z614 u80 80),(R u81 (zp true [28,37] [16] 1 0 (by decide)) 81),(zp false [30,33,51] [] 0 0 (by decide)),(R Z614 u80 80)⟩,⟨Z1490,(zp true [14,21,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.1.2.2.2.1.1,(zp true [26,28,41] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3322,(zp false [9,23,27] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1004,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z1004,Z1004⟩,⟨Z1621,(zp true [19,22,35] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R Z2482 u110 110),(zp true [31,38,41] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3585,(R (zp false [17,27,54] [] 0 0 (by decide)) u82 82),Z3585,Z3585⟩⟩,⟨⟨Z1203,(zp true [7,41,47] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1856,(zp true [21,26,38] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2841 56),(R (zp false [20,29] [40] 1 0 (by decide)) u85 85),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3806,(R (R (zp false [20,24,51] [] 0 0 (by decide)) u85 85) u89 89),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 0 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u85 85),bk1.1.2.1.1.2.1⟩,⟨Z1232,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1232,Z1232⟩,⟨Z1890,(zp true [21,37,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2862 56),(zp false [29,39] [40] 1 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z385,(R (R u81 (zp true [21,25] [16] 1 0 (by decide)) 81) u90 90),(R (zp false [24,57,63] [] 0 0 (by decide)) u89 89),Z385⟩,⟨Z1416,(zp true [11,31,47] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨(R u56 Z2066 56),(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R Z3205 u110 110) 126),(zp false [3,51,54] [] 0 0 (by decide)),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R Z773 u80 80),(R u81 (zp true [47,59] [16] 1 0 (by decide)) 81),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),(zp true [14,26,28] [] 0 0 (by decide)),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨bk107.2.1.2.1.2.2,(zp true [26,38,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3436,(zp false [9,30,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z1096,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z1096,Z1096⟩,⟨Z1652,(zp true [19,28,35] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk49.2.1.2.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3651,(R (zp false [17,53,63] [] 0 0 (by decide)) u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z184,(R (R u81 (zp true [7,25] [16] 1 0 (by decide)) 81) u90 90),(zp false [23,27,29] [] 0 0 (by decide)),Z184⟩,⟨(R Z1275 u17 17),(zp true [11,21,37] [] 0 0 (by decide)),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1970,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1970,Z1970⟩,⟨Z2999,(R (zp false [3,17,29] [] 0 0 (by decide)) u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z480 u14 14),(R u81 (zp true [22,35] [16] 1 0 (by decide)) 81),(zp false [27,51,53] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨Z1432,(zp true [11,38,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R Z2100 u120 120),(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3255,(zp false [6,27,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨Z895,(zp true [7,11,59] [] 0 0 (by decide)),Z895,Z895⟩,⟨Z1587,(zp true [14,31,37] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk45.1.2.1.2.1,(zp true [28,35,47] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3500,(R (R (zp false [17,20,39] [] 0 0 (by decide)) u82 82) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z1151,(zp true [7,28,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,37,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R (R (R Z2677 u114 114) u115 115) u120 120),(zp true [41,47,62] [] 0 0 (by decide)),(R (R (R Z2677 u114 114) u115 115) u120 120),(R (R (R Z2677 u114 114) u115 115) u120 120)⟩,⟨Z3688,(R (R (zp false [18,24,51] [] 0 0 (by decide)) u83 83) u89 89),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z309,(R u81 (zp true [11,26] [16] 1 0 (by decide)) 81),(zp false [23,30,39] [] 0 0 (by decide)),Z309⟩,⟨Z1320,(zp true [11,22,62] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2018,(zp true [22,28,41] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z3077,(R (zp false [3,20,63] [] 0 0 (by decide)) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z577 16),(R (R u81 (zp true [25,47] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,39,53] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨(R Z1463 u90 90),(zp true [14,19,59] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u56 Z3284 56),(R (zp false [9,17,29] [] 0 0 (by decide)) u82 82),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z991,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z991,Z991⟩,⟨Z1609,(zp true [14,38,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [28,59,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3557,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u82 82) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z1173,(zp true [7,35,38] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk43.1.1.2.2.2.2,(zp true [21,22,47] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R u56 Z2792 56),(R (zp false [17,23] [40] 1 0 (by decide)) u82 82),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3760,(R (zp false [20,23,27] [] 0 0 (by decide)) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R u81 (zp true [14,37] [16] 1 0 (by decide)) 81),(R (zp false [24,29,39] [] 0 0 (by decide)) u89 89),(R Z350 u69 69)⟩,⟨Z1375,(zp true [11,26,41] [] 0 0 (by decide)),Z1375,Z1375⟩,⟨Z2048,(zp true [22,37,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z3105,(zp false [3,27,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R u81 (zp true [28,59] [16] 1 0 (by decide)) 81),(zp false [33,39,53] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨(R Z1515 u89 89),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨bk107.2.1.1.1.2.1,(zp true [26,31,35] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3328,(zp false [9,23,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1032,(zp true [7,21,37] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1625,(zp true [19,22,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2486 u80 80),(zp true [31,41,59] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3594,(R (zp false [17,29,33] [] 0 0 (by decide)) u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u56 Z1208 56),(zp true [7,59,62] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1864,(zp true [21,28,35] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u56 Z2845 56),(R (zp false [20,51] [40] 1 0 (by decide)) u85 85),(R u56 Z2845 56),(R u56 Z2845 56)⟩,⟨Z3823,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u85 85) u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 6 (by decide)),(R (zp false [20,53,57] [] 0 0 (by decide)) u85 85),bk1.2.1.1.2.2.1⟩,⟨Z1239,(zp true [11,19,35] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨bk45.1.2.1.1.2.1,(zp true [21,38,62] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u56 Z2866 56),(zp false [29,63] [46] 0 1 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u70 Z392 70),(R u81 (zp true [21,31] [16] 1 0 (by decide)) 81),(zp false [27,29,53] [] 0 0 (by decide)),(R u70 Z392 70)⟩,⟨Z1420,(zp true [11,35,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2076,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z2076,Z2076⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (zp false [6,17,30] [] 0 0 (by decide)) u82 82),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [7,11,19] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1574,(zp true [14,26,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk107.2.1.2.2.2.1,(zp true [26,47,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3463,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u82 82) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z1102,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1102,Z1102⟩,⟨Z1658,(zp true [19,28,62] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.2.1.1.1.1,(zp true [37,41,47] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3656,(R (R (R (zp false [18,20,24] [] 0 0 (by decide)) u83 83) u85 85) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u81 (zp true [7,37] [16] 1 0 (by decide)) 81),(zp false [23,27,53] [] 0 0 (by decide)),(R (R Z188 u66 66) u67 67)⟩,⟨Z1308,(zp true [11,21,59] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R u70 Z1976 70),(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u82 82),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u81 (zp true [22,47] [16] 1 0 (by decide)) 81),(zp false [27,54,63] [] 0 0 (by decide)),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨Z1445,(zp true [11,41,62] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3262,(zp false [6,29,51] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R Z905 u17 17),(zp true [7,14,22] [] 0 0 (by decide)),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1591,(zp true [14,31,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.2.1.1.1.2,(zp true [28,37,41] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3506,(R (R (zp false [17,20,57] [] 0 0 (by decide)) u82 82) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z1155,(zp true [7,28,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1755,(zp true [19,41,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,20] [40] 1 0 (by decide)) u85 85),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3713,(R (zp false [18,27,63] [] 0 0 (by decide)) u83 83),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z320,(R u81 (zp true [11,47] [16] 1 0 (by decide)) 81),(zp false [23,51,57] [] 0 0 (by decide)),Z320⟩,⟨Z1324,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨Z2025,(zp true [22,31,35] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z3087,(zp false [3,23,39] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z589,(R u81 (zp true [26,31] [16] 1 0 (by decide)) 81),(zp false [29,51,54] [] 0 0 (by decide)),Z589⟩,⟨Z1468,(zp true [14,21,26] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3297,(R (zp false [9,17,63] [] 0 0 (by decide)) u82 82),Z3297,Z3297⟩⟩,⟨⟨Z996,(zp true [7,19,35] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1613,(zp true [14,47,59] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [31,35,47] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3566,(R (R (zp false [17,24,53] [] 0 0 (by decide)) u82 82) u89 89),Z3566,Z3566⟩⟩,⟨⟨Z1194,(zp true [7,35,62] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,⟨(R u56 Z2797 56),(R (zp false [17,57] [40] 1 0 (by decide)) u82 82),(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3764,(R (zp false [20,23,39] [] 0 0 (by decide)) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z360,(R u81 (zp true [14,59] [16] 1 0 (by decide)) 81),(R (zp false [24,29,57] [] 0 0 (by decide)) u89 89),Z360⟩,⟨Z1385,(zp true [11,28,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u56 Z2052 56),(zp true [22,38,47] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [3,29,53] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R u81 (zp true [31,38] [16] 1 0 (by decide)) 81),(zp false [39,51,63] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1520,(zp true [14,22,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨(R u107 Z2241 107),(zp true [26,31,47] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3357,(R (zp false [9,24,57] [] 0 0 (by decide)) u89 89),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(zp true [7,21,62] [] 0 0 (by decide)),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1629,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1629,Z1629⟩,⟨bk49.1.1.2.1.2.1,(zp true [31,59,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3614,(R (zp false [17,29,54] [] 0 0 (by decide)) u82 82),Z3614,Z3614⟩⟩,⟨⟨Z1212,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1212,Z1212⟩,⟨Z1876,(zp true [21,28,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2849 56),(R (zp false [20,63] [40] 1 0 (by decide)) u85 85),(R u56 Z2849 56),(R u56 Z2849 56)⟩,⟨Z3829,(R (zp false [20,27,63] [] 0 0 (by decide)) u85 85),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 59 0 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u85 85),bk1.1.1.2.1.2.1⟩,⟨(R u56 Z1219 56),(zp true [11,14,37] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1883,(zp true [21,35,47] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u56 Z2854 56),(zp false [23,29] [46] 0 1 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u16 Z371 16),(R u81 (zp true [19,26] [16] 1 0 (by decide)) 81),(R (zp false [24,30,63] [] 0 0 (by decide)) u89 89),(R u16 Z371 16)⟩,⟨(R Z1409 u89 89),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2058,(zp true [22,41,62] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u126 Z3189 126),(zp false [3,33,39] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z724,(R u81 (zp true [37,41] [16] 1 0 (by decide)) 81),(zp false [54,57,63] [] 0 0 (by decide)),Z724⟩,⟨Z1547,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1547,Z1547⟩,⟨bk43.2.1.2.1.1,(zp true [26,35,47] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3399,(zp false [9,27,57] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R Z1041 u82 82),(zp true [7,22,35] [] 0 0 (by decide)),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u16 Z1637 16),(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.2.1,(zp true [35,37,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3619,(R (zp false [17,39,53] [] 0 0 (by decide)) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,(zb 62 5 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u89 89),Z159⟩,⟨(R Z1250 u120 120),(zp true [11,19,59] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1949,(zp true [21,47,62] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2960,(zp false [3,6,27] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R u81 (zp true [21,47] [16] 1 0 (by decide)) 81),(zp false [27,30,51] [] 0 0 (by decide)),bk1.2.2.2.1.2.1⟩,⟨Z1425,(zp true [11,37,38] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨Z2084,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z2084,Z2084⟩,⟨Z3235,(zp false [6,23,27] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z787 16),(zp true [7,11,28] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1579,(zp true [14,28,37] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk107.2.2.1.1.1,(zp true [28,31,41] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3488,(R (R (zp false [17,18,54] [] 0 0 (by decide)) u82 82) u83 83),Z3488,Z3488⟩⟩,⟨⟨Z1113,(zp true [7,26,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R Z1672 u80 80),(zp true [19,31,59] [] 0 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u56 Z2646 56),(zp true [38,41,47] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3677,(R (zp false [18,23,29] [] 0 0 (by decide)) u83 83),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R u81 (zp true [7,59] [16] 1 0 (by decide)) 81),(zp false [23,29,39] [] 0 0 (by decide)),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1313,(zp true [11,22,31] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u70 Z1988 70),(zp true [22,26,41] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z3063,(R (zp false [3,18,51] [] 0 0 (by decide)) u83 83),Z3063,Z3063⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R u81 (zp true [25,31] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,30,54] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1456,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1456,Z1456⟩,⟨Z2177,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z2177,Z2177⟩,⟨Z3271,(zp false [6,30,63] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨(R Z957 u17 17),(zp true [7,14,35] [] 0 0 (by decide)),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1602,(zp true [14,35,59] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk109.1.2.1.1.2,(zp true [28,38,47] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3522,(R (zp false [17,23,30] [] 0 0 (by decide)) u82 82),Z3522,Z3522⟩⟩,⟨⟨Z1163,(zp true [7,31,37] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨(R u56 Z2750 56),(R (zp false [9,17] [40] 1 0 (by decide)) u82 82),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3721,(R (zp false [18,29,54] [] 0 0 (by decide)) u83 83),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z334,(R u81 (zp true [14,21] [16] 1 0 (by decide)) 81),(R (zp false [24,27,30] [] 0 0 (by decide)) u89 89),Z334⟩,⟨Z1330,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1330,Z1330⟩,⟨Z2035,(zp true [22,31,62] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z3096,(R (zp false [3,24,39] [] 0 0 (by decide)) u89 89),Z3096,Z3096⟩⟩,⟨⟨Z611,(R u81 (zp true [26,62] [16] 1 0 (by decide)) 81),(zp false [29,54,63] [] 0 0 (by decide)),Z611⟩,⟨Z1487,(zp true [14,21,41] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3309,(R (zp false [9,20,29] [] 0 0 (by decide)) u85 85),Z3309,Z3309⟩⟩,⟨⟨Z1001,(zp true [7,19,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1618,(zp true [19,22,26] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u16 Z2455 16),(zp true [31,37,47] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3577,(R (zp false [17,27,30] [] 0 0 (by decide)) u82 82),Z3577,Z3577⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(zp true [7,38,41] [] 0 0 (by decide)),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1849,(zp true [21,26,28] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R (R (R Z2836 u115 115) u117 117) u120 120),(R (zp false [20,23] [40] 1 0 (by decide)) u85 85),(R (R (R Z2836 u115 115) u117 117) u120 120),(R (R (R Z2836 u115 115) u117 117) u120 120)⟩,⟨Z3793,(R (R (zp false [20,24,27] [] 0 0 (by decide)) u85 85) u89 89),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 59 3 (by decide)),(R (zp false [20,30,51] [] 0 0 (by decide)) u85 85),bk1.1.2.1.2.1.1⟩,⟨Z1228,(zp true [11,14,59] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z1887,(zp true [21,37,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2859 56),(zp false [23,57] [40] 1 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u70 Z380 70),(R u81 (zp true [19,59] [16] 1 0 (by decide)) 81),(R (zp false [24,51,63] [] 0 0 (by decide)) u89 89),(R u70 Z380 70)⟩,⟨Z1413,(zp true [11,31,37] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u56 Z2063 56),(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 Z3197 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z764,(R u81 (zp true [41,47] [16] 1 0 (by decide)) 81),Z764,Z764⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨bk43.2.1.1.2.2.2,(zp true [26,37,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3432,(zp false [9,29,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z1065 u17 17),(zp true [7,22,59] [] 0 0 (by decide)),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u16 Z1644 16),(zp true [19,26,47] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.2.2.2,(zp true [35,41,47] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3639,(R (zp false [17,51,63] [] 0 0 (by decide)) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z163,(R u81 (zp true [7,21] [16] 1 0 (by decide)) 81),(R (zp false [23,24,54] [] 0 0 (by decide)) u89 89),Z163⟩,⟨Z1255,(zp true [11,21,26] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R Z1966 u6 6),(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2971 u62 62),(zp false [3,9,53] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z469,(R u81 (zp true [22,26] [16] 1 0 (by decide)) 81),(zp false [27,39,51] [] 0 0 (by decide)),Z469⟩,⟨Z1429,(zp true [11,37,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R Z2096 u120 120),(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3246,(R (zp false [6,24,27] [] 0 0 (by decide)) u89 89),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,11,38] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1584,(zp true [14,28,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.1.2.2.1.1,(zp true [28,35,37] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3495,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u82 82) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(zp true [7,26,47] [] 0 0 (by decide)),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1676 u80 80),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2674,(zp true [38,47,62] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨Z3683,(R (R (zp false [18,24,27] [] 0 0 (by decide)) u83 83) u89 89),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z300,(zp true [11,21] [32] 0 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z300⟩,⟨Z1317,(zp true [11,22,41] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2006,(zp true [22,28,35] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z3074,(R (R (zp false [3,20,24] [] 0 0 (by decide)) u85 85) u89 89),Z3074,Z3074⟩⟩,⟨⟨Z565,(R (R u81 (zp true [25,37] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,33,53] [] 0 0 (by decide)),Z565⟩,⟨(R Z1460 u90 90),(zp true [14,19,37] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2202 u110 110),(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u56 Z3281 56),(R (zp false [9,17,23] [] 0 0 (by decide)) u82 82),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z962 u17 17),(zp true [7,14,59] [] 0 0 (by decide)),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1606,(zp true [14,37,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk45.2.2.1.1.1,(zp true [28,41,62] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3546,(R (zp false [17,23,57] [] 0 0 (by decide)) u82 82),Z3546,Z3546⟩⟩,⟨⟨Z1167,(zp true [7,31,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,22,37] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2787,(R (zp false [9,24] [46] 0 0 (by decide)) u89 89),Z2787,Z2787⟩,⟨Z3756,(R (zp false [18,51,63] [] 0 0 (by decide)) u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u81 (zp true [14,28] [16] 1 0 (by decide)) 81),(R (zp false [24,27,57] [] 0 0 (by decide)) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1365,(zp true [11,26,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2044,(zp true [22,35,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z3101,(zp false [3,27,39] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨(R Z616 u80 80),(R u81 (zp true [28,38] [16] 1 0 (by decide)) 81),(zp false [30,39,63] [] 0 0 (by decide)),(R Z616 u80 80)⟩,⟨Z1492,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1492,Z1492⟩,⟨bk107.1.2.2.1.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3325,(zp false [9,23,29] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z1005,(zp true [7,21,26] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1622,(zp true [19,22,41] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R (R Z2483 u80 80) u110 110),(zp true [31,38,59] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3589,(R (zp false [17,27,57] [] 0 0 (by decide)) u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1204,(zp true [7,41,62] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1858,(zp true [21,26,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2842 56),(R (zp false [20,30] [40] 1 0 (by decide)) u85 85),(R u56 Z2842 56),(R u56 Z2842 56)⟩,⟨Z3811,(R (R (zp false [20,24,53] [] 0 0 (by decide)) u85 85) u89 89),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 1 (by decide)),(R (zp false [20,33,63] [] 0 0 (by decide)) u85 85),bk1.2.1.2.1.2.2⟩,⟨Z1233,(zp true [11,19,26] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨bk45.1.1.2.2.1,(zp true [21,38,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2863 56),(zp false [29,63] [40] 0 0 (by decide)),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z386,(R u81 (zp true [21,26] [16] 1 0 (by decide)) 81),(zp false [27,29,30] [] 0 0 (by decide)),Z386⟩,⟨Z1417,(zp true [11,31,59] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨Z2067,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z2067,Z2067⟩,⟨(R u126 (R Z3207 u110 110) 126),(zp false [3,51,63] [] 0 0 (by decide)),(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨(R Z774 u80 80),(R u81 (zp true [47,62] [16] 1 0 (by decide)) 81),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u78 Z1565 78) 126),(zp true [14,26,31] [] 0 0 (by decide)),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨bk107.2.1.2.1.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3437,(zp false [9,51,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z1097,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z1097,Z1097⟩,⟨Z1653,(zp true [19,28,37] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk49.2.1.1.2.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3652,(R (zp false [17,54,63] [] 0 0 (by decide)) u82 82),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z185,(R u81 (zp true [7,26] [16] 1 0 (by decide)) 81),(zp false [23,27,30] [] 0 0 (by decide)),Z185⟩,⟨(R Z1276 u17 17),(zp true [11,21,38] [] 0 0 (by decide)),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1972,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1972,Z1972⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [3,17,39] [] 0 0 (by decide)) u82 82),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z484 u14 14),(R u81 (zp true [22,37] [16] 1 0 (by decide)) 81),(zp false [27,51,63] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1433,(zp true [11,38,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R Z2101 u120 120),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3258,(zp false [6,27,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z896,(zp true [7,11,62] [] 0 0 (by decide)),Z896,Z896⟩,⟨Z1588,(zp true [14,31,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.1.1.2.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3501,(R (R (zp false [17,20,51] [] 0 0 (by decide)) u82 82) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z1152,(zp true [7,28,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1731,(zp true [19,37,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R (R Z2680 u114 114) u120 120),(zp true [41,59,62] [] 0 0 (by decide)),(R (R Z2680 u114 114) u120 120),(R (R Z2680 u114 114) u120 120)⟩,⟨Z3707,(R (R (zp false [18,24,63] [] 0 0 (by decide)) u83 83) u89 89),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z310,(R u81 (zp true [11,28] [16] 1 0 (by decide)) 81),(zp false [23,30,51] [] 0 0 (by decide)),Z310⟩,⟨Z1321,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1321,Z1321⟩,⟨Z2020,(zp true [22,28,47] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z3078,(R (zp false [3,23,24] [] 0 0 (by decide)) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z579,(R (R u81 (zp true [25,59] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,39,54] [] 0 0 (by decide)),Z579⟩,⟨(R Z1465 u90 90),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z3291 126),(R (zp false [9,17,30] [] 0 0 (by decide)) u82 82),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z992,(zp true [7,19,26] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1610,(zp true [14,41,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [31,35,37] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3559,(R (R (zp false [17,24,30] [] 0 0 (by decide)) u82 82) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z1182,(zp true [7,35,41] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨bk43.1.1.2.2.2.1,(zp true [21,22,59] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u56 Z2793 56),(R (R (zp false [17,24] [40] 1 0 (by decide)) u82 82) u89 89),(R u56 Z2793 56),(R u56 Z2793 56)⟩,⟨Z3761,(R (zp false [20,23,29] [] 0 0 (by decide)) u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z353,(R u81 (zp true [14,38] [16] 1 0 (by decide)) 81),(R (zp false [24,29,51] [] 0 0 (by decide)) u89 89),Z353⟩,⟨Z1381,(zp true [11,26,47] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2049,(zp true [22,37,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk45.2.2.2.2.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R u81 (zp true [28,62] [16] 1 0 (by decide)) 81),(zp false [33,39,63] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u85 85),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨bk107.1.2.1.2.2.2,(zp true [26,31,37] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3335,(R (zp false [9,24,27] [] 0 0 (by decide)) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1033,(zp true [7,21,38] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1626,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1626,Z1626⟩,⟨bk49.1.1.1.1.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3596,(R (zp false [17,29,39] [] 0 0 (by decide)) u82 82),Z3596,Z3596⟩⟩,⟨⟨Z1209,(zp true [11,14,19] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1869,(zp true [21,28,37] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2846 56),(R (zp false [20,53] [40] 1 0 (by decide)) u85 85),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3826,(R (zp false [20,27,29] [] 0 0 (by decide)) u85 85),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 1 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u85 85),bk1.2.1.1.1.2.2⟩,⟨Z1241,(zp true [11,19,37] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨bk109.1.1.2.1.1,(zp true [21,41,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [33,51] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u70 Z395 70),(R u81 (zp true [21,35] [16] 1 0 (by decide)) 81),(zp false [27,29,54] [] 0 0 (by decide)),(R u70 Z395 70)⟩,⟨Z1421,(zp true [11,35,41] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2077,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z2077,Z2077⟩,⟨Z3211,(R (zp false [6,18,29] [] 0 0 (by decide)) u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z783 16),(zp true [7,11,21] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1575,(zp true [14,26,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk107.2.1.2.2.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3464,(R (R (R (zp false [17,18,24] [] 0 0 (by decide)) u82 82) u83 83) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1104,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1104,Z1104⟩,⟨Z1660,(zp true [19,31,35] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨Z2628,(zp true [37,41,62] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3671,(R (R (zp false [18,20,27] [] 0 0 (by decide)) u83 83) u85 85),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u81 (zp true [7,38] [16] 1 0 (by decide)) 81),(zp false [23,27,54] [] 0 0 (by decide)),(R (R Z189 u66 66) u67 67)⟩,⟨Z1309,(zp true [11,21,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u70 Z1979 70),(zp true [22,26,28] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u83 83),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z512,(R u81 (zp true [22,59] [16] 1 0 (by decide)) 81),(zp false [27,57,63] [] 0 0 (by decide)),Z512⟩,⟨Z1446,(zp true [11,47,59] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3263,(zp false [6,29,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R Z906 u17 17),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1592,(zp true [14,31,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.1.2.1.2.2.2,(zp true [28,37,47] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3515,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u82 82) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z1159,(zp true [7,28,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1756,(zp true [19,41,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2705,(zp false [3,39] [40] 1 0 (by decide)),Z2705,Z2705⟩,⟨Z3715,(R (zp false [18,29,30] [] 0 0 (by decide)) u83 83),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z321,(zp true [11,47] [32] 0 0 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),Z321⟩,⟨Z1325,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1325,Z1325⟩,⟨Z2026,(zp true [22,31,37] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z3089,(zp false [3,23,51] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z593,(R u81 (zp true [26,35] [16] 1 0 (by decide)) 81),(zp false [29,51,63] [] 0 0 (by decide)),Z593⟩,⟨Z1471,(zp true [14,21,28] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3300,(R (R (zp false [9,18,24] [] 0 0 (by decide)) u83 83) u89 89),Z3300,Z3300⟩⟩,⟨⟨Z997,(zp true [7,19,37] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1614,(zp true [14,47,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [31,35,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3569,(R (R (zp false [17,24,54] [] 0 0 (by decide)) u82 82) u89 89),Z3569,Z3569⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(zp true [7,37,38] [] 0 0 (by decide)),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1837,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1837,Z1837⟩,⟨Z2807,(R (R (zp false [18,20] [40] 1 0 (by decide)) u83 83) u85 85),Z2807,Z2807⟩,⟨Z3767,(R (zp false [20,23,53] [] 0 0 (by decide)) u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u16 Z361 16),(R u81 (zp true [14,62] [16] 1 0 (by decide)) 81),(R (zp false [24,29,63] [] 0 0 (by decide)) u89 89),(R u16 Z361 16)⟩,⟨Z1392,(zp true [11,28,35] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2054,(zp true [22,38,59] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk109.2.2.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z703 78),(R u81 (zp true [31,41] [16] 1 0 (by decide)) 81),(zp false [51,53,63] [] 0 0 (by decide)),(R u78 Z703 78)⟩,⟨Z1521,(zp true [14,22,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨Z2242,(zp true [26,31,59] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3359,(R (zp false [9,24,63] [] 0 0 (by decide)) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1630,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1630,Z1630⟩,⟨bk49.1.1.2.1.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3615,(R (zp false [17,29,57] [] 0 0 (by decide)) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u56 Z1214 56),(zp true [11,14,26] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1877,(zp true [21,28,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2850 56),(R (zp false [23,24] [40] 1 0 (by decide)) u89 89),(R u56 Z2850 56),(R u56 Z2850 56)⟩,⟨Z3830,(R (zp false [20,29,30] [] 0 0 (by decide)) u85 85),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 59 1 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u85 85),bk1.1.1.2.1.2.2⟩,⟨(R u56 Z1220 56),(zp true [11,14,38] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1884,(zp true [21,35,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2856 56),(zp false [23,30] [40] 1 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z372,(R u81 (zp true [19,28] [16] 1 0 (by decide)) 81),(R (zp false [24,39,57] [] 0 0 (by decide)) u89 89),Z372⟩,⟨(R (R Z1410 u83 83) u89 89),(zp true [11,28,59] [] 0 0 (by decide)),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u56 Z2059 56),(zp true [22,47,59] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 Z3191 126),(zp false [3,33,51] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u16 Z729 16),(R u81 (zp true [37,47] [16] 1 0 (by decide)) 81),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u78 Z1548 78),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk43.2.1.2.2.2.1,(zp true [26,35,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3401,(zp false [9,27,63] [] 0 0 (by decide)),Z3401,Z3401⟩⟩,⟨⟨Z1044,(zp true [7,22,37] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1638,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1638,Z1638⟩,⟨bk49.1.2.1.2.1,(zp true [35,38,41] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3620,(R (zp false [17,39,57] [] 0 0 (by decide)) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,(R u81 (zp true [7,11] [16] 1 0 (by decide)) 81),(R (zp false [23,24,39] [] 0 0 (by decide)) u89 89),Z160⟩,⟨(R Z1251 u120 120),(zp true [11,19,62] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1955,(zp true [21,59,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2961,(zp false [3,6,29] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨Z429,(R u81 (zp true [21,59] [16] 1 0 (by decide)) 81),(zp false [27,30,53] [] 0 0 (by decide)),Z429⟩,⟨Z1426,(zp true [11,37,41] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨Z2086,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z2086,Z2086⟩,⟨Z3236,(zp false [6,23,29] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z794 16),(zp true [7,11,31] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1581,(zp true [14,28,38] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk45.1.2.2.2.2.2,(zp true [28,31,47] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3489,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u82 82) u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u70 Z1135 70),(zp true [7,26,31] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1673,(zp true [19,31,62] [] 0 0 (by decide)),Z1673,Z1673⟩,⟨(R u56 Z2647 56),(zp true [38,41,59] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3679,(R (zp false [18,23,30] [] 0 0 (by decide)) u83 83),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),(R u81 (zp true [7,62] [16] 1 0 (by decide)) 81),(zp false [23,29,51] [] 0 0 (by decide)),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1314,(zp true [11,22,35] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R Z1990 u110 110),(zp true [22,26,47] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z3067,(R (zp false [3,18,54] [] 0 0 (by decide)) u83 83),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [25,31] [32] 0 0 (by decide)) u90 90),(zp false [29,30,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1457,(zp true [14,19,26] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨Z2178,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z2178,Z2178⟩,⟨(R u56 Z3272 56),(zp false [6,51,54] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z958 u17 17),(zp true [7,14,37] [] 0 0 (by decide)),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1603,(zp true [14,35,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk109.2.1.2.1.1,(zp true [28,38,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3524,(R (zp false [17,23,39] [] 0 0 (by decide)) u82 82),Z3524,Z3524⟩⟩,⟨⟨Z1164,(zp true [7,31,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(zp true [21,22,26] [] 0 0 (by decide)),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨(R Z2759 u62 62),(R (zp false [9,20] [40] 1 0 (by decide)) u85 85),(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3722,(R (zp false [18,29,63] [] 0 0 (by decide)) u83 83),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z335,(R u81 (zp true [14,22] [16] 1 0 (by decide)) 81),(R (zp false [24,27,39] [] 0 0 (by decide)) u89 89),Z335⟩,⟨Z1331,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1331,Z1331⟩,⟨Z2038,(zp true [22,35,37] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z3098,(R (zp false [3,24,51] [] 0 0 (by decide)) u89 89),Z3098,Z3098⟩⟩,⟨⟨(R Z612 u80 80),(R u81 (zp true [28,31] [16] 1 0 (by decide)) 81),(zp false [29,57,63] [] 0 0 (by decide)),(R Z612 u80 80)⟩,⟨Z1488,(zp true [14,21,47] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,28,31] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3315 u120 120),(R (zp false [9,20,53] [] 0 0 (by decide)) u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1002,(zp true [7,19,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1619,(zp true [19,22,28] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2456,(zp true [31,37,59] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3578,(R (zp false [17,27,51] [] 0 0 (by decide)) u82 82),Z3578,Z3578⟩⟩,⟨⟨Z1201,(zp true [7,38,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1850,(zp true [21,26,35] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2838 u115 115) u120 120),(R (R (zp false [20,24] [40] 1 0 (by decide)) u85 85) u89 89),(R (R Z2838 u115 115) u120 120),(R (R Z2838 u115 115) u120 120)⟩,⟨Z3800,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u85 85) u89 89),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 59 4 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u85 85),bk1.1.2.2.1.2.2⟩,⟨Z1229,(zp true [11,14,62] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z1888,(zp true [21,37,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2860 56),(R (zp false [24,63] [40] 1 0 (by decide)) u89 89),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u70 Z382 70),(R u81 (zp true [19,62] [16] 1 0 (by decide)) 81),(R (zp false [24,53,54] [] 0 0 (by decide)) u89 89),(R u70 Z382 70)⟩,⟨Z1414,(zp true [11,31,38] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨Z2064,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z2064,Z2064⟩,⟨(R u126 Z3199 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z767,(R u81 (zp true [41,62] [16] 1 0 (by decide)) 81),Z767,Z767⟩,⟨(R u78 Z1559 78),(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk43.2.1.1.2.2.1,(zp true [26,37,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3433,(zp false [9,29,63] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R Z1068 u17 17),(zp true [7,22,62] [] 0 0 (by decide)),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u16 Z1645 16),(zp true [19,26,62] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.2.2.2.1,(zp true [35,41,59] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3641,(R (zp false [17,53,54] [] 0 0 (by decide)) u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,(zp true [7,21] [32] 0 0 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u89 89),Z164⟩,⟨Z1260,(zp true [11,21,28] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨(R Z1967 u6 6),(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2984 126),(R (R (zp false [3,17,18] [] 0 0 (by decide)) u82 82) u83 83),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z474,(R u81 (zp true [22,28] [16] 1 0 (by decide)) 81),(zp false [27,39,53] [] 0 0 (by decide)),Z474⟩,⟨Z1430,(zp true [11,38,41] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R Z2098 u120 120),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3250,(R (zp false [6,24,30] [] 0 0 (by decide)) u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(zp true [7,11,41] [] 0 0 (by decide)),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1585,(zp true [14,28,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk45.1.2.2.1.2.1,(zp true [28,35,38] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3496,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u82 82) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z1148,(zp true [7,26,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z1677 u80 80),(zp true [19,35,47] [] 0 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R (R (R Z2675 u114 114) u115 115) u120 120),(zp true [38,59,62] [] 0 0 (by decide)),(R (R (R Z2675 u114 114) u115 115) u120 120),(R (R (R Z2675 u114 114) u115 115) u120 120)⟩,⟨Z3684,(R (R (zp false [18,24,29] [] 0 0 (by decide)) u83 83) u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z307,(R u81 (zp true [11,22] [16] 1 0 (by decide)) 81),(zp false [23,29,63] [] 0 0 (by decide)),Z307⟩,⟨Z1318,(zp true [11,22,47] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2015,(zp true [22,28,37] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z3075,(R (zp false [3,20,29] [] 0 0 (by decide)) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z570 16),(R (R u81 (zp true [25,38] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,33,63] [] 0 0 (by decide)),(R u16 Z570 16)⟩,⟨(R Z1461 u90 90),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R Z2203 u110 110),(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u56 Z3282 56),(R (R (zp false [9,17,24] [] 0 0 (by decide)) u82 82) u89 89),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z989,(zp true [7,14,62] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1607,(zp true [14,38,41] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk45.2.1.2.2.1,(zp true [28,47,59] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3547,(R (zp false [17,23,63] [] 0 0 (by decide)) u82 82),Z3547,Z3547⟩⟩,⟨⟨Z1169,(zp true [7,31,62] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨bk43.1.1.2.2.1.2,(zp true [21,22,38] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u56 Z2789 56),(zp false [9,63] [40] 1 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3758,(R (zp false [18,54,63] [] 0 0 (by decide)) u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R u81 (zp true [14,31] [16] 1 0 (by decide)) 81),(R (zp false [24,27,63] [] 0 0 (by decide)) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨Z1371,(zp true [11,26,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2046,(zp true [22,35,59] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z3103,(zp false [3,27,51] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨(R Z617 u80 80),(R u81 (zp true [28,41] [16] 1 0 (by decide)) 81),(zp false [30,51,63] [] 0 0 (by decide)),(R Z617 u80 80)⟩,⟨(R (R Z1513 u85 85) u89 89),(zp true [14,22,26] [] 0 0 (by decide)),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,28,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3326,(zp false [9,23,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z1008,(zp true [7,21,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1623,(zp true [19,22,47] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨(R (R Z2484 u80 80) u110 110),(zp true [31,38,62] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3591,(R (zp false [17,27,63] [] 0 0 (by decide)) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u56 Z1205 56),(zp true [7,47,59] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1862,(zp true [21,26,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2843 56),(R (zp false [20,33] [40] 1 0 (by decide)) u85 85),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3813,(R (R (zp false [20,24,54] [] 0 0 (by decide)) u85 85) u89 89),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(m.conC 7 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u85 85),bk1.2.1.2.1.1⟩,⟨Z1235,(zp true [11,19,28] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨bk45.1.1.2.2.2.2,(zp true [21,38,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u56 Z2864 56),(zp false [29,63] [40] 1 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z389,(R u81 (zp true [21,28] [16] 1 0 (by decide)) 81),(zp false [27,29,39] [] 0 0 (by decide)),Z389⟩,⟨Z1418,(zp true [11,31,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u56 Z2068 56),(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R Z3208 u110 110) 126),(R (zp false [6,9,24] [] 0 0 (by decide)) u89 89),(R u126 (R Z3208 u110 110) 126),(R u126 (R Z3208 u110 110) 126)⟩⟩,⟨⟨(R Z775 u80 80),(R u81 (zp true [59,62] [16] 1 0 (by decide)) 81),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1572,(zp true [14,26,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.2.1.2.2.1.1,(zp true [26,41,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3439,(zp false [9,57,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1099,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1099,Z1099⟩,⟨Z1655,(zp true [19,28,41] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk49.2.1.1.1.2.1,(zp true [37,38,47] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3653,(R (zp false [17,57,63] [] 0 0 (by decide)) u82 82),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z186,(R u81 (zp true [7,28] [16] 1 0 (by decide)) 81),(zp false [23,27,39] [] 0 0 (by decide)),Z186⟩,⟨(R Z1278 u17 17),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u70 Z1973 70),(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [3,17,51] [] 0 0 (by decide)) u82 82),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z485 u14 14),(R u81 (zp true [22,38] [16] 1 0 (by decide)) 81),(zp false [27,53,57] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1434,(zp true [11,41,47] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨Z2102,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z2102,Z2102⟩,⟨Z3260,(zp false [6,29,30] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z898,(zp true [7,14,19] [] 0 0 (by decide)),Z898,Z898⟩,⟨Z1589,(zp true [14,31,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u45 Z2312 45),(zp true [28,35,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3503,(R (R (zp false [17,20,53] [] 0 0 (by decide)) u82 82) u85 85),Z3503,Z3503⟩⟩,⟨⟨Z1153,(zp true [7,28,37] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1742,(zp true [19,37,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.2.2.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3708,(R (zp false [18,27,29] [] 0 0 (by decide)) u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z315,(R u81 (zp true [11,31] [16] 1 0 (by decide)) 81),(zp false [23,30,53] [] 0 0 (by decide)),Z315⟩,⟨Z1322,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1322,Z1322⟩,⟨Z2021,(zp true [22,28,59] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z3080,(zp false [3,23,27] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z582 16),(R (R u81 (zp true [25,62] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,39,63] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1466,(zp true [14,21,22] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.1.1.1,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 Z3293 126),(R (zp false [9,17,53] [] 0 0 (by decide)) u82 82),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z993,(zp true [7,19,28] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1611,(zp true [14,41,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [31,35,38] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3563,(R (R (zp false [17,24,39] [] 0 0 (by decide)) u82 82) u89 89),Z3563,Z3563⟩⟩,⟨⟨Z1183,(zp true [7,35,47] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1807,(zp true [21,22,62] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u56 Z2795 56),(R (zp false [17,29] [40] 1 0 (by decide)) u82 82),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3762,(R (zp false [20,23,30] [] 0 0 (by decide)) u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u16 Z358 16),(R u81 (zp true [14,41] [16] 1 0 (by decide)) 81),(R (zp false [24,29,53] [] 0 0 (by decide)) u89 89),(R u16 Z358 16)⟩,⟨Z1382,(zp true [11,26,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2050,(zp true [22,37,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,29,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R u81 (zp true [31,35] [16] 1 0 (by decide)) 81),(zp false [33,51,63] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1517 u85 85) u89 89),(zp true [14,22,41] [] 0 0 (by decide)),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,31,38] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3337,(R (zp false [9,24,29] [] 0 0 (by decide)) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1034,(zp true [7,21,47] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1627,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1627,Z1627⟩,⟨bk49.1.1.1.2.1,(zp true [31,47,59] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3603,(R (zp false [17,29,51] [] 0 0 (by decide)) u82 82),Z3603,Z3603⟩⟩,⟨⟨(R u56 Z1210 56),(zp true [11,14,21] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1873,(zp true [21,28,38] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2847 56),(R (zp false [20,54] [40] 1 0 (by decide)) u85 85),(R u56 Z2847 56),(R u56 Z2847 56)⟩,⟨Z3827,(R (zp false [20,27,30] [] 0 0 (by decide)) u85 85),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(zb 62 2 (by decide)),(R (zp false [20,54,63] [] 0 0 (by decide)) u85 85),Z141⟩,⟨Z1244,(zp true [11,19,38] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),(zp true [21,41,59] [] 0 0 (by decide)),(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩,⟨Z2946,(zp false [33,63] [40] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z398,(R u81 (zp true [21,37] [16] 1 0 (by decide)) 81),(zp false [27,29,57] [] 0 0 (by decide)),Z398⟩,⟨Z1422,(zp true [11,35,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2079,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z2079,Z2079⟩,⟨Z3220,(R (zp false [6,20,29] [] 0 0 (by decide)) u85 85),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z784 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1576,(zp true [14,26,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk107.2.1.2.2.1.2,(zp true [28,31,35] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3465,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z1106,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1106,Z1106⟩,⟨Z1662,(zp true [19,31,38] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨(R u56 Z2633 56),(zp true [37,47,59] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3672,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u83 83) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u81 (zp true [7,41] [16] 1 0 (by decide)) 81),(zp false [23,27,63] [] 0 0 (by decide)),(R (R Z190 u66 66) u67 67)⟩,⟨Z1310,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z1310,Z1310⟩,⟨Z1981,(zp true [22,26,35] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [3,18,24] [] 0 0 (by decide)) u83 83) u89 89),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R u81 (zp true [22,62] [16] 1 0 (by decide)) 81),(zp false [29,30,39] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1447,(zp true [11,47,62] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨Z2155,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z2155,Z2155⟩,⟨Z3264,(zp false [6,29,54] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R Z907 u17 17),(zp true [7,14,26] [] 0 0 (by decide)),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1599,(zp true [14,35,37] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.1.2.2.1.1,(zp true [28,37,59] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3517,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u82 82) u89 89),Z3517,Z3517⟩⟩,⟨⟨Z1160,(zp true [7,28,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1768,(zp true [19,47,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2734,(zp false [3,53] [40] 1 0 (by decide)),Z2734,Z2734⟩,⟨Z3716,(R (zp false [18,29,39] [] 0 0 (by decide)) u83 83),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z323,(R u81 (zp true [11,59] [16] 1 0 (by decide)) 81),(zp false [23,53,57] [] 0 0 (by decide)),Z323⟩,⟨Z1326,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1326,Z1326⟩,⟨Z2028,(zp true [22,31,41] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z3091,(zp false [3,23,53] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨Z599,(R u81 (zp true [26,41] [16] 1 0 (by decide)) 81),(zp false [29,53,54] [] 0 0 (by decide)),Z599⟩,⟨Z1473,(zp true [14,21,35] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z3302 126),(R (zp false [9,20,23] [] 0 0 (by decide)) u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z998,(zp true [7,19,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1615,(zp true [14,59,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [31,35,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3572,(R (R (zp false [17,24,57] [] 0 0 (by decide)) u82 82) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(zp true [7,37,47] [] 0 0 (by decide)),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1840,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1840,Z1840⟩,⟨Z2833,(R (zp false [18,23] [40] 1 0 (by decide)) u83 83),Z2833,Z2833⟩,⟨Z3769,(R (zp false [20,23,54] [] 0 0 (by decide)) u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u16 Z362 16),(R u81 (zp true [19,21] [16] 1 0 (by decide)) 81),(R (zp false [24,30,39] [] 0 0 (by decide)) u89 89),(R u16 Z362 16)⟩,⟨Z1393,(zp true [11,28,37] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u56 Z2055 56),(zp true [22,38,62] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z3185 126),(zp false [3,29,63] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R u81 (zp true [31,47] [16] 1 0 (by decide)) 81),(zp false [51,54,63] [] 0 0 (by decide)),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1524,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1524,Z1524⟩,⟨bk43.2.1.2.1.2.2,(zp true [26,31,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3388,(zp false [9,27,29] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(zp true [7,22,26] [] 0 0 (by decide)),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u16 Z1631 16),(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 (R Z2505 u17 17) 49),(zp true [35,37,41] [] 0 0 (by decide)),(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩,⟨Z3616,(R (zp false [17,29,63] [] 0 0 (by decide)) u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1215,(zp true [11,14,28] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1879,(zp true [21,35,37] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2851 56),(zp false [23,27] [40] 1 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩,⟨Z3831,(R (zp false [20,29,33] [] 0 0 (by decide)) u85 85),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
