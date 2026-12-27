import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 9372026965513663807564) (lf 57349)) (node (lf 88859811120682653817520134) (lf 123158389325876) (lf 828760191729549324) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 819738698689445912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 918844280247222316) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111943) (lf 3228009) (lf 1071972719723921428) (lf 110512261111943)) (node (lf 59926672416811) (lf 1144024269602144328) (lf 81371645968404) (lf 59926672416811)) (node (lf 13893197963) (lf 756691603112132638) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 1144030862041055278) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361882121) (lf 734173610880778264) (lf 122607895412792) (lf 44531361882121)) (node (lf 100067571941522) (lf 756683906530738192) (lf 91267250618406) (lf 100067571941522)) (node (lf 123709085573321) (lf 7527172388865490616350) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306159669) (lf 954863182198292534) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 828746454143238280) (lf 1116985077504344104) (lf 7231952413996934955016) (lf 828746454143238280)) (node (lf 66524279021593) (lf 9371846788543219826704) (lf 7231979458684443410482) (lf 66524279021593)) (node (lf 6510288981) (lf 8265042157312772997160) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 1144037459110920250) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3547567) (lf 9372062998708729348180) (lf 1597579)) (node (lf 57727112241161) (lf 954870335600754742) (lf 107759387836428) (lf 57727112241161)) (node (lf 4899528711) (lf 9150404799263056248856) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 1117005965339246636) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3506545) (lf 1071972720797663268) (lf 1138699)) (node (lf 34637904994319) (lf 1008922877850550356) (lf 765702104391434276) (lf 34637904994319)) (node (lf 114362968260804) (lf 1080950779504066590) (lf 114362968260804) (lf 114362968260804)) (node (lf 13429734148748914294828) (lf 1144014369366392884) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1204243) (lf 918841536568459288) (lf 14966227052) (lf 1204243)) (node (lf 11363716797751741415444) (lf 1080943082922672144) (lf 801734199945347114) (lf 11363716797751741415444)) (node (lf 8855446076609906966728) (lf 9150539910550412492830) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16712130743) (lf 8855337975369133785142) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080563215) (lf 113260637044780) (lf 738668406630367244) (lf 2080563215)) (node (lf 34638576050203) (lf 9372026932528314974224) (lf 882809987817570366) (lf 34638576050203)) (node (lf 15101272217) (lf 9150666016837537234984) (lf 15101272217) (lf 15101272217)) (node (lf 3457297) (lf 1144026463994478656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 936823495659749384) (lf 11074183301)) (node (lf 128104984289447) (lf 131952334995514) (lf 8781695092272004923406) (lf 128104984289447)) (node (lf 57729796874309) (lf 1080947480969347096) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 131948911951918) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 950373881993625642) (lf 9887797105876965343236)) (node (lf 26941189333009) (lf 1144050657881211000) (lf 828752498637864996) (lf 26941189333009)) (node (lf 113813078204559) (lf 900806791724957726) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788374758) (lf 136347495432244) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14295408787) (lf 107212987269150) (lf 7674512142180183867400) (lf 14295408787)) (node (lf 105015777091735) (lf 954842291477315600) (lf 1071950177185398826) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 1008898681950535720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130745) (lf 9371954895824997842998) (lf 16712130745) (lf 16712130745))) (node (node (lf 6510092313) (lf 10939269166) (lf 828752495148040204) (lf 6510092313)) (node (lf 69823350956063) (lf 756688303771942936) (lf 127551134335080) (lf 69823350956063)) (node (lf 1827027) (lf 4295393324) (lf 1827027) (lf 1827027)) (node (lf 3244321) (lf 7600977402648716738632) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3490139) (lf 122608297689100) (lf 1122313)) (node (lf 8560118009301034123400) (lf 131948912050211) (lf 6789194534027151147028) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 8855364980474223640600) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 123151745286190) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124972175) (lf 107212047810576) (lf 116010288775216) (lf 113810124972175)) (node (lf 91882494649641645491191848) (lf 6198817656675055681552) (lf 765703203903062054) (lf 91882494649641645491191848)) (node (lf 53331750412305) (lf 900806791725006878) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 1008919572671742004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282175639) (lf 954870333990141982) (lf 6789167505832317108232) (lf 12282175639)) (node (lf 31339772813337) (lf 1008885487811117072) (lf 882802291773046832) (lf 31339772813337)) (node (lf 1777875) (lf 1116985074618105896) (lf 1777875) (lf 1777875)) (node (lf 2089209) (lf 1080973869248479290) (lf 2089209) (lf 2089209))) (node (node (lf 88253503491431971867082756) (lf 13086703668) (lf 855777391849848844) (lf 88253503491431971867082756)) (node (lf 17047216286) (lf 918817891967926296) (lf 17047216286) (lf 17047216286)) (node (lf 2089183) (lf 1144014369366392876) (lf 2089183) (lf 2089183)) (node (lf 3391789) (lf 9150666034429723279432) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 9150539936938691559502) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 136352529055796) (lf 97863783038988) (lf 1035920284480454790)) (node (lf 125908377215173) (lf 918817891967991832) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1080973869248479276) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325701) (lf 3457387) (lf 1004399484933111844) (lf 92919001325701)) (node (lf 26941055082509) (lf 1008918477656555596) (lf 8560036937906308562980) (lf 26941055082509)) (node (lf 44535388921925) (lf 9150341752166807830558) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 1117024657037197358) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957257) (lf 89620398571544) (lf 950367286265937982) (lf 5435957257)) (node (lf 1089971177395601554) (lf 9150341744470226436112) (lf 7231916403891613597738) (lf 1089971177395601554)) (node (lf 123709085573265) (lf 9150485867354883948574) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528305913909) (lf 1144014369366425654) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878684850667656) (lf 100066497314860) (lf 828737106011947016) (lf 972878684850667656)) (node (lf 94300641436780481776779288) (lf 9371864802941729341456) (lf 1044932977333436466) (lf 94300641436780481776779288)) (node (lf 6510288969) (lf 8265060171711282511912) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 918844280247222336) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3293509) (lf 9372063014101892137072) (lf 1089541)) (node (lf 57728185999397) (lf 1080971125167358006) (lf 1071984262045827084) (lf 57728185999397)) (node (lf 13893181639) (lf 918817891968040984) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 1144030862041055276) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3309941) (lf 950352991003951142) (lf 5033517067)) (node (lf 61026049810471) (lf 1144030862041055267) (lf 7674638258362913259556) (lf 61026049810471)) (node (lf 1695823) (lf 819741997224280094) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 113254932627508) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 765686706262343688) (lf 10134659219)) (node (lf 30239992635415) (lf 79168729890832) (lf 8560118005998136262698) (lf 30239992635415)) (node (lf 8855446076609906933904) (lf 9150666011339979096094) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 8265060179407863906358) (lf 16577781943) (lf 16577781943))) (node (node (lf 999886538786652302) (lf 123156241842220) (lf 765693303332175884) (lf 999886538786652302)) (node (lf 11585104751532957909018) (lf 711652307498156056) (lf 1071961172301676606) (lf 11585104751532957909018)) (node (lf 9150593986187708924056) (lf 100059182383148) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3375385) (lf 1117005965339246656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 116008006303756) (lf 1006706695)) (node (lf 97318121808009) (lf 139648916504634) (lf 6567779561946705330196) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 7600959361861928157208) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 100059853537326) (lf 15503777959) (lf 15503777959))) (node (node (lf 43431850270727) (lf 3473791) (lf 1071972721200316458) (lf 43431850270727)) (node (lf 62125695688721) (lf 684626311687372816) (lf 8560226089090658467876) (lf 62125695688721)) (node (lf 8781650092566125297806) (lf 1008893184392462366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 954873077803057204) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408773) (lf 107212987334686) (lf 6493992579054663139336) (lf 14295408773)) (node (lf 105015642841255) (lf 1143993478645448720) (lf 7231925414389403238448) (lf 105015642841255)) (node (lf 118761551708356) (lf 92362466770984) (lf 118761551708356) (lf 118761551708356)) (node (lf 16711884985) (lf 109955995140154) (lf 16711884985) (lf 16711884985))) (node (node (lf 1297089473536000016) (lf 116559171977262) (lf 1044925280483049484) (lf 1297089473536000016)) (node (lf 34638576082975) (lf 7527028270378879615000) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 123151745187884) (lf 1728667) (lf 1728667)) (node (lf 3260709) (lf 9371864833728054919240) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 14160855052) (lf 40134926016521)) (node (lf 25841543503883) (lf 136350381572160) (lf 8560081965106489327636) (lf 25841543503883)) (node (lf 8560262138234951729288) (lf 8855392002071987912728) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 1008916274136809518) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 1004403883919212594) (lf 7600770206283894702214)) (node (lf 16107577488) (lf 6715326490739862650896) (lf 8560081975002093977638) (lf 16107577488)) (node (lf 44535388905489) (lf 1008893184392511518) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194321) (lf 1008922871206674484) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282224791) (lf 1080971123556745246) (lf 765686711228645384) (lf 12282224791)) (node (lf 66524816023607) (lf 900799095143661584) (lf 936845487301591088) (lf 66524816023607)) (node (lf 1777815) (lf 1008898681950650408) (lf 1777815) (lf 1777815)) (node (lf 17114800353) (lf 954875276826345530) (lf 17114800353) (lf 17114800353))) (node (node (lf 88255274414894044026257412) (lf 13086752820) (lf 93465736462348) (lf 88255274414894044026257412)) (node (lf 4362592305) (lf 1080947480969183256) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 123151745237036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522863) (lf 8265069198701746569292) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 9371954909019137376334) (lf 1335429)) (node (lf 26940786663461) (lf 139651063988276) (lf 1044936275599491084) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 1080947480969248792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 954875276826345516) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 3342701) (lf 1004403882979688484) (lf 110512261177481)) (node (lf 11068532859376786292772) (lf 1144026466477916236) (lf 6567806592340562624548) (lf 11068532859376786292772)) (node (lf 59929625468997) (lf 819741997224263710) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 100059853537332) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559503) (lf 89620398637080) (lf 950373883738456132) (lf 114910844559503)) (node (lf 29140480991253) (lf 819734300642869264) (lf 8781442906086034505770) (lf 29140480991253)) (node (lf 114912724066449) (lf 8855355976573503766558) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724918087123332661300) (lf 954863182198341686) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1302683) (lf 4295327779) (lf 7674728314962298044424) (lf 1302683)) (node (lf 136901614182553) (lf 8265096187314162008080) (lf 855785092055285816) (lf 136901614182553)) (node (lf 5973286937) (lf 9150512894450206359592) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 1080973869248479296) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 950349690455752712) (lf 4630585349)) (node (lf 57728185999369) (lf 109962102112314) (lf 738668411462385678) (lf 57728185999369)) (node (lf 13893165191) (lf 1080947480969297944) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 1117024657037197356) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3424633) (lf 950356289807319082) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 1080987068958376032) (lf 792723702155706404) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 954849988058660894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 136347495383092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 1080971123154092056) (lf 855758700151930888) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1116971880478523408) (lf 855777394937020458) (lf 93696104730989123407855638)) (node (lf 679955) (lf 92362466754600) (lf 679955) (lf 679955)) (node (lf 66528306077753) (lf 7822347328837284118582) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080579601) (lf 136350381572140) (lf 882786895388639244) (lf 2080579601)) (node (lf 35738356244527) (lf 7526983234382605828120) (lf 1044942872938086468) (lf 35738356244527)) (node (lf 1007709) (lf 112155286683692) (lf 1007709) (lf 1007709)) (node (lf 3490073) (lf 1117009263874179136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 122606552645644) (lf 11208302727)) (node (lf 128104447385737) (lf 112161125400640) (lf 738671710534139924) (lf 128104447385737)) (node (lf 128106595147973) (lf 9150485864056349065240) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755017) (lf 109955995090990) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 43432789794827) (lf 878285499884830736) (lf 1004403883784994864) (lf 43432789794827)) (node (lf 35737416605713) (lf 7379382255796850196496) (lf 8781695104366632828964) (lf 35737416605713)) (node (lf 44535523156041) (lf 819741997492781086) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 1144024264971190324) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 107212987383838) (lf 738665112927502344) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 8855256889685120040976) (lf 7010591507102250238000) (lf 9076653869361651925158)) (node (lf 778329) (lf 1116985074618056744) (lf 778329) (lf 778329)) (node (lf 2089087) (lf 123151745286202) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 131952334995502) (lf 765703198936973324) (lf 417827)) (node (lf 69823216672815) (lf 9150341748868272947224) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 100059450884140) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 9150512912042392404040) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 950349690858405902) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 918844286085726280) (lf 7010564470111323176980) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 9150593950447406153752) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 1008918473160097838) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9346855575561) (lf 954870333050617872) (lf 122607492759602) (lf 9346855575561)) (node (lf 32439284441139) (lf 7526983229984559317008) (lf 7010591501604692099110) (lf 32439284441139)) (node (lf 62128917192777) (lf 900806791725056030) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145137) (lf 1080987063388209204) (lf 16175145137) (lf 16175145137))) (node (node (lf 3825410071) (lf 1144021518340046878) (lf 7674638242969750470664) (lf 3825410071)) (node (lf 35737953542169) (lf 1008885487811166224) (lf 1071953475720282160) (lf 35737953542169)) (node (lf 1827015) (lf 927833887450071080) (lf 1827015) (lf 1827015)) (node (lf 16712081633) (lf 1144026463994478650) (lf 16712081633) (lf 16712081633))) (node (node (lf 1026913085091496068) (lf 112163272884276) (lf 828759092217905164) (lf 1026913085091496068)) (node (lf 1614019) (lf 819738698689396760) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 109955995140140) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 8265096220299510841420) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 9150593983432754987092) (lf 1335431)) (node (lf 26940786663433) (lf 107214598045750) (lf 1044939574134423564) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 7379517368183718068248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1144026463994478636) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3408241) (lf 1044951123033391140) (lf 7379454313395251101828)) (node (lf 61026184060971) (lf 1008919579315667022) (lf 7674611236765148987428) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 918821190502809630) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 954863182198259764) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 936845489248256136) (lf 107212584730648) (lf 116012436258896) (lf 936845489248256136)) (node (lf 64325255864357) (lf 918813493921415184) (lf 7231925411090868355114) (lf 64325255864357)) (node (lf 132506252353737) (lf 9150512888952648220702) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800631) (lf 1144014369366474806) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 109962102112300) (lf 936823497069035528) (lf 10671579275)) (node (lf 1116994424628641944) (lf 8855446040869469945872) (lf 1044936275868319800) (lf 1116994424628641944)) (node (lf 16711885013) (lf 9371900844932887904296) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 954875276826345536) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 950363984107126792) (lf 4630683653)) (node (lf 92919941079177) (lf 116559171977274) (lf 6789203537927871021070) (lf 92919941079177)) (node (lf 57729259987013) (lf 918817891968090136) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 109955995041838) (lf 6912794663) (lf 6912794663))) (node (node (lf 42332338626565) (lf 3539321) (lf 950360687853895722) (lf 42332338626565)) (node (lf 35737416622125) (lf 1144037463741677664) (lf 801730901410463780) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 1144001175226794014) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 113254932676660) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182836929063844724740) (lf 1144021517937393688) (lf 7674485120582419595272) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 79169132593168) (lf 936842188229836842) (lf 101717107957927)) (node (lf 1728659) (lf 900812289283031080) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 8855392018564662329398) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509813777) (lf 10939170862) (lf 747687700647411724) (lf 6509813777)) (node (lf 35738356211743) (lf 8855148807692109463576) (lf 1044949470544724048) (lf 35738356211743)) (node (lf 1007691) (lf 131948911902764) (lf 1007691) (lf 1007691)) (node (lf 3440927) (lf 1144037459110920256) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 116010422517772) (lf 13355835527)) (node (lf 128105521160329) (lf 116559171977280) (lf 8560054943508725055508) (lf 128105521160329)) (node (lf 114912455598217) (lf 8855355973274968883224) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 109955995140142) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365067) (lf 79169333854224) (lf 1004410480854859824) (lf 87420906365067)) (node (lf 62126769446953) (lf 8264825971336519286800) (lf 6494019617145101828134) (lf 62126769446953)) (node (lf 53331750412361) (lf 8855256897381701435422) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 1080976068271767604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691175943) (lf 900827138461597726) (lf 8560036922513145774088) (lf 3691175943)) (node (lf 9076653868811560468630) (lf 900799095143612432) (lf 828759096244502576) (lf 9076653868811560468630)) (node (lf 974919) (lf 927833887449972776) (lf 974919) (lf 974919)) (node (lf 14093884494345342271550) (lf 918844280247222330) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1466531) (lf 139648916504622) (lf 91266713174028) (lf 1466531)) (node (lf 140200551833759) (lf 819738698689380376) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 927841584031383596) (lf 1040479) (lf 1040479)) (node (lf 3424553) (lf 9371900862525073948744) (lf 3424553) (lf 3424553)))) (node (node (node (lf 84122371432583) (lf 3309923) (lf 950360686377500692) (lf 84122371432583)) (node (lf 128654337392778) (lf 1008916278633300040) (lf 828743702544842772) (lf 128654337392778)) (node (lf 13893214411) (lf 9372062965723380514840) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 1008919572671741998) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175854089) (lf 1116982327450206224) (lf 950367285863284792) (lf 26939175854089)) (node (lf 63225878454323) (lf 9150296708473952649232) (lf 855775195913764902) (lf 63225878454323)) (node (lf 114912858317001) (lf 1008893184392560670) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852679219) (lf 1144046255204073524) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825410057) (lf 92369916002344) (lf 792708308992917512) (lf 3825410057)) (node (lf 66524279119897) (lf 7527172381168909221904) (lf 8560118010396182773810) (lf 66524279119897)) (node (lf 1630359) (lf 1116985074618204200) (lf 1630359) (lf 1630359)) (node (lf 3219847) (lf 1080980466318344250) (lf 3219847) (lf 3219847))) (node (node (lf 30239724199943) (lf 116561319460916) (lf 1044931877552914444) (lf 30239724199943)) (node (lf 46734412161093) (lf 1008889885857529880) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 123151745286188) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 8855446073854818779212) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 9372062994310682837068) (lf 90117)) (node (lf 100616656707719) (lf 131952334995508) (lf 882803388063301644) (lf 100616656707719)) (node (lf 117111747322053) (lf 83566776451096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 927851479636181036) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 3260777) (lf 950352990869733412) (lf 84122371432581)) (node (lf 24741897609229) (lf 927853686511222860) (lf 6272640672762163413028) (lf 24741897609229)) (node (lf 15772246155) (lf 7379454321087469649950) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052578913616040) (lf 1080987063388209198) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473613) (lf 878288798956634136) (lf 1071979319209607224) (lf 3288473613)) (node (lf 133053122240674) (lf 7822176171160722800656) (lf 6567833617236861780010) (lf 133053122240674)) (node (lf 132505178595529) (lf 7822320294045380313118) (lf 132505178595529) (lf 132505178595529)) (node (lf 64329148440629) (lf 1008906378532044854) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 972861642219094152) (lf 1116999921246863400) (lf 7674674271766769500168) (lf 972861642219094152)) (node (lf 94298575369917379513745432) (lf 7822338300747308433424) (lf 855781792983531570) (lf 94298575369917379513745432)) (node (lf 5973385289) (lf 9150485872852442087464) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 1117024657037197370) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3178821) (lf 9150666047623862812768) (lf 1335443)) (node (lf 31339370061861) (lf 1008906383028650038) (lf 107759924707340) (lf 31339370061861)) (node (lf 6912860231) (lf 9371765728147973521432) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 1144027563506122796) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3178869) (lf 1071979317867429924) (lf 1006739467)) (node (lf 61027123601455) (lf 1080980469741125716) (lf 6567833613938326896676) (lf 61027123601455)) (node (lf 13960323274) (lf 1116979577059901470) (lf 13960323274) (lf 13960323274)) (node (lf 1957999) (lf 4295442484) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 639585914816921608) (lf 3422724115)) (node (lf 1499191) (lf 1116971880478507024) (lf 7010591503803715354666) (lf 1499191)) (node (lf 8265082710607389065360) (lf 9371900839435329765406) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783987) (lf 9150485880549023481910) (lf 17114783987) (lf 17114783987))) (node (node (lf 4228112399) (lf 113262784528428) (lf 792711602964119564) (lf 4228112399)) (node (lf 67624193450027) (lf 9372062961325334003728) (lf 8560226103384309628990) (lf 67624193450027)) (node (lf 16711885001) (lf 9372026945722454507560) (lf 16711885001) (lf 16711885001)) (node (lf 3358995) (lf 954876376337989696) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 1004417075240370184) (lf 13221666949)) (node (lf 128105521160359) (lf 131954482479162) (lf 78073111085070) (lf 128105521160359)) (node (lf 44535120437257) (lf 1116976278525181976) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 136347495333934) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 1044951123436044330) (lf 9887797121270128132100)) (node (lf 62125695688745) (lf 5829855753602429288464) (lf 828752499174735908) (lf 62125695688745)) (node (lf 131405532717199) (lf 918821190502875166) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 139646432968756) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876933) (lf 89620801241118) (lf 666607518889443336) (lf 10268876933)) (node (lf 135802505339063) (lf 1008885487811067920) (lf 93466273873962) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 1080956277062205480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 9150666024534118629430) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6510092305) (lf 13086752814) (lf 855774093314916364) (lf 6510092305)) (node (lf 34638576148527) (lf 756688304174596120) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827019) (lf 112155286732844) (lf 1827019) (lf 1827019)) (node (lf 3178789) (lf 7822338331533634011208) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134925950981) (lf 3539291) (lf 116011630624780) (lf 40134925950981)) (node (lf 8560118009301034107016) (lf 131952334995520) (lf 7010555462912068419604) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 9150512885654113337368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 131948912050222) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 107212047859728) (lf 1071972721602969648) (lf 113810124955787)) (node (lf 132503030800529) (lf 711647908914774032) (lf 6789194543922755797030) (lf 132503030800529)) (node (lf 62127843434513) (lf 918821190502924318) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488242360368) (lf 1080977167783411764) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671546515) (lf 1008895937332641822) (lf 7674611221371986198536) (lf 10671546515)) (node (lf 66524279136309) (lf 1080943082922786832) (lf 8560226095687728234544) (lf 66524279136309)) (node (lf 1827033) (lf 1144006672784982056) (lf 1827033) (lf 1827033)) (node (lf 2089201) (lf 1117002666804314170) (lf 2089201) (lf 2089201))) (node (node (lf 88255274414894044227608610) (lf 4295393315) (lf 882798990016725004) (lf 88255274414894044227608610)) (node (lf 139650796011678) (lf 927825091356885016) (lf 139650796011678) (lf 139650796011678)) (node (lf 1826975) (lf 4295442476) (lf 1826975) (lf 1826975)) (node (lf 3359023) (lf 9372026963314640552008) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 9371900865823608832078) (lf 1106053)) (node (lf 8486322021408760414342) (lf 139646432870435) (lf 97864319909900) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 927825091356950552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1117002666804314156) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3178861) (lf 950357388916310052) (lf 110511187370117)) (node (lf 59926672416805) (lf 1008918479804039244) (lf 747687705345048612) (lf 59926672416805)) (node (lf 59928820162629) (lf 9371702681051725103134) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 1144046255204073518) (lf 7449960491) (lf 7449960491))) (node (node (lf 82209907429028706310520840) (lf 83567380365336) (lf 116011228299326) (lf 82209907429028706310520840)) (node (lf 31339638579237) (lf 9371702673355143708688) (lf 7674638261661448142890) (lf 31339638579237)) (node (lf 132505178595473) (lf 9371846796239801221150) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724918087124272316468) (lf 900819985864589366) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 972878684850651272) (lf 107214597963820) (lf 7231979435594699227144) (lf 972878684850651272)) (node (lf 101717107875993) (lf 7822347307946563190800) (lf 97864320385074) (lf 101717107875993)) (node (lf 8120967257) (lf 8855355982071061905448) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 927851479636181056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3342661) (lf 116009886015530) (lf 872488965)) (node (lf 57727112224777) (lf 1116992774085738550) (lf 130849266565132) (lf 57727112224777)) (node (lf 15503794375) (lf 927825091356999704) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 1080987063388209196) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 3252619) (lf 950356289538883622) (lf 10403045515)) (node (lf 61026049810447) (lf 1144030864524427348) (lf 8560081973902582349860) (lf 61026049810447)) (node (lf 61028331806791) (lf 86865311285278) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 116553870164020) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 1008889885857701912) (lf 792708304429219848) (lf 10403094675)) (node (lf 65424633258023) (lf 79169132544016) (lf 828755797172748330) (lf 65424633258023)) (node (lf 8855446076609772716176) (lf 9372026940224896368670) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9372063017957968363702) (lf 8855355989767643299894) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 999903581552459926) (lf 123158389325868) (lf 792714901499052044) (lf 999903581552459926)) (node (lf 11585104751532957843482) (lf 711652307900809240) (lf 104461390151742) (lf 11585104751532957843482)) (node (lf 778333) (lf 3892690988) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 1144027563506122816) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 122605076070412) (lf 2617319431)) (node (lf 128104984289445) (lf 139651063988282) (lf 6789140490831622602772) (lf 128104984289445)) (node (lf 99135164195684672269221896) (lf 7822320290746845429784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1008906378532012078) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 3506559) (lf 116009886187562) (lf 25840603766799)) (node (lf 35737416605737) (lf 6715299469142098378768) (lf 936838889694953508) (lf 35737416605737)) (node (lf 8781650092566125265038) (lf 1080950779504132126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 1008916274136809524) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 819744752982736926) (lf 6789140484234552836104) (lf 954846693886673028)) (node (lf 100617327796375) (lf 819734301314039824) (lf 8560090987698906873904) (lf 100617327796375)) (node (lf 972894631594852500) (lf 92363272077352) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136904835801273) (lf 112155286831162) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 303139) (lf 116561319460910) (lf 90167201529868) (lf 303139)) (node (lf 69823216705583) (lf 7822176175558769311768) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 131948911951916) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 7822347338732888768584) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 14966161420) (lf 40134926082057)) (node (lf 58827026571307) (lf 136352529055808) (lf 792714905525813268) (lf 58827026571307)) (node (lf 8560262142083443769480) (lf 9150539907251877609496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 1117002666804314158) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927820697673220230) (lf 918841536031588368) (lf 950367285460631602) (lf 927820697673220230)) (node (lf 131953274978448) (lf 711647909854298128) (lf 792724801130463270) (lf 131953274978448)) (node (lf 62128917192781) (lf 1080950779504181278) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 1080980466318344244) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282159239) (lf 1116982328389730334) (lf 6567833598545164107784) (lf 12282159239)) (node (lf 66524279136297) (lf 918813493921579024) (lf 1044931877821808688) (lf 66524279136297)) (node (lf 1728711) (lf 1116985074618155048) (lf 1728711) (lf 1728711)) (node (lf 2040049) (lf 1008918473160097850) (lf 2040049) (lf 2040049))) (node (node (lf 125905424130181) (lf 109962102112308) (lf 1071950177184858124) (lf 125905424130181)) (node (lf 4362543153) (lf 1116976278525018136) (lf 4362543153) (lf 4362543153)) (node (lf 15101272273) (lf 131948912001068) (lf 15101272273) (lf 15101272273)) (node (lf 3211569) (lf 8855365009061525962828) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 9150666037728258162766) (lf 1597573)) (node (lf 31338833174565) (lf 100066497347638) (lf 101162317971468) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 1116976278525083672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1008918473160097836) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 3244399) (lf 1004407181514620964) (lf 110512261243017)) (node (lf 26941189349415) (lf 1144026468625399884) (lf 6789167521225479897124) (lf 26941189349415)) (node (lf 59928551661581) (lf 86865311268894) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 900819985864507444) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 819744752580083736) (lf 1044951125180874820) (lf 114910844559497)) (node (lf 64324987412517) (lf 79168729874448) (lf 792727000690589738) (lf 64324987412517)) (node (lf 132506252353741) (lf 9150503881753393463326) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023543) (lf 1008906378532094006) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 10939269164) (lf 8560226073697495678984) (lf 1269907)) (node (lf 101717040758936) (lf 8855391997673941401616) (lf 7674728341350577111096) (lf 101717040758936)) (node (lf 8120901657) (lf 8265096200508301541416) (lf 8120901657) (lf 8120901657)) (node (lf 3260681) (lf 1117002666804314176) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 950352988990685192) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 109964249595962) (lf 6789167509130851991566) (lf 89464347826477860678582280)) (node (lf 8486430125394151096454) (lf 1116976278525132824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1144046255204073516) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3449251) (lf 1004399485335765034) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1117015863829921888) (lf 6789203550022498926628) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 1008893184392413214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 139646432919604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46730922074131) (lf 1116982327987077144) (lf 936823494652559368) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 1143993478645399568) (lf 855777395473891370) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 819747494782402600) (lf 1745107) (lf 1745107)) (node (lf 13872496543863466164312) (lf 8265069186607118663734) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4362330137) (lf 136352529055788) (lf 1044916484389896204) (lf 4362330137)) (node (lf 35738356244511) (lf 7600770210677578252312) (lf 107759925035076) (lf 35738356244511)) (node (lf 761883) (lf 113254932529196) (lf 761883) (lf 761883)) (node (lf 3522841) (lf 1144030862041055296) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 116009885581324) (lf 13355786375)) (node (lf 101716705222793) (lf 112163272884288) (lf 747678909252026388) (lf 101716705222793)) (node (lf 110514274869385) (lf 9371846792941266337816) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 123151745237038) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43432789794823) (lf 878288798419763216) (lf 950363986791481392) (lf 43432789794823)) (node (lf 62126769446957) (lf 7526956208386795044880) (lf 1044925281288912932) (lf 62126769446957)) (node (lf 53331750412365) (lf 819741997895434270) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 927853678659469364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 89620801388574) (lf 8781388844198808289288) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 9150404794865009737744) (lf 8560118009296671146032) (lf 9076653869361651925142)) (node (lf 729159) (lf 92363272126504) (lf 729159) (lf 729159)) (node (lf 14093884496544902529118) (lf 131948912050234) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 131954482479150) (lf 792724797103849484) (lf 1351843)) (node (lf 69823216672799) (lf 9371702677753190219800) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 100059853537324) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 9371873840927309676616) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 950350790772703252) (lf 79791760605869319544422404)) (node (lf 11476942986) (lf 918844288233209928) (lf 801722104780570644) (lf 11476942986)) (node (lf 7181279307) (lf 9371954879332323426328) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803273) (lf 1080976068271767598) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973581) (lf 1008895936393117712) (lf 116010423058482) (lf 1140973581)) (node (lf 30240126951443) (lf 7822131135164449013776) (lf 7674674288259443916838) (lf 30240126951443)) (node (lf 53331750363153) (lf 918821190502973470) (lf 53331750363153) (lf 53331750363153)) (node (lf 16174948529) (lf 1117015860944044084) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677893641) (lf 92369915838504) (lf 8560081958509419560968) (lf 1677893641)) (node (lf 66524816023605) (lf 1080943082922835984) (lf 96764808757296) (lf 66524816023605)) (node (lf 2023647) (lf 954855485616947240) (lf 2023647) (lf 2023647)) (node (lf 139654621692128) (lf 954876376337989690) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 1026913085091496068) (lf 113260637044788) (lf 855780690384781324) (lf 1026913085091496068)) (node (lf 1630403) (lf 83567179055128) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 112155286831148) (lf 876647) (lf 876647)) (node (lf 3506485) (lf 8855392030659290234956) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 9371954912317672259668) (lf 1597575)) (node (lf 57727649128487) (lf 900819991971561526) (lf 104460852903948) (lf 57727649128487)) (node (lf 1630279) (lf 7527091320773662916632) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 954876376337989676) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3441009) (lf 1044957720103157796) (lf 7379454317793297612932)) (node (lf 34637904994343) (lf 1117005968225271886) (lf 8560054952304818077732) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 927828389891768350) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148749317144620) (lf 1008906378532012084) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114361021636750) (lf 89620398735384) (lf 127557509677160) (lf 114361021636750)) (node (lf 64325255864341) (lf 927820693310373904) (lf 8560090984400371990570) (lf 64325255864341)) (node (lf 123709085524113) (lf 9371873817837565493278) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130803) (lf 7527172402059630149686) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269909) (lf 109964249595948) (lf 8781695088973470040072) (lf 1269909)) (node (lf 1116994424628641944) (lf 9150593946049359642640) (lf 1071957873766793272) (lf 1116994424628641944)) (node (lf 14564368537) (lf 8855446054063609479208) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 1008918473160097856) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 950367282642059272) (lf 10000343173)) (node (lf 128104447402149) (lf 116561319460922) (lf 801718806245687310) (lf 128104447402149)) (node (lf 40136939708425) (lf 927825091357048856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 113254932578350) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 3187075) (lf 828755796300333098) (lf 42334217707533)) (node (lf 26941189365777) (lf 1117024659922944112) (lf 7010591500505180471332) (lf 26941189365777)) (node (lf 131405666967755) (lf 819741997224329246) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 116553870213172) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981059645083369476) (lf 756694358199435294) (lf 6272559592575707807752) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 900799095143563280) (lf 8781587021274110623786) (lf 101717107957911)) (node (lf 1744981) (lf 918826688060948520) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 9371900852629469298742) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6510092319) (lf 13086654510) (lf 765702099425329164) (lf 6510092319)) (node (lf 69823350956087) (lf 9150296712871999160344) (lf 1071971067906326608) (lf 69823350956087)) (node (lf 614427) (lf 136347495284780) (lf 614427) (lf 614427)) (node (lf 3473695) (lf 1117024657037197376) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 122607492284428) (lf 11208417415)) (node (lf 6789194545579406164104) (lf 116561319460928) (lf 765693307761541140) (lf 6789194545579406164104)) (node (lf 128107668906181) (lf 9150503878454858579992) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 112155286831150) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431691) (lf 107212047745040) (lf 950373882396278832) (lf 113809185431691)) (node (lf 62125695639569) (lf 8855121781696298680336) (lf 6789167522324991524902) (lf 62125695639569)) (node (lf 62127843434569) (lf 9150404802561591132190) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 1117004865827602484) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 8781397851398063046664) (lf 10268893331)) (node (lf 1515577) (lf 918813493921529872) (lf 8560145030894435418160) (lf 1515577)) (node (lf 581655) (lf 954855485616848936) (lf 581655) (lf 581655)) (node (lf 115457101795695841518534718) (lf 927851479636181050) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 139651063988270) (lf 792726996127137804) (lf 1351717)) (node (lf 12819284126) (lf 83566776385560) (lf 12819284126) (lf 12819284126)) (node (lf 778271) (lf 1008906378532012076) (lf 778271) (lf 778271)) (node (lf 3162411) (lf 8855446071655795523656) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454791) (lf 3342691) (lf 950367283447365652) (lf 92918464454791)) (node (lf 128654337392778) (lf 1008916280780783688) (lf 828743703081713684) (lf 128654337392778)) (node (lf 15772262603) (lf 756691601769955358) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 1117005965339246638) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3288473615) (lf 1116999919636250640) (lf 950373882933149752) (lf 3288473615)) (node (lf 63225878470707) (lf 9371657637358869921808) (lf 8560226090190170095654) (lf 63225878470707)) (node (lf 123709085573325) (lf 1080950779504230430) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880243) (lf 1144050653250650164) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252196339615170568) (lf 107213658521640) (lf 7674647250169005228040) (lf 84628054252196339615170568)) (node (lf 35737953443865) (lf 7822320286348798918672) (lf 828760195219259442) (lf 35737953443865)) (node (lf 2023575) (lf 1144006672785080360) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 1144030862041055290) (lf 3252619) (lf 3252619))) (node (node (lf 88858040197222780681601030) (lf 123151745187875) (lf 96764271394828) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 1080947480969199640) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 131948912050220) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 9150593979034708475980) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 8265096221399022469198) (lf 90119)) (node (lf 819747502366670982) (lf 131954482479156) (lf 936846584397053964) (lf 819747502366670982)) (node (lf 125907840344261) (lf 83567179104280) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 954873077803057196) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 3309929) (lf 1004396186398179364) (lf 92918464454789)) (node (lf 59926403964965) (lf 954875282128011340) (lf 6494001601647080685604) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 7822176178857304195102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1117015860944044078) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 878294296514854936) (lf 116010825711672) (lf 5435957261)) (node (lf 1089971177395601554) (lf 8264898028930557345808) (lf 6789194546121779052586) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 8265042151815214858270) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306045013) (lf 1080963973643714614) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 972878684850667668) (lf 1144006675268616232) (lf 8560117987306438590472) (lf 972878684850667668)) (node (lf 94300641436780481776877608) (lf 8265060158517142978576) (lf 855781793520402482) (lf 94300641436780481776877608)) (node (lf 8120901717) (lf 9371846801737359360040) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 1144046255204073530) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3195205) (lf 9372026976508780085344) (lf 1597587)) (node (lf 26940786647049) (lf 1008913531129298998) (lf 114356457701388) (lf 26940786647049)) (node (lf 5302181895) (lf 83567179153432) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 1008922871206674476) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3195253) (lf 116009483534372) (lf 2885787659)) (node (lf 34637770743847) (lf 1080980471888609364) (lf 6789194542823244169252) (lf 34637770743847)) (node (lf 13758972100) (lf 1144001175226777630) (lf 13758972100) (lf 13758972100)) (node (lf 62129856929871) (lf 109955995090996) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3422740499) (lf 954870333587488792) (lf 666607512983797768) (lf 3422740499)) (node (lf 31339772796967) (lf 1143993478645383184) (lf 7231952432688632627242) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 8855446048566051340318) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577880247) (lf 9371846809433940754486) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 116559171977260) (lf 738671705165299724) (lf 86441664369572064459407374)) (node (lf 11584834533905444192282) (lf 711652306961285144) (lf 936853183346114622) (lf 11584834533905444192282)) (node (lf 14564270233) (lf 9372062974519473537064) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 1008919572671742016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 1044951121154342920) (lf 13221798021)) (node (lf 128104447402121) (lf 136350381572154) (lf 6272631656766815633428) (lf 128104447402121)) (node (lf 57729259970569) (lf 1143997876692058136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 139646432870446) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 116009886122026) (lf 9887797121270329483268)) (node (lf 35737416622097) (lf 684626311150501904) (lf 855774096402137124) (lf 35737416622097)) (node (lf 8781650092566125297862) (lf 927828389891833886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374734) (lf 918844280247222324) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295441557) (lf 107212987285534) (lf 6125057697579801018376) (lf 14295441557)) (node (lf 101717107859607) (lf 1080943082922737680) (lf 6789203556619568693296) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 1116985074618040360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712016089) (lf 9372026953419035902006) (lf 16712016089) (lf 16712016089))) (node (node (lf 1297071879068254224) (lf 109964249595950) (lf 882795691481792524) (lf 1297071879068254224)) (node (lf 34638576148511) (lf 756688304577249304) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 113254932578348) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 8265060189303468556360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 116012436029452) (lf 22541666230281)) (node (lf 1400875) (lf 131948912074816) (lf 7231916391796985692180) (lf 1400875)) (node (lf 7969930299079227113608) (lf 9371873814539030609944) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 136347495432238) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955783) (lf 89619861864464) (lf 116010288840752) (lf 113810124955783)) (node (lf 11879645328) (lf 711647909048991760) (lf 7010555472807673069606) (lf 11879645328)) (node (lf 53331750395977) (lf 927828389891883038) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 1117005965339246644) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159251) (lf 1008913529518686238) (lf 765686710691774472) (lf 12282159251)) (node (lf 35737953558569) (lf 1116971880478621712) (lf 936845486764720176) (lf 35737953558569)) (node (lf 1777863) (lf 92363272175656) (lf 1777863) (lf 1777863)) (node (lf 2089185) (lf 1144024264971190330) (lf 2089185) (lf 2089185))) (node (node (lf 88255274378863047984037892) (lf 10939269172) (lf 936842186350477324) (lf 88255274378863047984037892)) (node (lf 35738356228145) (lf 954846689523761176) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 112155286781996) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 9372062992111659581512) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 8855446074954330406990) (lf 1138821)) (node (lf 1035927981061849222) (lf 139648916504628) (lf 855785088431357964) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 954846689523826712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 1144024264971190316) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 3195245) (lf 1004400584444756004) (lf 92919001391241)) (node (lf 59926672416781) (lf 1080976073842098252) (lf 8781397866791225835556) (lf 59926672416781)) (node (lf 44535388872717) (lf 86864505962526) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 1144050653250650158) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 97316511015049) (lf 89620398587928) (lf 122608298065982) (lf 97316511015049)) (node (lf 31339638579221) (lf 79167924568080) (lf 8560081977201117233194) (lf 31339638579221)) (node (lf 123709085556937) (lf 7822338308443889827870) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434528969722038816768052) (lf 918834384642506806) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 10939220012) (lf 7674701293364533772296) (lf 1269787)) (node (lf 136901614297257) (lf 9150512881256066826256) (lf 8560145035292481929272) (lf 136901614297257)) (node (lf 6510288921) (lf 9150503887250951602216) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 954873077803057216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 116007603634184) (lf 1409359877)) (node (lf 31339370061833) (lf 10939269178) (lf 7785512972) (lf 31339370061833)) (node (lf 13490512007) (lf 954846689523875864) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1117015860944044076) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3375481) (lf 950360687585460262) (lf 11476787339)) (node (lf 61027123585063) (lf 1144030862041055299) (lf 792723701618835492) (lf 61027123585063)) (node (lf 61028331806735) (lf 86865713938462) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 123151745237044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 801715503818178568) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 954842291477266448) (lf 8781478934883053535274) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 9372062969021915398174) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 9150503894947532996662) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459918) (lf 131952334995500) (lf 801722100888010764) (lf 999903581552459918)) (node (lf 1564735) (lf 711652308303462424) (lf 8560226106682844512324) (lf 1564735)) (node (lf 761939) (lf 4295344172) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 1008922871206674496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 116008409006092) (lf 2617368583)) (node (lf 101716168319113) (lf 109962102112320) (lf 7010501419716539875348) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 8265042148516679974936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 1080963973643681838) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 43432789811215) (lf 3539327) (lf 950357389721616432) (lf 43432789811215)) (node (lf 26941055115281) (lf 684626312090026000) (lf 936838890231824420) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 1116979577059967006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1080973869248479284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 878301993499017246) (lf 7674584199774221926408) (lf 1237015)) (node (lf 135801968418983) (lf 7822239221555506102288) (lf 801737497943359536) (lf 135801968418983)) (node (lf 118761551708308) (lf 1008898681950552104) (lf 118761551708308) (lf 118761551708308)) (node (lf 1121531562716496056) (lf 113254932676666) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 319523) (lf 123156241842222) (lf 1071946878649925644) (lf 319523)) (node (lf 69823216705567) (lf 8264898033328603856920) (lf 69823216705567) (lf 69823216705567)) (node (lf 122059885199514) (lf 136347495333932) (lf 122059885199514) (lf 122059885199514)) (node (lf 3326245) (lf 8265069196502723313736) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 14160920588) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 139648916504640) (lf 792714906062684180) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 9371900836136794882072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 1144024264971190318) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394254614662) (lf 927848735286345744) (lf 1044951123972915250) (lf 927828394254614662)) (node (lf 131953274978448) (lf 711647910256951312) (lf 8781442903887011250214) (lf 131953274978448)) (node (lf 53331750395921) (lf 1116979577060016158) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191877809) (lf 1117009263874179124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1116999920575774750) (lf 6789194527430081380360) (lf 1253401)) (node (lf 66524279136281) (lf 927820693310537744) (lf 8781695110963702595632) (lf 66524279136281)) (node (lf 2023635) (lf 900812289283194920) (lf 2023635) (lf 2023635)) (node (lf 2040033) (lf 1080976068271767610) (lf 2040033) (lf 2040033))) (node (node (lf 92370051022980) (lf 109964249595956) (lf 93466273333260) (lf 92370051022980)) (node (lf 1441187619047669808) (lf 1143997876691894296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958062288) (lf 136347495383084) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162419) (lf 9150512914241415659596) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 9372062995410194464846) (lf 1138823)) (node (lf 22542605918217) (lf 107214597996598) (lf 101162854842380) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 1143997876691959832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1080976068271767596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 950367284521107492) (lf 6198790635083801870468)) (node (lf 34637904994347) (lf 954876383787122766) (lf 7010528450110397169700) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 86865713922078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 918834384642424884) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96766755192968) (lf 878301993096364056) (lf 116011630952516) (lf 96766755192968)) (node (lf 64324987412501) (lf 79169132527632) (lf 6789203553321033809962) (lf 64324987412501)) (node (lf 123709085556881) (lf 9371864810638310735902) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 1080963973643763766) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 4496818220) (lf 936823496532164616) (lf 1269899)) (node (lf 136351858475176) (lf 9150539902853831098384) (lf 882806689282687032) (lf 136351858475176)) (node (lf 15101272277) (lf 8855392010868080934952) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 1144024264971190336) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 950357387037261832) (lf 4630618117)) (node (lf 97318121824421) (lf 112163272884282) (lf 7010555459613533536270) (lf 97318121824421)) (node (lf 1646665) (lf 1143997876692008984) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1144050653250650156) (lf 7449927719) (lf 7449927719))) (node (node (lf 909820593553129611) (lf 3473785) (lf 950357389318963242) (lf 909820593553129611)) (node (lf 91277957943850287122137102) (lf 1117015865977405536) (lf 7010564478907416199204) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 1080950779504082974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 109955995140148) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46730922074117) (lf 1116999920173121560) (lf 74774038544392) (lf 46730922074117)) (node (lf 93696104730988573316399126) (lf 819734300642934800) (lf 882798992701292586) (lf 93696104730988573316399126)) (node (lf 1728707) (lf 92362869407784) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164280) (lf 9150512902146787754038) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509813785) (lf 139648916504620) (lf 81371108376588) (lf 6509813785)) (node (lf 69823350956091) (lf 7822131139562495524888) (lf 1044949470007853136) (lf 69823350956091)) (node (lf 680011) (lf 116553870065708) (lf 680011) (lf 680011)) (node (lf 3359007) (lf 1080987063388209216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 122606955347980) (lf 10134610055)) (node (lf 128105521225897) (lf 113260637044800) (lf 6494019607249497178132) (lf 128105521225897)) (node (lf 128106595147913) (lf 7822338305145354944536) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738633) (lf 136347495383086) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43433863667727) (lf 79167790276624) (lf 1004407182319927344) (lf 43433863667727)) (node (lf 62125695672337) (lf 7600743184681767469072) (lf 1071946878650515492) (lf 62125695672337)) (node (lf 62127843434573) (lf 7822239229252087496734) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 954875276826345524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563207) (lf 107212987432990) (lf 6494001586253917896712) (lf 2080563207)) (node (lf 9076626847213796245654) (lf 9371765723749927010320) (lf 828759095707631664) (lf 9076626847213796245654)) (node (lf 974937) (lf 900812289283096616) (lf 974937) (lf 974937)) (node (lf 14093884496544902398014) (lf 136347495432250) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 136350381572142) (lf 828753594659684364) (lf 1368227)) (node (lf 69823216607263) (lf 83565971079192) (lf 69823216607263) (lf 69823216607263)) (node (lf 794719) (lf 900819985864507436) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 8265096218100487585864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014209030) (lf 3162467) (lf 950352989795991572) (lf 79791760605869320014209030)) (node (lf 15704875170) (lf 927851487487967304) (lf 801722105317441556) (lf 15704875170)) (node (lf 5167996939) (lf 9150666008041444212760) (lf 5167996939) (lf 5167996939)) (node (lf 132506789159081) (lf 1144026463994478638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 122607492825138) (lf 26939175854093)) (node (lf 63225610018867) (lf 8264852992934283558928) (lf 828753598149492774) (lf 63225610018867)) (node (lf 62127843385361) (lf 927828389891932190) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367650955440) (lf 1144037459110920244) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410069) (lf 107213658357800) (lf 792708308456046600) (lf 3825410069)) (node (lf 31339638497305) (lf 1116971880478670864) (lf 7010591508201761865778) (lf 31339638497305)) (node (lf 1826967) (lf 1008898681950699560) (lf 1826967) (lf 1826967)) (node (lf 3162371) (lf 1117005965339246650) (lf 3162371) (lf 3162371))) (node (node (lf 125355399856260) (lf 113262784528436) (lf 882802288551657484) (lf 125355399856260)) (node (lf 1663171) (lf 900803493190025240) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 113254932676652) (lf 942183) (lf 942183)) (node (lf 3522869) (lf 9150539935839179931724) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 9150666041026793046100) (lf 1204363)) (node (lf 31338833174537) (lf 927848737836482614) (lf 1071961172301299724) (lf 31338833174537)) (node (lf 5302198343) (lf 8264961083723387158552) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 1008919572671741996) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3457393) (lf 116009483468836) (lf 7379454317793767399558)) (node (lf 26941189316623) (lf 1117005970372755534) (lf 765702103854563364) (lf 26941189316623)) (node (lf 114912724082885) (lf 954849988058644510) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1080963973643681844) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 936845489248256136) (lf 107212584779800) (lf 127558314983528) (lf 936845489248256136)) (node (lf 64324987297813) (lf 954842291477250064) (lf 801734199408476202) (lf 64324987297813)) (node (lf 132505178546321) (lf 8265096195010743402526) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114800375) (lf 7822320307239519846454) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261716) (lf 112161125400620) (lf 1071931485487726600) (lf 1261716)) (node (lf 136351858360472) (lf 9371954874934276915216) (lf 101162855268408) (lf 136351858360472)) (node (lf 15101272265) (lf 9150593959243499175976) (lf 15101272265) (lf 15101272265)) (node (lf 3293453) (lf 1080976068271767616) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 936823494854443016) (lf 11074084997)) (node (lf 101716705222823) (lf 123156241842234) (lf 855762001774231566) (lf 101716705222823)) (node (lf 44535120453641) (lf 954846689523925016) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 116553870114862) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217674757) (lf 3219847) (lf 950363986388828202) (lf 42334217674757)) (node (lf 62125695688749) (lf 1117024662070427760) (lf 7674674287159932289060) (lf 62125695688749)) (node (lf 114912858300559) (lf 86865311334430) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 123151745286196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876947) (lf 878294296917508126) (lf 6493920521460625080328) (lf 10268876947)) (node (lf 135802102669491) (lf 918813493921480720) (lf 1044928579286925354) (lf 135802102669491)) (node (lf 64327135043605) (lf 927833887449907240) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496542763149099064) (lf 8855446061760190873654) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4362280977) (lf 100066497314862) (lf 792723697592205324) (lf 4362280977)) (node (lf 35738356146207) (lf 9371657641756916432920) (lf 114356994801744) (lf 35738356146207)) (node (lf 1007643) (lf 139646432821292) (lf 1007643) (lf 1007643)) (node (lf 3490079) (lf 1144046255204073536) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 116010825220108) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 123156241842240) (lf 765693308298412052) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 9371864807339775852568) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 113254932676654) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365063) (lf 107212047761424) (lf 1004417077924724784) (lf 87420906365063)) (node (lf 62126769446929) (lf 9150269686876188377104) (lf 765703203366191142) (lf 62126769446929)) (node (lf 44535523123217) (lf 9371765731446508404766) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722499121) (lf 1144026463994478644) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671562903) (lf 927848736225869854) (lf 6494019600652427411464) (lf 10671562903)) (node (lf 35737953558581) (lf 927820693310488592) (lf 855780693471903792) (lf 35737953558581)) (node (lf 974871) (lf 1008898681950601256) (lf 974871) (lf 974871)) (node (lf 17114718399) (lf 954873077803057210) (lf 17114718399) (lf 17114718399))) (node (node (lf 29140078370853) (lf 100066497314868) (lf 801734195516096524) (lf 29140078370853)) (node (lf 17047216310) (lf 83567179038744) (lf 17047216310) (lf 17047216310)) (node (lf 1843423) (lf 1080963973643681836) (lf 1843423) (lf 1843423)) (node (lf 3195179) (lf 9150593976835685220424) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001325703) (lf 3178857) (lf 1044951121959649300) (lf 92919001325703)) (node (lf 26941055131685) (lf 1080973874818842696) (lf 882786898073387028) (lf 26941055131685)) (node (lf 13758980235) (lf 756691602306826270) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1008922871206674478) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140957193) (lf 1144003925214478352) (lf 1044951124375568440) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 756683905188560912) (lf 8781587019075087368230) (lf 92487031301390908245950482)) (node (lf 132505178595533) (lf 1116979577060065310) (lf 132505178595533) (lf 132505178595533)) (node (lf 135256239390898) (lf 100059853570102) (lf 135256239390898) (lf 135256239390898))) (node (node (lf 101715094446217) (lf 1008898686447255592) (lf 801715507710803976) (lf 101715094446217)) (node (lf 66524816023593) (lf 8265042144118633463824) (lf 8781478939281100046386) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 7527172394363048755240) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3260675) (lf 1080987063388209210) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952419553314) (lf 123156241842228) (lf 1071953475719790604) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 1116976278525034520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 136347495432236) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 9371954907919625748556) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548875) (lf 3359035) (lf 8855392031758801862734) (lf 548875)) (node (lf 1035927981128999074) (lf 136350381572148) (lf 1044932977064558604) (lf 1035927981128999074)) (node (lf 112713432342661) (lf 900803493190074392) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1008916274136809516) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 3342697) (lf 950356289404665892) (lf 110510650499205)) (node (lf 59926403964941) (lf 954875284275494988) (lf 7674593222366639472676) (lf 59926403964941)) (node (lf 1679437) (lf 8855193846986918133790) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1144037459110920238) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473609) (lf 83565836787736) (lf 122607895478328) (lf 3288473609)) (node (lf 133052920774802) (lf 8855193839290336739344) (lf 7010555475006696325162) (lf 133052920774802)) (node (lf 132506252353743) (lf 8855337962174994251806) (lf 132506252353743) (lf 132506252353743)) (node (lf 66528306044981) (lf 1116992771199549494) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7969822186296669536392) (lf 10939170860) (lf 828737105475076104) (lf 7969822186296669536392)) (node (lf 94300641405253634983526424) (lf 8855355968876922372112) (lf 882803390747803698) (lf 94300641405253634983526424)) (node (lf 5973385241) (lf 7822338313941447966760) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 1144050653250650170) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 9372063005305799114848) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 1080963977066709046) (lf 127550597431308) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 900803493190123544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1080980466318344236) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3277173) (lf 122606553301028) (lf 2885804043)) (node (lf 25841409253391) (lf 1117009268907638868) (lf 7010555471708161441828) (lf 25841409253391)) (node (lf 13960323268) (lf 86864908632094) (lf 13960323268) (lf 13960323268)) (node (lf 62129856929839) (lf 112155286782004) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 82814444134824463330082835) (lf 1008889885857439768) (lf 738665108095467528) (lf 82814444134824463330082835)) (node (lf 34638307680295) (lf 79168327237648) (lf 7674674290458467172394) (lf 34638307680295)) (node (lf 8855446076609906966672) (lf 9150593953745941037086) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114783927) (lf 7822338321638029361206) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014031999119) (lf 116561319460908) (lf 747678904554258444) (lf 105014031999119)) (node (lf 11585104751532957909034) (lf 711652307095502872) (lf 8781587032269226901566) (lf 11585104751532957909034)) (node (lf 16711884953) (lf 3490037804) (lf 16711884953) (lf 16711884953)) (node (lf 3293461) (lf 1080977167783411776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882795696851320965) (lf 3490127) (lf 116007604420616) (lf 882795696851320965)) (node (lf 101716705222821) (lf 136352529055802) (lf 6493992585651732906004) (lf 101716705222821)) (node (lf 57729796874249) (lf 7527172385566955733016) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 100059450884142) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3441023) (lf 122606955888682) (lf 1171471)) (node (lf 62126769446959) (lf 684626311284719632) (lf 882795694166409252) (lf 62126769446959)) (node (lf 8191291231262545068174) (lf 954849988058710046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788341966) (lf 927851479636181044) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117108257235077) (lf 89620801290270) (lf 6272631650169745866760) (lf 117108257235077)) (node (lf 135802102669479) (lf 1116971880478572560) (lf 7010564485504485965872) (lf 135802102669479)) (node (lf 119311307415701) (lf 1144006672784916520) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712016057) (lf 9372062982216054931510) (lf 16712016057) (lf 16712016057))) (node (node (lf 1297089473536049168) (lf 112163272884270) (lf 936838887815544844) (lf 1297089473536049168)) (node (lf 69823216705591) (lf 7379454317788934766616) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 116553870114860) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 8855355999663247949896) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 127557509644300) (lf 40133852274697)) (node (lf 32438747504683) (lf 131954482479168) (lf 7674638249566820237332) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 8265096191712208519192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487591464) (lf 139646432968750) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 711647915559436422) (lf 107212047908880) (lf 950360688390766642) (lf 711647915559436422)) (node (lf 16107577512) (lf 711647909451644944) (lf 7674638259462424887334) (lf 16107577512)) (node (lf 62127843418185) (lf 954849988058759198) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194345) (lf 1144027563506122804) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546503) (lf 1080953531370700830) (lf 8781415865796572561416) (lf 10671546503)) (node (lf 35737953558553) (lf 1143993478645497872) (lf 8781587024572645507120) (lf 35737953558553)) (node (lf 2023641) (lf 918826688061063208) (lf 2023641) (lf 2023641)) (node (lf 17114800369) (lf 927853678659469370) (lf 17114800369) (lf 17114800369))) (node (node (lf 88255274414891845003001860) (lf 4496818228) (lf 1044928579017981964) (lf 88255274414891845003001860)) (node (lf 4362592313) (lf 1008889885857513496) (lf 4362592313) (lf 4362592313)) (node (lf 6510321745) (lf 113254932627500) (lf 6510321745) (lf 6510321745)) (node (lf 3506479) (lf 7822347340931912024140) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 9150593980134220103758) (lf 1204357)) (node (lf 1384489) (lf 139646432993332) (lf 882806686598234124) (lf 1384489)) (node (lf 117111747289221) (lf 1008889885857579032) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 927853678659469356) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3244397) (lf 950360687451242532) (lf 110511187435657)) (node (lf 59926403915789) (lf 1117004870861127756) (lf 6494019616045590200356) (lf 59926403915789)) (node (lf 59928820162573) (lf 86864908615710) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 100059450884148) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 107212584632344) (lf 122608298131518) (lf 114908697059465)) (node (lf 64325255864371) (lf 79168327221264) (lf 792727000153718826) (lf 64325255864371)) (node (lf 132505178579145) (lf 8265060166213724373022) (lf 132505178579145) (lf 132505178579145)) (node (lf 13724904574675183108148) (lf 927841584031465526) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3959676955) (lf 13086703660) (lf 855758703239348232) (lf 3959676955)) (node (lf 136901614297241) (lf 9371873810140984098832) (lf 855785091518414904) (lf 136901614297241)) (node (lf 8120901705) (lf 9371864816135868874792) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 1008916274136809536) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 950340894362599432) (lf 2483101701)) (node (lf 57727649128457) (lf 13086752826) (lf 6493992582353198022670) (lf 57727649128457)) (node (lf 15503843527) (lf 1008889885857628184) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 1144037459110920236) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3408249) (lf 950373881725190182) (lf 13624270987)) (node (lf 61026049777679) (lf 1080987066810892384) (lf 8781442902787499622436) (lf 61026049777679)) (node (lf 61028197523471) (lf 900806791724908574) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 131948912001076) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013723795) (lf 1080953530968047640) (lf 828737101985054728) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1008885487811018768) (lf 828755797709619242) (lf 93696104730989123407855654)) (node (lf 696403) (lf 92362064101416) (lf 696403) (lf 696403)) (node (lf 66528440295481) (lf 9371864823832450269238) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 999903581552427150) (lf 131954482479148) (lf 828743699054886924) (lf 999903581552427150)) (node (lf 35738356244535) (lf 7379409281792660979736) (lf 936856481880997956) (lf 35738356244535)) (node (lf 761931) (lf 109955994992684) (lf 761931) (lf 761931)) (node (lf 3473689) (lf 1080980466318344256) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 116009482878988) (lf 9597689991)) (node (lf 128105521160357) (lf 109964249595968) (lf 738671709997269012) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 8855337958876459368472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243881) (lf 4295442478) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 43433863553039) (lf 734170311808974864) (lf 950360688256548912) (lf 43433863553039)) (node (lf 62125695672361) (lf 684626312492679184) (lf 1044925280752042020) (lf 62125695672361)) (node (lf 1712209) (lf 1144001175226843166) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 1117002666804314164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080579607) (lf 89620801339422) (lf 8560027915313891016712) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 8264961079325340647440) (lf 801737498480230448) (lf 7010591510958326464662)) (node (lf 117112082825364) (lf 1080956277062221864) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523833403) (lf 116553870213178) (lf 8523833403) (lf 8523833403))) (node (node (lf 352291) (lf 123158389325870) (lf 90167738400780) (lf 352291)) (node (lf 34638307647519) (lf 8855193843688383250456) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 139646432870444) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 8855365006862502707272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 14966226956) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622626) (lf 139651063988288) (lf 6789203541226405904404) (lf 90068884532267570048622626)) (node (lf 1663051) (lf 8855446045267516456984) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 954875276826345518) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 954852740864573456) (lf 116010422992946) (lf 1187857)) (node (lf 1466419) (lf 7379409277394614468624) (lf 801732000385220646) (lf 1466419)) (node (lf 62127843418129) (lf 1144001175226892318) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 1144030862041055284) (lf 16175145169) (lf 16175145169))) (node (node (lf 1677910025) (lf 1144003926154002462) (lf 7010555456314998652936) (lf 1677910025)) (node (lf 35737953542185) (lf 954842291477413904) (lf 1044931878358679600) (lf 35737953542185)) (node (lf 1728663) (lf 918826688061112360) (lf 1728663) (lf 1728663)) (node (lf 1974497) (lf 1117004865827602490) (lf 1974497) (lf 1974497))) (node (node (lf 125355601207458) (lf 112161125400628) (lf 801737494051029004) (lf 125355601207458)) (node (lf 565315) (lf 83566373748760) (lf 565315) (lf 565315)) (node (lf 843877) (lf 139646432919596) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 9371873843126332932172) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 8855446078252865290324) (lf 1204359)) (node (lf 57727112241189) (lf 100066497396790) (lf 936853181466918924) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 819738699360550936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1117004865827602476) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3375473) (lf 950373881590972452) (lf 7379382255801213173892)) (node (lf 26941189349391) (lf 1008919577168183374) (lf 7231889378995314442276) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 900806791724892190) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 927841584031383604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114358941237384) (lf 89620398686232) (lf 1044951125986181200) (lf 114358941237384)) (node (lf 31339638464533) (lf 900799095143497744) (lf 7010564482205951082538) (lf 31339638464533)) (node (lf 132505178579089) (lf 8855364983772758523934) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147447) (lf 1116992771199598646) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579283) (lf 13086752812) (lf 8781587002582412951560) (lf 10671579283)) (node (lf 136351858475160) (lf 9371900831738748370960) (lf 8560226100085774745656) (lf 136351858475160)) (node (lf 14564368585) (lf 9150539916047970631720) (lf 14564368585) (lf 14564368585)) (node (lf 3326217) (lf 927853678659469376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 950360685572194312) (lf 2483200005)) (node (lf 101716168335525) (lf 113262784528442) (lf 8560081961807954444302) (lf 101716168335525)) (node (lf 44535120453701) (lf 900803493190172696) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 4295393326) (lf 7986798631) (lf 7986798631))) (node (node (lf 42332338626571) (lf 3506553) (lf 828755795495026730) (lf 42332338626571)) (node (lf 1450033) (lf 1144037461594194016) (lf 801730900873592868) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1116979577059917854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 112155286831156) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 1144003925751349272) (lf 6493893499862860808200) (lf 46732801155093)) (node (lf 105015777091763) (lf 79168729939984) (lf 882798993238163498) (lf 105015777091763)) (node (lf 1990867) (lf 92363272060968) (lf 1990867) (lf 1990867)) (node (lf 13872496543863466033208) (lf 8265096208204882935862) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4362330129) (lf 139651063988268) (lf 81371645247500) (lf 4362330129)) (node (lf 35738356211759) (lf 8264852997332330070040) (lf 8781695128555888640080) (lf 35738356211759)) (node (lf 1007699) (lf 123151745138732) (lf 1007699) (lf 1007699)) (node (lf 3408159) (lf 1117015860944044096) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 116010288283660) (lf 11208351879)) (node (lf 128104984289417) (lf 113262784528448) (lf 7231889370199221420052) (lf 128104984289417)) (node (lf 128107132035269) (lf 8265060162915189489688) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 139646432919598) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81604190059559036492267526) (lf 89619861700624) (lf 950367285326413872) (lf 81604190059559036492267526)) (node (lf 35737416572945) (lf 7822104113566684741648) (lf 90167738990628) (lf 35737416572945)) (node (lf 44535523155985) (lf 8264961087021922041886) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856716849) (lf 1008918473160097844) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 900809546275553310) (lf 7674593206973476683784) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 79169132642320) (lf 8781478938181588418608) (lf 9076653869361651826838)) (node (lf 729111) (lf 918826688061014056) (lf 729111) (lf 729111)) (node (lf 14093884496544365527102) (lf 139646432968762) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 136352529055790) (lf 936839987327189004) (lf 1400995)) (node (lf 96114251527134608588390430) (lf 83566373732376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 778319) (lf 918834384642424876) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 8855392028460266979400) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014209028) (lf 3195235) (lf 950356288330924052) (lf 79791760605869320014209028)) (node (lf 128654337392778) (lf 954873085252239432) (lf 8560117993903508357140) (lf 128654337392778)) (node (lf 7181295691) (lf 9372026936926361485336) (lf 7181295691) (lf 7181295691)) (node (lf 136904835670185) (lf 954876376337989678) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1140973577) (lf 1080971122617221136) (lf 1004407182856798264) (lf 1140973577)) (node (lf 32439150206995) (lf 8855148803294062952464) (lf 7231979452087373643814) (lf 32439150206995)) (node (lf 62128917192721) (lf 954849988058808350) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 1117024657037197364) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 92369915904040) (lf 8781442887394336833544) (lf 31337759285257)) (node (lf 66524279119913) (lf 1143993478645547024) (lf 7674674294856513683506) (lf 66524279119913)) (node (lf 2023623) (lf 1080956277062369320) (lf 2023623) (lf 2023623)) (node (lf 3187075) (lf 1008922871206674490) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 116559171977268) (lf 936845484885409804) (lf 30239724216359)) (node (lf 1613893) (lf 954846689523777560) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 116553870213164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 9371900864724097204300) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 9372026969911710318676) (lf 1335435)) (node (lf 57728185999399) (lf 954863187500105782) (lf 104461389774860) (lf 57728185999399)) (node (lf 6912811079) (lf 8855256894083166552088) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 1080977167783411756) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3482023) (lf 122606553235492) (lf 7379454317793767399556)) (node (lf 61026184060967) (lf 1144027568137027662) (lf 8781415881189735350308) (lf 61026184060967)) (node (lf 114362968260804) (lf 1008893184392396830) (lf 114362968260804) (lf 114362968260804)) (node (lf 13429720636300764741676) (lf 1116992771199516724) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114361021636744) (lf 900827138058944536) (lf 14160920684) (lf 114361021636744)) (node (lf 11363716797751741530132) (lf 1008885487811002384) (lf 8781451913285289263146) (lf 11363716797751741530132)) (node (lf 132506252353681) (lf 8855392005370522796062) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 8265042165009354391606) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 112163272884268) (lf 74774576201736) (lf 1302559)) (node (lf 34638576115755) (lf 9150666003643397701648) (lf 7674728344649111994430) (lf 34638576115755)) (node (lf 16711950553) (lf 9371954888128416448552) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 1117004865827602496) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 950373879711924232) (lf 13221568645)) (node (lf 97318121824393) (lf 123158389325882) (lf 7674728318260832927758) (lf 97318121824393)) (node (lf 57729259986953) (lf 1008889885857677336) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 123151745187886) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 950367284923760682) (lf 9887652990688889487364)) (node (lf 35737416622121) (lf 1144050655733727352) (lf 8560118002699601379364) (lf 35737416622121)) (node (lf 131405666967695) (lf 86865713987614) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 131948912050228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108257235091) (lf 89620801224734) (lf 6789068426640514777096) (lf 117108257235091)) (node (lf 105015777091751) (lf 927820693310439440) (lf 8781695107665167712298) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 954855485616783400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130793) (lf 9150593966940080570422) (lf 16712130793) (lf 16712130793))) (node (node (lf 6509764625) (lf 13086703662) (lf 801730896981164044) (lf 6509764625)) (node (lf 69823350956079) (lf 756688303235072024) (lf 1071984262045859944) (lf 69823350956079)) (node (lf 104576584825608356753915930) (lf 3892740140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522847) (lf 1144050653250650176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 116011227922444) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 123158389325888) (lf 6567833605142233874452) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 8265069170114444247064) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 116553870213166) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 113809185431687) (lf 89619861766160) (lf 1044951123838697520) (lf 113809185431687)) (node (lf 91880723694654925561987088) (lf 9371630615761105649680) (lf 8781415882289246978086) (lf 91880723694654925561987088)) (node (lf 62128917192783) (lf 86865714036766) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 954876376337989684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 954852741804097566) (lf 6567806576947399835656) (lf 10268893319)) (node (lf 31339772813353) (lf 954842291477364752) (lf 882802291236175920) (lf 31339772813353)) (node (lf 103367511432038938879508502) (lf 1080956277062271016) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1148553160883421374) (lf 1008916274136809530) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29140078338053) (lf 10939220020) (lf 828755793682972684) (lf 29140078338053)) (node (lf 139650796011678) (lf 900803493190008856) (lf 139650796011678) (lf 139650796011678)) (node (lf 1827023) (lf 1116992771199516716) (lf 1827023) (lf 1827023)) (node (lf 3326251) (lf 9371954905720602493000) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110511187370119) (lf 3211625) (lf 116008409726996) (lf 110511187370119)) (node (lf 26941055131661) (lf 1117002671837872200) (lf 1044916484659019796) (lf 26941055131661)) (node (lf 15772278987) (lf 756691602709479454) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 1080980466318344238) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175837705) (lf 1144021517400522768) (lf 116010825646136) (lf 26939175837705)) (node (lf 133602945163411) (lf 756683905725431824) (lf 8781695105466144456742) (lf 133602945163411)) (node (lf 114912858316945) (lf 1144001175226941470) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528306159701) (lf 918834384642457654) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 119309428007061) (lf 1008913530189774888) (lf 7010591485112017682440) (lf 119309428007061)) (node (lf 66524816023577) (lf 8855337954478412857360) (lf 828760195756130354) (lf 66524816023577)) (node (lf 1777753) (lf 7822320299542938452008) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 1117015860944044090) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 123151745310772) (lf 96764808265740) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 1143997876691910680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 139646432968748) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 9150666036628746534988) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p36787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f43f541ef83a607ba0fac79903a607d48c182a322f6466418d943283eb46640fa877722f507d612791930c3608dc8ab8633041e1f4c136870d03a60be41788315228201040fa862f232a46441f7887b22c6502434481fd112317dc3e888bd10ed21ee02088a502311dde3d382790fa60c8c12791932332186c11b91570c66083c386917122c650240fe87cf0eee222c8ca82810db64f7a3c2c78511211f7e45d87ce8fa707448bd81cf27951e66452879884db1c348b8869d04da1e668cc91950e1a45c40e9943d03de07b48c885f90016010489984a72282124c18a831b286245ec8c18339041909b6136917b288209b48bd87990082450418a91988f3322941279193046e455c319942d04da45ec0e981f50c2e18bc8ca919123320fbc37c87df0232458a3bdc77b0fa504660e981f50c5e46448ca870d22e244cc25384930f3204623efc26f0d121f7c2fb878510f5513e8b8869d8d3a44caa16c26d22f61c34a169409046e51061519182a85b1c348b881d30546460c11b829f22ad0a8e187919885430a8c150942ca87302b413b426d83a609b4a19d141008204b40fa85fd060d09be344826ea84f1d74360426d84da4f2e8b1827983a64f2c2fd85fd060e007413c53cb83a607d4006800f060e182c13c48a5a2661c348b8869d851a4652136c70d22e209b413f913284db466418d9183049e464c132870d046e50248ab820f22e209b4317869d232a4644249913284db18cc0e981f5001e00a40229133232209b424991948e1b51048c19433228250e43868235080107c611a81d3114a07c42fc85fb289d2296005800d0412180c13b4401a87a46440e981ef080207b2386c70d2331220e0e9800d03e920060e981f48e231fb445d88008e1b455c386917b0e220c8c3d3c1d3284d1dfe1f880450c5e105a3bcc0ef05d11c468ab9433228251048c187a7041e092c8c9861b0e6218cc388853b0a7a46441f880450c5e105c21a866511061dfc40293ca8e23455ca1987a70496464ca2091830e62186c10793cb10061de44528710a7974f2c8c147a7a8664504a209183287a4644313853d286a464c39894510e211e0e3c187a6a8a3087c31988a50ef221fc33094378d960b9aa1ac1d30c5a07ba451c8bb0fb51c360e69433228251048c181230df20c9417e87ed0eee208c4519435287a46441f78627007214f438683ff0e5a1cc421a91930de21a02a1ad44123060c940e686f92866450409182fd0fda1ddc400820f0496464c39893cba7960e1aa19d19522660104a2081d3286a458c0fa81ed286e17f4316862f046a46442538493286646648c191930e623b6c8ab917b064a3a5439083550ad21d32a27c209002a09daa1ac287008251048c181d303ea17f431791912332124c25394351b8551362b48356a8970fc420c8027289311f42515447802e10b40a585a508d51e76432879ca88b165c2a654438f3622ac4135441848e074ca1e9191288207bc200c041228244cc014800d07de074c2fd8617232a4664249853d0802209c3bd879b04ee458c052828701855106123943f83a607b2a1ec1d3008a18bc0f8543b8c4a00dc0f446938d2602cc13c5437a86e4504a1c9183048e07bc0f685fb001a09e2a1cc31b233150de02081ed03ea091c2fe9183233250d6187917b286704b41834799815a26740fa85fb04ed09b605287990eee1f3c3ed81fd04da0c8c178830122f51e663cc80c2a863455c4ce82b71b6250bea04829f853a0a7ca16d1392857465ca14c0ad0d8d1a7630b91950d121b6c137869d0fb622ec445542786020c0c00785fd03e9046689982b72272046407a8b18a84b16542f65423839e013415381fea843230c3da541f83b250760c98306a837012c31981fea833351432d8e0aa82f07649f88027025a0672a0acf9318a20dc4767426184c2096c3168678a827158c2b09411832a02cc2e6540f8ac615840558c83815e17323c4c8b111662062377c6ef1906342432c8d068f0f22d445b87870f1220d43d8844d0ab605eaa06c8b52817227c41a5409a2ae45c41499162a80f17742ce851b0bd950165d78bb90cae2eeaa01ccc1199a195c665540181ba116a377c6ef1912195c64346ef8cb6197469446838dde1a0634185f90d014ffe37982eaa7fb0b2415d8dfaa29f086c108914ea0c3177427d8479098d116e0c881a888a3116c228857ca0bf417c830857ca7f74fd435f53f98332009a236c6330401119e236856508cd4fde0e9862f03e94fd634785cca7e716940c353f18326065401353ef8b4a06229f6c8690cd322fc42646678cd217bc33353eb89021332423c789108d4fa62ef842908f213e426353e788f2127a363c69104f51b1636386030d894f961c785a703114f8e3de88711195062e39486148303062c2b48180a7c302c413c53df8d121a6a35ac6310d161ad29eec35d075e4f6e1788330a7b3054409b817aa7af0bc418f53d58b260db439b53d3828a060c0c2808d07294f369e68d27a7a6349c0db8b9aa7a706ec0e18af8a79b33f47db81b916e916ae2d58cfd1f6e06d462145aba79a349c0d98c708aa314bc2a885ab0a854f460c881aaa79f4f449e78f1706c23b029e8cc4318420d7460953cf86e20d9c74f53cd838206ec5dd53cba28205d48c153c9a32e46543689170a78f183c2fd93c5808207d29e1c1cb03c9) (ReplayFast.packedGroup 6 0xdc8c18119229a02fc8b8822303b20f94001832305320b7c89980f52272028602b81e504c60812003c0bf289d000e01b9183017e45c41f285f10232453411181f522c609f414a81e10f8a22f43f582e12792028401b91830232453405f9171044607d48b1829507ca09f42f881e10f8a22f43f582df01de0b843658803070a1cb43e5886510521f0c45d88110fb607640e59041207e40f482186a30c8a465431286db0d1209bc8c9827107420e8c00180070152029c89c805703ca039c1a5834d033e0f5c3a887150d821d4c2fd88c50cf222fc21a845110be46442df849107f9028605f917103ea458c14a803723060f9408c914d04fa088c2f881e10f8a22f43f582e10d960b7c40183830f8622ec40887db0396028413886850d16465c32286c10ea206c41eb41f5806e460c05f917107ca17c408c914d044607d4120913922660a2407a81e104260b7a120c1d9015a09ca109c26d0f8907d605f917103b20a820f2c63f2789078601b91830232453405f91710446078205fc5f10232453489980330426187c01b81d9039640fc82180bf025a0c0418391990692182c0cd862922ae17340f386930f86458c45d82831a620c2412f86e7232d02fe08c914d226600cc0e59141232a0a3ca1d87c50f8e22f4455887f0f3602fc10986f1232607d40f2422983b221ea109c61f006e460c08c914d042608a48ab8241232518f637882e68c3f46342f894311b4e36fc1d88dc083cb04648a6861f0d961bac3308631232d02fe0f29163014a1de405f41e583b209cc17480a103c907d601b81f48be300dc8c185ef8232453418c9198848307641a4863f0482081a184c68b061111b634582ab014e09c219ec63f04820a8a0f0c119229a072c0f041fd809a0a9c0e5846d03fe17bc2f981e303fa0cf2236c1cb0f9e1f4445d88bd0f861f740f185f106790786a1481e0883304b41ccc1d906010cf605382a704e10c26154863511510bfe2d186770e990ab602e820883fb228c3e141e990ca20a20f2c0ef017d04ee0ec85fd0609030e11e820a806f50c40ec8119229a072ca208323066e0ce48c69157285200dc8c9861f0c66085c0f287c311761f3c10081fd009a0a9415691392856458a01bd199073200dca20833d0676076408c914d207e410c18e9141033604b418385fd0c0a182c30885cd018604ec2538255207e410c0f486f10cf507a61c785a30afa1524214814b001a121209dc2550e8e19fa061c39904aa40fc82187470c7900dea20833922ae0cdc8c6832328620e640ec8119229a072c01b8307233218a4061888f03d1030e3058119229a072c3e188bb0f9e030c8c98633042e11b40fe804d054a44e4a1c916281871f2444a88a70232453431486f70c0a17f412a86f10e9500dea20833922ae0cdc8c6833d06760c8ca18800f004a048409682ff2282466408c914d006e072c31481e90f861f1c3e488bb115622543e7879b0f4a04ec29d853d2322030c2fd862b232618cc10b830903fa0a948b140c3823245340e5903f2086106420b848708a2464c10b846d000a030c8995441a8620e640ec8119229a072c18183010bfa18440078121025a46648a08629006e0c740f487c50f9222f444a887f0f4a04ec09c853b0a7a05b48c883970726105c396820f04aa08f421a919322ae18cc33254339d460f3465f543182324534899828f23290c260ec8119229a072c13d801d015a0c2489c8323009a0802a13c6cd284d4f7e21680268e9719ec396870a8d3b0fbc29e83fe873345c408c914d0d3a08448ab820f0672076411391930c7e082c02d805d002e40fc82183050bfa1bec2be874b0732169433f469d8d3a0ce40ec94310c0a4f7c106543183b20ce4181542f83b2180c305820d002e0c22a16c3b3075e32ea14cc1d9053221ee00a801d041a1814184429983b20a64106801700ae0c2489c860b052e50b214cc6030c8a09ec8cb829922c51a768b881d922ae50bc8b88119229a072c43d88bb0f861a74a18888f03c950c608c914d0c524662a14c119229a223e019913290f7455c8b8888f10f5509e343869a911f1f6c3e781d9023245340e58323284e07ec2f98635000a01348cb91390d3a09c4a14916290f70764180917103b204648a681cb003a003c012812d228200dca1883030bfa182c37b91990c520c740f387c70f9222ac44a888f114e50cc08c914d063a18a48ca887b0d3d50ce08c914d04fa50b2a18c01d03b246543428689285b09ec8b15427823245340e583230672455c10881fca7bf005c180463d8c560e541ce833b067a05fc228857d0c7a19fa452c5970af91c3602e820a880319242be41f5a3061cc48cc41198802046411b91830e1a45c41f588a503ea3702440c8ab11014f1602b820c823344cc08c870d281207d49e291709153073c3e787db03fe00141384775918622b214fc77500110466452840103ea1c340e9829f22ae08ec08c82770d224f244544119914a0462373c63b0dce509a08cc00d02314f1608f8103164d0a7e45281f50e1a45c40e9829f1b4d22a637a8dca8fdb22ac44747b383a64f123c5c8bb0fd91e0e3c587b28e1f1c3c09d8783115121ee387848710f507ce0e981f2911717dc44588bb10e907ce31681f2a797074c0f9487b8a7614f420c91908fa70fc420c479980ba15f23bbc895114d0a8e02b820884db)) (q (ReplayFast.packedGroup 6 0x62409f8834870b178c1c253db87ee119222ac4550af94bb62ee92ec9a7f17743558df50a0217b2413c2db0dc51fb63f68826906734fc419483b90e220ea9e4c29908914f1606c80dd004d4bb628685eca5cf147404781830af211aa971c4fb093d1e263c483eca32b1c542ec874f076a46528cbc7b507d9465616c8755232308a41f6518d83ee4b8a8b1c8b31065456e0ae808f0305455e2688e12a2a71cec456914191861764460875481eb436c97380f50af920263a785d9078e1c643aa427b84f62022899c68b1bed191e32384b086d70dac821c7170e7541066fd85e313260ab40d581a907b21d7406e80e11ba636b417382051bea0b0c35781f725d940f60708df49b7f20fc4174d4988f2128a2a0c52f0a81351e1e58dac9a8b196432e8e089a8710742264d418dca22c469fc8b3113534f62cc868a9a7713ac27884df1be637c49f48df48f03002443287809a73060469bc18302c20e5269ac579030534ce39d86ab15fb2bf445a485390e2214a698d19b22a6085c8ad483f918620fa16bc2d905ae2c82697c5d90e2a34ba454c3d1115134be35686e30eb20c2444b4c7b8fba2052342c5330d0907f629981fc977f19742c78069083a13742264afd8dc6227644f889c92eb10242a4497385b20afc6dc47e990421fa2454c1f70665229e46487e5913e1f92451c54310df213c39b47ad8cae11321a8c4790b990d3e1a7857b06a11de60a281610b360612248c08f27dd0ab62488c7b055a2efc0d98d36855b34dc3bc8d410bba16842f687ad02c2124463d82ad1a8a25cc4ba81b715fa501c28f85151a72350c69d858f0cae21bc447c183010601e443dd3f1033921be1568d45026205146988d3f06e61c2429785d310af1cf42a1884f8cd222ba41ac08300f2009a3bcc49118f606ec69b44918f5a0ab46a285e3032205a40d58d37075a0f6469a8d470bb21c543a787551182230c45684911a8220d45df8593037a0dfc57e873b280e1de469c4835892235042f187ad02d206440d583ad07b2351c2ec82ad1a8a1c5469b8d350e9e1d5446088c3102a34bc4b989750b4217b440f8afd058a0fb41b98d3090630dcc414c7090e6d207e2f1819103520e8406c810f05be060a248c5e30f5a05a40c88d37035225cc4ba81c103862efc57e83a109212046299944490070cc43ffc3a90ff21fee45f88088fd714bc1fc853e8fbb230c3fb47db8e6e1dd63ba87f68f9f0c2445647bf9186215c2af47b59042207a3d6cd33055a351469b83690e2e1eb463d85db02ae06cc0db81bb177e2bf46a085a10bba17b4a0384cf0a3e142469c8d431a7a163c32b841d0e7622b445a88c3113e215c41a855f089214bc29683f71a7e05142a547ad9a660ab46a28d3706d21eb46a087b515fa06f43df8bbe8f8f23243e2c89f10891efe0ae85e327a20eb469982ad1a8a0da43da87170eca1dbc6a38d430f8a230446187be8f8b17641d687590d5a34ba3dfcafd05ba34cc1568d4506d21ef640a83ec8f6b178c1568d451a661c5ca038d390b1e1ed411185ed1a7e15a42d0852f08b62efc07081511a7a175c20e855f10ae230c456873b0ef3195c3bc47b5855a35142c784cf0a3e142428a8d431a7a34ec32b85d7083a11c439d88ad118620fc25886af1a5d1eb62f182ad1a8a34dc4b989750baa162c0e081c3177e2bf40ae83a108b6031c06c80e11a5e34f43d6859b0b4a34fc69c85cf09b210742f48867118620fc25b84b30d5e11bc2388d431a761ec628b84a28f5b0b7c1ca81848f371c5c1b193da8ef31dbc6a143838b1e195c39d42ad87060ab23b4c58909e217a21c1cd37070625cc4ba81bb0382070c63d8bbf15fa178c2d3815d0742061422d80d905bd1d2e28584ca8e3f20843df470d8a2a17b237ec10f03111bde45987fa880322cc3d643839a6e10041c18c7a88031004156422984522302200cd37080207045df44018802178c0ae838f07ba4f42200c4011a6d0e8e1d187b48dcf14dc37e468b8a661532342c4030a91192627f93e68c8f11bc252461f8a6615222f8c87110dd100620085e112e625d43b68d410376070463d8bbf074206440ae81a909230364236c2df0339100657e81c30801027e216857c813b0274005809e88a31a8c37144018ed235021f2c5a703090f5e1b083308747230c433426d8b4e09b21d0c16728010e160cc80d903510e0e0dd82ac869b20843ff434790ce0c2646188c085c3176438c83bb0ea90b7e0a1813d004d0ab63b68d408543113c14cc84d117e20c214ac8b3109d09ee45f88c484e3213445f87aa84df05740c2426d82c2061212dc8710f7909064378871116d08a6461881484471774a1242138b2e152a0fec4030a9507d603887cf11761e320f2c6490c8e15f20f0c6910d8103d60ea86490e1902fe0ea80bf068e15f432482ac817f075410383950e3e1002054c60b0c1e5072050c8b7006f21c43d84007814e035a001c037230604648a680bf22e2088c001825b000e50242f88d48800f001c1209138800f000c8ab85f1000e07843e188bb0f9e00dc8c18119229a02fc8b8822303960a740fe804d22c607fc0fa86350c6646348cb91930d221b9a001c5f1000e07843e188bb0fb602fc01b81d9023245340e58003231a0d24a178229014209ec89c916308da465c32282070dce098a001c5f1000e07843e288bd0fd6) (q (ReplayFast.packedGroup 6 0x384461c479098d22fe35683d10eb122f61fb83f9116637c245dc6ab096122ce33b84668f3b18ac20840c58f961e7406248b18e421d32455c42908c5227e01d803f0a9522560b5805380a615f2446c1691ba505960b280268c8f175c32348898b4e5022443c043289503d686e80f4827f166c09f48798b364f4a3c3c5910f0d21de005944690eb1694973487186ba4f5a432c58727b10b5e16582d68e97177c3a54863859625ca410c619284d086610c914e8a8b0b149fe42fd8442506a0fdc1cd03f507460e882fc83ff07340ff43fd87de0ff21ffc3ef07fd078e29785448397072c0f144b38bae12ca2a1c52f0a8514fe297853e8bd317542f447558bb21d520d2c5db03491d5e2ec87568ea717643a9475b8bb21d6a25cc5d7097112de2eb84b68963175c25844b58bae12d20f3c1cb03cd203e410880e8feb20843fa485990e221623bec8710ef91e46455879090b722f442d4825917a2092430c8bd11191a3644f868c9073227c41c47a1913e1e823d1c8b30f451f6645987d890bf22cc458482d917e20b241bc8bf106d1fc645f87f08fc322fc3f041279186049a403c8c3100d1f8e46187e29027204c443482b902620aa213c865084d1e7e432879e8f2b21943ca4805912a20123d2c8950f4917de45d85f6853f22ec14f468d91121a322fbc8750bed217643c85f690b721dc2fb45bf90c616fa42cc8610b7d20b642f85be8abf21742af47a390b2157a3bec85b0abd109e4168426824f1e8c09340098efa002295ec6330403073410047698baa1da2342c5970d094a1e0c8917b82ba06aa3acc5d90eb1456e38b93d48e1b1774386514d8b4a456a136c38f04d9084e29982128547075415143a18bc60e8222dc5e308b5452e2ef93ea8d8f075c363441187e2104220bc3f1082d1fde0eb93e084170754105420d83aa0832139c1d704e517b62ee85ec84130754104420783aa081a102c1d50409153e299854e8a9714cc2a5448587ea1212209c3f1082510561f88414898f177c263443387e610ca13ac1d704e909de0eb82768993177c26444c58bbe1312265c5df099513362ef84cc8ebf17843af411982324532001c00322f50c1e0ec8306860b0764182430383b20c0a391c16127c906be2f181ae8353178c0d441ab8bc606aa349c59d25d917ae39186e6867b075419e41ed83ae1a4a061c02705be056c0c1409d8b4e192c1188221045608bc233846b287a15e4216842b257a4aa494393e5018501960f6876f0eda37f41568dfb0cb22f741c085eb162a0bb403282db0fee027434091728fef164c2ee859d0f5622c4459889b0bda133c3718d3f0fed1eae39d87150fed17ae3b68dfd055a37ec32c94070d021eac2f5914b055a0b0c6d6514ba80e37c46fd914b09ce136c6f994019a9237d28a5c2e726c51eae5ee82ad1bf61eac3fbc7651bfd1eae2ec85dd0bda133c38694070a1237cc6f88df50b2201ac32d940083db07b43d5876b0fed22a60fb8dac908b04c40ce47f797ba0ab43fb83751b811fde6fd8df917ba06fc58a81b5192a0ab44228dd3115237c4035865b0fed230601d819c8fef37e40df8b15036a32546fd903d0bc61fdc2b4874508b6461408793969153168c6fc81b5192a06fc58a88451ba60ab446087f6908b37ec2f182ad060205a422d80e11b5a0b9c3628df505861abc9ab47f79bf216340a887611bfe3704422817b0f52230c3fb88a8918337e40df8b15036a32546fd903d0bc616342ea82ad00c205bc9e88df30ba217a443388c30fee23043b08dff229622a638c88a91b594f46288937985ce047a9bbc5e327a1452e6e9816908b64f446f180e1075a1d3c6fa86ab0ead1eae0f687ab1bf144fe215857ca26710a4282846aa07b137c81e8d3aa08311c424a4d478076026c451c0170295215e0da8c94908b04c409b91328f572f742c685d5036a06fc64a8b150726178c0c8816903520c049e880c701c237fc1d68de31b5a37d43a786b30eae230446488c3113e219c422876b1bf6137c2f485af096915361c28026835b178c0d641ed873a07b22a4c7cf0e6d0c062f0943083db37e418085630ad215242d48bdd055a37c40358dfd0702264c4cb81b5037e325458a8dc103220e8442683850136009c0f6914b2312050418e913e8a93165c42b8df686032f746fc87ab055a37f41c08993132e215c6fb85331b8215346fd87730cb217840da81bf192a2c540c883a1208221340b481631ba60c040138de30a920bc406c93791a76115c9bb454d8a660e042c685d51326265c3b18dff0e2a06d40df8c95162a178c0c883a10a3a21346f1854d1a8e04c40a088c1004e230c06c83850f52045c0a6806102f5215e5ee8df9055a37f41c0858d0a5e173c4518dfb0cb2370409b870910ad228e6fc85cf0a5e0ab45ee83810b1a1d8c6ff87151b8204dc38488a2a873181433d543182d20f649e8542f826e3702a15c1510665351e3a78d470ea925d62998974a8531c246e047ab9bf21eac6fb8bdd055a37c40358dfd0cba0e040da81bf192a2c542f181910742213404d91850d021a0c378811e909b05240ce47ab97ba0ab46f8806b1bfa19741c0858d0a5e173c6e081370e12150c42688bf115e1eac39c855d02f550962bd8184a83b177c214857ca81306140c0857b00c21d34325844ea803107423886ab089a36fc258413f830a) (ReplayFast.packedGroup 6 0x1d942f685d31bfe140469f8df508e24fdc2f780c7096a210433494290a8517be5ee8003162a06c464a81910e2a17bc22d81ad02d20eb46e9875906da231c46484010f8a05ec07b84b4a8f321bc2a1547780062c545ee81bf1bf151d62ec81510e321df44658752a8db133c0018b1509ee13d46fc946d1be151ce25887c70ea551c632b87870f5551be072845aa8db16742f6546b80860672a34c72707b21d7aa30c71528c1027e3e287ba80ab015404f54678d5a1d5aa32c74d0c961132a31c55d0e6d51863558752a8bf0fdc3258468a8bb0c24417545b896251662dc8752a88b185423f86b709890a6614c853ea7b74f6c29f54418e9e500638a8754a7db4fd42618484a0870db4821488d8852131a41cc47d094110de20e84b284e316e4259411d807e104a032cb151b5a0ba42a291708007000c032811d1be6501c6f8876f09ce37ea0b2c16b02c90476032800317ba1dbc386859f1bfa133c1118df70a5e15fc2b286931be237ec26d86571bea11e483084c5018e03843518c951b5a176c0a787651bfe1c541ea8759118a231c465866910be1e8c12d873b086e06940ba85b30a81019600184cf00ca2f746fc883905c622346f984e509a637c46fa809104e20472446cdf90006133c4468df1207b1364a00488d80ca20e41718003099e024408f4857a7da14fa41ccbdd1bf2000c6fd903d10ad101e324819d080e4fc2138c0e110ad000e5ee800304e2145428d851f0a1237cc6f88dfb1bea164420e8471107237f432b87651bfe1c5435584b11086217c8b1873b02f2113241cc76d04e11ebe3e384b08c8f0fe42a0849510722142138cbdd1bf206d464a800304e2043c22d81691ba606440d683ad02c615a42f78065012237c40428061288a16340ce8dc102960d846f1817b0c3e0bc43d487af07ee1f74a0583310ab2112a138c00317ba37e40da8c95032216343238dfd1b82378c1388df509fe03846f985ef08b606b42e88169075a17a46e988670fba1e6a138cbdd1bf2000c2c68065111a147428b82e31be237cc08a841d0ba211c40638271096522365ee8df9036a3254a2286471bfa06444cb89931bc637041bc819d074216346fd941b1bee2134a208141111a009c6e9841901b20bc40d687730eba512c9be541b8b9e506a323cbdd1bf206d464a81910c8e37d4070845b035a05a4a2b46478ed62f746fc81b5192a06444cb8993033a0e843238df702920504013888d01b206b4a2bc76107b9191e03284a90c8e000c29086770b462f746fc81b5192a37eca258df308e206440ce85d1288a163429d9457083611a41fb80430a82052c4258129107e116c06384b4a8af512c2c6945584e212c2323cbdd1bf206d464a81910742178c4c98997033a191c6fb853328a705240a0802708fa1732a28c4b7289f1f1c3ab46479bf22f7400184ff1bea145c6fd944b0a2237c4a2285cf083a16342f4886710d220fc334854107ee191aa25c6af1b59511e9f2845aa84f509c2a053c98ba64f2242cc74f10b222da9e4c3f927921502a17c8591195502642388a08f5b10743d653eb82c6009a446c3a102d21532432c56908b517be0a6814f08b63252001cbdd000617bc12b88651bf917be0018bdd1326265c6fc85ef1bee06d464a83a103224ff44268141004e37041c28361111921961bc8dc08bdf37e42e78bdd0b1a000c03293eb036a32546e083611ba605a4180845b1bfe031c0708dad1bea1acc2f780911be2107443253eb97ba05e4001416f818e045a001cbdd0006088c6fb858704ae37f40b793eb280e37c43b787651bf637fc32b87150f0e1cea9f5c00317ba088ca175397909e14fa0b7c00317ba088c6fb858704ae37f4297940902de501c2f68df10aca1dbc3b28dfb1bfe195c2ec87150e7622b445783090f7e19a421d841d0a8237d42d885d30ea637cc351918388f21312459c6af096d095e2cf85ec800701945ee8993132e37e40018dfd27d651144598c9503220e84a238df727fa2134a2081412306009c04880d91be2046c17182571bf6195c9cb54478b1a50c62e79430a88b2f746fc8131036a50ee9fe8c94a85f50bc6fb53eb9bf2264c4cb8061287637dc4598c9503220e8442693eb27f951061d081490282009c1cb8169070950ee6fc85cf000637f45ee858d281250c66e0941b8e12506aa13c66910d217a2a0dc5e927da150aa04c17317b922ce0da8bdc800737e40328bdd1326265c45981b5192a06441d080031bee166469e884d0282009c06c8385022e046c2bd825704a61d32001cbdd1b8206d464a81910b1a019429d85cf27ee000c04280911be206740a581630352031c0708df51b5a1074a04876b1bf550262c686af10cb12dc138c83f10ce17a2001c06517ba460c0018119071a0c4c6e9854304e221929fec19103394fdea178bdc916701845ee8df91326265c0da8c9503220e844598df71a7a21349f5c141004e036408b497385c6047a459cbdd0b1a173c032806102e606d464a88b30bd122f69fa86c29167219c434883f0cd215041fb88bd116637cc6f88649094225cc08b8df508de4f9606384b2a7c31e0442e53d98e9e1d52213c42710b94f5e3db87b90cd21e8c2a0841b27b510563158414a7a74f4c39953d5808a4fda9e9c55908914bb632b873ca5cf11c4258514f907e12c286ec043082925ce20d841d1bea)))) (q (q (ReplayFast.packedGroup 6 0x160c6fd8df50bae10743b687651bfa37fc32b87150d563254933c843118e516a64ac85f22c61e8c39d844d029a0d6c64a503d8efa22da6fcc7190f46231a032c00300ca36b62cd8d3f828a1a2a69dc3630e6d32560308188962b10a4262499782c206224cac15f0305264e32c83770e791a1e04781808467172c2514089883a4b9a032c23300ca37c46fc8df70b9e160404481310ed637f44c88df31326150c33488690d0e17a24c9d4291bed26462e7858109ca0fe4a13488781be009a3ecc043082d02260328df11bf237dc2e78581011237cc27283f90bd221a433489910a7d02260328df11bf20224343c4cf2079022611980651be237e46fb85cf0b02000c2f4886910d619a442f9163132614fc1fb87d91bea10743b58dfd0d0e0604030844d0cba0ab4044807d110d264e6fb899184661daca148dfc911719741b547d989fa4f9a343c00306b61cf439b865d0e2e0ab41c58dd2846701946f88df91bee37ec27882331bfa34fc6fc8df700ca37c46fd82331bfa1a1c2e7876910d6458c42f865709e21604001818100c211342ac94290e651a1e2e7876910d6217c2c0835b28524bb22a2c39107f702340c042339bf201946f88dfb1bee08cc3ec8b150b0237ec2e7876910d219a4098854107f237cc2a183fb07ee21b444e886b22c6000c2d384f1132a264c4c889971b821c0c0dc8c9502ba36b42a28687055a0e440c4807d24cd1a1e32d8069089a1b94371841f0d0e222c34f47d98262000c4c989970fb23254454c15d070a0e8416f47d99bee16042e7876910d219a42a083f91be60fdc433883f09e219246fa841d0fb212dc06a8dac8fb31aac3b08dfe846737ec6fb85cf0ed221ac3ec80030b4e09b46e98d3b162a06e464a815d030a060c1ad839100c20ab432d82db115208ca69dc0030b4e264c4cb8d3b192a05744474d3b9bf637dc2e7876910ce5084001826d1ba6055c4c98997033a06340ca81931bc620d41e28181034a0e4469d52cd896e03e43714451818e03e422884cca5530fe49d750db8cea1474171846704c6010c04ec62f0fa501960328df91bee000c4c98997013a022c047807f162a1dac6fe888705be143c6f984ed1a7d143e2879448910f265c4c9887a880f057422d409d9bee101c33a809d21b6221a8ccc57b0311221e4c98003080e19d46fb809d110e37cc2d2876b08d637f42148df509a634fa443c50f110d027600185a5030621d40ae809d16291eae3e2886c89f305740c44407800637dc2e78581055a1eac20381431b8250fc27c90db899e1dac69f8dfc89f304c46fb85cf0b021dac6fe83770e12150c33488af09f2192c39e44f99be6000c2d2846b085237d42699199259a08ac9dc4407800616940c1815d192a101c27c47ab855a37dc00189930a1e1eac0988dc1110e192c3398dfd0e120ddc2a18669115e1cf2443c13d08ce21dc20288868f57143c27cc5a5030615e423586731a71101e28e87aa81eb0fdc23440659bf6000c2d28df91bee173c2c08407162a13dc0328dfd0bd234fc435885f01ea060c0c2809306b60ab432c8dc10e121cf207ac00302ba02760dc8c9480cb37e46fd8407162a13dc0018993132e0274032808b012601fc9f882ad05da0b6c27c8c950bc605740d480f50a4e038c23640f59326265c9f8800321b603d4641cc8305bd13e620387aa80cb37e404e8dfb080e2c5427b80030b4a264c4cb81b9192a06440ae81a927de060c1c88143287e019429380e301ca0b7a04ecdfb080e2c5427b80031326265c3d58c95032205740d4809d009e022c04982ad05da0b6c27c8459033a499e16f874388fa129238dc71b060513e60018993132e03d4a2482de81eb499c6e0943f25520c749b4409d8006101c3d58c9502ba06440d480c71bf62c5427b85a527de060c1c8813102860ab4a1f82db00ca13e46fa944b0b9e16042f4886710d221b441f8669113a12dc2a086e30836517a032cdfb162a000c9f78391055a0b6c17687230b4a264c03292a9013a08549b1874301e91eae0dc8b148187057c06144079bf6000c2d285cf0b02023c20387ab1bfa17a443387dd1a7e060c8a6814d02c2378c64a8dd3078a1e6c6e04d3f8b0204c4a18481f82ba207a3d5c003011e1c8c6e98dfb080e173c2c085e910ce0c243b087ab1bfd34ee0638bdd85ce04523d5c8091bc5101e0018993132e137c69d84eb1bea37cc06f80db05be101a2f7c3f70c3d05c61ec81aa800705c4001876f28ed05c65ee858d0b2637e43b68dfc800737eca368003162a2f74a3b876d1bfa05c42ca8dc106f21a2c09894710b2a2f740018b15036232540c8868b0262088c3b68dfd1b820de43d58df30eca37fc38a946d0a0234fc6fa847127ee17bc06384b51082210c3e28837080223240bd875301fa16c430f83f7092d51c66f8806728e14fde0a6855b035612c41d68dbf8f8a23243ac47ab8eda37f4a368003162a2f7434984fb1be237d40338657083a1eaca06844c82e337eca368df728ee51ec6f88bdd00062c54033876d1bfa195c0d88c9503224fdc1508df30a5e1d946ff85d90e2a05c42b4845b018e51f403284fb1bea1074355844d1b7e12daa3ec04f1183230404b417197ba000c58a80670eda37f42f684fb1bea1074226882f28161efc45a81710f550a861fc85d305421502a3dc76d1bfa51b4349859d1be6) (ReplayFast.packedGroup 6 0x4aac10a92e8a8530fc41f99428aaa3169c29a83f30e42553e0b0857caa9b06e4473554b836a2552aa4c16906ad551e0d98964aa8b0af4987554394a60fe452d483389b6350c41986e49157036c24084c68b7b16042f443a78a0622aa1d2c3a70b7a0e92aa0cb491d8606dc667553f89d23e3aa9ec1b9159d54d6a9a89548c7f18fc11a862d2796002c104510d9f7e1acc7d442fd839a0bf2863c1d704ee1834013506b87820ecc61a505f83822e922b9d0930ae215cc2ba8563221a417a82ad0c720aa0a1483550c785060a3c8635085a0a24214143909eaa7706cc0dd8be6aa7325fc4be8834aa5f0914a97510d851e4432a9bc4931c0154d60da891caa670ecc5b3551daa3a33faa98c3cd1df954be31f8051041554b602b8204aa570f547ab46b587820f4c72444ad895a1ad2a94c0510411549e078804900d91c2e31486f90e1554961e083bb076a3342a91c3cd1af554861da8c8aaa3f0f4c1e38cdeaa3b0f147ab551b8c8a0822a8cc04b040118d602682af0c6a07faa8bc3e106a55456331951390261f5aa88c04f01d1510e32282a2865f015c076432d865e157419640c1806a0ff4a2180c0a78700cc9e1550f90561e5aa86c5a10e19542e3598756aa13107426c84b29fd71c543a94fcf9f9e3f1c26c8fea9f8313ac7e0550789aa136c7e24fc189be13c47e04fcf89a613947e755058b32187aa81c3f909ce4eba22fc45f0c5600fc20b412b8b1213642f440ab825602ac0134df58e9e37d2a2ac4df0d5654043a985550ab25152a80c8c911961f142f884b10aa617a2a7fc6ab11761c646df54fd828a0672a7dc58909e24502a5ac6590cae3602a0cd41918e20d8479f541986c60de460e454b828a152a8aac89d10d945266af86571aa945168a48227043608bc8a25149a29208ac10b9154a29352d48a44d45855a3514a0c8e30a9f300ec04d54f78b1613aca3d54f5956a195c53d54f3a9e653d453e84eb14e553d627884e5151953ce5588a7b09b62a62a78c287260d53be1469330a9db21543fa8320a9d74a8496b8281256153a68e792d7051a4ac2348c1ed0d221fdc2e65477a8ee1ceaa73ce3f04ce3ab2a72c69104e952d61109284a6ff0924a1f52b9999a52d466d52759de63dfc1788f3e8ff3063ca5083c50ff149be9379275050a0a0c9045275a56e0a1c8df526fa63a4a4414791dca49349bc93a92b90636492293ac319062e49d2937d37f24de0c7495954e3a9c646fc13e91eea9c70a0c13f92a2a9c34774981828925211fe63fc87fb0749537e0218026a9bb17442f454db8ba213ac2f454d981ca038c01354d78c96530aa6acccd0e2e32eaa69c6070c1a1b0aa68c5fb0d85533e3dd87c50f72176c066841d0f4616d425954cd8b7212c2a65c85f07054fe646487c511754f1628e867508d5059e2bc8167098e120401341fd8b2e07f23d7c6b3083a11c43d7875a832f065c9e28197035e06b40b393f8a99306540c9808500f6009aa63c511023d53163a79140a98715a42bc8468a98302442888466a97f0a2c94a54bd9986134c662549d81225272a5dc715291552e60ab94b790120d34a254197832e058c0d554b585e233b2a59c51d023d1ff61e281572942063c3fe825b034952c63318071295f1e5444254ad88e212d29f5c16727d522ee2738471083a22ea3ffc2f1078a1ffca5054ab8b0a163c62554a9a0161abc740503da07a1ceaa53cef90cae3b42a50c157294152960c984850b99528e0c98398a9430f143cd549f8e1210e23f9c5430fe60c7aa4ec6750a3a119a451c00b1145526e32b8d2e8f07003400e814a8e730244233443f8b16526a21cc52f0872212c42a86690f7e1e0c457817b087e1ce22a8c0c7034910ee3ac87cf0e7510e6297855103c610ec0bd87a90f061efc45c8438887710ec22287bf115a1ce21a3c759068e17a2a4dc5850b26319aa4cc5d30a85525e2e78542a92b174c427c84f0a85524e65181b517d55246384948aa91f1c648a0d1410bd1523638a871716a9522e2e79478a91305443cd5487825a052aa42c58529071c242e99478a90316142e987090e2e51e2a3fc3f90a8151f638a87171e7551ee39b9477848217a2a38c7150e2e3d02a36c00d04ed519e285811e869b0d34466545b8fea22e23f9c8530fe5512e1e3879aa87710a4281846a8817024c1c5816127dd084e2058149042545068a08866a7b30c249ec54318f5612daa14c5a30ce6118aa13c00d012d191e2c18646a6d31ab43ac4dff8e9e0f2c3aa4dfd861a0ea221cc4390e7137ee1fb84a09bef1ae42624df58796519a338c7150e6d19b633686710c2937ce42e81e907f937066e08be50b1a38926e0c5870b022f9a032c6bd0d761852001c0031b82051403241998332038c0d44df18cae163c38a85d908e2107435584b110861f1464a88c90b6e1d4a6f1c0c70351374e219857c80cb000c0328dc10b421a2a6e0cdf700ca4da43b78dfb00ca1db46fe80030b421d946ff87150b0a37cc2e98de30262370438485430cd222bc39987371326195c1ad8363055a37c46e98093132d378e032876d1bfa000c2d087651bfe1c542c285ed1be6378c6e0870928761d3c2ec85d30a5e01940c783cd0eaa2314334882d0a7e11c41fc8df50a0237c29fbc0cd086d4f9e29f884f0e654da66fb852f000601942d086930bda37c4267851309f6)) (q (ReplayFast.packedGroup 6 0x5a42e881bf26ee116c5b98f5301c2587c2698fa6ac3f162c1d683d929ea3ef2b0dc7151e895866a5b8b62ac2f038422d5613ac26587c7da96132c2e586c2c585d11f22215cb0f5617ac263ed467d96190e5a585cb11562583722dcab11cfb519f6584cb0c8faf0b4a121c39681b908162dcc75f808f1a6e04c40a1941b099e134c3e984291f4d58862058d36ac335864b0fcdad1f5d586678a96192c3b3e4438b95f51d7d58662d296191a7e3ebcb0dc7091d7d586638b858b1d7e0d8c39b88ad0fba52847a95617828a06e42058d3716e558561b18ebeac273ed467d81b518815846276941aab4f10a44554d3b8e2e34ea42bc4e507f2215c2f44f3988525074790c8ab02c937f6a4c8b7f9bfa20a23edc3630fb51c16ad38ef88dff3ce47bc94b91dd511d67908f6129723b32239c4e516fd10863848542883f1dd43cd413584ce0eaa099c541026a04cc69987a30a7e11cc23a8421083e1c1437f93e0ac1f0f34a62560d8e121faa44fc89f0305582e16383b10d5e0fb4371889d103558261b9837f180d581e16382d317a9581632b8c94ac073dec7b28eb32c031c24ad4557b87720ecc7845525aa4a55ec67755ff8d5e57f4a0486e0abfb1abca5655fb85ae0b441564d419a821ceaafcc2d905a60ab2afbc1410292009a450c59306fe1cea24dc4ef01761a5c24d86e5107720ec45055f590de4f9c1b186571e294f9e2c785d307f21c249f3559188e21074ac855f396d230dc0d88cf0abe31c5c38a8f18abdf4cac3989342abdb2db461d81b119e957ae13b85fb100157a61f985350af9579e0ca80b3033a57962e685330f05529600e85392949578e62095e199f606c45b955df8d2e1b82aeecc2519be06c45ab55db99fe31140d88b76a72f16149cb55d9928e06ec4fe55d7927606ec4be55d59a3e06ec80b55d3a03606ec69140c38ad2030a023c24f08ae011aae8d01b2ae63ddaae7c4d109ca4012ad1c5610ade060aa75d4eb2b460a2c13e9342ab474dcc1429312a9db53b4a4c5425a3fe14f48d55309a6120a3413f9334a6134d7c14393088f73159ca1247b78b0a1edc3dc866910be568a69bc5a5011e34dc34355cd832a120405a55cb9b0235746cf871510dd57268da91a5051646aaae3c1d903aa0d52ae2c56d0a6e0c1c1aa467f82c219fc0c454ef84fe53ba69ac5651a69570e1e083b5197919ee047867b2ac155ee1d9957a8fa711ac232862b0fa5570677481c3168156fe2d28183030a024c1ca4cd799ae06ec0e18ae899af2d3c0db8cd6ab7b56f40db81c31a3956f657981bb172120a62c28828ab7756ec0db81c3199156ee5a181bb15cd56e62d2854b028a11640c153dbaae61d3c178914f918a1fec1d44d338a5e174c416473d8d560a643718553229e225a14cc7151a6501de14c844880eb161438494830e6e04c445781830cd215e49ed400180ea000403b47358e6a155439e55b789ce195c15055b5861255caad9c7152b631aac3ac95af8f8e52b2ad4c5d30b0a56a2ad6c7090b0a0b6432c8afd95fa264aad5c7ff0b6e40f2ad4c65707f24e5e9cb873c8fb71c5c3ed94a0ab4f3f8c7a2901f0e2e21baad2c161011a0e2c0c455a38a7e1cf4a6bc3f729ad56864a5894d004d567e0af807f03055676691959b836e2e5a437c58f0ba60fe4384886eab3356640db8b5d0d562d8aacccceb0d563392acbcb59036e3382acacb93036e347aac9cd03036e2deaac7c4e72b1d2236282888cab231c543a786ab28e5563e2e983f90b260e0c32b88af116a19a4a05854102e6113aac6c2d307d9562e2ce85010bd956262c981372905561e2b485ecab0b1aac26a86e0ab072b140db8ba491231be444881feab030b441f6557f8a1217b42b28569098e172c0d4557d8ba651fa5e3c6590cae2f1aabdc3af076a33725dbcbb7036e06ec56c4bb7976e070c5615579812252caa5dc58b29751fe617887f88fff063c3ff541b8b16506a150c58305414f262c193c8a5db1624976551f8776547a35ac3d50d693f3e7e08fceaa0f137ca8348bf8e3222fa821c5932085049e2988126aad31784ab445bd8b9e16f29bfc03d26fd52ae2c994aaaaef02b4139417182d205c2abac6fb0c161814361875e92eb165c4ba55738e9e0ed4a0055718d5653343ab556f8ed213c4436889d0dc9229629988a490df21bc29f556d89b2107425853ed8b9a02bc9f6556b88e25422ab4c53507e6169c38e857ca8ab1d3ca2a55678b1a161c550556593f227c4500899113d919fe2b383548cf7181c2ff867f228a19ea878d0f1213e0c4c89052e387e20fd497152ff8b2a187a946c3f50c1a0fcc303850925fd466e1f883f30c0e17fc2ce851b08c61194048867a9a63466c698822104564a32ab1c5112aad53de0499560a76b4ed49b186d1276d53d638a94c4a5ff1b04262527b8a221282928d24924f60c2c92852898d821332920c6ab019a49028cdd19b25fe085496851738ba253da8acd4f51561451628e9556843345148b98219251208948ac556187e20fcc2d28468aabf530c9f7555d8a2e127aaa7c7272a9d2a0e2679429093e29d654184d309ca29d2541ca8309b229ca24fc3f107ea127a2a5c59b0a95556e2f0955987ea14d40c885ccaaaf0fc41f9808f0b4a1192aaac50b1bed554e1f883f509494ba68f892130502477a6fbc3f507e637da8b9d14522e6) (q (ReplayFast.packedGroup 6 0x14c68b185ef089112c60c7814f0b26176c75f8a6114ca3e447de81330e2a1d3c1e6965d1f5e500432a86510b2a088c46288c71192232c2678509106e217c8b187c504b63e9c39b81a508e2107438080d101a612c43be861f0d6216b429883f710ba125c225802b0f011b1e36a84b0893313bc05d8697093104ce1fc85d30a5e063c0a785930bb61c5409946bd8a12088a09ccea3079238da004c0090f4a04e235dc71706d21cda309c4711a65154617e804b03e910fe1d99688886310c416382d31b6d10c674182b91c550be617c8e8305b2353217cc2bf058e366a14bcd4d05720ab20f4c431004d02ceb4280b3283207a461f8c0f2d023074a5087fd0ff21f7440a83ed052e2fe20f4c0b328321cb41cb81e903663af20f4c14f033e06cc789871729420f1417894b72b121f747dc8fad115a0f6c789871726ea1d8c20c914d10220e0c7c740b381665a120efc65709ce1b8a059c0b32cf105be3a7942f2ae502ce0599677036659fc5fc81b715b205bc63782c707da205440b8819107e19a442f84cb18be077c21f8c670ba61c24b00853f13261cd462683f7179a192c282873883bf59dc05981b317f259fc0b78c6f058e0fb440a883f0996317c1848df518e61c9c2f0881b113a205c41b87e1100e063c0db8ad91256249c29d855117ce1a5c13386c72bbe0a441d283ab0cae193432986a703be0be42d885b910ba12540f483fe8aa324a449684cf09ce313421482131e422292265c4d501aa57f20b7c1b317f205bc3b18c7289035a1c414416f831e1d3cab988c50ff60eac133953a816730fcb3b967f1cc25a3cb4980b32cfa063c0a78e612d1e453404f8fa50e4e17840b784cb090110c60b2820300f6037c218805e8997063c730968f229a053c04f8fa502de1af435d84ca82df04c40a785931f5a1c24b00949529323e3c6ba884b01221414a10816f0349132e0c7814f1cc25a3c8a6809f1f4a184c44c40b3acfe59dc61f8e612d1e5a4cb3e818f029e3984b47914d013e3e9439385e10b2602cc4ba8fad0e12580409b94991f1e212c2148505284215442654975831e053cb47914d013e3e94240c481113325d46ba8659113125d60c7814f013e3e944ba889980061b1e34b8267057a1b9444b88991136201c3f0885f074a0a4418987348903297c52e84cf09ce3e3c58a8429042612040b288a4816739840a780b31f5a1c2409b800329ca099c92e40b3831e39848a6809f1f4a1aec2f085330166000c3ae9690813f135406a81a5013e57f2059c6c7016606542e656918d2e099c99849758c96195cb488f8e8c2714cc52f8a5d099e139c7c7821312ea165c3098614ad271cb43b956918a0a165c214809108d55a3eb48818f0e2a1d3c6ff88c50ff65a3ab48c7631f715a3e09a8002ad1b1f14428568bad163d441e08f80ad170ecc1e68fb8ad130ee478156878aba0692b42cf512d0706cc6175681987e0ecc617567facfe0ef41d98e52acff3d441e48e60acfb06c45b8567b836631cab3ccebd0366303ab3bc37306f230fa755ceef1d923aac2c7965c8e57181c308872b2bd159d62ff86070cf11b9e1fa848105bd120e01085cd0dce120c33652898c0e0fcc30683f5251159ce2c29478ace30d5c1a78725060d52ce04794b297ef2fdc6978c6c89370b5424d445187f2139c32b85850bb6063c3a79401118a231c46488cb1a66458c44e825b08de1124227841b0ab611440d2566f96f62d7cb36c6572cb959ae1848758acd3196414c409d808a0272b33c6592cb905d60ba81792b6d599638a962cacc70de4b00566187f230b2b2fcf791fae1974b2e41338e9e0f34a0088c5118e19a4099565d8e2a1d3c1e69152a92b1c2409b94951325596e34b86e488c31184340554584ce1a5caa2539b8d2e4e6ab2cd38f26a20a349065657825a0c1a103c19504e5016e102820700b60792b2ac69705aa02ec8fd56538b26053c0bd40b3816609dab28c1ed0b9958feb1e963eac9f159c2b48354ac9b1f3ca00564b8cb235fa8a4c7cf0705115e36586592291105622b8414ac633ab40c78e3f2c6204d2b24c62f0f65591e020814aac53159c2b48352885b15a42b383552b8e58a2040c42d010211a2b22c5090909590e06684b2ac371c5cb0d563d82ea05e48a154198e5a5064b1e8c0ea7374d549cc86d5273559062b185ccac7f49e40b99186ac7b0db474d563b8b0a163c7ea563988e2134c35995010eb158de3928614ac6b134ca6e5633899e047a443c0db110d10064638061080205eab18cead079238fab17c5df08522292b16c3792b1158ae32e85d307f24e5ab14c203004d589e2c585d10e12215ab0fc7152b11184e39286131e71584e09b8709293151362b3944cac230f34a2055e789da134c5c5514dac26579c5318fb514ce4534098814511523afc7d7961116e545362c585d1250e06448a685e910d6217cb0f8f150e2e3afc1b1882929fa3eba8a6c4e509da3e448a68b72ac4722a48a655e7ac26298c7da8a67188217442c595e71f2213942f488670fba588c78a8151037e2dccb14813113223afc7d781492c4e065ab14d3fd2c25589e1d6879b1ea5587eb0f8f52abcf584c7da8c4114ce298c2f1872d2c4e3c5438b836d27fa06fc5b983a11d7e0e5cac48faf2bee25d400187b31ea6106417892012566579c1419314ac4f584c7da8c412c47) (ReplayFast.packedGroup 6 0x39f41de8e2505720fb440a883f03d24014ae78471083a319606a84b297ef503ca0995cd022e04541718520883f125c059841f18ca02cc6d6963b083e125c7658dc91d5a3ba41fc8bf704c6357432e82cb0962206442f91630e76156422493e789ce4f7e3b18ef097ef3a6c3b187171de2195c2738bf6883f02cc24b83731b5a58ec20f826327461c249ef962b1c0e3d7c16584b11032217c4c987631fb54f7e1b98d812c021d8c6cd53a386e63f547128f771b26197416584b1103622743b1901709ce596a20fc373087e436c3b193750e2e055c4378829083e3d7a9bacf1f2c023cf286dce251eee3cdc3fc82671cf9125e05990db26ea051475e84971f5a174c2c281310e12150c33488af290a1cd438b8f13081635d432c925ca6eb023c2d28a5f14ba567c9ba81831ea205340b0819d1e264fc438b83c51d7a084c3cd8fad01731f7405c50db8166121c7c7858f21b60d6c9ba8131027a05140a18ebd1f5a104c1b183770ba61c241fc8f131aea51fcad2884b100e000c7308a5f1ea259fc9d153d383d214829d1c267074a0bbc2169413266d4dd61ad83fb1aea0ddc75e50db9f1e436c0a28ebd1f5a580492ec7631f69436e75e8f8f1b5a3eb42e9870907f221bc9cb87170cba3c4c1318d74989f12440b08e9a89630ecc1f64075896201d46275043859646426a6c4290a0a1f4a6a0d57319af08a4ac64c6586b60df41fd8d5c989f3bd46e48ead0e9e55cc46287fb2c6102de0b0809307164fca03ac0b3096201d45ce80b707820dcc0cf8b61031e55cc9ed88cd19ae1ed42058b1f07da0b2c58240b7973a1c541b98b7d10de36b45c84075816636b405b80750e2a0f04b4983730e5a21d4098948529660adc8c895d090eb34dc33a887480eb1cb43b980b31b5a406c38485d30b0a02dc04785a506e61cb428e807528e25884098854310aa1ed4a5982b72d160fb205bc0b31b5a0dcc05b8715189e3f5441488ad061255cc7af4c4f816636b405b87152c760dcc4378c4f1e6e055ca5b8f76989f05841e0819f1eee57440c7874f0f3a231432e87fb1b260ea41c595a505de159ca8b426387160fea05bd63b06e6406c7ef85d30e120fe443795a9016e14fc9cb9471204a023442a864b07160b8c3fa818104c604c40ed8320914f4fc4a7e44b196e23ee475e80b309623eb438a88a7229a313c7c78c650262521424bc35b06c6125c2484c658e5a58847a894b91e25313e32b93e6914f3eb42e98715090e229c7c785a5011e147403a835b06ee1a1c86d8d74914f1c242e985850e2a0fe429f884b061239846ff8f508963297c52e859b028a53f475e8193032a3d4441a874f0ffe060c24bc1611e2502de21a85d307f2572c32e9396816702cc05b84b082ab229c159415390be20a205cc8ad105102de0db8133189e4972004c5d30b0a14bc26b84710bb610741fc892b1082210c41b86690f46125ca3f853f02a6055405c80b70e120022627c133189e30ec26b80cd0e2a1dbc62095b107aa2fca416c46f105911461e68450989f04cc627958b186d313e0998c050ede31042c7865717eb30943cec715031e0f343a7965d2802231446387fb10be1ccc18783a8896302cc6a6876502661e742588ad515be1dbc56d84d507821c54ad880d5158d05be2ed818f02dd12c63b28133189e501c2588c5318920f0426a95b301aa2fd25ffc2d32bbd12c60998c4f09ce12c41b98c0b1806564460a44b1989e139c32b858f17fe1c54b2e8383096230aa5ffc657186a3194b058bfe989f1dbc6308c770ede501c6278c3107821c54268874f0f5e2fea3cec1330f3a1dbc56d8acd1a821d9456f4d418e2a55cc463885f2b162b441c1837315912fde34b82d31a811e7609990430eca1af4a03879d184e30b461a86570e2a4f9c601479d8266410ca03819f07664dd41f593d32c1214243b294070d7a195c24383e117ee4e8c1fc879d273d4f4e2739608a6eb0ecc09990430eca501c9ba8c532ae623343da958d17bd4dd63b294070d7a52ac32b965d18da580460a50438ede30c43b79407189e1af463483f90ba61d9463b94ab2ae62314334853f0e1230426a6c0b302662b3c8218d4d1875410e3b78c41208649763b28c44a087501c61b8f2189ce56446124d4d8266501c61b876f1882195c35e8c3d0eca311438a93e7180929962778a61819a56c24f3c53f10a219a4a0588af27a5278e32c873492eb217ca31492b89d211c49fb4927856e0452452c657208522662ca868a90bb1564973481187e64f7a3d2c37906da3a423c0c4ef059257fa39cc5d30cae51fc9e486690ab222bc1c14133836604ca358c8ad070519563c1887a826704cc32a83791d4519560998ea30caa1d947ab46558266067c38a95891e9e1654aee86518e2a501c3b78f490bda3d4c28483831e9a12c6456883f117504ce25883790eca04ca2d6c1b1167104ce4f389e31d861d3c1e681b128022ce446494070ede1f1475a8ebf117604cc75c86bd1d7512c63b284b10b5917be12a839c8b5b063c0a78593033e06c4aed83cd2cba1dbcaf186572be6562caf6809f165512c6a03876f096216b42f78eb51f1a587c7ca45ef8b26195cb2e8ec32cc63eca2d6d4070ede12c40c7814f044614242d68f951f160f3404f8e588b5b088c28484cf0b2a501c3b784b10b26195cb2e8fab083a14c442184cb1ccd))))) (q (q (q (ReplayFast.packedGroup 6 0x1c243d081b71691279e49387090f42174c29780752b16279c0db8b3f08e205bc59b4afd836e2d124f3c19f2a81249e22b87a10b0a02cc03a85a10bda133c0cf89270ede11d436389e70e2a1cdc45683092ae6565a4f3c1b7170111d62c2853b0e0a586c39b88af0cd211d41fc82da924f161403a819f0ede562c493871507821cdc45683090eb255ccacc49278f42115c2c281b716aa52345a48737115a1f74a508b6688af1e842c280b300ea16842f684cf02c2249c28d85092b4a147c4f3870915fa115c3db87150782597439d88ad06121d643558ea88f6f16842f6851b0b0a133c7688a0d14221eda57ec5851d9a3be47718d5f07f21c5420e865d0892503439d49e7816601d43d085a10bda249c28f851b2b4a14242c284cf13ce1b1c57e871507822e3e39b88ad06121d64ab986ab1eb52bf63638ed11fa63614ad686af1cd9279e2c289e70e2a1cdc45688af061219a4ab982db07f23d824f3cfe32c56368a493c7a10b0a02cc03a8927036e279c3848b4915fa2c1659d86572cba2cda57ec5a10bda133c205958b15fe2cfc16c966893cf06dc49380b300ea1e842c285a10bda133c36389e717021c5439b88ad061255cc5ac49e7836e249c05980750f4216142d085ed099e102cac589e70e2a0f0439b88ad06121d64ab986ab16b9279e5a48b8f161656b43578b32924f1e8445c8585036e2e845a287150e121cdc45683092ae62d8a45cc76f00e9223e59c836316952236b0e8f1490eb3e44b158d769037107481e47b78e7204c444747a18eca01d2363c5d307f2195c24b431fac2a3c52045cd771f4e58ac2808f9080eb01d40db808a85b716142e9853e82170e2c6ae40cb8e5244fa04fc65905b62bf2045c0b30116169452f8a5d013e3eb410981452b3e21ea04fc0b30116169475e831f1ea2161404f87db1e25027e75e809f0166022c2058727016605842e985850116169475e831f00ea35d41bb8763229a13bc16d89930cb222b445788b5272e20fc33487a1113a150c37281310926398406584cb02163e9403095a32839027e059808b0b4a0c7c7a88fb92d16027a18fc7091a7e3eb204fc74f2802231c42f88c50cd21fec38a818f011601d4059809f1f5a16146fe409f8e9e500446386f729423c4c465825b10be1c540c78145016e35d41bb87370aae06940658e6081173af404580751f1e13a404f8fad0ba60fe438484970cae497204fcdad0165022e7dc8f8f0b1e02cc7a8968b0e9e500446286691b5a3eb42e9960c80eb027c5a1809f00ea2d3c5b883690e2e0c7c5c88829115a1f74a508b6080eb027c5a180b302c2027c03a840b16c2027c582831f17221c245b883730ba6161403a80b30766022c098854329da215433487b5115e0fb411387348117169447a88f32b3e060c045887a863f02cc03a85a51a7d01d603a809f016636b45b8831f06e62d0a24bc58f13cd0c7e5a18b7d172258043b18b98813f01d436380b30e5a121c18f809f1a6e023c43a85a50286353477084971aba0df46e482cb0f6e12c475647b7903622743b187b71de121d60a28d36813f1b1c059831f011e169424b84870e5a102c4fe8e9b06d20ee40ab887910ea050c6a68ee10ec63bc4756818f013e38fa257c18f09aa176cac682d3102a206ca1087bf113a069425795de90eb102c74d8157077221d46e48ead1de2063c0ce958d0b962054a1081a5018e223477080d51c7d21e62d281450426567c20f46c781661cb418f86c71a6e04c424b8373011e21e42c285d30e12520c2a1855d0cd222bc3b188a70ba6150c42a87b5109650840c783b3034a0fb40638926914f35a44c98f7c90f302cc243831f011e1cb43638d37028a16940a18d4d092e40147bb8d9306e6389416584b1103622743b190170f6f196426a965a8d8f125c1b980b3063e023c2d28487081621e43db81310286353445385850ba61c24a4185430ab21c5c42588550cd23ccc41f87b5115e1cd4238843f0ec63cf426a86c707d9229e04785a51a9a102c79b90051eee1ff406a8e7c8f6f02cc24b831f081621e41b9808f0b4a1cb40c1887521b610fc0a685850ba61c243db88a70e2e20a445688b90fba1ed43cd8de92b1a3df2453c5a5011e060c0a6840b087e34d4acf8687144628946ed8f031e7a063cac6819d034a205c9f880c70cd2045c29f804701e921e61b985a50e5a051410988792b3e21d40a6843f083e28f451189a9155e1e6c63d958c883f152c1f888a6863f125c059841f02620514b1d831f1d963ba41fc85d30a8219a44578bf71aba0df432e873b0ab24f9c9e44bf78166107c0a2831f1dd2174cb1d81311d960fe42a08669115e212c41f84872aca050c09e849717ee3a6c38b836907064f7a5fbc08d1d9627f424395a51c7e2fdc0f48ee108e210742688c64863f0c7c24b83730166107c0a2963b026245642e987090a8619a44578735296a1d8c6cd962b1fb5456618f84970166107c0a293a2863f125c1b980b3083e0514b1d8131063e4564a4187170ec64dd28accfd51e6e38941dc871706e645641c18763202d456645c87b507da0ae473e431f8166023424b8373090e107c0a28143082658ec09e81310e5a058439395a50716571c5fb93f70ba61c242a188550cd21fd4457873522b229ec21682ef063d456624383f923021d8c223915927a64e4a9fbcaa11faa) (ReplayFast.packedGroup 6 0x1ce63c487348e5f100ca6047078e0e3f1c32e8d8a8e0f196432b8d7c8e0b0ef416383ec8dff0b1c1628b448d8f13ec2f646b18b4217b2354c58b28f51a96297871702ae206a328c6e3281212da298c53109c613d4624453195a2136c56a44af8a2a5912228c55728c503d620d80f485ef155c4ba41278cae163c42f85310ab20e0a068c4e70d8d02ce09895be80eb0da41b9837f1801002605980750b4234fc031800900ea3aec7a787650ede3ecc7d78715079a03447c6858f01a7195c3ce40d1a80e562c5b78a651f45022e1bb89e280c7002405980750b4217b426788b900c6049c3b2808b1a7e51f4069850905ee114406884af1dde3b246f88ede895f055ca5094b70fba1ac47ec40d19ef603447ae44519e763c746f88f3085ef1bfc80f40d3816601d42d0800900c6049c0458d3f0eca22e40cf80d2811702cc03a85a11a7e022a0d0c1b711bd022e05980752b16501c2d085ed0012018c3b288b9099e067ca3e808b0342055c25781b72b3a52dc5af41a19e763cc45a683c114c1049e1b483731b5a3a6204fc3b307723a3a045c19f2b29018e00480b300ea16846d6808b016601d43b285a1013e36b445c8009033e018cad280d3ab2a564c2c781b72cde2e5a031c0b300ea1d942d08161013e36b445c80090bda133c32884510e0a1424755872f01a6366416c806281a7163cb2e80d19be23dca031c58f1b32402c5548aad1ef611c420e818f07660fb440a8819107e217c8b184b325ce1cd46a180d30342034435286a90e0e1c04030806327c2060c17b8131024d1cbe2288fcb1afe3f6423882d90e791c160db8b9716f6163cb3746518eca407c6ca8fd70b1e597a045c37301165694257c1b71681114632b964a813f02cc0b088b9001201d42d085ed099e501cac5840b2b72022c04f81b716062e2c23a8b92813f01d43b280092b35022e1be83731ab5002600487a1016601d42d085ed011657c445c809f111a12bc32887051d223ad41e994ff1d463ae428484510e5d1c161b195f51e1519463d08009011622e404f84af111a57c42c288590e9e0f34b2e87550cae231c0a98eb4895f57c476195f51f29027e03a87a11172002404595f1280e562c04f831f111e12bc39c83631e1e54c453244af9d860d8c78c409f816601d4ac594070f4222e4004808b2be216142d084af0e5e1ce404f8709290a20a40498131115e060c334870505b60fdca61864b2cba3bf43288f4c8e5f2ce45a58157296e2d5a04fc0b300ea22e400485850b4217b42678705013e1cba39ccebf1d223ae4328c3d314c912be03a958b280e1e84004808b1d863c645bb8fab019a1ff47ab408b801202cc03a85a10bda0584045835b030a06240988061095e146cad2851f0e7112be059807502c21684045835b031201840c281310012174c2c288b90ca212bc49395b71d6a1c242a1884b061258447a44927826200242e985851f2251fc42583092c223d4a39cc53b2b6e1ce2257c0090f423b0c2578b768ca322e405980750b42022c00487a10bda133cac5840b0ca21ce43db809f16720ddc58047b79ae20ddc75c47399d7e0ddc6bb46519d860ddc6bd453b9d6a0ddc6b6408b8012161405980750b4217b429d808b0a361424ad2851f0ca2249c382408b8a761c5405981610012161403a85a10bda133c243876f0f6e14942548739026206141c5808b10b2249eb2e88758cb2195c6b648599e925804751408b9d7e1c2404547398b0a520c75f87391d691ede03a80b30b4217b4004853b0ede1614267958b08161c14397809f1602599c5ab409f8d561c542c28a65079a3a8c6b28709013d1cbe7a696671ae11c1638a85d30a5e176c75f8fa71ea620a4238818f10b114ee00487a1016601d42d085ed1d861c242578b770a36569428f8f952c0221d2257c7090f4200242e98585016601d42d085ed099e12bc7de86c71f2a562c2058fab1af611c44c988af106e126400144af8a32141c7ca8fab07f224acb4682da88eb11c416c86590e79115e0db8b50854306dc5aa416f836e2e82004c7a1016601d42d085ed099e05bc1be836906e6115c00482a11d2611d4284851f1d2e37c474e447582de0da41b987a106fa115c1508e93016601d42d085ed0012121c3b78b350a4a3a742288e8e854302cc03a85a10bda1e840b7837d06d20dcc22b8009099e0a8428495a50a3e35646af8df11aa90a86059807502de0d6c2d08161031201840c281310f420df41b4837308ae1dbc15095b7036e2cea150c37315f900261ad84cf0b4205b46b18ea11da2282c50795a502c22d240c2818902620184adb82a11df21cbc28380091dcd115e03a80b3280e1dbcac584570e2a0f0423a840b166a3a745328e9688eb356457f8a651abd115e6b1840b1d4105be2c280b300ea16842f684cf124e142428f84af08ae1c2423a816f1be2195cb2e8ea882df02cc03a85a10bda249c28d8509095e115c38485d30a5e3b1c238816f1d4911d62e9852f1dc611c40b78eae88af12bc1e08715016601d43d085a10bda249c28f85090a36115c2c284cf08ea1b1c5c744af816601d43d085a10bda249c28f85090a36115c2c2853b0a5e176c38284af2c02195c3db8ea11dce053438b881a895f161429d852f1fa63c9438b83b902ae38342579602924f161403a89270e12279c5fb876f15fa06dc5824bf7924e)) (q (ReplayFast.packedGroup 6 0x45c62f84cf1afd360623c8c5f09b635feb058bf8881f06742a7868b032a064ca64840f0aca15a4013820300bd1e860dd80090eca1e826bec58f18ba30a4b368c589ad31d946074d67ac0e2fec15c8be898af30c41698bda97a71d9463749958eca30ba453c3b91329114617c876f114e0dcc22881bb0c5e018a4bed64d1051229e0dd845105f21dbc3b18dad001218bc03188a71ed518be28b885288a30be4171876f021610d40d981bb125a24a400487a10a2e1ec445c811f094e07b423e80432a7601ecafb8c0f18ce105c384862f29d5018e0318ed685f30be4228810b17a625f25e3c3731aad25f60dd897d06e63574a868d6692fb06ec2c784350012315c1d9897d178e5434383965d1b1d25f63b28d9b12fa25fc6c486570e7a57e46c98a891ab92f1e2c78d9b0cae2f1a6b3c0091aad315e6b4950d1acd2f4e17c84510216163c0cf876f0376575c4bf80091ad2362439e8d930ec635746cf8bcd86e635fa5e3cd692cba367a17ccbcd05f211440dd837d021619742c7800917a61c541e0965d0e7622b41848759178e54342d08f6d0bda1aac2848f6697a706ec004837d17a654345e78edd200236b462b8ff697a706ec004837d033e4094b458ffd156e2ae477a873d18ae574a5e7c3b3078200247b84bcd88a21dbc17c837d021619742c781bb2d1636b45e68bcf2cba406c5448ef4979f1dbc5e18eac979b1dbc1be82cb1c5e59746f4443f8e2a454a17cc763021610d4396868103761d941be865d033e0be41ca843f07b64e32382c00915622abc7788ff91e7a1cf405c901685f311440dd8009021610d439686810eca0df432e8705178e0be416c8bcd179e0b9c9a9875d17a60cdc9a58d8506260c549559269180f0104a1f4bd39c7e0b9c6e4936d04ce1abc9868ee103da24aa5e7c1bb1dae36b46c04bcd85ce4d6a17cc76506fa2ac45578ef11ff21cf480b870905f21ce25e3c37d0cba28fc7568a3d1ed63df439e82d917873ddc544c7090e711c160dd967e8ca3107426d865088a3042c2c7843508a21c143b781b315122f3c5e98bc7178607f4b2e4a898366042c382845106fa19743b785e50b1e41ac0048a890e2a597439d8c31185222b43868515061215943ac86a30d56460c6154a8986fa19743b78c7718ba0b64386859518da1ce43848c148e0b1144085858f036606ec6398bcd0cba0df4b2e8c2e88a31d94085876308a11206b308c2888a310d4396868103fa0e7422881b303762f3463782d905ce4d4a228c6570cba06cc5e741fd86e60df41bf8bc08217301c08585a103fa501c3b2950d0bca56946c580091eb23f2478d818f27b63b120fec10b180e1684a03876f0eca54342f280091a7e3d647e18d7d0e0e3f242c2837d2cb902e638b80b92941042e6038451011e05b40dd80090e0a07f4085968b09023ab47b58f811eee531c38a82b70f1220a2240c1bb2d1600240c78481114e1444a638117056e031c1f6881510325084184885f034a57442ae8828914f3ff47f88715096355cc3e78828890306ec004819f10b23b5cab994c7119a0adc3da84b0821706ec00481fd0e0a023c453818f0766042c6d18a890a22531c08b82b7018e0fb43fe881510323cdca10885f09012a267f88f290fb7161438487da83fb21e40a281fd1511368e3968705011e588420581450ec64f446c0cd891ff23fc462bc7091b09042e0dd88a70766063c3828009011e067caec8ed710f21444a638ee9022e0adc2c280c70962205440c942110be06940a6855d02ae124439d8e9b021619649ef48a78e0a00240478a3d1d5a3dac43c94c71eee0adc2c28709114e3c0c21f8c4f8f121aea453c72d1d5a28f443c8f770e1216142889621081604c43b188a7115e19a40f183f7094d1c161ad836906e6313a2a4c3c12af5114660381bb14f629e47af8c570e7a58ec7ea8ecb06e61c2422885491fbd114653c8a7b18ae1cf47ea8ecb0e120dcc1d9818f1cd21d8c7ed8d850e0a360440a8819011a508442f8451034a031c06a811709fe3f326ccd4132b9936560ce85cb0f61362e1d983c11ec9315e0048fc4980f315ca0381b3184e06cc62b9407180e58242f28d8b0012311a6c5d4070e1a15fc2ca87651896314c6bfc7090a931c542a495729abf09542354c578376357c0d98c2f031e2fe4b3f800918ae303cb3b8d7f1b160fb440a88192842217c22881a5018e03549f48c5e9b170adc15f94c701222f326c2c2d90cb21ce26bfc7090d0a319a6b1c65905b21b8a6afc1bb036631326add40b10d935661ad873a9aab1074268844a98f7502c6a1488b9d6a354c4458e9098cb136c624c41d17ef03545834b8f914603b2583c6af0ca12c16063906095fb00247ce48c389fe230a56ac3c91ccd2ab632b865d1aed25ce0da8c388e67231c42f873290a702344b9453f8be2214c2f4853f099e37ea40dc37710352aa69748287051a4c12459c41d116529962e593f1081e1282530ca2d145e3d2c6b288b91ea5283e3fd8669075616c42a1488b8b1e222a505c5150445279ea08827293c7145c2534995877a391a45cc517117125d623c892b89fe128a493c0631dfd0b5e16b95fb2bf22c1a45cc2e3033a532408f408989a2022242ccedd2a823bd4a868c149037197439a44038806152a3d0c1bb0366315a39ed4fd0b3605142a581950326103c01388351329) (q (ReplayFast.packedGroup 6 0x192408b93e51f5510062ed8ec31d463aec38a818f079a1d3c2979401118e232c3d1825b083a06945828eb887d73e547a48eb51f1a1c541e6874f06f225f2109c063042606d4b458f511f723eb43a787152802231c42f8ebd06f220a2109c59300c606d475e8f511f721e7432586570e5e3e3a099c0630266311461c871500121744275858b07d504ce0318451280e04cc7c48fa10cae3d2c03185930f3a3ada08dc07b00d6018c1098401188a3104612876f05c6145c3d883cd0e9e30fc08f811b08de11e4a008091018e30ec4648c370f8a5422200c0630bb6053c2c984010ede501c28a870d1f7a3d4c7c882230aca1c540c783cd0e9e3ebca00852f118e232c3d1825b083a06945828fa68803164c0a78063124e06d475e8a5d1f6a5a2c7a88fb906f222e417185170e9e04c408f84012801084e03d806b00c6084c17c840f05c611446228c39092e55e461b44978ba21c54031858b09ca0faeb078c248427018c4ca407b80d60fac3b280630426000c2f0886d123a246c61f8c05184a162c03d8c370a220244a63811717e60adc06383c904ce1ff460b8727092e30f438487071876137c35785bd05661fa443947078b9e10a423c91830a7e1a8c3f382b2892f1444299859700aa1c1a03dc0630cae13c403d8c3d0b9e1c24a0d849702620fdc06fc19d0b96129203dc65700c6000c2f0807b09fe30ec5e98bf280f7246c48e870700f6045c08f8bf301be0adc6248c3a90db018c1098003029e21b42888091298e045c15b80c7036a3d44b3f8e61031e069413387bb0fca0acc35186af1f4a10a48c1486d8b26018c109800310da0de40da8f8f0cae2f3c7d681370e121cd445788b70cd200dc0f1965307ee110c3248bf4979f000c2f08bcf099e13fc5facfa51cc22f4e15e8c48979f297452f870700f6045c08f8e6101be0adc6328fa490db06d475e42138eca018c207858b08a2301461c84eb29ba219c434886d0fba20fc334889d17ea30dc0488213187a1c2416d83f700061a5c5e9864b179e119a5e9cbd30dc9084e61c8c05184a528460b8213179f14145e78c3a84271c9c10985970a6630e448d891d17e6132c79c8c3a97eb018c20784511872195c00185d10d2e55bc5e9c2bd17e52f3e2658bf288a3018c2284bc59d6e3ae42e8869720812f0e27884eb1f1129963fd83aa924f557453347078a662994a29819c8d4f13647d344b189ca3962213c6a7084d0be68a68f9c80d7249c03186cb05f21794a0380090eca1c1c28a870d044615fc0358d531af635940698d6c80d71b2c39686810cb212c41c0872d073a176c0a78afd2cba3ecc7618f95026e01ac93b8d4723092bf67518f571e923d3c38a8137293d1c1e7c487071d6e3e842c789938f3a3d2a258cc4517ea301217cc06307021cb41ce86cb15fa000c2588ebd187e35d40ee85930cb20be47d681370e120c84a2d89928963000c1c0872d073a1b2c2c581b5178a3014258865905f230f438485cf13264e5c45b83f70be219242de84df18750be617c86850d010be617c92be95fb018c207858b036a2f1461c86590ba213ac557c5e910da22740018a89859e596a4cac5e50ede2bf2493c06307021cb41ce83eb124e1c143b79407188235dc7de8f910b261974b2e8f52924f018c0da8c4500c63094001818f079a1d3ca0088c50ff60eac1338bf28e0b018c7da8d751d7a103c28b87b1094e07b4001943d03ba4704960828725250e061c08bc506ee30121c0c3790702354a258cbc503ba30121f5c76500c60faa228c1b5081f00247cd43eb8ec631040da8fb485f350fca1e81490a9d054e45581e882170b1c697406385f2103c228810b03760024031836906e60fac4ca950d12ea3bc47708657083a136c5fb8e3e80c706ec207845105f2042c39680630962054c32b87052a1a1dca382c0090b1e1c142d095a50bda34fc28489270f3a3cbc05c8ff6924f163c2ed89271ed21a947b347059ffa59747b54153837600240cf87052a1a3df48128ab1155e55cc38a873d118e054caea4705979e3fe48008f6d0b42063c9ed95a51e5512c603181bb081e114417c810b0b1e1d9425887050cae59fc5e18c571b5a2a2479b8bd31bb5315e32b838b0ef210c44ba87390e1239f480284db2c152f0e51e8a3f1bd21cf41698bc28e0b06ec0cf8f7d15622abc715818f07661c1439e82632baa04c474184310e12099c1f68a0f102d12c60048ff91ed6195c1d984b095131c5ca508775070512c66d68e711fe20b1c54440638376002417c840f011a05b4228810b0b1e067c031885909625434778966d1d5912c62c78ed90cae12c2031c7651de2018c756818f07663724ac688151032508442f83830aba06940638e3f022e035427f8ee0932b3b5c74a87a18b425692258cea72cba3b72207c45105f2042c207837307ce06ec0d98d69182a300c5eb818f2ae61d3c46287fb0756099c5f7440f837606cc20780090962195c2c7906b1afa1e8428a8223132a597460a8c6d17da2f4e38482d30e7126566168c0318ae2a223d0cc2f18e61e7460744b198ee304462c8c6f0e2a14541118c31096231a2207c1b303762f4c4ca85e10f421d940dd81b3181e54ec494892d0766063c32b858f05a6563439c881510321c24a1087dd10be319ca50873b0a6630742ae81a5018e103c0a481411b0217340ca94c903d2) (ReplayFast.packedGroup 6 0x4de402bc03700f618bc03d8517093e015401b80630e5a067c0c58395030204c408f8117094e128c1fb943d08f211f407686f10032057c02b813f042a35cc6a98d7109b2506a0c5c07b0a2e127c02a858f086a00dc031819f022e129c25183f7287a171c2e1847908fa11ec076800b0032016402b818b082e18ac3b182151ae635c46bd85cf09b21c54b078d64842b197410a84d90bce3ae47d187b70e124e5a10ad1932592085497d418b82c2166c206857d0e4a062a09cc4db17a503d632b956e811729944624055806e01eca86806301ea0fac02a8ebd1e263eb41b180b91ea101562c583eb00f6022c28880370b4a023c02a80f500c61cb4a6382b7022e000c0638403026210142e7840f0272506c38484df0a8619a44578d3b1dfa392478783c904ce1c1a09cc52f0bb63a44751813902ae1c5c0c793d70349103e78a8ebf0ffa3d4a202cebb1e221ff47a744038b4a023c3438d391a6a357a1f5c037011601ec02a808f08164f420f4ca5913ca25e41f58a62811703d40318f8d01163c2c75a836301723d22045c06300aa3e4407a8f8d006e01eca868f8f1d6a022c098941b12ea137c7c5408b8e1254347c785cf0b16098c0ce8d6d0b96022c29f88b680ab01ec01b872d033e100c0f485a5011e145c31787b10a1e0e542e385c308f2045c08d805501d9100e07a803700f6067c0b081e9011e16940c18517093e1ec428785c70b8611e423d84a7022e1014076801910ee0154335963683d301ec01b862f00c600dc03d950d1f1e03d47c685cf0b161d8c7ca87151d6a14ec38494790262365207ac03700f6100c01b807b00c6293c526873c80f700dc03185db00f61a2c07a858f03d23e6c7cc85a10eca1dbc2f6852f1f423e7426785090e2a3e5c20e86ab2c0a499a068c70901a103d603d806301ea501c0048f8883d301ec0044153858634ba06dc42f0af901ee031868b00f6036c0a98f0d1f320d8c397415381b601ec34585e501ea162c03184e50ba2589c2f48f1110ce1f7445c40db80f61a2c2f280f5086a162c01b80630bb63adc75d8e9109ca1744297899102ae1c5c2f4813110ce21ac3df885f083a222c75c808d07f60d6c1c1888d05c6519a03dc68b0bca03d401b806300f6036c5298a511f3207a47d0840f1ade569413185650262050c09e941b099e13640a98f96881f162c32e899283d31c24207881b1ade098c098941b09e207a2207c5cf116e17c43b481e98ec63e7206dc58b0ba2179407a84e500c600dc345807b2c4e036c7d987150911036e2c585d10bca03d427285e910ce20fc3458063006e01ecb138a5914b61d8c7d7840f1ae656941318143027a397c2658fa303d2036c6cc440fac4e3ebc32b858b0ba21394557407b8b163adc75d84e50ba226441fc85e9026221ac131885f22c6354c32e844900f6113a07ac06301ea103a21cc6ab1b7e4b9a16dd3e3034903d607a82db0e5a00dc34584390ee6023c28e88530b4a0e5469c81890af21f4c241c04308c910e634580370b4a023c2c5806302c212440c1835b026210e47d08eb71f321c54a4844398d16174401b808f0b4a05840c1813109220d6c2c580630286353421c84830e2a52147d184d30913583c7a744839f663eac269941a887317442c580631d863ae438a84d32c1e3a8a17cc5d12c710b6e0318eb51f2a0b6c17c8f0b02ae52dc7a442db8e2a018c7c485d11d6a00dc2ed808d0a7636b47c6870910521aa4457866905b63d24244818f0e9e34ca17cc0631f12174401b868b1f1a0be424b843885f3018c75a803705f20d6c29d81810262506c20fc4cf10a50be638a8829115a0c247a48dff1cb103d6031840f00c600dc07a808f1f1217440468a4d00f2020c3b1841f087103d601b806301ea3e2475b87630906125c786836305f23e64397c0b91e95120e03187631f3a00dc2d28eb714a21cb46b78d3902620fac43c8f9887d7162c2e78709109e022a17cca5110f103d601b80630ec60fac24b868b0e5e00dc2d285d10b16178403185db05f213ac2f4886710d221ac3ee866910be20dc098886d02ae1c5c4be941b01ea27944f4864b028604f439d839906b6046c0c4856f02be030c9f8848292fb3aec45cd4a11e9d03d6297854101ea1efa436ce9128363c4241bc58b0ba213ac2f4886b10be21a441b88670fba00dc031872d07f656fc1ad886d0e2e1cec32594c307ee00dc2d2858b0e2e1cec325913300c6000c5e294a110523d3a436c86b10be21a43348e911e221c2416d94d70e691cbe75a8f0b1f223e3438b83630e1245ca345c037028a00dc2cd868a892f102cad282631d6a3e442cd81311786506c7c64451828a06021f5c7630ba2018c1f5843900c60be42c585d109d617a4433883f0e5a00dc2d28d390262018c228941b0286353475c84cb1c6d114601b85a500c6050c6a68fa30996397a21cc58b1d6a35b47c88f8d17861c242f482410115100626786a887d700dc109c72d0b36051469c41759f725a2ca208f5082671d3c21f411b8ace466203dc0610ab235640c0406b82ea563a01bc06b00c601ec08d8133006e31146128213280e1c3461b857f01a63012109c6cb2d2500de03185db029e164c10994070a2a1c34111856507d6195c200837915fa59747d98709026e1cd421c88ad115e22dc2ac883f0cd200dc2a181e32ca616bc1fb844300c2)))) (q (q (ReplayFast.packedGroup 6 0x64428a819d29f2047c3b782e69ad70bac5e881c11af10bae6b58d9d05d636246448d811af136266b58d9d037635e26bec71902ae35d60c7874f05e2200a6b8c309107e1aac44a81a30a7535ae2d082eb0eca1dbc6d285ed1b4235e426785091ae2364464486ab078235aa6b8c5a113062604175881f0bd90bae4c18981161235e46b881c3036e36446ce8c89250e17742d08765032205746be83ad0ede17b46d280c71b42133c16e86ab112a20541f6835b04de062409e8143009e009c17586c5015e438c2e64d719aea35c26b5cd6b1b1a362423884b5011203346c194071611362641f889717fe0ab26b5c6931b0610746b5874f0eae23243e284b7019a2c24a8681b317a136064c1898103822f446bfc191115206726bdc66917ed35d66ba8d7d161224ac6ce81c11af535f60de8d7b880e2f426bac9831302038407280e3161206f45e8846d832211b26b9c15f01ba06a26b8c1b7191135b60a293fc9ad31354ad84d5f866e0e626adcb6b15e206ec5c24d59ab06351e0de81b315c534eeadd8cbf167206e475e4d39981e2b240e18c04987f000c0de81c1163d2ede5db8bad2a7a30fa21cc4d50871325626a95b2990b0e6420c812f0305319e355889498bf1c24642478b8b1651da14bc297057e0b2c6db45f58fbe1e2ca8c85f503a1315e30e84450002543c1fe4c498b0a162c77440ab83120614027803b0155305e01e81f2913f3a6c71f81f71ab9051e2cd8147113d2fde42287a497eb06442f18273070a15bcb284bdd831e055c1e281a497a7012401580f100e12f3e30c8633088e1b643314bc38c3a0bf41fe88250fa115d60018bc3037a2c34a0385751b5d2f161ee93768aeb0dfc38a8383115a0c242ba4bc3800607046db451b8446000c5e18daf0a362c340db81bd191a2f540ae95b89787000c11184cf0b2a369c1b98127118e15d6ab98daa880706040c481430ade15d40af8402960b178caac4895907e0c244bd47378b260dfc39b4489861220fc35984890ea50e4e04d839d07261c843a48894853b013414e81fe95fb492c18a92c2955f06440d64aad83ca374a532c075279d298638c8332932b0efc9b4499387ba22324bec7270ebd25ee25b84b50ab25162495c0e12afd22e62bc81a8911b05740d7488b801e003413b860b060d21b601586190926217622283fc802f0e6418180170c0a0832429cdb90eca36f438a8db1280e36bc4298bd510ba36cc284822300d636d242ec4e72b2236aa429d4071b5e168438285ed0a1236ca427c3b51b5520de0dd80028ffb102c15647bf82c21ede390838f2b8d1c0e31387031be515262a495248f5f1604a4b47a58b0655f2397c5a52b3d1c1e2c78c948e0b13546f846a789c64b32352c08d2a711a2e26e94ce8cdf13443d7416782c6059a335c585291519762ac875a8c2b051469e45e788be1d322edc5cd0a72052a2b2c62d0f6514ee3ac85592ae113f686b85cc892f006c01083f301ce131a109c58b04251226269885c88c71e946028363182d113e1b9837f181111261b9837f182910be17c8b6c88431414ad344058cde1012207c41b278910361e48efc880b19ac30a4403a7e21732197c32f16d213dc7c843eb894a129c23c852886a305841c59516865f13cc2788b728433456c69d8c04842b1c2469d42138b9e10820f4c2dd05a237720c5c47909fa128a0bac67508c504fe2ef83508273209443f40b990ce537203dc2d52bbd015e13382b2806f00dc02b806300f601540418079011a02e4a868ebd027205f46ba83770cba10d43968705000650fc36581dd0d024afa09cd50d14ba297c43d40b98d1600dc02b80790106015403d8063017204e4046813103d22ab421a872d0d0205f403c80610b1e25d4001818b042a0cbc16f847d0946044c09f941b1ae60ddc1679352827f3aec75c85bd1ab6350a09cc4350a2e1ec424f84a708fa105c30082de81731a2c01b8057011a01e4041805500f6018c6ca8aad086a1cb43408975033a000ca1f818b017204e49f88a5b048225ea09cc21912f102e64f289e927e1015e031803700f6543402b805501723ed432b950d000625d473081391f4902e6031803700f6543402b8ebd00aa02e47d68709027e206c3178d74827f00dc03d950d00c622b4184876302e902e603d8063006e543402b8a5d14be1cf202bc0b902621a2c1f5805700aa01ec0318403000625d410940b9827e00dc1fd835b0d160fac107805700aa01ec031819d0b9602e449586570b1e176c20684051e223e8c7a781570e2e1074ad5440d8b1e176c7488eb90d4a3aea202c58f0b9e1c2429f88b725d902e603d848700c63c5475f8faf01722982201c4cf09e2045c063840e87d704fc01b82630262015c02a95a50b3601ec031800312ea062c109c2130cae0cbe75f941b1f5d084e0c5821328363ebc7d181391cbd084e75f8eb9027238da0c5c4f10d4d04fe01b821300c600dc02a8057027e133c197807b09fe062c005800d17ba067c07642418e1216f4120881a865f35dc6b98d530e1216f4a0d886b0262217c0c0835b25d9062e02b818b17b9086652c89e50e120774969418b80f604fc27f84cf00c6015402b8aad086a1cb43408111031604c4197941b1f5e397c10c8fa2865f3afc71b8eb904330b0c624421594b6506c4f4418b806e1cb40cf8d39281e50fc1978218827f) (ReplayFast.packedGroup 6 0x44e4222923e88770efc35987150875074618781d09b4b0dcc38a87092ce5368e04993ee85870b0c35782b49b3f057ca37488987f2160c2e985e9132221ac09891631111366638483792ce5209e32c88268a53149c34285289b2f0ee41d98f069b07195c39c4d6b99820fe46634ca98f4a212c42a883f0f6a12cc0d183ec977f50345df4b9788fa0b7a583c15d035129460678b0685932ce41648e368d171a2c0d24a4d93ca29345348a5114c636b40688a5890071bfc72042f78e2e0ea440182f710152e566658ceb05e233625c9c14303392e460048fba97170b5c00182cd859a35dc16a8b00859b0b341678b7297072bb40048b6a96f747ec07e917496df0dcc1ae8b528c4b02bc07540c5851e031431248a7836e25b207bc8a701ee33441d88ca881ef0ebc1db8caa800b0014415879700dd03ce07b80f322552d7e22280c0969b1784aa74b41832225544a993f080a7057c02948a78766229a447c88f16e92cb6143928e962b44dc07e91a2873f393c65683c51c910c9e1cf82a5064e391a56bc47d0a49264e38a882890a71bcc174484f8d5a1acc70f45759b6e146e427806917aa15d46dd859f0e1a146a2bac76f0aea36e2427c76f109d15d60348bd50eca15d46de484f80d22f543b68dbb10a6146e58681bd000501a6034876d1b7501a628d80691619146e3b7950d10a501a63b780691b5236e42d080030eca36f41dd83690bda146c6d785010d2606dc6d98db1191a325406389928a37146c6da85850cae10fc399c74f1b5501a66dc876d1b761684001884f0d261c3456b8daf161a1ccc03482ac909f36e43b68dbb10a61db46dd87651b7a000c38a851b0e6636d415685850cb20df439d88ad109e4f646d54ad78b4217b4267876d1b761a4c38684fb1b5e2c346d9858f0cae1074226916311361d946de80030d560b7437147338e661d946de4733881636bc2c781610b420e2c0c2813103120184586876f1b720b7428d84f50cae36d4adb8db10bda13ec6d98da70e230dcc14c46b78e2a1cccb084387849650d21a2c6b7162907461c3871103a104e6016861b088a14f41ff81390cc902fe12381ee80b7016c1a280be8c4b189414793c291e320fc18492e70ab21d4a477c2f1229e20221f2cb6f111a2e446c195bd03822b5c1f2928717060eb45a088ef172a162c1b988f1172e2cb41f6881d0be217a42758b4c965b23c45cb8b2d058e2d363b18b929607231446388cd0ff61bdc3da83a5169a0cb2478c88d1722070456b95bd168223bc5ca83730b164a1c1d683e51706360c38a8b5f165a1d3cab9813305f24504466864b171613ac27287b517262dec1f685a52876024c15f8b0291df2234ade8b9103822b5c94383ad07ca2e0c0ae845b1b0623c44778761172e35ac136872316be2cb40a1813d009e1d3c01380e31716579c6cac6b308e25404a854d83911a2e442e88d8295e7156425c488d911a2bcc2f2876d172a0f940048b829b070f945c14b4d85260fb258ec0c71929223658e888d16f52c763b68b950ede2e4c349859d2b162e0c2f68b8b099e1d945cb8d830d56232444e8bff163922363b68b95111a2d343b78b9306d21c5c1c188ad0612360c3b28b969b2710742389446911b1db45ca816903224ddc0b88b2d075a2e5c5af9573119a1ed44468ad706fe0fb4163876f172522365af876d172a06440b88b972ae623343da88c710be1c540b49377075a1dbc5a08b9306e622326c6c2c7293522361c183ed16f60b646c640ab8b4202ac446405d80ba0822055c0ab03550bfe1c882fe9b2322544334d6b972235ac3a881bb15e636261ee92869aa305a49bb43e59aa22e5c1f28b950e2a2c746c48b9316de0b4c6c88ad71b2656f494383ad16820dcc1f68815061226545964d938e2a1a4c2d08b7b0bda163c32b84cf09f62e2c35582990dc60f9cb3588969b2335445cb83e5172a1c546c48b9316de0dfc0e08b910d262dec1c188ad0612360eab98b5e87cb2dbc1f28ad70382360a1f2cd51172e36245c98b6f163a23c4477876d16be2d041da8cd7169a05843908d912b1a56f41b78b03071e116c2d3818907ca024c03e82df0bce038c29488389b2320541848df51659335e1da835d19ae20226c6c40b160501fe0af807f27dd362658e8d51172e2d7c5a08b6f076a1dac6c48b949b1708a44044d8986e655cc46687b507da0ae45964d838eda2e426a8cb6f165a35446c18b2d16de2c7415c8b5f29ca099c3b1875d05d24c1a6c1c3b116bd36063ae90d29ad7070456b4d5196de1d946a894692b7935466a88b6f0eca2cb43b18b93058e35ac3af8b5f0bc22d341ed81910b9a14e429b830516820bc417490cc9ad717842b685cd032256f26a8c76316be11e45c58b2d17261abc23e847b04ee2e4c5b78b2d058e2c741748267262104ce1e5813299131d74362462b8c56105a584d53f16e1026600a800d0131074637c81d093070c942fa49818b4a2044013807f08c90bae1758bd113022c240de8d78930335ac6ce82eb17a235e40d98c89280e24ac6c18d911b0236346c48da1130202243578d50930335ac6ce82eb17a235e4a0381b319120e840c8898313020674a7c81311b0236346c18841109219a43da87a51b2e0524afb8d61032e03641b883ad022a0adc1f64d899ad61dbc6ce4d819ad636741758bd11af206cc64494070742)) (q (ReplayFast.packedGroup 6 0x4a1c1d685bd05861c744dd82ff15fd26ee43987b510d30afc164c36507d90b0e2c093fd0262173c2de88690cd215041fb88df060222a41608b351302057422d8b470e2e0da43c5864b01022bfc1ca952d03ee01fc8568c828103169404980808583173c2c093fd1152237c430813109c216f443486690a820fdc0e182c305820b246a98ebf01261d9c4dd42c391be0c040ae9287075a116c063886109c216f40e18e910b024ff409885cf10d219a42a083f71152106416189bb02fa013c0498c832a5a0b946db42c38e3a0b0c17f8d528587219c3f181f705861d9c75f49bb82ba4fbc1ad88df06023a442d293fd1d820e5438b878b0c960206040846911c315ac64148df91be3b0c0e188e093034ff44f289e911522ce2470d3fd142228344548b4891bf21849fe814502ba116c06388df11c2138475d8e370d6625de6c885bc91c3237c4f288df11c24ff44f488a891c32ce446fc861056a26ec26784df09a613844f689810b02173c46f8a092aae238246fc75101c6057430481d503a6183c46f89ef14061244047862f06b626e436489770d6634c432586730876281a504c98127fa04c40ae845b018e4a1c1d688a9164e2cf4359883907ee1504425883f06121d5c3ac89f98b722bca4ddc861056a057422d80c7038626042de8867112a1acc59389b91376588c71c4981a7fa05144fc89f711520f92430d3fd01c6218241cc13d028620e44c049f38722062215ac0e3056a4ff4430c9f513e622a44308b3e93e31c64a6242b593e213649fe814502ba116c0639287075a0ad409585bd0b6216bc77795090f8a38f4464950a856b27c49fe815d08b6031c94383ad10ce20fc18495090b722944504950b1422283445482b494134a1c0ae845b13e2031c433883f083a136425b8309075a39144f0957114121dac7204a51818e219c41f95090b720c241d68e372a163b0a4f8c4d9083a4ff40a2815d08b6031c4f88ebb1c6e16f4433883f096e1abc3b18ebe93e3556c18084d927fa05140ae845b018e4a1c1d689f1115226e44ee89df13ee261c2de82b904ce219c43987e3100e1ed415883a5064a0fb24f8d3fd028a01a40ae845b018e1d8c26c841d13e2070cae08b270b7a1abca184a099c861acc77d49f183862d124f6c9ed13d613846bf8b3a93c3162c26c89e12a1220fc3e28867119217a42d8940093c3162c38a85b90b5e4502430c1c31d71207e0e18b2690070afc71f47818ea2362237fc1c316751a7e15c8056856b070c5a4410b8b4a0d6c1b28189012625da071c15d08b60384085806901c627f446f81c313c9042e0348a0111c2070c4f440e382ba038c22d40698eca1ac40348a11141a042c77384fb0a0211b2085c0690eca16843b78ef90d622844506881f1692057422d80c702161a4c76e8e450f021a5c6e7410b80d21d9476185a10ede3be43588a11141a207c5a482dd0eda3bec2678ed1294e10745288e4480d31ac4034810b0d3e1b8427d82b51dbd1b862d08d3e8d3f042c0348dad13f227dc236410b80d21db437f86b102ba116c0639287075a1dbc349958b2b723bac76a8c951dbd01a63b686ff0d62133c0ae845b018e042c3b794070d26562c0348ed91da62cf43558895112e209c6ab840b0d3d01a60ae876d0216562c3b786ff0e2a116c0639287075a1b840348a091dc63ae44ca8e3a8dc3280c64a89f280d3057422d85a10eda1bfc38a810b0ba61b844628669280e562c23b876f0b0a1ac40c885e30d3e102c9ff80eb001a02bc43d85cd026201a487085410926415a370c8c710be231433485850e5e013c03f805902620d6c2a0945f0e751a7e3b28d8888ef116c00d802101d5042e3b686ff0d62042c27d89e127fa2314098866919b211b44f88bf713d9042e3b686ff0d62133c94383ad0ede0ad47638ee31d72195c0858e3a856b1dbc3b686ff0d62133c3b2815d08b6031c94383ad141223243e287e5113a200c64a86ab096e12d420e842508ee3ad47628d632a1a2cec16e86e10dc6186406383ad1d4a38e41ee82b505660c8c95e82670fa2218434f4803a50e1db437f876f141223243e286b1099e057422d80c71d9a107440184b694131c541d687590d56200e3598e408dff1ac4267815d08b6031c94383ad0ede3bdc40186932b163b6c77284710d561bfc25a48038ede3bdc5038a090d62133c0ae845b018e4a1c1d68ecf08da13ec77286ab083a12dc37fc7c511921d5c3a78eb088db1ac42d0881f0ede057422d852501c7367c071846c80d301a44018ebe80d30b2416986ff00d136de86790cd064a42aa66cc4fb0a0227bc3d289ea93c3057422d80e31b3e1ac4283876527fa050c09e89e1004e28344f28a031372307e38a899493c328444f4957313c12fde0c88bf696a3212c41f80889453137421b4a27877e0be222bcdb7183e33645138a291afe115c79e8b511e29320e0ae845b0322178c6414db788ae36f479e4c1f88ae36dc79e44579d3a115c3b28f4488af3c143b68f431e2a115c60f8371076a55cc46687b507da377415c8e4c88af1d9422b8d8919b1115e78a876d1e86018c22b4dbd983e070478a468f8d1e12125a8c1c316a136e62d1941c9b2b17442698d948187030c0c44db783763c526dad2bb25e208449a840ab82ba02aa42ec61d10b936ce99d82a725f907fe0ff95130cc136be38a87589b4f) (q (ReplayFast.packedGroup 6 0x154c21186530d2a116c5578169075a2f641b486bb14c22244198400791c21a4c2ce80030bca501cac585ed099e1db43b281bd000d0a764ca8574800f2c6458d8b23164a002438a86ab15c6001c18488950eb2031c1d68aae800f2c9438a800306fe2054456889711421cdc003874f1625001e329864d00062c943558d6315c61c5423888d911aa3faca3988c71192156c21286f70f8a52b4063845b155e05a41d68b1106660cc437c80070db60fb2003c6ab08e25614163829d0fa21f5442d879f000e1a32470c76f00062fa4a0381bd1641237e254884f0d5e38ca158c0cd0561227e0db80028cab32846518657192d0036006865490ef1dbc65047998f322ab203bc58307f2134420e807690d311ec3d848618fba4f721e8c3d1078e36aa42ec6050e520c1c1a9415b811e124403f818102b6537a424c1c117d120e60e08bea903f00c442e48118076052a401c04308251fb60e080028e1f11bc23887b11c251bfe38c8157077235d234ec69d09b2455a34ece0709a6380234cc1c11b91141e70a85071c1d1a2e0e08bec8ce72fb40da8ca481af06cc651404d854e0134a1180d70f3e1f520ffc633043e013415381fe8cdb18c4331887d0fbe0aa417e429f839e029c024829e8bd7088431984450062188c5e182fd0d2e545201cc0390d39149e09189828a1f012c31982210401135e3f68698896b595ca0f819c895718cca8c442b8cca52bc03943d38a7a00e409186f9062a1c3a15ac08d05690b0e16180371a290cae1618d15036e00dc5c442c386563174161832b18ba0dfc73a83d31ffa24aca03876f1fde3f2480084db0cae582c7b843d38656070462e432b95262a441e98ffd250e3b741b981c3171222a41ee832b04c6363a1e9c5a10bda133c3b7900102ba2a4c54892870dc211b476e8ff70a0239d47f786af2b5a363c6d1838b07b90cae0b48d6d08b63fdc73a82bf250e0eb45498a9107da070c40e8b890be2588c07085bd1f9213647f742c3837a2e22065cebd01963bc475683011dea05a41da82c311921f9471f82c706550d9620e832886573bd47788e3f0d5a116c063832b05650b0e0658ef106023bd47568df51c7d0b06afb8d3c81973ab41808ef502d235441d68ebd1c7e0b041c28081181e0e8422d819101c23b8416180cb1de655cc1bf88cd0f6a0fb415c8dc885871acc4fe8a010a3a145c765819d1dae04c4afb82c31dd1032e18082c102d23af422d819107420e142f189fd14020d9433985a307a6047c0438091004e357429c8803019608246ae8dc92aee50fca73930d25b2085c94743d38b4619cc77a8e3f01c23b8435985e3021a0b8c23584671aba15ac215943d041234c49fa86c886cb3544160816908b60384063819107420e141d68ead06023bd43a7819d1dc23b2c20e8ef51c7e1acc4fe8a01026257dc77482c31dae128c237944f09710b0e5a887a485833af45a181bd0102303a15ac5a713e50ac60ab871907a61a2a040c0690216020475e40e3883a137425b4081821601a49fe8a0113fa22a45a1815d08b604f40a1814501c63b841588ecb0102133c27184d71de23b5c15a8ef50a1e169471f8ee113fa03ac408804f00fe11ac1ad864b0ce63bcc624843a856b4ff4034810b140227f404088a91686038c77084e327bd0206085806905623b2c9fe8a0113fa22a45a1815d08b638fc16281451dd2038c7708131250e0eb4161855b0aa615642558ef506023ab474d8365056a02042d985b10b5e1ef406387dd100e20fc19984b505520eaa15ac15d00d2042c22d9287075a038c9fe8131028a3ba416185530ab212ac77a82c110a902060ae806902160ac4765845b250e0eb407193fd026205147748a0113fa22a45a18e3f058a1694161841b0aa615642558ef506023a6c1b284190ab63b840c885e30a820fdc2f582b50fba0ccc44f809301024fbc23286750cda09542938ef108f617346c086af21c50ad60ae80690216116c94383ad01c64ff409881451dd20b0c2a9855909563bd440a82b4895738fc77080c70d6622543ac884b11921f14a5684b51dae16bc237854107ee12921b2c35b06ca4fbc0498d5c8587042c03493fd140227f44548b4302ba116c71f82c501c63b840639287075a0b0c25b88490fd20acc08580690657539c6e442c380d2042c0ae845b018e038c7708e3f0d660b0c77a43298d66514217fcdbf096d0ac603480e302163b849fe8a0113fa22a45a184dd083a057422d8e3f018e4a1c1d68ead05621f1446482ff1dea1acc3a7875685ff042c03493fd02ba116c06380e31dc228044fe841d11522d0c26e82c385622124160c7b5056b01a408583011d364ff450089fd11522d0c71f82c5250e0eb43b08ef306d20fb2158ce3f096e1acc35793df1de9042e9fe82b50586042c75a89eb11521bfa085c2c327fa042c71b89b91152207a085c2c311be0c0443085d527fa05140ae845b018e4a1c1d682c113ca27dc4ef89dd0a5e160408589870572099c1f68815103220743f188070be20ac415983a50b7a12ac19583290f450b0eaad88de85834ff40a2806911520b04ae08eba85834ff445488df060221840989287075a16042e782c113022cd416184cf09be134c5a28b3d10720fdc2a088550f6a0bfc4348afe85ff4ff42d28145012619d4235887711c10b0e46f830127fa22a41608b351302) (ReplayFast.packedGroup 6 0x500446388c9119a217c3e287b504e238ac7098ddb02d2032c2ba845b2c2e000c1b980c71c3a0fb44c9870f0cde1acc14b8e250972381c0488597081d09c63a79401119617c42c580871bae26744cf816908b6585c00180c71c1e27840e08e012c462f82043d4dd099e134c27280871342268c7019623000607a60e08be2810f0e84b0b80e10af205a40b188ab131626246ea8027010e045a034c1e9064636240348bdb17ae20241e3836305e2000c5818bd483d30c8c00380d79c5e36243f68bec80d3001c0018069038237a2034c151296e1a62003c0d700d207a4138876f0eda1d940038e311c6636245f48dcb02a252dc6f540078eca001c38685691789001e3b687650532001c495876f0bca000c1618365077638d2161c369070622b418485750586265426d8e2285871a3416181df1c450d9671a8e311c4253fc70b42ff8cae10fa138c0d700d207a43b687650532000c3b785dd000e10d41b285a102ba17b439584cf095209c471a8e33136a0da416e8657070611b445a84fb113a388c37186af0a3509c600183bb0b4217b4267815d000e10d43b282990ede116c06382711c6226c423684fb1c42107435582fe84e3000c040835d02ba116c06386e10b4217b42678007086a1dbc21d89ad1c4e11b44c984fb115a387c41f8309083a09c4170443b8876001a254c4cf02ba10d414c88d716462c94590846d08b60da41c184fb018e22b46338b1a86cb1db400180070eca1dbc1b28ac517d62fb45f4843b84ae146a1b2c003037a2c8c5928b2107761be43568b0c85331c6438b8e3483d301a406b80031312262c003876d086a377c2c78299162206f45ec87650d6211b46f0876f099e13ec6ee81e90102376432b871085331db46ef80070ede24ac6ee8dd906ca2f6414c87651bc10a661bf84db0cae163c355829907d21be21b2c76d1bbe001c3b285a12a1a37843828dd680d301a43b680d706ca324401b8dde86cb01a43b7876d000e035c21d80371c6212a45f587650b4254340018e350bda385c1b2850929fe3882254c1b3000510ee001876d19461dbc650800708761d94652443b8e2e0da41c188ad061226546464069800e10d43b680d708761d942d080030ede17b403481b71946324465286550b1e0da41dd843f0e9e324a034c4cf0bca2c8c5718b11164a52345908369070601a445684fb1ae22c6a21dcd5900050d961dc83c11bc1035e06b8765000626d44db83650bca15d421d8ca502d2116c00380c7086a37bc25485070d6211b43b78dcf099e13ec71983731c46195cb054507964a06f45f644a9800e1dbc4958e331c460b1c32b88df0ca10d963b283648877018c0db8b2486cb1db471a4153883a136c35594cd1fd5035e06b85e50aea1d440a983650ede501c3b68beb1c621e8435886ad00060b9c3418d450a120b1c362936c86cb054c2f2857508760584358876d0006133c00389b313622c8c1df8435036e328c22d846d1bda031c27d874f06c910ee3b68bea82a7000c2f285750ede054c21d8be9158a095c003443b85d21c542f285750d62133c003868d086a163c6e58b2106e60b1421d84a909f6141c6d6886f1c4d10ee3968751109e1b1470f935708760e2c6a24153877e1cb4a038007006e163c34a87a10d620ab46a284cf0a120df40a9843b1c3d1a565f48ba50d1a24ac26d8be284af13d434640d780061db412b80d7000e17942ba83bf04ae1a5401b876f19421ab437c46959a8e095e00185e50aea095c0de876f0eda001c1df8deb1c622c843a795730e2a0dfc49588c71c3e372c42f866f132638545058e2684af05a422d85e50aea1a5426782570d5a001c27a84db00060efc37c8b231256388237cc71506fe45246d74695818e17942ba876d0006001c0de83bf0d1a37b4591874f12560d961b28e208d1b0efc6c6434d869a0f5e0a882f107ad19ae27288888a771c2438b83630cd5109638388c683bf107426882c70d5e077ca0492e6853b0c2441f86ab09c614ea034cb1900122c8a003c29d000e10943b2940700061a4c2f2876d2b161a540db80691bca326470b8e190dc255cc3468e1080d3562c3b680691bde37b46498de702ba4a1c22d83ad163901a62f2869300061db4ac586950b4217b4267958b0eda000c0348e35194638841da874f02ba1aac22d8757018e56ba034c0030df2329494386e1075a38a4034870906e60f746c287fc8df316842f684cf2b161c54ab983b5118e232442f86f7113a1be464d86ab0872209c2ad82ad08163244a258c8e8df31c540ae86e108b6031c0348d6906e6264c70d469596322c4c5928b23163600241da8c9515c6031c20344258d2a1d9421246958ede1db4718442580060a743498007084a1dbc2f28e151bd6389c71980092ae621dc346c8c710be01a41b98992884b1b84003442382ba0f740d5429d8006108c00386b1099e1d94706876d1c1626644cd829d192e0574370846d08b6381427d80c700d2380c1b989930d562254456429d8eda382c03181b7162d001e003829d08471dbc704429d800e1db470585e50eca383438a8bdf00060dfc2ba80c9858e0efc8c88994800f238400386930b3a000ca03958b17c62b1416e85ed099e241c4858be10bca1db43b28beb17da002438a86ab174a0a7446388c910be1bdc3e2889d295a4b9c37195851ac6031c06780c90ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c46687bb0f8a1aac1e6865d096d07163b686fd0a0e1a642a98087125a0714387876115711c462a58aa08e1f11c40c785d707e21d3c2a58aa11a662314353876b1561071634c86fd0a0e2a2c0e28ab12aba0d460db88f4838b1a642a9892d0dfa141c1a88761144a063c1d98ab9038a28021a8c6cb0b4e021c30686110a6a00941f98607169a55441c7872115721afc35583071402440c1a8836f12fd1bf634c85530dfa1db449646fd8bc6554437cc69d1b11141e2838699810e1a640dd86f90ed625a237cc3f12a0a258426f85bd10ce0c24353876112e11a9e1da86508d33556c34c469f83860f9234cc553010e0fc4a828699127224943a783b50d3e16f443383092a16243a34fc08709be2a0c49846998bc61a6234ec15d2ad11a66aa88d888d2b05a423b468b837a23d231ac0c70651168e28e94288aa706cc2a98635076a1d3c043876d0b462334a8586838382273a2d1c3f12a0a021c3b695670c6a0ed42eb87b50fd206f40e088f50c8614bc4d585a314f610743418a2502d2116c4e780c70d661a7a2d1c3f10b4610fc512836707da56341658ab1293a25fa341c1511bf2202231ac6350eda070455c46518e9e1aac3ab464387e2541455046358366556c2a9c1c10a0f1db44b2443b8382551a043c0870c6a2a7a043c5531246295c32185531246295c51b83b50876287404389f48877194421d88ad0aa6248c52b83f102d2141c54e837f25fe2a544c989f48a0f1c84283443b8ca2295c184868312ba28dc3a783b52ae620243aa8a9d143a1c4c2cf843a8d07154c49181b314ad19462a9892314ae070454c4643836625722a9ca570c8625742a98a99036e23b4031876d1539190e2a98a990b4217740ae95e90c8628746a8845b08ee0d0c13846438c6a154c54c85a102ba1774191876d0e5518d62a987651531154e2a98b0512b9154e0dd8a568a374924928830d06224b0a283c5dd0b3e57a2128c251182d12a60ae80eb08b511f61f8854a887f1c8421dc5e302d257a2207c4cf2aae29d21e8d1c123be0a1490943659d0e0ec47c0435f9f561abc733434d851e4a9219ac3b31f090cc639087270ee500e630d844500710be63b68e8885871a9c6a14299a3e2470413e91de852f200c0ce42718b421bf4358416782ba585a065c15d056901a600380691c5e26d44db8167000501a60018069076a0efc6d54069819601a20e2c74f11dd032e0e280cb052d07a635588f0819709c40f483dd155e031c07082c30196370c5f080871bad07a60b4845b2c2e031c14c80cb819607a2161cde50196379a138c15d08b64a1cb0b80c707ba0c8c17c82c304e21c546f28de7144e36aa17cc15d0bc61edc136955111510b0e70b80cb1c410a5e0e28007135226ac7098de91b920a5c5f38dad1b12588c4548e251c0e09b40688e2c852f1b2c14b41c58d96001c58281c5135237a46e48d7f17ce0a5e1b88575086246446fa41c5832207042f18007038a2f6c3a78297070a11f4160c56f0b990a5e0e28909032206741d095f71b822f942e7829702d24fac5ec8043291e192426f8be2852f116cb0b80c701ae2f8a0e2c191033a05746bf845b028a585c06389a51342035e26f86ab12ed01a600380690006035c71589ad135e35fc42440d78322000c0ce83a1000e55743d8847d08f2035c4d48e2f1bd238746e48d7f2bee1d3c1da8be71c4a0dc42ba950b118e217c4c982c081af557400180d7136a059e6bf868a81af06440ce8517094e010c3d8847d2aba000c06b816902ba4fac4c689891212261c1da808681af1ec423c847d0b8e145c25388692aba0644001819d26ee0f7406b876b136235fc41c40d7a6ee0eb41d085e30b161c5406b88c7119a217c3da816706fe0dcc085416780861cec1f6864b056e1bd408f86c90bf2182439486432bee15f422e841681af1c54ab987591bce1acc6d54091878e021e38c834d101101a60348007010e0c8c06b8069010e02440b38323000e1c641e38809118e1bdc0e28d89052d0716191819f01de0b0c08582f9038a36245f042f99b122f8a0e2c5d105e2202446585f111921f1446386f7078e1c6426984712c6a54042ab855327ba0cc419a84b3038a0d7c31a877b0f81042e0858bd68587202446585f1118e1bdc1e387190b1a0f5c6e296351b85059e0038de91bde37946f383d10e320be46d54091810e0644b0b80e1155e0eb41618091131e26340b38dea8587585c0708191136a26dc71981678a16067408b803b02cd0246b0b815d000e1c6440488c70dee024414bcbe707ae3722048c809118e1bdc38c961702ba053400193dd03822f5a043c0070122376c6f08dd71ba236245ec858d010e219c14b8dd901c20f7455742978e9e12246d44091800e024414b8e2b05831dac716429782d2116c06380032c2e0e141d08007052e385c4ce899f1b62383c16086b31c2225dc34e9623053307045f0429782d24ddc1d6845b018e585c0658e210ed6387a065c4d3019620fc3e28867119253742aa82f90e661d52065c47109a61744a5684b30d66154c2ac94c51b55024671a876b1c6501a60038069012238bc6f089b5136e38642c58169010e116cb0b800310ce031c711883f2ad638340e0962317d902460038715012237a46e88de502d236acb0b8003144e379a048c091075a0f2c9bb81691b5102463a78715000e) (ReplayFast.packedGroup 6 0x26aa02ac25b00aa05d40e0851280ab082c03b858b04b602540318435010e0154254840f07361094b1a84df151910962c594dd038224821cdc867061255cc0e0839a881f12a42c583f10a96023c20795610c9610941b984b310d6217c39a873b0e121c5c51044b3a9ba16f4543442581022522105c25b00c607140e081bb0a32132c212409580ee018c12d80870416025425985198d2a1372289c1c311a112ce8a2858b038206ec25989032c6a0c0443395b512710256105807700c6096c1f88513012a24b41bf8519293a25fc0d9896502d20c049bb868315720eb415f851da32255ca28cc25b0a26018c04a868b1259144e105806304b61dbc8a288f5036e1a544b2420b80c6096c10585130ede451447a84770df9144e04a892d03662c144b24095a80e0252105c07700c6096c0e280870a26082c0e089148737240caad893884170ebc1b487170b160fc4303801b0382070c468949d0a3a12cc105839b120a174426996350f164bcc439821b232d144e031825b228a05d623b84dc812b0fc400983f3003616740ba85190129132e2d295a50cf511f632594f6858716945a64077838a096c23e8ab5010e018c3888077154e2ad41618abd228a070c47d42c3956a137c161447d838a096c031847d126a501c47d8477114d11f612d81c50996018a03bc077156a11f449a84cb8ede466c291407788fa1c42031c06307e2152c03b40e9915e1fc44384077838a096c03b80e9096e24b43b981b32ab6259225bc1c103761096582890280c703a403b955304b610940318a7d15622a9454696271409018e07480772aa653cc290825b084a0714b3a80870ee612dc35784cb14f6018caad895889970fc432b93ad138e0fe44e544b7838a53cc2909675096e195ca6993b6896f53cc2908a7b14ee29cc2de8867107e021ca56860d0042181c00d8277138a1b0c1d884cb1b664e9c4ac83d9041910960e28087157a2ad426f8aa7058716f443383090d4e2b04aad851281d32c142f2807704b607140748969157a002454681b3126254340db88f681d31d9412d81c5010e03a453f8ac112da107426d86a70d5623243e284b7117606cc0668a8f126a543447d40e98c1a01dc30387650d7e0714b3a825b010e03a44ac897109b6195cab986ab2b22231c46493b712b6458c3e2889d0a2a0b0c46940e984b6183403b86070eca1afc0e296750e1e00dc0d98657010e008400d80e9084a24e492088d0884b195c26d841d0bae0fc42d0854b036e23fc44695730e2a14bc212470f8bca002453981b3123e54340db88e88a4706f447d44b3aaba248203bc76f04b60714043807714fe29ec2c5806312b2556c5409573119617c4b1a8a732aba070c47440638372018c474407780ee12cc04385892c6a219c41f956b018e096c0e285230e1e144c2038711838224d2387c5892c6a219c1849573107e55ac063870f080e556c0e089388e1f1624b1a8867107e55ac06381c10376240c387962712911c3e1f8854b080e018c4b0452380ee12cc043825b038a1624b1a8867107e55ac18485232ae6070c26e955b11fd148e47d80cf13ad12ce043807704b607142599553038623aa26ec1bb0386234a259c4d907e2557454784b310ce16f40e08a870a962482259c3092ae60cacaad80978376256a03bc0771516557404b444b876204d204bc087083a096c47a84dd012e112c2918815100e20fc25985bb0b72273c1d881351355148e47a81c5156a008400d89cf01d60ec42918369144a05840db845b12c9148eac089aa8897031c066840712c9025e0de892c80ef071455a808704b6121c268870f11ea148c03b8097088a1c7c1f88021003603ac91f4097810e071455a84870a46134403b88f507e2004c010801b0896025c4e780eb019e369a225c4d108e2107422596430e562592225c58f07e2210c8b1844b07f21c42395c15d09a2364a03bc8f509a211c42c7841d00ee1134417883f09661c7e06789ce80ef23d41f88067125a152c55085d300ee1c24500470f89a211c455a841d00c6259438f845b018e12cc3e288c92ae61c3a38fcab5029a05a4512955b140252dc55c470faab62ae237ec1b712c9144e0dd896c812b0254232425b84b6297c38788e70dfa1c3c23b851284b71d9438788e70ede096a289c70f11ce071453589550372297c3b2851304b51c3e0e28a6b160a00dc4aa4699837e297a12dc08714ce138c0e28a6b07e229bc3a786ab1fd6232c2f8825b14be16f4387425b94ce021c0e28a6b14de1aac3a78feb118e458c46487c5113a0b0c52788cb04b6138c38f855b0d32063c1e680cd03491c7e973869314a50b0e271858f0cae107416145138bca002452981b10a261ac448e470f94b6152c37e417587e20fcc2ce851902e91bf60df891c8cd7160442b451b8a364924187831315f912a61f883f524f507160e286990952071448e876d036a297a321c5d30c8511de0ae84768cbb0fd429a855383361732254c5530eda0714010801b11ce197425489548cbb06e452f4611837225522a9c76d038a021c1f88a5f2a0a296c2e78611149e558c8a28a5314ce11c4a2a85528c23297c26c83f12a0a296c2e78581002618343088025004217fc09588670cba294c4c888570cd60e444f483072796000c13b831524dd1976493865d0d332c144aa465d9ae2154e3b08a6e8a0f)) (q (ReplayFast.packedGroup 6 0x1584865813903ce083c11a8247049642a485c90c30e9a186c3989649218618cc819804b0ad6158485f846900621114332887d110a1f7c3ca820100e60d8476741e7805e301c8414139805e420c09c90b903ce430c31680be83cf41d40179083027242e4123943d217e14f40e5856f0ac2060c2b585610396192c2349033217e11142998173189504e60e5903320ea00b401790830a6615bc2b0835b02ee061c0f3820f046a092c85490c3009618cc30d8731027242fc3bf84350855079e0e5903302ee00bc8418533287a42fc29e8bcb043a08c4854863f2185072e017937f210500ce12a8032824b14cc401883880671d1c340402fa19618a4019882f217208ac1139033005e096412a90c3042204940f387cd10260a6c41790b90066096411e90a904aa430c1139033219618a4017822b024a079c3e4877703961f2c3ca804b0b9215bc17480ef00e201b48298435088e090c8608003022206a40d9865484b308ac12c429b8d96210a12cc2ad20a6090e14790c4845708ac107863d006508ae861822b2066089e41790b910720896299853902fb05f440842118c6618c485490c9047a1bac17341fb888a1c42019d0cb216200cc1449052839720bc85c85370a721cb41c686bb060a42d2019c82f2172049411280330e8e430a092c5370a720c4c18390b4806742c410882ad105e42e431481cb0f861f7c01982252186096412190332152012c1138323024a07ec14d90bc844f42e42b7856103060e5a112c629216208440e587cd0f0a431436d88210d424324829848f21821ba46e5403383961f3440987850f961e5415690c5000e20bc00185330262371c6e490530066089436d869b0d4217cc4c88662844b42e48618259048640cc85480ff009607040364211905e42e400182270422089486190a9206654bc19f83e9217904963ef82ad217240ac296853306460e2c19b951917ae371c6e690b50c7218dc2c385f5024a40f2424c11127fd210e33186f3088e430241cc5c9033920be8629053105e0a3c085c0071b92000c0e081bb0216323a417c3192195209e29b8539060d1fc62e385330946104a3f6c5612c811fae0f684a28fd32aa4974827f26551f1e55493548f771eec144828d04fe4a723ddc7b7239609f48f447b785020a2c8dd47ab85120a3484e44cb89963e823cfc49322211d5e1be837318f90dee1bd8d608eab123c88a475389e613dc7e347378a661732399c26723c51cae2c187ea8d1704c43d244ef8d1613bc2758b7c8d172de427b8fc48983177c2b584c10b99132e195900287d70fac295449f847e132a207d42523e90a6614c840f254a09fc949440f85120a0c982416780aa059c399840f139e142c395440f8e66273c24f89c3081e070c46e449f82ce1a2c4ed8733139e270c24f89c70ba21cdc4eb858b0bd2219c1849573137d1cde3b58166881f1ccc4e7816700aa0fd41f984c701c2251436583f1036a103c32484e5138d1cce3b781678e661d940b3473382ce1a5400d80210d3a2c140734167939e1ccc4e18055038206ec487816712891cce4e7872b91ba070c4e143ff888a0ffa38fcef103ba366a1cfc0f7073d1c460188bc28e1f00c462b470b878a35f237fc02b2a4d1096084842487a7189c1e946fd86ba1bfa35dc3130e1519ae2e8866a8a8f14e42a34643911657aa23fc5d10c850d1623f834487030fd41c0469da512015234ad28d00a91a2e6fb80548d07555402a467ba5c6015215dc2c50576000a29fc5810a7d086635d82188c8f0df46c2404784b2011a03dc4ef00f5151e2b795c4892f174c32342158b0a08521c0c49700a907f60fe83808a47172ca7e45198ea61f1c07145138dc645542de44cb80a2546a259c12d0a8e010c0a544a98bc617342b781aa88fb07bca1f84778bf651b221fd1af236e0c3c8d64425820e03f48fb42afa50a4abc157922e873717f4a1c412b80122a2a03bd54d14bd01560958077006e0154517812b036e238a095cb050255096e42188c702a5071635983bf0eb104ae02a8950810f1aac3ac407780ee021c02a8a3e80ef1db403b408780ee07140438055149628bc34e81c11231021e043812b04b6015421f84250736289c4df443f80aa28ba212c6b3137d103e48789d3228a27121cdc4d30ba215542ac85e90f564b9a12dc0551469082e43385bc838b01544a881bb145d04ae03b812b00aa238c0e281bf1231071602a88e308ee06e44a8412b80aa04ac48c81c1145d04ae02a8087145e55745219563146613641f8854b147616f44338309107e10740958a15038a292c34e81bb12a107161dd9570825755745219563146613641f8854b147616f443385cf0b4e14d41f9843f169a04ac6b88a4a82570fc41fa85a72ac61c8cad2895900c224f42c484d902561284435851722c625a432d8d4282eb0fc41fa8515094102560dd8a6a80ef015452340638e9e518202ac1c504b6018c03b809500aa103c0ba80ef037a082c4b284771259082e12d8175037a07140318077012a015420780870b3a17b42678765160a25a4481897105ba0ed4355829d112e209c371847d127905d60e2825b00c601dc04a8055081e021c0ba919b160a234a0bac20b12ca23d41cd84d52ab62ae4ab986ab119222745ff8174881f06dc004839b23361a4c475439b91ea12a4545420b91ee466c5584175a336) (q (ReplayFast.packedGroup 6 0x4cc055829d0ede3fca055c0ab18aa0de476a429d8eca3fdc38a829d0fe20f9214ec0ab18aa06f47cc40ab8eca3fdc5438a851f321f4c0558d0d1e4e1db43b78ff510220a74ac5846c853b3fcc1f282dd06d20eec7f3829d0f7920463b28ff71f3202ac79387d31a1a1db47fa83690ede3fcc38c87f19256501c7f38fc30fd3532c12d4527811e149a3e9c68d03763fc23a5c03707c902ae3e98c55015604ce3b68ff4815702ac1f2876f1fe6164c1bf94071cde3f0c7b48657026502ae05581b71a1902ae055874a8fa702ac686868d8fa606dc1f240ab9ed23e64055835b071e0e2c7fa8d870eca1dbc7fb91951fe502ae5428a871f3216840b080ab075a0f647378ff70ede1db42f68ff31fea133c34682c71a5e3f0c32c8da31b0d1f4e3b680371fe91d2e0de8c548b6b16d4a39462598f622d21eac3d501aa0ca2263d4730b6a51d2260c3cd0ca111de2d0847680b301642b585cd09821892208c4c706f506b620881ac8d730a1c8c344c9a4c24d6418a9344898f07f41b8836f17a1104635c84c887a3104499583d105064b020d6c0e12c2e15e40b484c70b960f740d644c981c2142c264874b0b9622e21bdc1fd18260dec76047cd863a4d3a3e5d1bf25460a3495b47c9a9c653823e3d22d062a48223e1c04b0c6652c2309c3f50c2513161f983f5098a0152395c5d30e5512062408c268c270fcc26380548baf175c30944c78a16131a3dcc70918591e7e0ee82cf25491e162cd87548c4759c41ab812d0f7109f613e862288571eec215477784e655dc05881a881171d3c13383cb011637fa3aad3d50c3d08e601e8239287d1c4614693028dd30c3c35046bba4aa0a348d446a1a62647b414693428d374824187922c8cab195413f828724d519568d582812369192e3d985fd2cad18fe13a82730bf6220a31ec7e90f8d18e69c1938f061e4eaa215c42b0c6f18dc1478b2c8c6f46f414291da8c47188c9534629a13e0a3484445f58bea423a2a8c55123e5188e9ae8285260d17d685288270be70c3c8454599851a433a13ec599258a09f49984599850252fa112c599044a49c22ccc30b061a493211dc23b2869161e01e943e86070c0c1cc860b003a09da2a8d21b0516470a0d7c72702d20d5ca349443035d153606783288a5b203c42a45278b4a44ca16dc4c5098e1a8c06382db0eb512fe0cb84a183222132247c3bb291d11de0ae818288d70b4c1658d4e88571eec956930f050647ea206cd9719b60ebc676424b976e092c20681bf036233e2206cbb7037a092a1cfc7f72ca103de07b839f081a0f0c1e78cde881b10346694413882610ac94a8287238510ae147828523c1104e90d92c505064cc2208c3d1050e0a3c94943fda3de0c3c8ff42bf86de0afc1f6433da5fe437444c424b976e092c0e081b315e9092e5b881b515d9090e311803507f9087610e83bf078232ba10ece6d077a342a092cb811fa6033468540c58afa04442e384a3018a15f4088810d0b9251ac29987d30fe1031608681110afa090c81f91112bd2049421585c7094211942f684130822111488b810d02220cf48579111006a171c250846501de446410e820f0496031484b421da07e1a043a3818921f605e410e8bc8882704442be95e9024a03fc2154243abd215f4092842b0222171c250810d08ca17b42e48539082611ac07f81110b8e128423b84f12a0e3e6c7f484c501c239c468783bd04864422235c1110b8e1284246844308d611de7ce8ff903763f3c0708d1088d704442e384a1021a13c4a838f9b1fd213140708e711a1e0ef41219038885704442e384a1021a11942f685c90a72419481690630886104e20884131fb629e47c795071f9a03844438d0503662e4c62644139f9e13ac0708f910376341a092c57d022217b408685c72bd2049423284a108564194816906920c6122c209442b8afa0494086811108ca171c25095e901fe17b4378842b222240fc88b8445082110ae215903b2226111c208442b8826411422084108827110c208cf891f8a29c40e081bb188e34044548182824b15f408885c70946044408681250de211aa1f4c5e10bbe1b1218bc02b0aa10c162cc857c85370d042be42598c5a092c33e42438eba0f82116d339244a0a0c965402d80960bf4223802d03e908ae3df8a22844f05746b9854c844b0c5c95a409fa85a027c65e421b874a201c40a4211882611dc20840ff81fe1e7c88c420188b204720f9d11b223e1cc487f40ff891a1d52039c4bf0dd23222017c02f210603fc128802f210603fc03990b10b8e14dc2998539218607cc85f905321960804112824d20ea14f486284a50926361c76a821b062a42a485a83390609080686590c321721cc403990b10ac215b43a6905303e642fc2e390c5094a0a342498e1683e714cc01790830efe03fc22c809d0b8e128a0bbc4930e1d03fe017908301fe42e40bb81cb849e50d20bbd0c3005e420c819856b0ac24f5485f8469088a42fc82980732162171c86284a5051a54da07fd053005e420c9ea8073216240cc07f81f3218600bc841835b039641d40bb822d217e1c3c24990c483e740cc017908306b6072c83a905303e608ec0179435210507ce854804b005601cc85880ff045a05dc036878d104e42d4186852683cf093c0f941cb8a6614e42b78561008204e60c4814a80e7072c01790830ada) (ReplayFast.packedGroup 6 0x308a3acc1b315f50bfe38a86932956095c1bf81bd05fe06444e5892b0a2a06744dc811f094e04c41d682b707ee0fb440a8817061219a4a0087590b6215043de49cb87ca272c1da9573118e233442f87b5132656345a249cb8e2a2d8c0648b2885ff095c0de81b306fe1a4ca5582ff138b1c3428a89750466045c0ce940f171d0bfe57b8aeb15de0ed43a782fe84af1a4c4e28257139624ac28a84a713721fac9ea83ad0f76273cab988cd0f6a0fb41b99609182223a460542578d260b444e783b52ae623343da83ed06e6582412b8c10939f30b46018c31184e0dcc384865711d21ce461583ad09f626e24e5cadb159a0f945648ad105a60ed44e3c3730e12360a4e2d4ab138e271401b8baf177225d416988e91765271e39681b705a223545da940517522eac38483b50e71271656d8acd15862b240698ad0881317742ca861f113217b424e819b0e6d096e204825a93870f345ab4425884a45c4082912a937f06f457d49bb99fe00247d04935926a2eb235cc6b9225d26b64d989ac8d731ae48b049b9ab0e4dda4dacc45036233fa432c8650bd926be4d789b3837a06dc5dd49af95ba26b60d98af89347449c89a8285225126868868e64933f4efc968828f2451266e4cd8285050648aa4ced34123d60a3c94f499ba5aa0a1c8e643ff80620ffa258ce5b09623982268cfcf1fb63fe4268900c8733064c2e6412f825e0e624a2cfc11289005600a9426830f15bc0c346458022008c0a541e18c8a07823a9c04b0ea513be27a84ee9333002c2fc8208932b07f4208837518850c16299830481e3028c0788980931706ac1254983a7d6116a4bfc16506a91d4e01580708cdb111c336447388e6040627687528183040424680c088e725fc2758472888311044c14987822614aa4c1c48d0c3a03024c0c61909262d7a4bfcb8709e22de2446c8d510f920beb04941486cf20bc1b3888c92bb3e6c7d683f91f1d2516a838fcd09ce3fa249ec4e71709242e49e86ad121524f680886af1d0d210e68988431a4124e65c88f9c926b30e40048c42926300dc2d54927974600245c449258152173244acf7f112a3a12491cc3903622daa490c3b515d5247e1e09532866b248448f83351f79248667d8d2b076a33aa48fc3c1079a3d4a48cc4cb1232338c1da8cf292330f041e68f4a922b05a43bb48f19eaa00dc66f466f81de00dc47886b50cde3e7c7c994ff1f51243e01b8bac8baf3d547a98f491e9a054e16a815289831d3c2eb88c50981242e3558e78920f161ca1f8041030124160ee8377064123fe8e58313241123de5ba8b6d16d204cc5b948f599fa33d4678813319f519f62fe867c91e33eec01b8b728e972cec0998b3e8e0f1d2c7d8466f9e2e00dc5a545919ea63e447ce8fa71cc61d3c33745778aee1ab43558e5c8aef3e9c3598e62898f136c2c887190d56107426345039d721eb475a444d977e206a12dc5030aee58ba07cc6570b1e13d438a851904b610740a9916301f21132099c7150d561c1c20e81328e0f1c542ec865704b6107438348ef857232d21b4c71706d21cea3f7cd2b05a6329234ed0432ae5184e02a80e10c261a72199c3af076e394a0fcc7ef115905660fc8159066523b660c83f918351c16670870519c523a626d81538cae054a471c1df1c89238616882d31741237e1b48c4e8e0b1c1467246e38ede1d9469541538d561b8c44b883f0612054a3dbc2c7132a1ab40aa425784ae2fba1b2c74f06c906be1ec81ae8c6f18dc14687b687ff18741ff44ad8da612b246ec221179d090e2498242868b140c1a2470387de1c0a430c3c3160514fe2e7853e8a0f1d3c283466d844219b20adc3f102b50d961e388ee814f21841b2404d814e0132256c2ab0959236609b8d9891ab0dcc1bf8ba8918730d41d98bbc8aef15dc3929444917f0da41b98cba91734f5497f48b588ae3cb479a8f231e8e22ac78348b3a0520ed47c1484dabf221341658e3091574fe435340cf8d66033a453c5172891036e2ef872901b5227668c841d1a110a761f983f5053922561338e2c91232174a94416b82d6080c1aa488d86e23a6a445c0550a161312444c0a927e9220e7c08e8704ce38ba43ecccd06e22eea43bc3bb076a3c1a438c3bf076a3952071c3b5078233b2029c15d0bc606640718053004d21a64ec8167004d199e33394af000121861df83b51ca507161df86b3038a27e4a85485b8efe129a42bc3bf058e22fc1ae91908aaf057c03c818883cb35ac66140538aae014a02ec57d03ca0172427d45d1a851fbe3ee88070fdd0b7616982dd16452136afc8da090870fe468442c590860b141688dba90872cc415c8b228b6f136c2db483b89f6352241cc72707b25522417cc0f06ba3072410c8f5038223423f7c32d05260e922abc5c90351155617888710fe61fbc2ab855510c1204608984a68933038446140e38332039401340cf819e038a03dc07b107612623f8c7df05f91eb627a825b22c6164c03387ac8fa716940478d4c8f7b1f4c3de90070d5a39da3e9d4a9203d1ef635986ab1cfd19be1e5866e85b7063c3a783cd05b514663558518845308a4170468d8e32022a2dbc0d5116511ae15c846a8b6b18b43a6429d899a0152055cf990fa634340558ff1150e2a1414e8c55038635fc1f2429d81563fc40e08f98815702ac686868d1f3104ce2db85b48157)))) (q (q (ReplayFast.packedGroup 6 0x2e8c1f28b490e124392092c76501120b4c35885a10bba15241ef80c306b60fb440a881910be04940db8ba2824b50842f2800906561a4c41d813505421c5c5ee8383024904d67848eb3042a3dea044d0291a5600dc0b740879b5a1ac426787650b42177404482d3026a5434a038509010e05843d08183031204c41ad83430dde0be4690889d1a264f246844343a80e00dc1e083ed102a205c41f83090cd20d0c3538fd120121e947f643439eea3dbc45d8f62810f0b4c2a48087006e22fc17cc2ff0e09021e45a8087118a233433487b507da0d6c1ae81811dda3b6c3458ece826b0b4c09a8161030606240cd838b180e0be209ac2d30a920f7c061835b07da04d440a88190612217c1a1880919da339c10a8cbc86873344ab98cda818706040c48143033619742b7857902be17340f6841303a64f542b280c30dce11a456b413585a60fb440a88190612217c09a8809036e2d9459b821507c904d609a8343036e2d4a1a1c2ff0e2a20a478041359d1e55cc74f40899b5a1ac426787650b421774044950d0a1204d40b087a103060624098835b068634a46658d1f1a22174c6d24343a80e00dc80e8fff1fc2404c4268471083a32a209ac765066a36b42d08c8507be115c09a80371f061bf477b40899b5a02240b081830312066c1c58c0717160be6176829b885607b42e6908721c20a3c82b4089866a32141ef8457011204d66948ccb1a3e2e5438493848113055c0db8b9f2c322d12035c06b0ede04d43b68765000e0a6c17c82d30686501c495808906e24f3c4178efb1d623b940b483b50e9e136c20e845b0c6a390a044c4491f0e02241f683ad075e35447a34089a80e3f94495901509b6205441f8437200602243578e8c886f064438685150fda219423780c7086d112649594070902112440a83ed075a354443b4449907e0c24043816908b6031c2244087916a21dc38c8809010e3dd2240c92b280e14544328871018e0fb440a883f061211262248df50d4e39ea224cf751ec61aac26d897a86870d0c1b881bd168d0d0e0de8ba316ca0ed4ac68815061237d459842f9800e40a44598f831dee1d3c1b882f905720fb40de8815173e0c24495950b20250a6e3b6829b036621f214dc76f0eda078c3b281b319da34b41da958d102a0c246fa8cb6843b1db44d641e3836634a209ac06b0ede1db43b28c7518f230cc6098007076a0b4c66b8c21026a05a422d8bfd018e1ab413381551be904d63b7876d18ea1d9463c8c33076a2eec4d98add280e31440ef8c5b09ce04d444b8bff0d5a2ff209ac18f0e9e201c09a8bfc83bf14542048233033a25d408b88a30f0603b20b1d3d50825049e38a87e880d7078c396876f0bba1d94003806b03222c14093821d06fe0d04a0383a1125611240b185330b2a128445c8737067a07b42fc860107a210cc0cb839706860a6a0b1c6971256501c1bf82d30e5a17740b18d51075a0fb440b88190cd2217c24086e50eb2402c74081df1fb11d662c996128dcb3b9c4718ed089031c5406482ff070639420b1c191072e2f14b1f90ff02c6052c2e68041089f07b41e8444985a61cb426582ff1eb223a47b34341843a0dfc09382d3032217740de83410d2e1ee422487090dc911265a482ff166d0d0639684cb05fe2d6a10ec127160a064439685dd089e1a5c224821d280e0e841a0844f0d2e1d64461829705fe12049d944498e5a0dcc2248a6518061c540b483b508b62fbc06382670f6d087616981910bba1ee410e87588f730ba49b947598eb20bfc3dc8c028eb330543848c6c824f2c140c8872d0bba049c1bf8759280e0e843dd8341894222e444c8737067a05040f68601004e0f440cb838506820e5a3ddc7bb280e064414b88ef1aa224541d6889b1df23e1480f8fe31d161c241fc8267266d226e1bf8715113655cc46687b507da0ae4720962d1cfd23bea03837f0322586c22b889b11de3be4b16901e91df55cc04888c51dd635ec766489b9ef23d844378eae8f770dfc8008f6d076a55cc46687b507da0ae47394759824e06442ee8759037a2e845a287152c5a1b961f2821d91721cdc0f682e90855049e0c885dd18ee30c460883b52ae60dcc46388cd10be1ed44c983ed18d222e439b81ed0f7501ae3b787650bba17942a09407006e235447782d3139e274c34b806b0a66165411188b9067a133c2fd839f07c2104c10e8657024e226c372406b91aa01ac4eccccf1a460344685406b8e2a0bfc670806b19cd23be01b88d50eca0cd43718ceb288223343da88ef07d915063b285e50a82273c1bf89d3001206f44ebcafb05fe2baa4e9c37f0e5a132c17f81b319c5273e2278009177a235417f8baa889f1cb42658c29089e0bfa3dec1b30f7915062f285410eb200243dec1bd15ed1d660de8b868a832ee40048c5885ff0ed46a041e38eca1dbc003840905fe112434994ab118606cc0de862b03221d644958515033a045c4dc811f094e04c406383ad19120adc1fb93d507da205440b87e3100e19a44e781e30f7a3a044cd82b283c7078c2a087090b6616c42258e44939f3dec759870903c51d665d08b6716920f945c082d30e12195c39c83ad075e35445aa462b8d261d6468586e31a46333c28a86570e1225d4119819d094e346c021862b09b64ee2461c44918ee31b461a8c1518a60b4c38486570e720eb446183af1aa2) (ReplayFast.packedGroup 6 0x341ad806b0ede000c3b2883b095e071c26d815306f22ce42818ec2895f000c1ad80c30532136c2578153959e311461b8c3b0a62054a061c00306b611241cc83df0185136e0ef8c40895f0de42d6825c895701ac3b78fbb16ea1a4c7c984f5001a3d543b2883b1f7e3ea43a7841d09560eb42a68e648957000c5ba835b0956168494389970892030a255c3991886354424bc1b104b9109659e800915cd10560bc919c8733118c9e742998b42265a138cb3906f22dd212eccfd06f232fa0efcfbb06f23afa0e3c5a109f100363b2800c817b243c621400d80d61dbc0068a6714c602f40e38191033a22a4620892b280e3ef47a9876d000e3eec75f87150122115c48a86c50b2215dc28a84a727aa049a05ec06b001a1dbc7a98b73038e1db4003866f017a0e5c0b48e6305d21ddc13382bb23b603f48ae41c7801a01ac3b78cfb00d61dbc0068fbd0bca1db47dd8f531d7e0024b088f9d118e102442f89931f5d00363b6800c829f4fac9bb412793362672079c12701e62c52093c10701f6040c891400d801a077c035876f000e049c49580ef160a06440cf85dd0bca06740a78397073a35440b48915067e1b141c2835f038e1f043bd825d048e22e49e38041023e12bc2ed425d841e0c8c12e825513364b7c4cf84ab22cd053ea0388a92a1a2932093c007032217740ce80bd072e35440b482e90eee0eb422d842b117201043c188a30d4e052c07582d5084a14e425e8398817b4a1c05e83dc801b077c035876f0eda0034093876d001a01ac47894070ede001c2f284090d7a0cf42ae82030bf217ec34b86bf07c20b3c2bb93a8824f23c4a0385e503c20e741388247023e045426785090a2a031c093855d0406053c65f8cf72cca33f20a7c037029e0f342838fa884e323c40f080070bba17941f089c50aba1a5c10182cf2216279c209425d822a55dc21541e18bca54340f0820393763efa0f0d50d0aba1ac428484cf0b42501c07788f5006e1c1c0c784c11f51049e0938c4282cb24d40d88cbf19ee33f4b328cf2801b1dbc174800c80db07b413b84a50bf61f62006c0070bba003444c88b903360a64215400d8ede077c003806b0eda01b405e800d27aa072414d869702ca06742e584a5092d0596003806b0eda072414d869703be1dbc03680bd073a003411b81d30bba04c43c180410c9619740b281e107c209c20f0c9b5075a246426d83590d2606c43898cf100ce33f20e4c4150d4d003600380bd073a10ac0eb81c904ba080cabb81e104e60a7400641c9800e10ac05e81c9040f081c0ce429b85aa2dea0e4c42b03da17740cd87830b9a09dc35a85fb0c061a5c33c8693092d02f62ee85a102c20e2c0c18b8b05da066c603829a80db17941cb839507be11240b685a11b5a1a2c077870d0aba1a5c0e487c10f22463c077820f243602f403686ff009648f497c82372aee104a345c4490d4e0ba4345435f8aee0d7a35ad0e10f5641a2345c3df089209c61388103020e44c231ac693186d113e64095231ac90ac675d8ea31d223ad475c8583031e0ac2138d1f301fa45ba0efc06b03be18d4345876d000e06441d685dd033a113c353892b07ba2fd40b4863d07a2116c13893d500824f1c08884a7294a052a353cb7716ae2ce45ba83e528821f3c4c9444f800e177439b88b9089d1a2e3b780ef0cdf0ba424ac4950206041c897463587c2077a2aecf9f006e33ca28ccb8316e912a62ae8518892f248c67941df83be2abc9bb8191000e2c1425481ed015e06440ce83d103a601049f544498892547478c441588de2dda0efc5dd000e077c44c88b903360f4414cc1ed0e6d077e003876d053201ac3b78497082a4e3c9c886970c6a19bc0ef8f9f01561c2475b466fa80e168435881892a1a14240b0866f19e518d69c8917f0c0203f4906460196ea0f943848b38818717742d080c30d61125e7df8cff006e0ba220ac2e911e20b3e1e683cb19590a6603582cf0e5a001cb2c82990c023b0c7d98cff0e1200dc24b8b768533001c2ee85330b2a088c45c84090c3e226414c891900861054348939a8c031c543968635286620a438488ad092e4d649ce830908de1b44478874f1fd5141e0c78507034911be4e18aec859f01ac300876d000e3efc67e8f550e160f3478b935108de4e3c1678b750d2e35e47cf87a103bd11be23793508c6b33dc1e68f4e88931ad422446018eda3b0226dcc25079a2eb224bd189020e4d6224ad16d01fa47c2240c0fd07c9019e27a865700ce1e1c1c1447790b60f42093cc45186e049c61d446f820e45fa224d51f19a510de1d883ec86871c5ca15432b99c600dc7b742f987822482150cb8705a238520b7c1b3137d04d60b483dc824b049457381bd175104960d981b7159102263598c60810f021c3de8bb8810f06cc0db8ada80d701ac2d0876f0eca1ac43b68007010e11dc27c9287080e55dc1ee838b180e212421540879b5a1d94043808905a60494a86940709961a5c09a89d91a5904d63b2950d09961ac42849407099e00dc8108f871fca40542e983b307f211c424a8497107a04c43da818106b60fb2092c7651b5a021c04482d30b4204946968ccf1a461614384813502c2060c0c4838b1916301c17681dd29d104d62a488df19b904963b28dad010e022416985a10bba04940b081830312066c1c58c0705da10ac0f681b70b9a)) (q (ReplayFast.packedGroup 6 0x179407185192bc2080c0d88165053209742ca861f0446226438a84590262019c678407b88e21aac03d406d82da021c006816f280e1c34505851502ea0e0c2b3859f00765124a4384a700da228c0a5800327aa026c011812508560d6c1cc823f12fd05be3b7816d010e003400a876d0eca1024349883b2bc205bc0d881df039105be14c8cff15da33d43d68cf0802b1a4c00a40878eda0034043876f02de08640f194070bca09c416b87650d620234a868dad0226132c16e80070b0e57e41688697255a00dc0ee82ea85af1d9463c80371779078e0f1803705ae1d941a68d2a85af1d9463b40a182a205b42c980a084331db40d9816f280e1dbc043800d00c209c43b286e31a5a342c3f78ccf000e164c32b82191a2a0b4434b86bd1066346a10cc76501de282c31540a182f6028410c427182de08763b2841483c71db43b2902882df1d943b78087001a01842f2816f02da168435884cf05ae078c3b680071b5a238413884cb05ba087428082d1036e249a168cd0b1a5a0344691421d89961a5c4708525012608740db82d085bb333c0048efa84e3179424386930d8e216413881b7123e2e8c1f289c7170109c66858d1b1a5a348c1b9858f0cae1c2413841e385ae1dbc04381e285af0cf40b7421d964a0bb42c3821d16150b4665282ed0b0e322c10ec1dd2559078e5d081b71a5505be3b680e30ede021c00381e30a821a4c204816f1185078e043821d18f1038e00680152b16015419593fc810f00342ee8751010e0b4416b876f03c61ac404681130eda001c071884d05b9078e3b782d705a2501c043800d07561db400381e3084a1af4284811d08a206cc6288c5b18d6139c34b92a888a33424689884309ce1a5c9d74425884a06cc6198c5118c622ac62d442599da342468c88ab1a25078e0f18c7487570b5c16880870ea21c3428a8a0b0ace15a42cf80070466129c092819d09660d6ca8b93ce870708cc0ce434d8d62043c20342d78ea21054168c087001a17743b7876d000e0b5c19e82e901c60b443a882dd87c20b721a0c74f07550b769ae91f305ba0a3c1438195254e4c1c01e95ea867b1dbc17484072aee2c140068191000e067421581d30b0e0794049846c85af021c3b6800d0bba0b5c32e89af065700ec00a859d2b1617b422c861f0296228c3c1802301d6260a16ed0d323e64d742e6828703da4c1a16bc0870eda4ff44d742d185ba0b445cf42a1a6aa0d348f841638946129c0f6816284af0a3c95341e583a6161c0f2807d172d07969ea84a4826705841c58184810f1d4400685dd0e5a0d0404386b11b5a04cca038037011a020c03c851f02261a043778695000e161c21581d703da4fc42e686b520ce0a3486f4133810e0d0400685e50ede001c099825703ca00241e080ab05420cf41b981b708490a8616982a083cb1cb416b837315ce331c66181e51996500c2e9849a85af1c541958cbd19c2338c4378ce684af1ac426785e50126562c16b825700120f04055833d06fa2f1a19ec3ed102a2064184885f2ae6264c75342578eae095c195c3b50705095e6728ce319d611d463f4133800e1dbc04386b1099e16841a0883b0a1a095c0998373036e1d2c5a24133826655cc17f88c7036e217c1f28993168904ce0db8b5916ba04cc5b1425784ae0cf41c1837315ce3304662832b19950e0eab988cd0f6a0bfcac08af6867b2bac6708ce519d60cae16888e884af1d441da833519c204cc6724087801a17740439407000e095c29985950812030e3aa822301860cf212bc341010e001c3b7803711aa501c38a812504ae0bfc6658d071a3e21bc6884257806e501c3968cbd19c2339c437832a824b501c00685150466129c3f5819d27aa11dc45194f904a610aa043c3410ea21dbc00385410812021c092825706e606f40d989d6868300341a086b1250e101c04083ad021e1dbc37080072aee0e0c04982ed0b0e10aa1c1c3730e2a272c16883ed102a2064184885f2ae6264c7ae83831ef10d063a88341082b001c4958055001a054c0c88bf507ba05a422d8385021e04342f6842b033a159c0e9803d0b0e08e4325824d12fd0d0600680150ede1a4c1a08006802b064400a801b118100560c888c1002a002c00c804f1305030e08985fb01850a6e3b68c4285331db467e42718c4a1cd20e3c8f519fd054e557810f1371030e1cf842a80d7063c260400d8eda030c006835b00d61dbc7dd831f0532136a061c0c3280e00341ad806b0ede17743b68765000609c40a985330d7a114444c833d0536066c2fc849727f61a5c20a4153a80e0d6c0e381530a1224ac05e855d04ba1a5c01b963d282a3ec4401950282a70d6c0e394070bba0a6c24b86972c7a054c0cd87830b9a1a3c20ac35f0829125e75b83791f3d0a6e6218c45187230dc7908c3a838f071c0f088f084e301ac00187650eda030c006835b0ede1454386950d094e35243f582330ace15a41cc93d5033a12cc1a98c8906be049a0efc271159d054e0bc9046818700341ad80c3038e01ac0a98acf16720de43b68b7482a701ac006835b0186071c3b7815318821db40ef415380d6000c16a800d06b6030c0e381530ede1db41cc816905d21ddc24b829b02f21a5c8ae8f4b04ce396a24bcc25187255145f940c382a600341ad806b0ede17943b687650a32030c14c84971269054e3b684ab0d26) (q (ReplayFast.packedGroup 6 0x20b416d40a18ea201a2003c007019e03a40618b1f00d21d8471680cf014203a664f953b000502860678be701862c7c4d489ab07424ff409880e900c237241bc817b070a57dc034843906021c240508dda82f7033c5f38dc906f226ac0618b1f13524ff4074803b032e0eb403081310b2605340b4817b1bb609943d440e9a7fa04c40618b1f0742033c5f389a91356372415d83852bee01a421c83010e12000c6ed8de901d2456a15dc1691bb6033c5f38dc9057610e410a88ad0fba37a4001833329110aee0b48ddb135226ac0618b1f019e2f9c1bc93fd07421284afb819701b20eb408a82b700060fb440a82658fba52246f440cf81862c7c4d489ab1afe37241328ddb019e38b464f8de9031e0d943b08e2e84cb033c7168c9f01862c7c4d489ab0e4609b46d68061011e020c03c8131027a10e470382df0b060aec70983f90f4a212c42888072816355470e88872b9a09946f4818f00060ecc3b083411c5d0aee4d489ab01862c7c6d680cf1c5a1c8c136807905be169c1c787210bce1d0a067cc9f018600dc58f40c39b92033c06180ef057e30fc5f38575057606448bd83011bb6000c6f4835d05e20fb440a88190fba201c42f832d074a07dc15482ad088638b41c887670eba0ba49ab4443842a108e6d68438857f000c6f483af1bb6033c18080c2819f110c00140c38006110c0c880c301de30fc2118be6818737a40018e2f076a227c64f80c30aea55cc22482bb2321030e0018de9018638b46e4872104da1c8c09e81430b4e0ed43a789a91356014c2ba8e1d2a16232446687c50f6a033c15f87fd1c0d030e07780c288930dcc6e44443836e327a21cc439000e389221cc003087207045f2443980061a7c41b8c9d134e26946bf407f80fe1a1c21082de87970adc1e58408884b114c22e857c810f218c23582ac80f701ec04344158e521814b2b835485af0b5c9b1936b0d9e4db216bc2d70db21b4c9b842d785ae4d92204d3b50dae1b749df43cb8daa1b7c9dd414782c2051a1d5d05521090e668d4853d23c50d3e0b08891069d0e0e9ea89e284af095c361434f82c2188c1a7435f928e2524013434d8cb6213c328434387e2192402a4101820211cc5be893d173102260448bfa84e3173c46c4101820209c47ed84e91ff101761ab90d521a6017219ed0d1219e017219ac53b07c90cae26785bc85631dd415843178a5a1eba17cc15d2b7d0b7639f845485af1b349b342d589e2195c3c542d1a9ca51a20f4c4d503d10b3e17c846e859b1b2c1af42c98da619b2160c20f1329030622180c085630db41a1407580ea118a14dca6507310a664a284d084e303bc277425d84421f0a12bc827111101662b880588447088418b402d844200b210ec4e516d1086616582c8842313c43b494fb10d61c4c2ac916328c9080e133874f07620ae43568df5118a23243fd87e508960acc0c68de28163178c0f6877704e602c4160420184ce0ae40aa41e5836e2d820f1cdad19cd054e0dd815283c30a3412b41c9876a0b3a0aac6b302aa542a0e3c037049506166fa86ad04ce0af41e588c90fca0acc0bac0c702df116c09a8aae82cb16cc2d8844a82a707045d54125875e0ec45f8411d8372239207cc4df0d5e144a071c00d0b55034e09f88bc819b585c2bc8498818730fc5f3409d89e613b47c4409b801a092a04cd41304e5021e1cb839907a101ee1cb8a6507a101b604e82110825019e3908161071e0d5200ac549089100363b6806d280e0054006808700ce01ec6d686b10a12147c267834d0eca16842f281c7006e24e40f08f5480f71db4a038c371872179449a8c4302a624ac1d68c3b083a1d944958c3b188a1c5421c876f188101b63b2806d1b5a1db4006806d0d62005410080870bca1dbc001807b149a026428c8203013602ec061893900121a5c7c98fb107f24882061c12519f5026e7c48f9f01563adc6798f9d1e96160c0694099960a11b203dc08700061dbc0368015001a1794049958b05da0cf428c8203013201ecb2a893880f733d467b8cfb0ba601ea04ccf9f01563adc6798f9d1e9635bc2c286590f3901b6033808700da1cb414d406d802a019c04385e501c624d200ac067010e0054a86870d0b3e087405e40158eca1db43b78067010e0034204867b002a01b42d086b10d8e133c286809b01322dd47df8f931eaa3ea43a783cd019a12a428340998136133c00180c3013203e45bb8f951f560b5432b8c651ccd03e60f2819f000623dc2eb818f2c220f3446287fb068209941f084128187026c0618f571f663b0c3ed8f18818723dc2eb82b10e9e1ffc78780f91e15026604d819f000605840998185059a0bb404c846110ea161c1ad951124d24aac9b7923703920c740668eb88137067c7dd8b731f7a3e447a98ebf1f5e3e9c19a94410b1e1f6c38480cd089a231446484571aee19a43e28133145204c42d7854280db310c6228c41180a309461e85850e121adc32b8634802b021c3b78067001a00542d086b10d8e133c286833d038d005600a8bac80cf021c00685dd00da000c033940701360474299859501850476a03808700061d943b6800d0bca047410e855d040623c434b8125006e3ec47c983f900d6139c7d48509275d049614c8cbf19e2034467b409b80ce1d943b6876f010e3eec01b841519f5019e04387650eda01b43b7816d001a) (ReplayFast.packedGroup 6 0x58840a182e7298e330c6a694bd29b645545444069806e31f432c837d05b21cb4173800326a61a0404794c719861a5c9aa4055998a03e4653402583822ea200dc00d00363af40408cc90ec23bd41e0802504da15147568e9b1aba00840014025803602043b085a7027a00940b095a5071e12441f0872106a62174b2b876b0cfa1d32012c003001a020400d87611d363324756818f1dea1a3471f40219b16086200dc00d1de6004e01b808119910026582801b002600241f8854b2a69006e009802514bd004e00d8013037a06cc5828020804b00241f892fe8043002402a89650d7a234a00dc01300120fc42a592ff1259004e00483f10a9612da004c01300ee179404b806900aa006c53588e7001206c4529891d09f61ac200dc01300ee025c0db85e500d2015447d800911d613ec0d986b111a1004e582809500d2004c0128021003625b44aa896112a225c4ab98585118e217c074835e80ef025c5828083012e01dc04b8b0502bd025e04a8069012e1a543b940978026183401085ff111609dc37580e7000502563b2806900aa004c01280210036556c3b1810b0686025c04a896d12aa25a44b0895b0382240c3e9895901a20d7a04ac069006e0252085c0550bbe14d41fa85cd2ab61d94009801b02be01dc5a0409780d22ad4095896480d301a404b860d0c0e1d843604069821601a426281110539042e0098025004217fc00d80031002431c21540978ee2042c04b80690d06184caa58a5e8217025c52f810b012e015403481670d06184c28585df07e20d0c0bd95510a960f8c50c8a532a8613949cf83cf12a905ee04b891c8217025c03485a3149d025e03486830c26168c04b8a7b0376256204bc0690d06184c04b8ab9037625c204bc1a300d2059c1df810b02f61a0c3098343012d05ee0d1805500d2059c1df810b0b12222c35186830c26177c23f84e503760d1c48187192aa22532085c5d900aa01a40b3888b0d461a0c309850b0bbe0fc401280210c0e006c49689652aa2152c1a1817b144a042c10683e315422a2c0ab875b0a5e0fe42c188cb25ee4e7c3be81f7087a1a948c541a380d21a0c309843a82f71d3c51f406980d205ec48e88d10eda070c496417b8eda01a40bd882111cd05ee0de869881cf2004215408391a605ec4aa406980aa177caa886f90eda01542ef955107ea18341f980210c0e006c0b380e707020f6c266876100d21b043768083031b0ae40014183a5464ac418a924682bf057c469817b838625920afc4dd06a1042e51287191571020e303801b041a059c306802104ee03dc98392e5054e48d2034c8e70c22297a026c1a30099014e0298cab1cae0f04727405380a60ef4a95405399de0efc66f400787660ec465c4003800e014c034800303862c9404187611645020e0038003038601a40418053164a0aec9438b0d07b22c4458983ad0322042c2c5814729fa10e20a3c35d05e21c2410a81f911bd020e0038837000e01a457181c3000501a6041806905c2051c3b082be828f01a40418007000600dc82f40698106042c003819f0bc606441d08069060205ec00181c112122f645ea835d27fa04c40a38beb072e14ec21c85332bee12fcb28841917b603641789239262a0aac3ae937c828f1d8403440838216001c00181bb02f6020c098813d0286051421c8147032201a40b88227131214ec3b089b0828f001c00181bb00a632940c18007000606ec0af81471925057e0418131028a10e40858007042619a44578709000606ec047808d192e206c15641478006042c0418131028a10e4003821310aa1ed4a0d84cf06e606ec08f82b7086e3232041c007000606ec0858053065a057c0418b9327fa0604ad18d35031a172c6528c9306b60ccc6518265028e098c1618439055a325c120866b09e232643d88ca084cb001c2c581bb0216324413282f10e2e237c17b82b70b620b6a199c053000e000c0dd93fd0ec23292196c007000606ec08580531b5a10e438493fd194a060e3b08ca282bf36b40038003037610e40af93fd127d057e0038003037605ec9fe815f192e1cbc43d415fa7fa001c00181bb02f619ac64c819d10f6172c03c815f0f6214fc0c08183194222dc1ad85a725da328a170c0530ce6001a16dc401023d0afea49800684cb0ebc1d98c9082f7014c4db955b128102862c594f480a7000c00381c1038606ec3a8826508461d44029817b01420afc0348b22857f000c0e18006814305ec0508003000e16043a895730386231c42f80e900d22c3a0bdc0030142014c0bd80070b02328cab988c710be03a464742bb8006001c0e081c31589028600180070142070c58940a182f60284649405382f6000c3a880070382070c0298c93131e26345ed8b131b1222a413640538006001c0e181c102f61d440298265974a01a4562405380060ed400381c302f616042d38053128224fc6478ae304ca32440b0826d071e1c8cad28131028604f42ab849100c20ab40138c97132232643b589752892328464d84cf06990996001874f02f60b841ae82f110c23232029c751032245ec029832307b9014e00180070386101c06385a70ea2001c03488db11ae2c44390826d0e46050c09e80531636035c3b58b2082f7000c0dd800681d31c5441840cf8e2a1d3c0c783cd2c22231446387fb0cd2217c5bf821281871d3c38c8157031e))))) (q (q (q (ReplayFast.packedGroup 6 0xc349c5420d840a0c3c9b9922d04fe4d0a102d34d241209fc98e42018caa496a0fbd28124e60c3c93c404d8c6601320ecd2c50aa20a249ae410b82160a3c9b982890215075e2e2819c83ab154c3149050835f06bc92241b183424a820d7d24f050e46920d0d2d7050e473a0afd0870f56413a095c289051e4dcc189934c823b042c47f8313051647ba085d22d051647fa073d30923c5025e140828723ed020e01d8482804751ac253401f8e3a1c841ee401980120e841c295f68023004400c8a69012e007c4a9802328ae4a1a011c0110046296404b89e5003229a448d8645026e1d8450b8a2d05e2076453683c707ba49c2011c011145a025c50b801914d2279430a891b004602445364023802200643b08a68803f004404b801914d22794041801f14b21854011401f945a007c0c7819f142e0bc40e981d901ce1d8453683df0e9e1c2c95a83a906320c5a073c131145a007c0cf8a1703a607643b08a6d07be08943854097802228b4008801914d21efc48d872113ca020c0ea81d9012e254c0d0816906aa0e344bc80e7037e2392073c9c114da183c0eb81d30c12585c0018a550d92099c0ee810a812f020c008801914d21efc011c1b51235007e1e6876114d90066008808313ca006448d81b512a628b41bc872d03ae074c0ec81bf11ca000c00f8a17072e0bc49599315050a4dea00fc01113ca183c0eb81d30c1207640d08169003e29b4b0b89c114aa1b2413386b3263e0c4c94f401f8022279400c891b06f2020c2c581a114da1c5433888ad061237fc4e040198022279404180191b5a296494383ad145a007c536871528822314463866910be084c414813106b606ba00fca2d1b5a296438481d703b20c0450b89c105e203d499040198022254c04180370239004600881c10105004604b876b01ce025c0088a4512d624cc0958763157e000c3a78407018e025c04181c311f206b454d820113a9004604b876302be0dcc04180e703ee0044480896f0e2a55cc463885f10520812008c15f0106039c0fb8373012e075c0e980230022007c0ea8019025606c449b8d6d15561c240e188fd10d2000c15c82670e724b8498992a105c6085c4c241b18256057c1b9871501a255cc463885f1052000c15c81b083ef0dcc4a78917149206446b68a390e122114a5d415f8106057c0fb42059b5a257a0fcc1692c2d06c64868dad139104ae1d683af07620ed40959287126d04ae0d089bc81cf06ec04140978256039c04b808303ee06c40dd81c112de259c4808205119a1ed4106835d06e607e2106d58d00050816a20880903f325ac3df894a83630ecc1da896e835f074c0ec851a825706c4073c0e7012e020c09581c11b12245a095c0e7012e020c2f281c1122e1efc3b940e7810604ac0738097010607e40d781c1125e000c66b891302d2080c48641af83f208140d78aba840b05746c487bf0006080c4ea41f9957e070449b81af8f7e3622073c0830bca5a4c04bc1f90106039c102809703f2020c0d7820d042a07044804215806e06cc0e188ce841b36b404b41af8bc206840c88737041a148c0d78082841b075c0e981d905e249bc0014205812e020c0e08dad122d025e0fc8761040a29043a8808313be28e41b985cf0376253c0d080970e2e14ec0e082d50262245c17c8a30840b1d8404181f90b1608140128aa30376259c0d08457075e051c4e8420581060814073c0e70256251a102c373010608140d08219042a287c178820d139205ec0014219875e0ec44de42158e1206841b980830b16070410683ed11be1ce440b89130cae19a40ae8a1b0166084a102c1bb0b16008c008801f0032257c38482052b420ebc46f820d85a6000a102c70906e606ec4a182c70762191c39c81c11276195c480840b12ad07e63b08083140e2aec0fc8a45034228ac1ae83af05e22754001958d04ce086a0fcc1bb12d507de0dd89468363020c0dd894e835f070448941a38442451a0afc083025702040e0891081eb099c001409794920684509408381ea04ac04b815f1566020c51181a112c600dc0db88f283431c9c0ea81d907b205a41ac4083800603d44fe812b010603d44fe8a3d05e207640eb81d30f91020e15b8a3d075e0bc404189cd02f7099c0b3c3a50ff6205c1f6415f8ec2025a095ca5d01eb1d9404b40e7806e0682068c3730a39025e0068a5d156e03444fe8a5d01062adc04b82b701ea039c11483ec81cf27f452e8097056e039c55b410b8d664a7a073c0f501060fb440a883f0612039a07ac74f1479039e5119401156608ac49481bd036623cc4b1816908b62734b0b80c7038a2a5a041c35d0106288a068c3b51479025e0eb81d3012b10ac001408386e60dc455987bf125101de0f695e504e50096012800d1de101a601287651de101562fc94d0804b3afc0128ebf010206ec6654013806e004c6658ef1010200960e08c10802700dc0128d5d1992004c32c8c0f0b26015477a83011d3638fc1b583b703ee0ac202ac013181e1c5445088ad0612307c71f4025804a020402a81c1178101563968411073a009416c865900aa06bc0e08c0107422fbc10282e7231901562c581c1182a1c5439d88ad0612307c5f74025806e0094001803718fa196416c8dad198e173c0348cc101ea1a5c661897500a901a601b872d00d20e546d6800318fa19642c585a5011e) (ReplayFast.packedGroup 6 0x32fa010ccbb001a33240088cbf1a76008419988791986043c66085d1199e16242728cbd013e27c2010ccbf001a332466385810b9e0084012807f199e043c00182d319761d8465e809f199a535445f801305aa56340468cc1102a206440e85110fc6217c2f8811706d216f465380c70da6015a03fc00305a632ec0068cc900221c641dd8cbd1012531446684df09e21ed46628cc107da0d6c03f4021998e003466485cf0b0232fc0018cbb197a027c3b18ccf0e320084a62841f18f9043e0018cc30ec632fc0068cc90ba2009416984eb0ec233342c588bf0bd221cc3da809f07d9037630c86330442198a065cc070339011606580450082037a065c00307064f54006877306ce074c3248801287e17e42fd86bf0e86032c10786490e5a0d3425284a70b96133c1c080c701ba0444087802704ee04845e282db06460e3431e81d1004a01a41068179044e085c187916883a307441668335057a0dac7338e5d12ee398219ac3af077a0cd48bb41d185a60ebc1de81d1038205e44859176877b1a849b9828723fd0ebe9818205050e47ba1c0c34d03510dae16982bd1cbd0d9e50595050ee50b5e16b83cb0db6102219ac17903a10c8630e844504b9069e0c8819d0022002400c81a70ec605ba0fec191074200440ce81fd114e0be20fec191033a00441a88517035a178c3c181fd023e00ec0cb814b069a14e425387b108be11ec37a875d0d9217e43208425082d07f60c8819d00060b8c603801106a206b437587b103da049c3b1876b073a0f440fe84111341053600683671d7901e6391826d00f2512416f40698006053463b81c7177231046188bfb1ace099c1d8830108ae01a41ae816785e2059a168c3d905a24c1a0e3c14d18ee0c8463a819f0eca071a190cc410eda0c820a6c335188205341908bb8829b30c4044c17b0ea206440a6845702d206a40638bfb18820ed43a7836b2c2e3184044950b1192000c3f28d6700ad0536620875106461c6440488c70dee0534012436b83862b6a0a6d3dd029a2f1219ec0371f75021e043833d16e60dac01b81e183c23eea1b5c08714c60d4467d433d866a042c0dc831e810f021c19ac5e502f5021e1908086865f169c14588b10e350c860dd810a856b0b7c0ce40c38f46106c061417b801a042e0018025056a34947da8e831efa0ec4218810b02f6408c18080d120490ad67da80250216408c0db8037173105ee08590231f6a10c474184570e2e0edc7be826705e21fe41d28d2510161bdc3cd83d7029a31bc3bb8d6d0482405c17487092625042e085817b065e349422b8fb50dfa3df2085c10b02f73ed42188321036631bc0b0838f036e2e6415a8d9b05ce1c7c483836f2549042e7da819f08ae05ec0858c6e82f73ed40b6817a865f1d8481243219a4a3ed47be81690ec24094741843104ce1ddc0858c6f06e206f45cc9617201a1b14359932d26220e34173417b9d060edc63783711efa0bc4001843102f507863b6831f1f6a58943b08fbd004a0c7c0f0831f004a1d847de8321027a04c430a8faf0eda3ed400885a702c20e3c390872309220b847c885e713221d0c7ce432184da07867a98457031e0d920ecc55103c2076218fc14727fa042c1908fb5028e0c7c0088407018e050c09e814505ee0d7c7d78b731f4e13843b08fbd0aee25da190c76d063f051c18f830104550c7e00681470102042c7dd84570e2e35b47d7831f105222dc2f8815d1f6a14ec2de8131048256fc197414799f6042e04387650ec2042c9438d6d075a0f64034845704824ff409883210386405c74190231efa16140a3432197320cd45cf424180220d42085cceb010e1d8419e8af700d234a46d68d1f0e120dcc3b28241026234942c585cf0a8621543fa83210f6a1fcc177855508ae000c0858905056e321c1f695a507160eb4b1442419a520dcc692858b0b9e1c241208263011a115c1d7871711be1aa415b9632848334a438485cf190e34dc68386ef048258ac9cb84d91a220fdc3248d16867b021c3b281c31a49021e0438d2b04574a1c006822b07b9021e3a88381004a05841b58cb5077e0ef43b685a7071e1c841368d2503862bdcad28c87180e0b9c043836f067a0f846da43bd8ea200343b9438186d632d422b802506ba1c646758b9510c237fa1b5c751250e0f743a8800d0457020400884070322178c3b9838f0e4609b402782df015e1734413854704720ab2095c22b25224a841879292823b04ac08e4009801212fa03fc00900fd0d7e00494d884b7002412d43538012260a1a8c0091afd0d3600493ea868f0024201434380121012199c0090e790cb600494c8862f002421642f9801257da0cbc009032d0bde00488a880cb002403242e1801220d216fc00905bd0b6e0049416804f00240134089811231da16cc2670ff10b0e08594e8857f1d7c25d95748577072456a8cfe856307f42088d78855b0a7484791050626439a14ec29d0be6429214ec30b063243ca145c5a70e990a26144921506264802144c30b0632482a0a7c009029d09964138924845708ac997830b264108ae18c8313262908a600183d12122423c4f342278c7a0864140828707f9089611286a101ce14f435d422585020a1c20742239ff61a5c81142198e22477210bc281050e44aa10ac44504450836106863c83ef07dc10a937b062a4e7210ac1f70636)) (q (ReplayFast.packedGroup 6 0x1cac7fd80751d09018e006800906de36741b88c7100263cfc74285e102c20d6c01083b3036e2e6c6d695a504c6368c80c85610afe04c40cd8fdd2ca22254031830f074a202c40682950f8a1e9403a8ffa80c7003480c8fdd031e018c42080751ff60a5c1fc933680eb04fc317900f0b6e042a031c0f5141d015e01e85b5100100960db8b4e804306ec00680210ec20092010c00d004200967bf803703c9008600680131e0600840cf83e101ae0792010c00d03765a0a009c0130005006e04785a70a0a10a4293842108ca1d1c0ad40138376004a00cc1b71739004e0098323033e0f6c004819f001a006400d876101c606cc5fc82d9185d006e006967a80330ee4191800d0036008400c87611d0a0ae444a9275260e0c0c9a34019801a3a1c81382b90031008600680371b5a07940cf8009001a1f6cade401b8772055c15b801900120d74191800d07da36b440a88190fba201c42f801b1efe225493a83a48037002400687170f3620a47bb401980120d7400687611f02220c0b3401380120d74006870b036e2d8401b8f7f1ca6215c3b5810a80130024006801319923af4add81b30036303a009c00d00123af40408c0f002606f45a140138032116c557816900261d8c1ee4019800600240068ebd002606b47708081018e38fc15c80191d3605341db83ed102a20fc18481c50ec63bd200cc009001a3af471f82b9018e004c0d68ee106023ab4a7380a71dea1d3c0aa401380060094004800d1d5a38fc00981851de9004e004800d1d7a3ab471f83b117ea539c1698191010205c474d814d2b1a205440c87b50fc61f74403885f074a0bec00986a30566031c3ae8aae802700240068c0f1d3605440a68ebd1d5a0ec44ff89fb0ec23bcc1cb859306d2229438b90b721764cb4329864d0abe05643578426801300640048ea31d82162c01080130102301403f80571d86018c01281ad03fa3ae475b817509a602e2031c58b02423adc0668eb900c6137c35588c911961f142f885bd0bd23aec2d786852ada3ad202bc0090042004c0408c0500fe006475180031d820c047488075072e38dc05883c304ce4c8c3b180250eba4cac99686970d5e3adc0668eb88043002400c8ec1033e003401b8d3a8033002401080191d7606d430a8c048033002402b80210ec23b0c00c8eb700f200942e7852f079a1d3c0c7819f0baa003469d80c31d7211c42df880f00060d041338e36818706d460285cf0b0214bc761819f0baa142c71b83e101ae3a4438c8dff0e32055c46280c3118d035e2d3838f04da1c8cad2813d069d01e62c094db10ce0c246fa8e36803300243b08ec300ae00840c780110006006401281b9036a2ce4602809f1d7213fc71b80790d1a3a4204fc4df1ae2082a00cc0090006008402b87611d860f340cf800d003234ea010c09f0026015c0048081180a16343b58025004203e475b40218012035c75a86850041035e3b580250012004c04f8057026a3adc06b80090026033475c8081180a00443a78021098e04940b48e90826b00940408c050b1a03e63b081211d85035e3b08ec2813f004c004809e80af3a8c004c00901ad006628b83e102c50026040805701f21d84040819f00ae004400681c11826008469e8d39001204d400c4125832200640ce410f8f32105421940f98382304a02bc1c300ae035a064cdad07c9015e06480f90b161cb404080570382300c60a8301072e30040928bef021e30340d38025058e0fb40018bf5102a206440e8267100e217c2f8816506d217a436c95ee821f02041808c0117de300c092872d072e03e42c585cf00062fd415c826707da4c8c40c881d0eba1d8c42f85f1265a00941b486d30bd1015e040805681930704064808101ad032638a80f9159200dc009875102de2fbc07080c91816009451381fd181103e6396801106fe035c0c88081053605a40e18ac907420c049bb845b2c2e0e146018c15075a031c07c8c0d05f2067206bc1bb0025027e0408c0500ff070404f401f8af6007c9bb4021802602040108c05021e0084040807f1d763a8c06b81fd035a3adc75c963510ce05d43b38ec282eb1d3c2448e3681af3a8c01287611d86048475b80cd1d7205d406b41218e9e536c433830903d2202475c81f91d21043e010809f837e2ce2010c1c10042020403f8c0d021e173c0408c0318021d8460a816f0e9e03842478c0b09a6137c04f410f801a34e2010c081001a00840e08d3880ff16042c68c0c8043020401081c118050086040802102d2116c0639377075a585c180808100fe03e6040874f03822fbc6058d9501ae027e60481fd004901fe0e08c1480af0704564402183823032009ccbf000632f402b8ba90026333cae1807f00421dac6664021997e027c010800d199255cc46585f101f20df463e8d3b0ef20b8c0468cc70656047a07cccbf2ae623343da83ed0572329a04fc02106b60e3c1c58ccd0d3a31f203fccbf0026333c02b8ba9197a000c010802500fe0d6c1c782ff199901fe0128cbf197a004c667874f2b86008402b8ba902c200346648d3b0ef212446638cc10b02173c27880a1199a169c39180610421004e0108057175232fc001800d199234ec3b08dad199a331c3b1802500260b4c1c583fb081604c46609403194e264407c8cc312ea331202bccbf001a07046644021801a33240108ba90382) (q (ReplayFast.packedGroup 6 0x99c04588c9011e16cc2dd87c5014202c434280db085e2daa058c1910a662da4058950916d604fc5b640cb816a00240e080d100060ae45634053816a00240658aed15f20704068800315860b2c2cd81450266014a065c0b5002606d46d68ace816b0034004800316e201fc5b080b517361dac0bd8cd7169e05a41018b2e816b00345b88b610006002406882b9165d01960b48d9f04da066416f405f8a6614e4b234047801a14cc023877f027203fc2e384a5015602d42e0856b0ada15bc2b0852b0a420314266805f0c76096202fc5610ada032c3a681390a66171c023877f094a02ac07f856b016a14842b0856d0ade170429580c5099a261c0e985370ee60194173823503d6539402f40ff8a66171c25280ab0de602d607f906320d2122c832405f8b92171c05a805e8273209c065813921fe43bc004830f223d04e609c823503e200bc0048003180e0a1c0e84139a6fe05d402080cb0a6614e42b78561027105d69bf85c70a66011c3bf84a5019605d42b6856f06aa14cc023877f00120e1c0c190f920ba40dc83c90fd0926111409b8c468307060c1b081c9038e41620e4c30d064a41ca0e3c533008e1dfc875903521da124c2228c46830714cc023877f0306071c09b830d11da43aa0e3c533008e1dfc83d907d205e124c2228f1a830714cc023877f20c6413409b88ec8197091c2e480ca808f4f540e381c9008e000c0b28009030607940f0904d063641b2023c5610ad611a431684650392071c2b78003100250d411d80470cee4fcc0c18547053507960c1907f0636447a0f0c28d030641dc18d90e483a34134836831520b107260e985c70a6614e42b585610082052c0e4846903ce0d1a0e4c5390a6601040a58093180d071e2b5856126fe0e1c23441c5842a0af40db41bda3ca485c8eb83272409038e0718289238106ee848908f0b99054e959908d02a5023e0de82e903762bb4125808f16ae4f341e4876107c24c1a0dec19116ae00bc0dd82e921662dcc98995450b9a2dac23c809916da4c2c3578529262218043b086c483770ae415e8b7280bf15bc2b5853900bd06e62b18346827750fc0f7800f0275036e1a285330b2e58bc06d872504b60d0c1d3405782ca015a0dbc031064103461da80d081a70fa406941b380220644583878306a506b633a824927aa119a02fc05f004d069e0b1837a834b1d54b27829a831b0bf43eb88130faa1e54319804b0c3a11140fd86632caa01c20c3c82507fd061686c84fc830741742cc90fe82eb15840c3416780120ff418d864b235505961268586826b0d6c28d819b00ee054c187813506b60684095416385820ac20adc1c318e105660ef837315b9055e37882e882a7000c937835b0a360a740a8c1ed0aa504d609a8002829b0dd41b7837703c201a209ac30b06320d6c071828f271504be0978319061643d2097d0a7061e4232071c28901c5049688383132121048636886db267d04261c8832e81f30e4414540f582d204ba00bc349002d038e8df830f239d03561f28b6907f22daa029c0d515c1001e02982bb0392001a06bc18301ae497c189926c81af0c443e640d580262c02066c8270559030e37d965681731c9c1ac40b1961213b410e40a7837233ca04cc0991f4a138c5b8409989ee137c5b64081801a343c0098f9a80ff003457a801316e101d6ade83e519ee06e47d6406d8c32042422386d904b901ae006806b002601d2035c06d00fe0704035407f9a4a1a5c687407580ea1a5c03cc10b036a071a03ac9731f3501b6679869719f501ae5d886971771018e5da81c11a39017602e929b051e479a02ec285050e4722012d32927320a1c908402186ba0dcc5b781c31e7d006e0a98ce880330e3c2d382511161004e0dd8003001a018c08581b300260064010818f07662fe413380810ec231ca009c013001a0174012801300ba00346d68f37003200841d9819f00c6042c00187611e820f7c00d8f1f00d63ca434b83f900da4e82035c01300420ecc00c805d001a018c0858003033e1d841ef8f4100363c7c3a7897502c63ccc267841d07aa392a00dc0031b5a006c28881628037003479b80111e5201ac00d8f3280c71dac00c405d80ba00640cf876107c1017600c876b0006008400c83b3001a042c1698161071e1c841ab85a701ae0ba402e8723048a0a2a00cc00300c601d403f8079057200841d9800901a21d8c00c407f80ea01fc010800900c60dcc1d98013001a042c21882e905fe06cc1f68019102a201c1d282ef036e00240068b4f165e2b64047863f2aee5394150897d023a0cfc157408f801236b4989870907c90066006801880ff0084133807500f300340db8b2e80eb00dc031c19f001a16ac001800d1d0a01e403a806300263cfc010818f0766002413383ed102a205ca1088070fc2112c1a083a50b72409c17787270ec6042c04780991b3a0774148822312ea403c357807e81330e2cad280992609023e0b082e7071656941aa8099046a04aa040c34104f637d203fc0d5034a0acc2ad87e7108e12e203cc00d031a3a1203ac00d00f1018e00680210766004c79f800906e231c41b78d9d00c605841ad819f00f2569413185672a2e0bbc32583e1112a026403a8319252901e60cf8d2680eb00343bc901902c2368c7ee90270e9e063c0cf83a9279a202c40695a504c60a543e285610336) (ReplayFast.packedGroup 6 0x124037414da62e0c3c999414982c204de1988354825f04dc264410b821610fa092c12f024a43a20a2c74704aa0e5209fc7470bdd00ce378803282770c64187815282731f2c18a95c9051a493a09bc13706360c349a74137a4da0c3c92f41338c7a08341fe82810dd20862085c10b24160c3490a410b86360c5490040ffa6e649ac18a934c80f3002413f828d01d1013e1168079051e013a078c0e505064d0c18e925a81d70c8c1a4838907ce104a044c4450c66022433240e9a68603ac92d87b30bfa4f5499a8627180e159499e80e901160c3cb2b931c81d34f5499a816501d24592075d3d5266a189c18d831526564c740b2916501d250d409d933d06460ce401c92dd104618cc11087df2a3103a601a820f049e08dc123933d25ba4c3c2228633031a022415e866281cb037418e91b5050a46a206ed1ed050a48b206dc009001a067c009824b0716015a03cd1c7244a0a148f2406980d2042c03c81c119f5033e0af81d4819b0f4488090ff13cd02e64be8257017103261d6897d01ed02ee5788ae929022be2059d21d24321b3490d409f8e82046a02bc09f15da2d2c05d8b75019a015c5ab8b750fb6032204fc0bb16ea2d2c066805716e21c5c447809f1ada05741f286010b9e1d8c5b982d52ce602cc5b44057813e1d8c02b40cd8eca027a05dc761013d015e02b872d16e200645bb80bb16960db438b8b39072e09c41f2853301961784001855303da0ba431e40cba7fa092a05dc01900a62dda05ad2cb020a472a058c265073d02863e391b4813f00645bb409b811e0266028805d050e068c941408fa5164b3c110915080a347248dc82211345013e94c8287238d00ee0478637050a009404c91b9093e049c3668051009e004400486190342038c398831b234a00ec096802705ca043404d82ab2341026e3188009001a044c08691c7234212b444988810cc2197c0a6836f086a229c2584099809e0a1431b80990012186410f82e705ca352c365810d06e607fc8d04099854e468408682e4809f0a1402787310341013e04c82850c6e08fc8dc83ab0c3207fc8d0804f0022002482781a101c60c6c8d2803b025a009c057855281330a1431b86cb0db2471c08982e8811f0a04012937f02ce0ef2012c3d1004a18f4047937f0d71023e04580990c7a0f44047809b050e4b6c11a81ef0bf20a8c07892328137475411a81ef133250fa047c08b013200c41f7861907a20734319804b0bd6024428783230136477c344826900121e9c04792008137022c04c804b04421114018863d050e090c044882b11ba1e5c993807101de214a04cc3d101320a1c9ea932481330f449ea920e81231f5c40987d1104a111440f869701b9022e31e83d12656484c9bf86b901164e72047c2f305ea4f82045d3d5272a1874004808b180e07bca1f927903ee17e400580390276208c19187df0a1e082497a408b888a00241f781cf041e08d497a863301121994384870107fe208c3ef85f704d60bf2044c44510fe22144128795103e02ec3a940658c3a186c30c93b280c301842068cfd078a3c5a030c40d1ea9015e00c8adf0ec6000c1748ac7159e01a416987610012004c0ac8acd1586099c1d882d107da2b2c178821a80a70c041254019801200640298057031e004c1b28b4a80af006405a805700c22b2c0e08b4a80c31d4400c80571b122ba202bc00300ae014c00482f1078e202446287fb074a099c572405780a6002417883c7101223143fd83a50006099c04880190f022b1a029c053159a00643a880571b122baa02bc01316ad006605a801916ae015c0e08acc80af015c00c8b5700262bac3a8808a80af00645ab801315d602d40048b650b160dcc0018057159a35b494383e5075a2ca407482b90f11015e00c8053816a07045ab40198e9e02d400480530e42006400983b500ca000c04d861502c2169c1c7872307ca018402b85cf0b021dac57b821115de368c57082ed06de1e7a032d3fd0ea2014c00c806507ca02d40e0808b000605a4390813108b61ddc4518783158e03ac1338203005e02246dc8ad11322062c569408b8ed608aa032c5e302d21c84182819100b2116a00cc0530e421d3c008800d0032178c0b480651a7a1dac182814902824ddc5b9841b08b60d7c1d680991656031c1948b6c80cb00642f18003016a002400683e500ca2b3c09b808b013e028459589e704ce023a050cb6d0ea21dac5b986ab0d8a420204fc5e31656099c047957729ca279c139856b2295023e3b5808e81170f940048acf026e05a40018721001a228c3c1845b01d609cc5958267011e00bc6dc8b691322062c5b5406580321d3c05a80110b4e0e3c3919287080e019413783ad018e013c5958b6d05be36543598977015e2dac26784a280331d3c00682cf15da022c1f2824b0e4600643918061071e169c0b080b50b02173c004876b11622dcc04f821116da2da42ef80cd05b9022e00686150495014e02983e5016a00240458b7500061c54067827115da2b3c94383ad1656510413388c5118e1fec334885f074a084c1868992811702d402983e50b0200245e680b503820ed4009874f00222b7457c800302c2101c0c880c716620b141338155171a066407282b480a702d40298d6d01162dd40e08adc8117032c0018715016a05a42f18533002200349bb845b075a279c59580c72882)))) (q (q (ReplayFast.packedGroup 6 0x27c07c4085802a427c84e803f02a201c694e809505d2214c3b180b500322ccc1338b66807f005496b8009001a012c927819d096a0c6c0ca8193032202a4a5186fb2582357c3fb83390676104c04a929d007e0b94026c38b049500fe00492d7249e0c6c960909d213e0044007802d05c2094c212803f072500b6077928b054a4b3c047802d009a044491840659abe0cec1c5898a8097012c032938b06224a02032c31d062649ca025d2d7249e0c5495b403d8096111401881b700e20af43f8878c802b028400480c1007a00540428065245a484c18d830f236a192c9044085807a0284171823526fe0054060800f0c7e022c042864b0f4e0604b1f93fd01121d8445883e1289902260ba80bc810b0044004800d03ee022417b814907b60212044c00903ee01040068079029604a409b829b0ec20f745e2808581ee18e203cd3d52a0a0692032c01100120194042808d100217f419684b5033a0834033c1ed2bd61fb43aa878280cb045400495770116083403c864b077a0c6c1004053888a02243a98709030e1e3a00ad3d5018200f407780a1048e093411b8053022a01941078067008a031c19183970e5a1d8400a83df25f2463c9d080892435031e10793d501fe031cabb8078818f476491080dd2269011600885e327fa064407080d900824f1c02f85cd090a053c02283d901d1019e11b824d048e083c9ea878507220e2c3d38241022a031c08f84cf0012019c03e80f5257248249c3917d01124bba07ac00d00263c5c4788fb717ba0e8c2de407d9a42004c7d84067806e1c2466a8ce705e255dc1024053a45a4ecc9b9919f038a4c0201ec0a100120034029824b0f0a01d401e824707224f34384922d26e618fc03c403d801a014c12580a10012019c0ce818103ee065401e807d05b5019e029800d04961e1403a80a127aa00440078009278e192c07a820d04ee07b43a19413068e08e4049810b279a1dac3b0806707d6040400a83df2749042e00481f30e1244841cf40f5801a092c004937f046a046c33f828b279a1c249ce922d233e03f402b405380a64ff4020801101ea1d54085815d0f060d32085d3fd00a603d40c880590f6617f425a80c103b60024abb808b041a4dfc17481890ed61bcc0ac869b020703f4082811881eb1ecc2fe84b50bc6028400485610ad205449bb820d05d208d43b1964f07b90166020805880a74ff4020819100a601660d981a90ad21d52029c0a127fa178c9ea8191048e093402c805f02a217349e3804101820044057814f01d217340578237049a091c10793d5001e0034191838d00a61dcc07a84bd090a121c07f807923d247649109135052607ea07fd35f23f645d497580fd01b903d625393ed0de903a6a2b839680b3067c007800d250e101c0bf838b00b20f74234875d0ec60fac16b831e81bb00c4222804b03ea143a060c00f27820284004922701ba49fc060831b02064e64123936a81bb003c9e080090f6617f406e9399061e595c9c440dd801e489c88d911d0142091c9b5815100f1030691393d527624f04004854f24fe0c6c29e831527320f949c48247049a4dac08a8079015a190a050c1ef0c2e17f42fc943f0052002c2c38c0727aa003c004847d096a028406e810b03ee01e407480ff014a0b9407a80c101de043ca1b81b6821f00240fb800f01ea0b94087820924a5043e22280ef07de043c9de938b022205cc091924300920a7c3c6806e821f11141e9803925de20ac0b982a30f2e055491d410ba76649f418a9386805b4544965928b005a493a07ad33d278203d49678283244d03d60048c07017e067493f85fd283e0c549c4406380c633da06ed19f22860c548be40cf889e004ca908c7e816307b4058400f801e000a02bcb6f00ad003e0078009019e072c1c38565021604bc14681f6819f0374067800f0012146c07a811d058604e406b40dd801e002493780950de202dc18780dd07a1033e0078009019e03d4156812502a103d637880dd84aa0b9a067c00f00120474019c1ed019d003e07a85e1104e279c00780f50ec60ba4001800f070e02dc07a8763021e0024006803307a20c6418d81af0832595c18085fd0c0a0e6c33c840b02ea16ac1bc80bc80670954019813f028a0e6cb2b9620816f06c406e8283051e4d0a007c0f500061d8c0ab810f012a18b412881cb100208ec2b294350f4e003c41c863d060e181413080b702b205d40c786a1077a02f4140963e831f000c31e8157021e056407a876300120c6ca63806b0401055e0778157031e072c07a8095104e17841818691066e25f20c7c6f104aa0bb20abc0ef021e03d40c781570bc2209c4f38094831f03bc0068251070e159424a818100a60a6a087c76101eb003407a810f0de21dcc3a38387104e063c0b4c16913cd063e0878003070e03d40c5c3e1000e104a0c1c5fd0969043e08780f507c2001c0c18003039609f20c1c10f0306192c04a418381ea001c1f0810f0006002431e817b077a0c6c931417ba9de486c14091e082eb004c446410f800603d413c83e1000e076207ac5e3032203d40bd88272ca103d60ba87470e7e1d142f186f1104e03d42be82e907422f149fe9617021e19dc173417b812a15949fe41758322178c00687730de2209c2e681ed012a15940ce41598012077c1b8815882d300241f08007212643dc18c910e82ab) (ReplayFast.packedGroup 6 0x4e00c802d002215842e4819d0026057c02f8c0705ee56941ed80f70c7e05ec86940138b9206742e085330a7215ac2b6856f0ac20064077802d002a003c0048047018a413c84c85f5035241c4143817d014600bc81881171302539437990952142010c366814b010e051c3b0801306790076046858680330074172801926fe091c015864b003a00649bf82e5048e00ac0238011006200840a881ed03710086018800f003a0b9400c824726fe046c07c82350cfe002400680250042003c00e82e50032091c012803126fe046c07c82350cfe0024006803d1e260d8c7db403d8062003c00e82e50032091c9bf811b01f208d433f8009004a015c9ea955f005a0ba43b186f307ba129c081809d037900c600e801926fe0b94123800f0056066c098823527aa00b4004800d049600d4012807905d2214c3b581ad094e05640818031007a06fc04e8c43283630f201ec95d1cc21ccc7a84031801200341b8837302b500ae00681810195006600e82e5005a00240068019040e02dc0d78315063649bc1e8819d03220134a514019803a0b94016800f0012003400c81ed033600c401a824b005636b408480750e124f3201ad5770bc62c1c03b402b801a092c0158dad00e900c601690a5214e0542015c00d0496002438493cd072204ec0dd4019802a00d4143801d05ca00b4007929b003208f41299283228e00ac0184019816e005401a8287001e00b494d801d004a1cc417488530ec61dac027810500322e8a01ac02d20a2413c0a891bb002a003c8e48619003a0b9401a823d04a646e489382e910a61bac02782c9024d00d60cd802d2376003c8e4801d05ca005400480e30076106412f82e906920d2c3b181ab031500c60368034803b00b400a800f0096019400e905102be054431b401d80ca003c00a802d009600c49e387f704f2010460393d5026200240f695eb094a1fb400e80ad0eaa01640a58071007a03cc07d824d07fa47c201ec00d00ea002401e80db06b60e2c1c880ba807b00440048347012600f49079203061e488a038d04920960e7a01ec00d00ea356c03f80d51322004c5774031801e0054016804b180e4f54032800900620a0407391e7007a192c099403d841e059411b912923a2041c01e4031802a003c016804b180e083c9ea806523f247d48ed807102ca08dc89591d3006218cc0c6809100da508c15482a5012e468c8fe807323e501c68ff8167155101960078015005a012c004828d050e01949ea8c070f66185c03883bd261a039c0298aa9061e192c9814053841e00240b2823722ba4b6407e805280e34f1c3fb804127aa0a3400681ed2bd612940c280ad092601640408d5b0386029a032c00f002a00b4025815f0c6e42240a8404b8012012c146806502be18dc84480b101ad0196146800927aa153c0328279025e059403d807126de45e49b080fd02e611f4042c20f02ed01ee146800d24ca44f424980fd033a037c0c88d5a80e30c549a4916b0a7a1202032d3d5050e0a3411283bd24aa0f9418d80fd004a05948ae404b801a01249ea854f0c7e08949fe8074809300248e7905102be18dc8d28315016246fa016c015009601241038015009601241478071001200b40424049851e076c004800d009218dc05b80e505ca0c640cd806480970024025807b0093076c024407b802a012c1478009005a01ec042c15120de0c4c82d407b80120054147804b005a01be0eb89e6809701c400a828f001207740ed804b096a02dc0728319033604b420c83d11abe0cec20981ab00f60b8c1c5818b00d625d4aba404b83b618da016d059062641b200ac06f001200b40ee80150096025405b83ab01e20c4c18c819b24de0f4425a8419104e030c19c833b066e18142e681ab082601ec1718253031602e406482bf0986045a03dc009019e1d841ce82eb1b5a00dc62f404b805a0054025406f805a0054037804b80e20024878804b02a2447c18990ee80e312d4305827480df00240068095016e03c417283130632066c937806587a204b40328418809349bc18980b6807f1dac173402d802a427484f8009005a05440f6839f04ca012a016c02d002a01c201ac853009d00b600a91cb007e4b1c01a800f259e427496b909f001203bc0168151010a025494e816d014a11040278113022245449188445009201bc3c78793104a20141ff8709011e4a2c04f808b027608c403d409f812a05fc11e805a811f0a9c10a402da58e472c96b80090096493c0ce80df0a9e0c6c29e80a929464b0405587f7066e0ce42468095253a104c02781130059021600a803f258e03bc00792cf25ae186c8e5909d213e00244f38095253a0294220804f0de6044c08882e722a248c4107844500a62f4c945878f0f2608f44128805011600e409a873102f2493c03dc0eb083100fe00a909d213e004401f8151012a021403d808f05ce062c3b582f7073a069c066408f80f6005484f909d007e054404a876305cd01ee0428015213e427401f8151253a010c96b8009001a023c3b0807b0036099c0508cad1966027c0e08dad174d028600980371cc9027e65b87091961006e004800d11e2004c676801b0e12078a03dc01105ee065c1ec807a811f005484f909d007e054404a808505c60034021800f259e4b5c00880090ee6062c0cb83a107ba0e340b780d905b604ec0454089811a)) (q (ReplayFast.packedGroup 5 0x192c9bf8c07001608d404480250cfe0c3c03083db2701009e8e28287252d008600c8011000a0bdc00a8dad00020adc0078009006e1c2467b802f003a0dcc2538511004a340c005865700b9006e00c8005027a00546d6816d0002004c077802d001e0084143801b02fa05fc005912700ba009c107805100530eac009805a80370a1c00882f702da03bc0048025061e00a402e815300760cbcaaf9127003611141338e6a8053192c9bf8c07225a481c1078027888a1c3c34b86668043002401091bb0c96002c8ee830f0049008609e8dad02da03bc0048021004a0c3c013864b26fe301c98d808522bd009e012849302da03bc02e812b065e009c1758177011a451a013c36f04623e7c4089146804305b40be817f00160eac8a3805d02ee083c02d809a8017091c6034005802a05b4000801901de00b4008800f27fa067406f819503260b840c0801d004206bc12380bf287e17e40058029004e00ac1cc9259227626044368445000900ae00c8011033a06540c982e1002a18840b680ef001e00240e78689050e46cc892844500561c3c381881f0c9e135a015c697036e08248d34027a4ae0a1c8d8402180120c5429e8027050e4a5c0109318804f47149018021830602fa00ecdad00020adc00c801501561a5c017400180260064077802d002a003c01081d7004e4f54015803102da00740198281051a1a8407391a923ce44a401c8445045e20ac3cb8000806700c400a8021005a004c0eb802727aa037c2a7802b044a02ac34b801927fa00bc1de4031802a00b4009802103ae009c9ea802b044a037c2a7801927fa003403580630ed624c2017c02f0ed61d84043402f801201f400d8037028e33dc3b180d11a4500ae009802100dd009e0048637009202c414680d6804300b400a8021006618da010c19b0032005400780090c96301c020802102ca0234033802680430104603864b003200540078009022a00ac0178027008a0082017c0ad2bd5008600a80190c96301c08a802b023e1ecc30b85f900824f540cd8013001e0024006802700421d540a58783114604a401e806b00d200c44ba84a5005e1d842e193fa807b142c07640318012003c00a8027072e08dc006833100d21dcc1ac875d005d0086004800f002a192c0138019180e0454015811f0f66185c2fc93c700824f540cd8013001a159ca0787ed0e9212f424294c713c616a403481410041009e113802502660c3c14683bc80434f544f18011004e0084069816b005f00bc1408120805f0ef401791f90d9a47f2017d3d5050e4c24029930c80570104008813d05ee18fc010838b2b4a503c18b402187b603dc0bd94f123e5) (q (ReplayFast.packedGroup 4 0x940088017807e058a008c00f0002064400c93fd006a002c01285e3000a002417180110ec2007c0b7874d021a15a49bb8bc5002e192c11a964e802f04d400b825e80230034008829a8017064400280010032003400d82e300160e5c008c1710ee5002e000801900360b8c9fe800b032200d400985e30aa6004400687610e920e340b78bc5022202bc0708579069a013c04180230531006e0028001000f00fc1ce4005803200441a880010036001405b8015000e1d8c00e824705cd00769bf8181120e192c11a867f07b603dc00e40078036001400a800707c200769998287243d006e009806f2aee101c0f680130aa6178431f800707c215ca002cdad00020adc0098019002a00440078009000a4f541d5805d00361c2401082f70aa600bc00e86d9093a013a010c00900361c2400c8037001e005400293d500ba36b400082b727fa0674017801d0cae08cc2888d02803700149ea8015003200b4008800f0012006c0ce81af032a064c18d831505c2009493794a306720e3c1318020803700149ea8dad003200440078009027a0bdc00d817d02fe009c014c3db01ee104a013c015005a003c1c7838b0052008604c82ea8037050c9ea8dad004a04ec25a84190bfa05842488416800b000400c802d002a00440078009000a0bdc010801b004e) (ReplayFast.packedGroup 3 0x3001e0054016801900260004002800b0012001c00682e3048e0044a7289e72146005c84d4011801a0174014806b00d21b641c6804f0b56144401b8657280a34140e08cf08013002c0028001002600640168015001e0024006801105c6006c00e806b00d225d400f93d5046a037c32587b3008201e402a814b025204dc1ed80f7029a0a1c059401f802a004c005801d001e00b400d8005001a017405b818b0e621d842d5401d8c7e279c2f081688037009431f909113cd0046016800f0022009423e8228802f1b340344011800a000400b800880170014000800f00124ff40c880350016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36787 : (runProg 6 (evenMask 217) (s36787,get4 s36787 0) p36787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h70 h78 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u94 Z3188 94) 126) 128)
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s36787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,Z5834,(R u1 Z3 1)⟩,⟨Z960,(R Z4452 u90 90),(R Z6982 u70 70),Z960⟩,⟨Z1756,(R Z4979 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z5473 u86 86),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z177,Z3795,Z6222,Z177⟩,⟨Z1099,Z4620,(R (R Z7288 u118 118) u122 122),Z1099⟩,⟨(R u109 Z1931 109),(R Z5198 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,(R Z5576 u87 87),Z2679,Z2679⟩⟩,⟨⟨Z366,Z4054,(R Z6556 u118 118),Z366⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4789 u96 96),(R (R Z7562 u118 118) u122 122),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2080,Z5277,Z2080,Z2080⟩,⟨Z2950,(R Z5657 u93 93),Z2950,Z2950⟩⟩,⟨⟨(R Z612 u80 80),Z4302,Z6841,(R Z612 u80 80)⟩,⟨Z1433,Z4875,Z7705,Z1433⟩,⟨(R u43 Z2243 43),Z5385,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3325,(R Z5746 u93 93),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z5861,(R u65 Z30 65)⟩,⟨Z999,Z4492,(R (R Z7018 u70 70) u118 118),Z999⟩,⟨(R u43 Z1793 43),Z4999,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),(R Z5491 u86 86),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3831,Z6338,Z194⟩,⟨Z1156,Z4676,(R Z7421 u122 122),Z1156⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5218 u86 86),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R Z2760 u62 62),(R Z5597 u90 90),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z406,Z4092,(R (R Z6696 u118 118) u122 122),Z406⟩,⟨(R Z1333 u30 30),(R Z4809 u86 86),(R Z7586 u122 122),(R Z1333 u30 30)⟩,⟨Z2096,Z5300,Z2096,Z2096⟩,⟨(R u107 Z3035 107),Z5676,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4342 u86 86),(R Z6886 u70 70),(R u16 Z729 16)⟩,⟨Z1480,Z4900,(R Z7799 u118 118),Z1480⟩,⟨(R u107 Z2275 107),Z5412,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3395,(R Z5767 u96 96),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z6007,(R u65 Z69 65)⟩,⟨Z1022,(R Z4538 u93 93),Z7164,Z1022⟩,⟨Z1849,(R Z5017 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R (R Z5517 u87 87) u90 90),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3880,Z6426,(R Z269 u14 14)⟩,⟨Z1207,Z4728,(R Z7449 u118 118),Z1207⟩,⟨Z2035,(R Z5238 u90 90),Z2035,Z2035⟩,⟨(R Z2835 u87 87),(R (R Z5614 u90 90) u96 96),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4196 u86 86),Z6758,(R u78 Z492 78)⟩,⟨Z1392,(R Z4832 u90 90),(R Z7627 u118 118),Z1392⟩,⟨Z2177,(R Z5322 u86 86),Z2177,Z2177⟩,⟨(R u128 Z3085 128),Z5701,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4382 u87 87) u96 96),(R Z6936 u70 70),(R u16 Z796 16)⟩,⟨Z1582,(R Z4939 u90 90),(R (R Z7844 u118 118) u122 122),Z1582⟩,⟨(R u109 Z2318 109),(R (R (R Z5433 u86 86) u90 90) u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3471,Z5789,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z6072 u70 70),Z141⟩,⟨Z1040,(R Z4573 u96 96),Z7228,Z1040⟩,⟨Z1882,Z5038,Z1882,Z1882⟩,⟨Z2650,(R (R Z5546 u87 87) u96 96),Z2650,Z2650⟩⟩,⟨⟨Z335,(R Z4000 u90 90),(R Z6478 u118 118),Z335⟩,⟨Z1223,Z4768,(R Z7499 u122 122),Z1223⟩,⟨Z2058,(R Z5259 u93 93),Z2058,Z2058⟩,⟨(R Z2864 u64 64),(R Z5633 u90 90),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4232,Z6808,(R u107 Z548 107)⟩,⟨Z1416,(R Z4854 u93 93),(R Z7671 u122 122),Z1416⟩,⟨(R u107 Z2226 107),(R Z5349 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z5721 u93 93),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z904,(R (R Z4428 u90 90) u93 93),(R Z6963 u70 70),Z904⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z4958 u86 86),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5453 u86 86),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3528,Z5811,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z5840,(R u1 Z18 1)⟩,⟨(R Z985 u87 87),(R Z4460 u90 90),(R (R Z6988 u70 70) u118 118),(R Z985 u87 87)⟩,⟨Z1771,(R Z4983 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R Z5477 u86 86),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z181,Z3806,Z6304,Z181⟩,⟨Z1107,Z4630,Z7406,Z1107⟩,⟨Z1944,Z5205,Z1944,Z1944⟩,⟨(R u49 Z2688 49),(R Z5581 u87 87),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4062 u86 86),Z6602,(R u16 Z371 16)⟩,⟨(R Z1306 u93 93),Z4796,Z7571,(R Z1306 u93 93)⟩,⟨Z2084,Z5282,Z2084,Z2084⟩,⟨Z2962,(R Z5662 u93 93),Z2962,Z2962⟩⟩,⟨⟨(R Z616 u80 80),(R Z4322 u86 86),(R Z6846 u122 122),(R Z616 u80 80)⟩,⟨Z1438,Z4882,(R Z7723 u118 118),Z1438⟩,⟨(R u43 Z2247 43),Z5392,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3337,(R Z5753 u96 96),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z5870,Z35⟩,⟨Z1004,Z4500,(R Z7028 u70 70),Z1004⟩,⟨(R u107 Z1815 107),(R Z5004 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z5498 u86 86),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,Z6350,(R u1 Z213 1)⟩,⟨Z1161,Z4689,Z7428,Z1161⟩,⟨Z1996,(R Z5223 u87 87),Z1996,Z1996⟩,⟨Z2793,(R (R Z5601 u90 90) u93 93),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z434 65),Z4102,(R Z6718 u70 70),(R u65 Z434 65)⟩,⟨Z1374,(R (R Z4815 u87 87) u93 93),Z7592,Z1374⟩,⟨Z2100,Z5307,Z2100,Z2100⟩,⟨(R u107 Z3045 107),Z5682,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4350 u86 86),(R Z6904 u70 70),(R Z772 u80 80)⟩,⟨(R Z1489 u30 30),(R Z4924 u90 90),(R Z7812 u118 118),(R Z1489 u30 30)⟩,⟨Z2294,(R (R Z5419 u86 86) u87 87),Z2294,Z2294⟩,⟨Z3432,(R Z5771 u96 96),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R Z6030 u70 70),(R u1 Z89 1)⟩,⟨Z1027,(R Z4550 u93 93),Z7191,Z1027⟩,⟨Z1858,Z5022,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R (R Z5522 u87 87) u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z307,Z3884,Z6438,Z307⟩,⟨Z1211,(R Z4738 u90 90),Z7474,Z1211⟩,⟨Z2046,(R Z5242 u90 90),Z2046,Z2046⟩,⟨(R Z2839 u87 87),(R Z5619 u90 90),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4204 u90 90),Z6781,(R u78 Z503 78)⟩,⟨Z1397,(R Z4837 u90 90),Z7636,Z1397⟩,⟨(R (R Z2202 u110 110) u122 122),(R (R Z5327 u87 87) u90 90),(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,⟨(R u128 Z3097 128),(R (R Z5708 u93 93) u96 96),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R Z4398 u87 87),(R Z6941 u70 70),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1586,Z4944,Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R (R Z5438 u86 86) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3493,Z5795,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R (R Z6086 u70 70) u118 118),Z160⟩,⟨Z1045,(R Z4578 u96 96),Z7233,Z1045⟩,⟨Z1887,Z5043,Z1887,Z1887⟩,⟨Z2654,(R Z5554 u87 87),Z2654,Z2654⟩⟩,⟨⟨Z348,Z4016,Z6496,Z348⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),Z4772,Z7507,(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨Z2062,(R Z5263 u93 93),Z2062,Z2062⟩,⟨(R u128 Z2874 128),(R Z5638 u90 90),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4240,(R Z6816 u122 122),(R u107 Z557 107)⟩,⟨Z1420,(R Z4859 u96 96),(R Z7676 u122 122),Z1420⟩,⟨(R u107 Z2230 107),(R Z5368 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3296 128),(R Z5726 u93 93),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z908,(R (R Z4432 u90 90) u96 96),(R (R Z6967 u70 70) u118 118),Z908⟩,⟨(R u16 Z1633 16),(R Z4962 u86 86),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2456 u64 64),(R (R Z5459 u86 86) u93 93),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3543,Z5818,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,Z5846,(R u65 Z22 65)⟩,⟨Z990,(R Z4468 u90 90),(R Z6996 u70 70),Z990⟩,⟨Z1778,(R Z4987 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z5482 u86 86),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,Z3817,Z6312,Z186⟩,⟨(R Z1117 u30 30),Z4646,Z7412,(R Z1117 u30 30)⟩,⟨Z1960,(R Z5210 u86 86),Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R (R Z5588 u90 90) u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z389,(R Z4070 u90 90),Z6630,Z389⟩,⟨Z1315,(R Z4801 u86 86),Z7575,Z1315⟩,⟨Z2088,Z5288,Z2088,Z2088⟩,⟨(R Z2972 u62 62),(R Z5666 u96 96),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4329 u86 86) u96 96),Z6863,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1459,Z4889,(R Z7746 u122 122),Z1459⟩,⟨(R u43 Z2251 43),Z5400,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3353,(R Z5757 u96 96),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z5970,(R u1 Z39 1)⟩,⟨Z1009,(R Z4518 u93 93),(R Z7078 u118 118),Z1009⟩,⟨(R u107 Z1828 107),(R Z5008 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R Z5503 u86 86),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z6402,(R u65 Z237 65)⟩,⟨Z1169,Z4696,(R Z7432 u122 122),Z1169⟩,⟨Z2017,(R Z5229 u87 87),Z2017,Z2017⟩,⟨Z2801,(R (R Z5605 u90 90) u93 93),Z2801,Z2801⟩⟩,⟨⟨Z459,Z4108,(R Z6723 u70 70),Z459⟩,⟨Z1383,(R Z4823 u87 87),(R Z7608 u118 118),Z1383⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5314 u86 86) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3067,Z5687,Z3067,Z3067⟩⟩,⟨⟨(R u16 Z782 16),(R Z4358 u86 86),(R Z6910 u70 70),(R u16 Z782 16)⟩,⟨Z1574,Z4929,(R Z7823 u118 118),Z1574⟩,⟨(R u45 Z2300 45),(R (R Z5423 u86 86) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3437,(R Z5776 u96 96),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R Z6044 u70 70),(R u65 Z117 65)⟩,⟨Z1031,(R Z4558 u96 96),(R Z7200 u122 122),Z1031⟩,⟨Z1866,Z5026,Z1866,Z1866⟩,⟨Z2636,(R (R Z5533 u87 87) u93 93),Z2636,Z2636⟩⟩,⟨⟨Z315,Z3976,Z6456,Z315⟩,⟨Z1215,Z4742,Z7480,Z1215⟩,⟨Z2050,(R Z5247 u93 93),Z2050,Z2050⟩,⟨Z2844,(R Z5624 u90 90),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z522 43),(R Z4212 u93 93),(R Z6789 u118 118),(R u43 Z522 43)⟩,⟨Z1408,Z4845,Z7644,Z1408⟩,⟨(R u43 Z2211 43),(R Z5337 u87 87),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3211,(R (R Z5712 u93 93) u96 96),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4406 u87 87),(R Z6946 u70 70),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1590,Z4949,Z1590,Z1590⟩,⟨(R u45 Z2331 45),(R (R Z5443 u86 86) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,Z5799,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z164,Z3763,Z6110,Z164⟩,⟨Z1065,Z4590,Z7240,Z1065⟩,⟨(R u45 Z1892 45),Z5048,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R Z5561 u87 87),Z2670,Z2670⟩⟩,⟨⟨Z354,Z4028,(R Z6520 u118 118),Z354⟩,⟨Z1255,Z4776,Z7523,Z1255⟩,⟨Z2066,(R Z5268 u96 96),Z2066,Z2066⟩,⟨(R u128 Z2884 128),(R Z5643 u90 90),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u16 Z571 16),Z4252,Z6823,(R u16 Z571 16)⟩,⟨Z1425,(R Z4863 u96 96),(R Z7682 u118 118),Z1425⟩,⟨(R u107 Z2235 107),(R Z5375 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3307 128),(R Z5731 u93 93),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4440 u90 90),(R Z6972 u70 70),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4967 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5464 u86 86) u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,Z5823,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,Z5854,(R u65 Z26 65)⟩,⟨Z995,(R Z4476 u96 96),(R Z7011 u70 70),Z995⟩,⟨Z1782,Z4993,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z5487 u86 86),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3827,Z6330,Z190⟩,⟨Z1152,Z4656,Z7417,Z1152⟩,⟨Z1967,(R Z5214 u86 86),Z1967,Z1967⟩,⟨(R Z2755 u62 62),(R Z5592 u90 90),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4080 u93 93),(R Z6658 u118 118),(R Z402 u70 70)⟩,⟨Z1322,(R Z4805 u86 86),Z7581,Z1322⟩,⟨Z2092,Z5295,Z2092,Z2092⟩,⟨(R u43 Z3018 43),(R Z5671 u96 96),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4334 u86 86),(R Z6872 u122 122),(R u109 Z659 109)⟩,⟨(R Z1463 u90 90),Z4894,(R Z7759 u118 118),(R Z1463 u90 90)⟩,⟨(R u107 Z2271 107),Z5407,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3372,(R Z5762 u96 96),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z5998,(R u1 Z44 1)⟩,⟨Z1018,(R Z4530 u93 93),Z7118,Z1018⟩,⟨Z1840,(R Z5013 u96 96),Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R (R Z5512 u87 87) u90 90),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z260,Z3864,Z6410,Z260⟩,⟨Z1203,Z4708,(R Z7442 u122 122),Z1203⟩,⟨Z2022,(R Z5234 u87 87),Z2022,Z2022⟩,⟨Z2821,(R (R Z5610 u90 90) u96 96),Z2821,Z2821⟩⟩,⟨⟨(R Z480 u14 14),Z4120,Z6742,(R Z480 u14 14)⟩,⟨Z1388,(R (R Z4828 u90 90) u96 96),(R Z7619 u118 118),Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5318 u86 86),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,Z5694,Z3076,Z3076⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4370 u87 87) u90 90),(R Z6932 u70 70),(R u16 Z786 16)⟩,⟨Z1578,Z4933,(R Z7835 u122 122),Z1578⟩,⟨(R u45 Z2309 45),(R (R Z5427 u86 86) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3463,(R Z5782 u96 96),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R Z6058 u70 70),(R u65 Z127 65)⟩,⟨Z1035,(R Z4566 u96 96),Z7222,Z1035⟩,⟨Z1876,Z5032,Z1876,Z1876⟩,⟨Z2646,(R (R Z5542 u87 87) u96 96),Z2646,Z2646⟩⟩,⟨⟨Z328,(R Z3991 u86 86),Z6468,Z328⟩,⟨Z1219,Z4746,Z7489,Z1219⟩,⟨Z2054,Z5254,Z2054,Z2054⟩,⟨Z2852,(R Z5628 u90 90),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z532 43),Z4220,Z6801,(R u43 Z532 43)⟩,⟨Z1412,(R Z4850 u93 93),(R Z7650 u122 122),Z1412⟩,⟨(R u43 Z2222 43),(R Z5345 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3236 u64 64),(R Z5717 u93 93),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4418 u87 87),(R (R Z6955 u70 70) u118 118),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,(R Z4954 u86 86),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5447 u86 86),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3510,Z5806,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z172,Z3773,Z6194,Z172⟩,⟨(R (R Z1093 u86 86) u93 93),Z4602,(R Z7253 u118 118),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u109 Z1918 109),Z5055,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z5567 u87 87),Z2675,Z2675⟩⟩,⟨⟨Z359,Z4038,Z6542,Z359⟩,⟨Z1261,Z4781,(R Z7542 u118 118),Z1261⟩,⟨Z2076,(R Z5272 u96 96),Z2076,Z2076⟩,⟨(R u49 Z2902 49),(R Z5649 u90 90),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4274 u96 96),(R Z6827 u122 122),(R u16 Z582 16)⟩,⟨Z1429,Z4868,Z7692,Z1429⟩,⟨(R u107 Z2239 107),(R Z5379 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3320,(R Z5739 u93 93),Z3320,Z3320⟩⟩,⟨⟨Z953,(R Z4448 u90 90),(R Z6977 u70 70),Z953⟩,⟨Z1742,(R Z4974 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R (R Z5468 u86 86) u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,Z5828,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,Z5836,(R u1 Z4 1)⟩,⟨Z970,(R Z4454 u90 90),(R Z6985 u70 70),Z970⟩,⟨Z1768,(R (R Z4980 u90 90) u93 93),Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R Z5474 u86 86),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z3797,Z6298,Z178⟩,⟨Z1101,Z4624,Z7398,Z1101⟩,⟨(R u109 Z1936 109),Z5199,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2680,(R Z5577 u87 87),Z2680,Z2680⟩⟩,⟨⟨(R u16 Z367 16),Z4056,Z6560,(R u16 Z367 16)⟩,⟨(R (R Z1302 u90 90) u93 93),Z4793,Z7567,(R (R Z1302 u90 90) u93 93)⟩,⟨Z2081,Z5279,Z2081,Z2081⟩,⟨Z2956,(R Z5658 u93 93),Z2956,Z2956⟩⟩,⟨⟨(R Z613 u80 80),Z4304,Z6842,(R Z613 u80 80)⟩,⟨Z1434,Z4877,(R Z7708 u118 118),Z1434⟩,⟨(R u43 Z2244 43),Z5387,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3326,(R Z5747 u93 93),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z5863,(R u65 Z31 65)⟩,⟨Z1000,Z4494,(R (R Z7020 u70 70) u122 122),Z1000⟩,⟨(R u43 Z1801 43),Z5001,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),(R Z5493 u86 86),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3842,Z6340,(R u1 Z195 1)⟩,⟨Z1157,Z4678,Z7423,Z1157⟩,⟨(R (R (R Z1993 u70 70) u110 110) u118 118),(R Z5219 u86 86),(R (R (R Z1993 u70 70) u110 110) u118 118),(R (R (R Z1993 u70 70) u110 110) u118 118)⟩,⟨Z2787,(R (R (R Z5598 u90 90) u93 93) u96 96),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z4096,(R Z6713 u70 70),(R u1 Z414 1)⟩,⟨Z1360,(R Z4810 u86 86),Z7589,Z1360⟩,⟨Z2097,Z5302,Z2097,Z2097⟩,⟨(R u107 Z3037 107),Z5677,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4344 u86 86),(R Z6889 u70 70),(R u16 Z732 16)⟩,⟨Z1481,Z4902,Z7803,Z1481⟩,⟨(R u107 Z2276 107),Z5414,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3401,(R Z5768 u96 96),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,Z6008,(R u65 Z70 65)⟩,⟨Z1024,(R Z4540 u93 93),(R (R Z7168 u118 118) u122 122),Z1024⟩,⟨Z1850,(R Z5018 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z5518 u87 87) u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3881,Z6430,(R Z272 u14 14)⟩,⟨Z1208,Z4734,(R Z7451 u122 122),Z1208⟩,⟨Z2038,(R Z5239 u90 90),Z2038,Z2038⟩,⟨(R Z2836 u87 87),(R (R Z5616 u90 90) u96 96),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4198 u87 87),(R Z6760 u118 118),(R u78 Z496 78)⟩,⟨Z1393,(R Z4833 u90 90),(R (R Z7628 u118 118) u122 122),Z1393⟩,⟨Z2178,(R Z5323 u86 86),Z2178,Z2178⟩,⟨Z3087,Z5702,Z3087,Z3087⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4384 u87 87) u96 96),(R Z6938 u70 70),(R u16 Z797 16)⟩,⟨Z1583,(R Z4941 u93 93),Z1583,Z1583⟩,⟨(R u109 Z2319 109),(R (R Z5435 u86 86) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3488,Z5790,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z157,Z3741,(R Z6074 u70 70),Z157⟩,⟨Z1041,(R Z4574 u96 96),Z7230,Z1041⟩,⟨Z1884,Z5039,Z1884,Z1884⟩,⟨Z2651,(R (R Z5547 u87 87) u96 96),Z2651,Z2651⟩⟩,⟨⟨Z341,(R Z4008 u93 93),Z6482,Z341⟩,⟨Z1246,(R Z4769 u86 86),Z7502,Z1246⟩,⟨Z2059,(R Z5260 u93 93),Z2059,Z2059⟩,⟨(R Z2865 u64 64),(R Z5634 u90 90),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4234,Z6812,(R u107 Z551 107)⟩,⟨Z1417,(R Z4855 u93 93),Z7673,Z1417⟩,⟨(R u107 Z2227 107),(R Z5351 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z5722 u93 93),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z905,(R (R Z4429 u90 90) u96 96),(R Z6964 u70 70),Z905⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z4959 u86 86),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3536,Z5813,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z5842,(R u65 Z19 65)⟩,⟨Z986,(R Z4465 u90 90),(R (R Z6990 u70 70) u122 122),Z986⟩,⟨Z1772,(R Z4984 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z5478 u86 86),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3810,Z6306,Z182⟩,⟨Z1108,Z4632,(R Z7407 u118 118),Z1108⟩,⟨Z1955,Z5207,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z5583 u87 87),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z376,(R Z4063 u86 86),(R Z6614 u118 118),Z376⟩,⟨Z1309,Z4798,Z7572,Z1309⟩,⟨Z2085,Z5284,Z2085,Z2085⟩,⟨(R Z2968 u62 62),(R Z5663 u96 96),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4324 u86 86),Z6856,(R Z617 u80 80)⟩,⟨Z1447,Z4883,(R (R Z7728 u118 118) u122 122),Z1447⟩,⟨(R u43 Z2248 43),Z5393,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3339,(R Z5754 u96 96),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z5903,(R u1 Z36 1)⟩,⟨Z1005,Z4502,(R (R Z7031 u70 70) u118 118),Z1005⟩,⟨(R u107 Z1818 107),(R Z5005 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),(R Z5499 u86 86),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3854,Z6354,(R u65 Z231 65)⟩,⟨Z1164,Z4690,Z7429,Z1164⟩,⟨Z2002,(R (R Z5224 u87 87) u93 93),Z2002,Z2002⟩,⟨Z2795,(R (R Z5602 u90 90) u93 93),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z437 65),Z4103,(R Z6719 u70 70),(R u65 Z437 65)⟩,⟨Z1375,(R (R Z4816 u87 87) u96 96),(R Z7593 u118 118),Z1375⟩,⟨Z2101,Z5309,Z2101,Z2101⟩,⟨Z3047,Z5683,Z3047,Z3047⟩⟩,⟨⟨(R Z773 u80 80),(R Z4352 u86 86),(R Z6905 u70 70),(R Z773 u80 80)⟩,⟨(R Z1490 u30 30),(R Z4926 u93 93),(R (R Z7813 u118 118) u122 122),(R Z1490 u30 30)⟩,⟨(R u45 Z2297 45),(R (R (R Z5420 u86 86) u87 87) u93 93),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3433,(R Z5773 u96 96),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z6032 u70 70),(R u1 Z91 1)⟩,⟨Z1028,(R Z4552 u93 93),Z7192,Z1028⟩,⟨Z1859,Z5023,Z1859,Z1859⟩,⟨Z2628,(R Z5527 u87 87),Z2628,Z2628⟩⟩,⟨⟨Z308,Z3885,(R Z6442 u122 122),Z308⟩,⟨Z1212,Z4739,(R Z7475 u118 118),Z1212⟩,⟨Z2047,(R Z5243 u90 90),Z2047,Z2047⟩,⟨Z2840,(R Z5620 u90 90),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u90 90),Z4206,Z6783,(R Z509 u90 90)⟩,⟨Z1400,(R Z4839 u96 96),Z7638,Z1400⟩,⟨(R Z2203 u110 110),(R (R Z5330 u87 87) u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3098,(R (R Z5709 u93 93) u96 96),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4400 u87 87),(R (R Z6942 u70 70) u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1587,Z4946,Z1587,Z1587⟩,⟨(R u109 Z2326 109),(R (R Z5439 u86 86) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,Z5796,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3760,(R (R Z6088 u70 70) u118 118),Z161⟩,⟨Z1046,(R Z4580 u96 96),(R Z7234 u118 118),Z1046⟩,⟨Z1888,Z5044,Z1888,Z1888⟩,⟨Z2660,(R Z5556 u87 87),Z2660,Z2660⟩⟩,⟨⟨(R Z349 u87 87),Z4020,Z6506,(R Z349 u87 87)⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z4773 u93 93),(R Z7508 u118 118),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2063,(R Z5264 u93 93),Z2063,Z2063⟩,⟨(R u128 Z2875 128),(R Z5639 u90 90),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4242,Z6818,(R u107 Z558 107)⟩,⟨Z1422,(R Z4860 u96 96),(R Z7678 u118 118),Z1422⟩,⟨(R u107 Z2232 107),(R Z5370 u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z5727 u93 93),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z925,(R Z4434 u90 90),(R Z6968 u70 70),Z925⟩,⟨(R u16 Z1642 16),(R Z4963 u86 86),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u128 Z2478 128),(R (R Z5460 u86 86) u93 93),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3546,Z5819,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z5847,(R u65 Z23 65)⟩,⟨Z991,(R Z4470 u93 93),(R (R Z6997 u70 70) u118 118),Z991⟩,⟨Z1779,(R Z4988 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z5483 u86 86),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z3821,Z6320,Z187⟩,⟨Z1149,Z4648,Z7413,Z1149⟩,⟨Z1962,(R (R Z5211 u86 86) u93 93),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z5589 u90 90),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z4074,Z6634,Z398⟩,⟨Z1316,(R (R Z4802 u86 86) u93 93),(R Z7576 u122 122),Z1316⟩,⟨Z2089,Z5289,Z2089,Z2089⟩,⟨Z2999,(R Z5667 u96 96),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4330 u86 86) u96 96),Z6869,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1460 u90 90) u96 96),Z4890,Z7748,(R (R Z1460 u90 90) u96 96)⟩,⟨(R u43 Z2252 43),Z5403,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3355,(R Z5758 u96 96),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,Z5978,(R u1 Z41 1)⟩,⟨Z1014,(R Z4520 u93 93),Z7097,Z1014⟩,⟨Z1833,(R Z5009 u93 93),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z5505 u86 86),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,Z6404,(R u65 Z239 65)⟩,⟨Z1172,Z4698,Z7434,Z1172⟩,⟨Z2018,(R Z5230 u87 87),Z2018,Z2018⟩,⟨Z2807,(R (R Z5607 u90 90) u93 93),Z2807,Z2807⟩⟩,⟨⟨Z463,Z4110,(R Z6725 u70 70),Z463⟩,⟨Z1385,(R Z4825 u87 87),(R Z7610 u122 122),Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5315 u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3073 u64 64),Z5688,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4360 u86 86),(R Z6912 u70 70),(R u16 Z783 16)⟩,⟨Z1575,Z4930,(R (R Z7828 u118 118) u122 122),Z1575⟩,⟨(R u45 Z2301 45),(R (R Z5424 u86 86) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3439,(R Z5778 u96 96),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R Z6050 u70 70),(R u65 Z118 65)⟩,⟨Z1032,(R Z4560 u96 96),(R Z7211 u118 118),Z1032⟩,⟨Z1867,Z5028,Z1867,Z1867⟩,⟨Z2639,(R (R Z5537 u87 87) u93 93),Z2639,Z2639⟩⟩,⟨⟨Z318,Z3984,Z6462,Z318⟩,⟨Z1216,Z4743,(R Z7481 u122 122),Z1216⟩,⟨Z2051,(R Z5248 u96 96),Z2051,Z2051⟩,⟨Z2846,(R Z5625 u90 90),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z525 43),(R Z4214 u96 96),Z6790,(R u43 Z525 43)⟩,⟨Z1409,Z4846,Z7647,Z1409⟩,⟨(R u43 Z2212 43),(R (R Z5342 u90 90) u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3232 u64 64),(R (R Z5713 u93 93) u96 96),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4408 u87 87),(R Z6947 u70 70),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1591,Z4951,Z1591,Z1591⟩,⟨(R u45 Z2334 45),(R (R Z5444 u86 86) u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3501,Z5801,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z165,Z3764,Z6178,Z165⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4592,(R Z7244 u118 118),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u45 Z1898 45),Z5050,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2671,(R Z5562 u87 87),Z2671,Z2671⟩⟩,⟨⟨(R u16 Z355 16),Z4030,(R Z6526 u122 122),(R u16 Z355 16)⟩,⟨Z1257,Z4778,Z7525,Z1257⟩,⟨Z2067,(R Z5269 u96 96),Z2067,Z2067⟩,⟨(R u128 Z2886 128),(R Z5644 u90 90),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4254 u86 86),Z6824,(R u16 Z576 16)⟩,⟨Z1426,(R Z4864 u96 96),(R (R Z7683 u118 118) u122 122),Z1426⟩,⟨(R u107 Z2236 107),(R Z5376 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z5732 u93 93),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4442 u90 90),(R Z6974 u70 70),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z4969 u87 87) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5465 u86 86) u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3569,Z5824,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,Z5856,(R u65 Z27 65)⟩,⟨Z996,Z4478,(R (R Z7012 u70 70) u118 118),Z996⟩,⟨Z1784,Z4994,Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R Z5488 u86 86),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3828,Z6332,Z191⟩,⟨Z1153,Z4662,Z7418,Z1153⟩,⟨Z1969,(R Z5215 u86 86),Z1969,Z1969⟩,⟨(R Z2756 u62 62),(R Z5593 u90 90),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4082 u96 96),(R Z6674 u118 118),(R (R Z403 u70 70) u80 80)⟩,⟨Z1323,(R Z4806 u86 86),Z7583,Z1323⟩,⟨Z2093,Z5297,Z2093,Z2093⟩,⟨(R u107 Z3028 107),Z5672,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z4336 u86 86),Z6875,(R u94 (R u78 Z703 78) 94)⟩,⟨(R Z1464 u96 96),Z4895,(R Z7763 u118 118),(R Z1464 u96 96)⟩,⟨(R u107 Z2272 107),Z5408,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3375,(R Z5763 u96 96),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z6002,(R u65 Z63 65)⟩,⟨Z1019,(R Z4532 u93 93),(R Z7124 u118 118),Z1019⟩,⟨Z1841,(R Z5014 u96 96),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R (R Z5514 u87 87) u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z3866,Z6411,Z263⟩,⟨Z1204,Z4710,Z7445,Z1204⟩,⟨Z2025,(R Z5235 u90 90),Z2025,Z2025⟩,⟨Z2827,(R (R Z5611 u90 90) u96 96),Z2827,Z2827⟩⟩,⟨⟨(R Z484 u14 14),Z4190,Z6751,(R Z484 u14 14)⟩,⟨Z1389,(R Z4829 u90 90),Z7620,Z1389⟩,⟨Z2155,(R Z5319 u86 86),Z2155,Z2155⟩,⟨(R Z3077 u64 64),Z5697,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4372 u87 87) u90 90),(R Z6933 u70 70),(R u16 Z787 16)⟩,⟨Z1579,Z4934,(R Z7837 u118 118),Z1579⟩,⟨(R u45 Z2310 45),(R (R Z5428 u86 86) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3464,(R Z5783 u96 96),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R Z6060 u70 70),(R u65 Z128 65)⟩,⟨Z1036,(R Z4568 u96 96),(R Z7223 u118 118),Z1036⟩,⟨Z1877,Z5033,Z1877,Z1877⟩,⟨Z2647,(R (R Z5543 u87 87) u96 96),Z2647,Z2647⟩⟩,⟨⟨Z330,(R Z3992 u86 86),Z6470,Z330⟩,⟨Z1220,Z4747,Z7491,Z1220⟩,⟨Z2055,Z5255,Z2055,Z2055⟩,⟨Z2853,(R Z5629 u90 90),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),Z4224,Z6803,(R u107 Z542 107)⟩,⟨Z1413,(R Z4851 u93 93),Z7662,Z1413⟩,⟨(R u43 Z2223 43),(R Z5346 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3237,(R Z5718 u93 93),Z3237,Z3237⟩⟩,⟨⟨Z883,(R Z4420 u87 87),(R Z6959 u70 70),Z883⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R Z4955 u86 86) u93 93),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5449 u86 86),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3517,Z5807,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z173,Z3774,Z6206,Z173⟩,⟨(R (R Z1094 u87 87) u93 93),Z4604,(R Z7255 u122 122),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1924 109),(R Z5193 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,(R Z5569 u87 87),Z2676,Z2676⟩⟩,⟨⟨(R u16 Z361 16),Z4040,Z6546,(R u16 Z361 16)⟩,⟨Z1267,Z4783,Z7552,Z1267⟩,⟨Z2077,(R Z5273 u96 96),Z2077,Z2077⟩,⟨(R u113 Z2934 113),(R Z5651 u90 90),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z589,(R Z4276 u96 96),Z6833,Z589⟩,⟨Z1430,Z4870,(R Z7693 u118 118),Z1430⟩,⟨(R u107 Z2240 107),(R Z5381 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,(R Z5742 u93 93),Z3322,Z3322⟩⟩,⟨⟨Z957,(R Z4449 u90 90),(R (R Z6978 u70 70) u118 118),Z957⟩,⟨Z1745,(R Z4975 u87 87),Z1745,Z1745⟩,⟨(R u113 Z2507 113),(R (R Z5469 u86 86) u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,Z5829,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z5838,(R u1 Z8 1)⟩,⟨(R Z983 u87 87),(R Z4456 u90 90),(R Z6986 u70 70),(R Z983 u87 87)⟩,⟨Z1769,(R (R Z4981 u90 90) u96 96),Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R Z5475 u86 86),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z179,Z3799,Z6300,Z179⟩,⟨Z1102,Z4626,Z7399,Z1102⟩,⟨Z1939,Z5202,Z1939,Z1939⟩,⟨Z2681,(R Z5578 u87 87),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z368 16),Z4060,(R Z6562 u122 122),(R u16 Z368 16)⟩,⟨(R Z1304 u90 90),Z4794,Z7568,(R Z1304 u90 90)⟩,⟨Z2082,Z5280,Z2082,Z2082⟩,⟨Z2960,(R Z5659 u93 93),Z2960,Z2960⟩⟩,⟨⟨(R Z614 u80 80),Z4310,Z6843,(R Z614 u80 80)⟩,⟨Z1435,Z4878,(R Z7710 u122 122),Z1435⟩,⟨(R u43 Z2245 43),Z5389,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3328,(R Z5749 u93 93),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z5865,(R u65 Z32 65)⟩,⟨Z1001,Z4496,(R (R Z7023 u70 70) u118 118),Z1001⟩,⟨(R u43 Z1802 43),(R (R Z5002 u93 93) u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),(R Z5494 u86 86),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R Z6342 u122 122),(R u1 Z200 1)⟩,⟨Z1159,Z4680,Z7424,Z1159⟩,⟨(R (R (R Z1994 u70 70) u110 110) u118 118),(R Z5221 u86 86),(R (R (R Z1994 u70 70) u110 110) u118 118),(R (R (R Z1994 u70 70) u110 110) u118 118)⟩,⟨Z2790,(R (R Z5599 u90 90) u93 93),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z420 1),Z4100,(R Z6714 u70 70),(R u1 Z420 1)⟩,⟨Z1362,(R Z4812 u86 86),Z7590,Z1362⟩,⟨Z2098,Z5303,Z2098,Z2098⟩,⟨(R u107 Z3041 107),Z5679,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z750,(R Z4346 u86 86),(R Z6902 u70 70),Z750⟩,⟨(R Z1487 u30 30),(R Z4922 u86 86),(R Z7804 u118 118),(R Z1487 u30 30)⟩,⟨(R u107 Z2277 107),Z5416,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3417,(R Z5769 u96 96),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,Z6010,(R u65 Z71 65)⟩,⟨Z1025,(R Z4542 u93 93),Z7189,Z1025⟩,⟨Z1853,(R Z5020 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R (R Z5520 u87 87) u90 90),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3882,(R Z6434 u118 118),(R Z273 u14 14)⟩,⟨Z1209,(R Z4736 u86 86),(R Z7464 u118 118),Z1209⟩,⟨Z2043,(R Z5240 u90 90),Z2043,Z2043⟩,⟨(R Z2837 u87 87),(R Z5617 u90 90),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4200 u87 87),Z6779,(R u78 Z498 78)⟩,⟨Z1394,(R Z4834 u90 90),Z7633,Z1394⟩,⟨Z2179,(R Z5324 u86 86),Z2179,Z2179⟩,⟨(R u128 Z3095 128),Z5704,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z4388 u87 87),(R Z6939 u70 70),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1584,(R Z4942 u96 96),Z1584,Z1584⟩,⟨(R u109 Z2321 109),(R (R Z5436 u86 86) u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,Z5791,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R Z6078 u70 70),Z158⟩,⟨Z1042,(R Z4575 u96 96),Z7231,Z1042⟩,⟨Z1885,Z5041,Z1885,Z1885⟩,⟨Z2652,(R (R Z5548 u87 87) u96 96),Z2652,Z2652⟩⟩,⟨⟨Z344,(R Z4010 u96 96),(R Z6486 u122 122),Z344⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z4770 u87 87),Z7504,(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨Z2060,(R Z5261 u93 93),Z2060,Z2060⟩,⟨(R Z2866 u64 64),(R Z5635 u90 90),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4236,(R Z6814 u118 118),(R u107 Z554 107)⟩,⟨Z1418,(R Z4856 u93 93),(R Z7674 u118 118),Z1418⟩,⟨(R u107 Z2228 107),(R (R Z5363 u93 93) u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z5724 u93 93),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z906,(R (R Z4430 u90 90) u96 96),(R Z6965 u70 70),Z906⟩,⟨Z1630,(R Z4960 u86 86),Z1630,Z1630⟩,⟨Z2435,(R (R Z5456 u86 86) u93 93),Z2435,Z2435⟩,⟨Z3540,Z5815,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z5843,(R u65 Z20 65)⟩,⟨(R Z988 u87 87),(R Z4466 u90 90),(R Z6993 u70 70),(R Z988 u87 87)⟩,⟨Z1774,(R Z4985 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R Z5480 u86 86),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,Z3811,Z6308,Z184⟩,⟨Z1111,Z4636,Z7408,Z1111⟩,⟨Z1956,(R (R Z5208 u86 86) u87 87),Z1956,Z1956⟩,⟨Z2705,(R Z5585 u87 87),Z2705,Z2705⟩⟩,⟨⟨Z385,(R Z4066 u87 87),(R Z6616 u118 118),Z385⟩,⟨Z1310,(R (R Z4799 u86 86) u87 87),Z7573,Z1310⟩,⟨Z2086,Z5286,Z2086,Z2086⟩,⟨Z2970,(R Z5664 u96 96),Z2970,Z2970⟩⟩,⟨⟨Z618,(R (R Z4326 u86 86) u93 93),Z6857,Z618⟩,⟨Z1448,Z4886,Z7743,Z1448⟩,⟨(R u43 Z2249 43),Z5394,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3351,(R Z5755 u96 96),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z5954 u70 70),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z4514 u93 93) u96 96),(R (R (R Z7032 u70 70) u118 118) u122 122),Z1006⟩,⟨(R u107 Z1819 107),(R Z5006 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R Z5500 u86 86),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z6362,(R u65 Z232 65)⟩,⟨Z1166,Z4691,(R Z7430 u118 118),Z1166⟩,⟨Z2006,(R (R Z5225 u87 87) u96 96),Z2006,Z2006⟩,⟨Z2796,(R (R Z5603 u90 90) u93 93),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z4104,(R Z6720 u70 70),(R u65 Z440 65)⟩,⟨Z1381,(R Z4820 u87 87),Z7594,Z1381⟩,⟨Z2102,Z5311,Z2102,Z2102⟩,⟨Z3052,Z5684,Z3052,Z3052⟩⟩,⟨⟨(R Z774 u80 80),(R Z4354 u86 86),(R Z6906 u70 70),(R Z774 u80 80)⟩,⟨Z1572,(R Z4927 u96 96),Z7818,Z1572⟩,⟨(R u45 Z2298 45),(R (R (R Z5421 u86 86) u87 87) u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3434,(R Z5774 u96 96),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R Z6034 u70 70),(R u1 Z100 1)⟩,⟨Z1029,(R Z4554 u96 96),Z7194,Z1029⟩,⟨Z1862,Z5024,Z1862,Z1862⟩,⟨Z2633,(R Z5528 u87 87),Z2633,Z2633⟩⟩,⟨⟨Z309,Z3886,Z6450,Z309⟩,⟨Z1213,(R Z4740 u93 93),(R Z7477 u122 122),Z1213⟩,⟨Z2048,(R Z5244 u90 90),Z2048,Z2048⟩,⟨Z2841,(R Z5621 u90 90),Z2841,Z2841⟩⟩,⟨⟨Z512,Z4208,Z6787,Z512⟩,⟨Z1401,Z4843,(R Z7639 u118 118),Z1401⟩,⟨(R (R Z2204 u110 110) u122 122),(R Z5335 u87 87),(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,⟨(R Z3102 u122 122),(R (R Z5710 u93 93) u96 96),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4402 u87 87),(R Z6943 u70 70),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,Z4947,Z1588,Z1588⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R Z5440 u86 86) u90 90),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3496,Z5797,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3761,(R (R Z6094 u70 70) u122 122),Z162⟩,⟨Z1063,(R Z4586 u96 96),(R Z7236 u122 122),Z1063⟩,⟨Z1889,Z5046,Z1889,Z1889⟩,⟨Z2664,(R Z5558 u87 87),Z2664,Z2664⟩⟩,⟨⟨(R Z352 u87 87),Z4024,Z6514,(R Z352 u87 87)⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z4774 u96 96),Z7509,(R (R Z1253 u86 86) u96 96)⟩,⟨Z2064,(R Z5265 u93 93),Z2064,Z2064⟩,⟨Z2876,(R Z5640 u90 90),Z2876,Z2876⟩⟩,⟨⟨Z565,Z4244,Z6819,Z565⟩,⟨Z1423,(R Z4861 u96 96),Z7679,Z1423⟩,⟨(R u107 Z2233 107),(R Z5373 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z5728 u93 93),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4436 u90 90),(R (R Z6969 u70 70) u122 122),(R (R Z930 u86 86) u90 90)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z4965 u86 86),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z5461 u86 86) u93 93),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3553,Z5820,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z5851,(R u65 Z24 65)⟩,⟨Z992,(R Z4472 u93 93),(R (R Z6999 u70 70) u122 122),Z992⟩,⟨Z1780,(R Z4990 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z5484 u86 86),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3823,Z6322,Z188⟩,⟨Z1150,Z4652,Z7415,Z1150⟩,⟨Z1964,(R (R Z5212 u86 86) u96 96),Z1964,Z1964⟩,⟨Z2737,(R Z5590 u90 90),Z2737,Z2737⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4076,(R Z6638 u118 118),(R (R Z400 u70 70) u80 80)⟩,⟨Z1317,(R (R Z4803 u86 86) u96 96),Z7578,Z1317⟩,⟨Z2090,Z5291,Z2090,Z2090⟩,⟨(R u43 Z3005 43),(R Z5668 u96 96),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4331 u86 86) u96 96),(R Z6870 u118 118),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1461 u90 90) u96 96),Z4891,(R Z7750 u118 118),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u107 Z2269 107),Z5404,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3357,(R Z5760 u96 96),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z5986,(R u1 Z42 1)⟩,⟨Z1016,(R Z4524 u93 93),Z7110,Z1016⟩,⟨Z1837,(R Z5011 u93 93),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z5507 u86 86),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3862,Z6406,(R Z244 u70 70)⟩,⟨Z1173,Z4700,Z7436,Z1173⟩,⟨Z2020,(R Z5231 u87 87),Z2020,Z2020⟩,⟨Z2810,(R (R Z5608 u90 90) u96 96),Z2810,Z2810⟩⟩,⟨⟨Z474,Z4112,(R (R Z6727 u70 70) u118 118),Z474⟩,⟨Z1386,(R Z4826 u90 90),(R Z7614 u118 118),Z1386⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5316 u86 86) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3074 u64 64),Z5690,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4366 u86 86),(R (R Z6913 u70 70) u118 118),(R u16 Z784 16)⟩,⟨Z1576,Z4931,(R Z7833 u118 118),Z1576⟩,⟨(R u45 Z2306 45),(R (R Z5425 u86 86) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3460,(R Z5779 u96 96),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R Z6052 u70 70),(R u65 Z125 65)⟩,⟨Z1033,(R Z4562 u96 96),Z7215,Z1033⟩,⟨Z1873,Z5030,Z1873,Z1873⟩,⟨Z2642,(R (R Z5539 u87 87) u93 93),Z2642,Z2642⟩⟩,⟨⟨Z320,(R Z3989 u86 86),Z6464,Z320⟩,⟨Z1217,Z4744,(R Z7483 u118 118),Z1217⟩,⟨Z2052,Z5252,Z2052,Z2052⟩,⟨Z2847,(R Z5626 u90 90),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z530 43),(R Z4216 u96 96),Z6794,(R u43 Z530 43)⟩,⟨Z1410,Z4848,(R Z7648 u118 118),Z1410⟩,⟨(R u43 Z2213 43),(R Z5343 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3234 u64 64),(R (R Z5714 u93 93) u96 96),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4410 u87 87),(R Z6949 u70 70),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1592,(R (R Z4952 u86 86) u87 87),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5445 u86 86),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3505,Z5802,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z166,Z3765,Z6182,Z166⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4596,(R Z7246 u122 122),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u45 Z1899 45),Z5051,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2673,(R Z5565 u87 87),Z2673,Z2673⟩⟩,⟨⟨Z356,Z4032,(R Z6528 u122 122),Z356⟩,⟨Z1258,Z4779,(R Z7527 u118 118),Z1258⟩,⟨Z2068,(R Z5270 u96 96),Z2068,Z2068⟩,⟨(R Z2889 u118 118),(R Z5646 u90 90),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4256 u86 86),(R Z6825 u118 118),(R u16 Z577 16)⟩,⟨Z1427,(R Z4865 u96 96),Z7689,Z1427⟩,⟨(R u107 Z2237 107),(R Z5377 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3317,(R Z5735 u93 93),Z3317,Z3317⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4444 u90 90),(R Z6975 u70 70),(R (R Z934 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4970 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z5466 u86 86) u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3570,Z5825,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,Z5857,(R u65 Z28 65)⟩,⟨Z997,Z4488,(R Z7013 u70 70),Z997⟩,⟨(R u43 Z1789 43),Z4997,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z5489 u86 86),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3829,(R Z6334 u118 118),Z192⟩,⟨Z1154,Z4664,(R Z7419 u118 118),Z1154⟩,⟨Z1970,(R Z5216 u86 86),Z1970,Z1970⟩,⟨Z2757,(R Z5594 u90 90),Z2757,Z2757⟩⟩,⟨⟨(R Z404 u80 80),(R Z4084 u96 96),(R Z6676 u118 118),(R Z404 u80 80)⟩,⟨Z1327,(R Z4807 u86 86),(R Z7584 u118 118),Z1327⟩,⟨Z2094,Z5298,Z2094,Z2094⟩,⟨(R u107 Z3031 107),Z5674,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z4338 u86 86),(R Z6878 u118 118),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1465 u90 90) u96 96),Z4897,(R (R Z7764 u118 118) u122 122),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u107 Z2273 107),Z5409,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3378,(R Z5764 u96 96),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,Z6005,(R u65 Z64 65)⟩,⟨Z1020,(R Z4534 u93 93),(R Z7148 u118 118),Z1020⟩,⟨Z1844,(R Z5015 u96 96),Z1844,Z1844⟩,⟨(R u113 Z2604 113),(R (R Z5515 u87 87) u90 90),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z266,Z3868,Z6418,Z266⟩,⟨Z1205,Z4712,Z7447,Z1205⟩,⟨Z2026,(R (R Z5236 u90 90) u93 93),Z2026,Z2026⟩,⟨Z2830,(R (R Z5612 u90 90) u96 96),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z486 78),Z4192,Z6752,(R u78 Z486 78)⟩,⟨Z1390,(R Z4830 u90 90),(R Z7623 u118 118),Z1390⟩,⟨Z2175,(R Z5320 u86 86),Z2175,Z2175⟩,⟨(R Z3078 u64 64),Z5698,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4374 u87 87),(R Z6934 u70 70),(R u16 Z794 16)⟩,⟨Z1580,Z4936,(R (R Z7838 u118 118) u122 122),Z1580⟩,⟨(R u45 Z2311 45),(R (R Z5430 u86 86) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3465,(R Z5785 u96 96),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R Z6062 u70 70),(R u65 Z130 65)⟩,⟨Z1038,(R Z4570 u96 96),(R Z7225 u122 122),Z1038⟩,⟨Z1878,Z5035,Z1878,Z1878⟩,⟨Z2648,(R (R Z5544 u87 87) u96 96),Z2648,Z2648⟩⟩,⟨⟨Z331,(R Z3996 u87 87),Z6472,Z331⟩,⟨Z1221,Z4748,(R Z7497 u118 118),Z1221⟩,⟨Z2056,Z5257,Z2056,Z2056⟩,⟨Z2856,(R Z5631 u90 90),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z545 107),Z4228,Z6806,(R u107 Z545 107)⟩,⟨Z1414,(R Z4852 u93 93),(R Z7663 u118 118),Z1414⟩,⟨(R u43 Z2224 43),(R Z5347 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3246 128),(R Z5719 u93 93),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z894,(R Z4422 u90 90),(R Z6960 u70 70),Z894⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z4956 u86 86) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5450 u86 86),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3519,Z5808,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z175,Z3793,Z6214,Z175⟩,⟨Z1096,Z4608,(R Z7274 u118 118),Z1096⟩,⟨(R u109 Z1925 109),(R Z5195 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z5572 u87 87),Z2677,Z2677⟩⟩,⟨⟨(R u16 Z364 16),Z4046,Z6550,(R u16 Z364 16)⟩,⟨Z1278,(R Z4784 u86 86),Z7554,Z1278⟩,⟨Z2078,(R Z5274 u96 96),Z2078,Z2078⟩,⟨(R (R Z2942 u122 122) u125 125),(R (R Z5653 u93 93) u96 96),(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩,⟨⟨Z605,Z4294,(R Z6835 u118 118),Z605⟩,⟨Z1431,Z4871,Z7694,Z1431⟩,⟨(R u107 Z2241 107),Z5382,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3323,(R Z5743 u93 93),Z3323,Z3323⟩⟩,⟨⟨Z958,(R Z4450 u90 90),(R Z6979 u70 70),Z958⟩,⟨Z1754,(R Z4976 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R (R Z5470 u86 86) u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,Z5831,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z5839,(R u1 Z14 1)⟩,⟨(R Z984 u87 87),(R Z4458 u90 90),(R Z6987 u70 70),(R Z984 u87 87)⟩,⟨Z1770,(R Z4982 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z5476 u86 86),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3800,Z6302,Z180⟩,⟨Z1105,Z4628,Z7405,Z1105⟩,⟨Z1943,Z5204,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z5580 u87 87),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4061 u86 86),(R Z6564 u122 122),(R u16 Z370 16)⟩,⟨(R (R Z1305 u90 90) u93 93),Z4795,Z7570,(R (R Z1305 u90 90) u93 93)⟩,⟨Z2083,Z5281,Z2083,Z2083⟩,⟨Z2961,(R Z5660 u93 93),Z2961,Z2961⟩⟩,⟨⟨Z615,(R (R Z4318 u86 86) u90 90),(R Z6844 u118 118),Z615⟩,⟨Z1437,Z4879,(R Z7714 u118 118),Z1437⟩,⟨(R u43 Z2246 43),Z5391,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3335,(R Z5751 u93 93),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z5867,(R u65 Z34 65)⟩,⟨Z1002,Z4498,(R (R Z7027 u70 70) u118 118),Z1002⟩,⟨Z1807,(R Z5003 u93 93),Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R Z5495 u86 86),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R Z6344 u122 122),(R u1 Z206 1)⟩,⟨Z1160,Z4684,Z7426,Z1160⟩,⟨(R (R (R Z1995 u70 70) u110 110) u118 118),(R (R Z5222 u87 87) u90 90),(R (R (R Z1995 u70 70) u110 110) u118 118),(R (R (R Z1995 u70 70) u110 110) u118 118)⟩,⟨Z2791,(R (R Z5600 u90 90) u93 93),Z2791,Z2791⟩⟩,⟨⟨Z429,Z4101,(R Z6716 u70 70),Z429⟩,⟨Z1371,(R (R Z4813 u87 87) u90 90),Z7591,Z1371⟩,⟨Z2099,Z5304,Z2099,Z2099⟩,⟨(R u107 Z3044 107),Z5681,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z767,(R Z4348 u86 86),(R Z6903 u70 70),Z767⟩,⟨(R Z1488 u30 30),(R Z4923 u87 87),Z7805,(R Z1488 u30 30)⟩,⟨(R u107 Z2278 107),(R (R (R Z5418 u86 86) u87 87) u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3418,(R Z5770 u96 96),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3686,(R Z6014 u118 118),(R Z87 u70 70)⟩,⟨Z1026,(R Z4544 u93 93),Z7190,Z1026⟩,⟨Z1856,Z5021,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z5521 u87 87) u93 93),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3883,(R Z6436 u118 118),Z300⟩,⟨Z1210,(R Z4737 u87 87),(R Z7470 u118 118),Z1210⟩,⟨Z2044,(R Z5241 u90 90),Z2044,Z2044⟩,⟨(R Z2838 u87 87),(R Z5618 u90 90),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z500,(R Z4202 u90 90),Z6780,Z500⟩,⟨Z1395,(R Z4835 u90 90),Z7635,Z1395⟩,⟨Z2196,(R Z5326 u86 86),Z2196,Z2196⟩,⟨(R u128 Z3096 128),Z5706,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R Z4392 u87 87),(R Z6940 u70 70),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1585,Z4943,Z1585,Z1585⟩,⟨(R u109 Z2322 109),(R (R Z5437 u86 86) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,Z5792,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R Z6082 u70 70),Z159⟩,⟨Z1044,(R Z4576 u96 96),Z7232,Z1044⟩,⟨Z1886,Z5042,Z1886,Z1886⟩,⟨Z2653,(R (R Z5550 u87 87) u96 96),Z2653,Z2653⟩⟩,⟨⟨(R Z347 u87 87),(R Z4012 u96 96),Z6494,(R Z347 u87 87)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z4771 u90 90),Z7506,(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2061,(R Z5262 u93 93),Z2061,Z2061⟩,⟨(R u128 Z2871 128),(R Z5637 u90 90),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4238,Z6815,(R u107 Z556 107)⟩,⟨Z1419,(R Z4858 u93 93),Z7675,Z1419⟩,⟨(R u107 Z2229 107),(R Z5365 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3295 128),(R Z5725 u93 93),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z907,(R (R Z4431 u90 90) u96 96),(R Z6966 u70 70),Z907⟩,⟨(R u16 Z1631 16),(R Z4961 u86 86),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u16 Z2450 16),(R (R Z5457 u86 86) u93 93),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3542,Z5817,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z5844,(R u65 Z21 65)⟩,⟨Z989,(R Z4467 u90 90),(R Z6994 u70 70),Z989⟩,⟨Z1775,(R Z4986 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R Z5481 u86 86),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3813,Z6310,Z185⟩,⟨Z1114,Z4640,Z7411,Z1114⟩,⟨Z1959,(R (R Z5209 u86 86) u90 90),Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R (R Z5587 u90 90) u93 93),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,(R Z4068 u87 87),(R Z6624 u122 122),Z386⟩,⟨Z1311,(R (R Z4800 u86 86) u90 90),(R Z7574 u118 118),Z1311⟩,⟨Z2087,Z5287,Z2087,Z2087⟩,⟨(R Z2971 u62 62),(R Z5665 u96 96),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4328 u86 86) u93 93),(R Z6859 u118 118),(R u45 Z634 45)⟩,⟨Z1449,Z4888,(R Z7744 u118 118),Z1449⟩,⟨(R u43 Z2250 43),Z5396,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3352,(R Z5756 u96 96),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,Z5962,(R u1 Z38 1)⟩,⟨Z1008,(R (R Z4516 u93 93) u96 96),Z7070,Z1008⟩,⟨(R u107 Z1827 107),(R Z5007 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R Z5502 u86 86),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,Z6378,(R u65 Z233 65)⟩,⟨Z1167,Z4694,Z7431,Z1167⟩,⟨Z2015,(R Z5226 u87 87),Z2015,Z2015⟩,⟨Z2797,(R (R Z5604 u90 90) u93 93),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z446 65),Z4106,(R Z6721 u70 70),(R u65 Z446 65)⟩,⟨Z1382,(R Z4821 u87 87),(R Z7595 u122 122),Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5313 u86 86) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3061,Z5686,Z3061,Z3061⟩⟩,⟨⟨(R Z775 u80 80),(R Z4356 u86 86),(R Z6907 u70 70),(R Z775 u80 80)⟩,⟨Z1573,Z4928,(R Z7819 u118 118),Z1573⟩,⟨(R u45 Z2299 45),(R (R Z5422 u86 86) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3436,(R Z5775 u96 96),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R Z6042 u70 70),(R u65 Z115 65)⟩,⟨Z1030,(R Z4556 u96 96),(R Z7198 u118 118),Z1030⟩,⟨Z1863,Z5025,Z1863,Z1863⟩,⟨Z2635,(R (R (R Z5532 u87 87) u93 93) u96 96),Z2635,Z2635⟩⟩,⟨⟨Z310,Z3974,Z6454,Z310⟩,⟨Z1214,(R Z4741 u96 96),(R Z7479 u118 118),Z1214⟩,⟨Z2049,(R Z5246 u90 90),Z2049,Z2049⟩,⟨Z2843,(R Z5622 u90 90),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z519 43),(R Z4210 u93 93),Z6788,(R u43 Z519 43)⟩,⟨Z1407,Z4844,(R Z7641 u122 122),Z1407⟩,⟨(R (R Z2206 u110 110) u122 122),(R Z5336 u87 87),(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,⟨(R u45 Z3121 45),(R (R Z5711 u93 93) u96 96),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4404 u87 87),(R (R Z6944 u70 70) u122 122),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1589,Z4948,Z1589,Z1589⟩,⟨(R u45 Z2330 45),(R (R Z5442 u86 86) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3498,Z5798,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z163,Z3762,(R (R Z6096 u70 70) u122 122),Z163⟩,⟨Z1064,(R Z4588 u96 96),Z7238,Z1064⟩,⟨Z1890,Z5047,Z1890,Z1890⟩,⟨Z2666,(R Z5560 u87 87),Z2666,Z2666⟩⟩,⟨⟨Z353,Z4026,(R Z6518 u118 118),Z353⟩,⟨Z1254,Z4775,(R Z7518 u118 118),Z1254⟩,⟨Z2065,(R Z5267 u93 93),Z2065,Z2065⟩,⟨(R u128 Z2883 128),(R Z5642 u90 90),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u16 Z570 16),Z4250,Z6821,(R u16 Z570 16)⟩,⟨Z1424,(R Z4862 u96 96),(R Z7680 u122 122),Z1424⟩,⟨(R u107 Z2234 107),(R Z5374 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z5729 u93 93),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4438 u90 90),(R Z6971 u70 70),(R (R Z931 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4966 u87 87) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5463 u86 86) u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,Z5822,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z5853,(R u65 Z25 65)⟩,⟨Z993,(R Z4474 u96 96),(R Z7010 u70 70),Z993⟩,⟨Z1781,(R Z4992 u96 96),Z1781,Z1781⟩,⟨Z2522,(R Z5485 u86 86),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3826,Z6326,Z189⟩,⟨Z1151,Z4654,Z7416,Z1151⟩,⟨Z1965,(R Z5213 u86 86),Z1965,Z1965⟩,⟨Z2750,(R Z5591 u90 90),Z2750,Z2750⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4078 u93 93),Z6654,(R (R Z401 u70 70) u80 80)⟩,⟨Z1321,(R Z4804 u86 86),Z7580,Z1321⟩,⟨Z2091,Z5294,Z2091,Z2091⟩,⟨(R u43 Z3009 43),(R Z5669 u96 96),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4332 u86 86) u96 96),Z6871,(R u109 Z657 109)⟩,⟨(R (R Z1462 u90 90) u96 96),Z4893,Z7754,(R (R Z1462 u90 90) u96 96)⟩,⟨(R u107 Z2270 107),Z5405,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3359,(R Z5761 u96 96),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z5990,(R u1 Z43 1)⟩,⟨Z1017,(R Z4528 u93 93),Z7113,Z1017⟩,⟨Z1838,(R Z5012 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R (R Z5511 u87 87) u90 90) u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z251,Z3863,Z6409,Z251⟩,⟨Z1201,Z4706,(R Z7440 u118 118),Z1201⟩,⟨Z2021,(R Z5232 u87 87),Z2021,Z2021⟩,⟨Z2816,(R (R Z5609 u90 90) u96 96),Z2816,Z2816⟩⟩,⟨⟨Z475,Z4118,Z6736,Z475⟩,⟨Z1387,(R (R Z4827 u90 90) u93 93),(R Z7616 u122 122),Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5317 u86 86) u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3075 u64 64),Z5693,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4368 u86 86),(R (R Z6915 u70 70) u122 122),(R u16 Z785 16)⟩,⟨Z1577,Z4932,Z7834,Z1577⟩,⟨(R u45 Z2307 45),(R (R Z5426 u86 86) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3462,(R Z5780 u96 96),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z6054 u70 70),(R u65 Z126 65)⟩,⟨Z1034,(R Z4564 u96 96),Z7220,Z1034⟩,⟨Z1875,Z5031,Z1875,Z1875⟩,⟨Z2645,(R (R Z5541 u87 87) u93 93),Z2645,Z2645⟩⟩,⟨⟨Z321,(R Z3990 u86 86),Z6466,Z321⟩,⟨Z1218,Z4745,(R (R Z7484 u118 118) u122 122),Z1218⟩,⟨Z2053,Z5253,Z2053,Z2053⟩,⟨Z2850,(R Z5627 u90 90),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z531 43),Z4218,Z6800,(R u43 Z531 43)⟩,⟨Z1411,(R (R Z4849 u93 93) u96 96),Z7649,Z1411⟩,⟨(R u43 Z2214 43),(R Z5344 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3235 u64 64),(R (R Z5716 u93 93) u96 96),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4412 u87 87),(R Z6953 u70 70),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1597,(R (R Z4953 u86 86) u90 90),Z1597,Z1597⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5446 u86 86),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3506,Z5803,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z167,Z3767,Z6186,Z167⟩,⟨(R (R Z1091 u86 86) u87 87),Z4600,Z7252,(R (R Z1091 u86 86) u87 87)⟩,⟨(R u45 Z1904 45),Z5053,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2674,(R Z5566 u87 87),Z2674,Z2674⟩⟩,⟨⟨(R u16 Z358 16),Z4036,Z6540,(R u16 Z358 16)⟩,⟨Z1260,Z4780,Z7539,Z1260⟩,⟨Z2069,(R Z5271 u96 96),Z2069,Z2069⟩,⟨Z2893,(R Z5647 u90 90),Z2893,Z2893⟩⟩,⟨⟨Z579,(R Z4262 u90 90),Z6826,Z579⟩,⟨Z1428,(R Z4867 u96 96),Z7691,Z1428⟩,⟨(R u107 Z2238 107),(R Z5378 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3318,(R Z5738 u93 93),Z3318,Z3318⟩⟩,⟨⟨Z941,(R Z4446 u90 90),(R Z6976 u70 70),Z941⟩,⟨Z1731,(R Z4973 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R Z5467 u86 86) u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,Z5827,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,Z5859,(R u65 Z29 65)⟩,⟨Z998,Z4490,(R (R Z7014 u70 70) u122 122),Z998⟩,⟨(R u43 Z1792 43),Z4998,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),(R Z5490 u86 86),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3830,(R Z6336 u118 118),Z193⟩,⟨Z1155,Z4672,Z7420,Z1155⟩,⟨(R (R Z1990 u110 110) u118 118),(R Z5217 u86 86),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨(R Z2759 u62 62),(R Z5595 u90 90),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4088,(R (R Z6694 u118 118) u122 122),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1330 u30 30),(R Z4808 u86 86),Z7585,(R Z1330 u30 30)⟩,⟨Z2095,Z5299,Z2095,Z2095⟩,⟨(R u107 Z3033 107),Z5675,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z724,(R Z4340 u86 86),(R (R Z6879 u118 118) u122 122),Z724⟩,⟨Z1477,Z4898,Z7797,Z1477⟩,⟨(R u107 Z2274 107),Z5411,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,(R Z5765 u96 96),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z6006,(R u65 Z65 65)⟩,⟨Z1021,(R Z4536 u93 93),Z7152,Z1021⟩,⟨Z1847,(R Z5016 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R (R Z5516 u87 87) u90 90),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3875,Z6422,(R Z268 u14 14)⟩,⟨Z1206,Z4726,Z7448,Z1206⟩,⟨Z2032,(R (R Z5237 u90 90) u96 96),Z2032,Z2032⟩,⟨Z2834,(R (R Z5613 u90 90) u96 96),Z2834,Z2834⟩⟩,⟨⟨Z489,(R Z4194 u86 86),Z6754,Z489⟩,⟨Z1391,(R Z4831 u90 90),Z7624,Z1391⟩,⟨Z2176,(R Z5321 u86 86),Z2176,Z2176⟩,⟨(R u128 Z3083 128),Z5699,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4380 u87 87) u93 93),(R Z6935 u70 70),(R u16 Z795 16)⟩,⟨Z1581,(R Z4937 u86 86),(R Z7843 u118 118),Z1581⟩,⟨(R u45 Z2312 45),(R (R (R Z5432 u86 86) u90 90) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3467,(R Z5787 u96 96),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R Z6070 u70 70),Z139⟩,⟨Z1039,(R Z4572 u96 96),Z7227,Z1039⟩,⟨Z1879,Z5037,Z1879,Z1879⟩,⟨Z2649,(R (R Z5545 u87 87) u96 96),Z2649,Z2649⟩⟩,⟨⟨Z333,(R Z3998 u90 90),Z6474,Z333⟩,⟨Z1222,Z4750,Z7498,Z1222⟩,⟨Z2057,(R (R Z5258 u93 93) u96 96),Z2057,Z2057⟩,⟨Z2859,(R Z5632 u90 90),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),Z4230,Z6807,(R u107 Z547 107)⟩,⟨Z1415,(R Z4853 u93 93),(R Z7669 u118 118),Z1415⟩,⟨(R u43 Z2225 43),(R Z5348 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3263 u125 125),(R Z5720 u93 93),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z900,(R (R Z4426 u90 90) u93 93),(R Z6961 u70 70),Z900⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z4957 u86 86),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5451 u86 86),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3525,Z5810,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z176,Z3794,(R Z6218 u118 118),Z176⟩,⟨Z1098,Z4612,(R Z7283 u118 118),Z1098⟩,⟨(R u109 Z1930 109),(R Z5197 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,(R Z5573 u87 87),Z2678,Z2678⟩⟩,⟨⟨Z365,Z4048,(R Z6554 u118 118),Z365⟩,⟨Z1296,(R Z4786 u90 90),Z7558,Z1296⟩,⟨Z2079,(R Z5276 u96 96),Z2079,Z2079⟩,⟨Z2949,(R Z5655 u93 93),Z2949,Z2949⟩⟩,⟨⟨Z607,Z4296,Z6840,Z607⟩,⟨Z1432,Z4872,(R Z7695 u122 122),Z1432⟩,⟨Z2242,Z5384,Z2242,Z2242⟩,⟨Z3324,(R Z5744 u93 93),Z3324,Z3324⟩⟩,⟨⟨Z959,(R Z4451 u90 90),(R (R Z6980 u70 70) u122 122),Z959⟩,⟨Z1755,(R Z4978 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R Z5472 u86 86) u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3579,Z5832,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36787 ok36787)
