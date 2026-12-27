import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s32901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 9445831947411052724284) (lf 57349)) (node (lf 131403384971431) (lf 1135030262339436640) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 1135020364117164076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 8707745983091911983112) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879440521) (lf 3162467) (lf 11879440521) (lf 11879440521)) (node (lf 1098981675118133396) (lf 8264979098121896673304) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728711) (lf 9150539923744552026166) (lf 1728711) (lf 1728711)) (node (lf 1990771) (lf 8781415881189735350308) (lf 1990771) (lf 1990771))) (node (node (lf 1548443) (lf 954870333587488792) (lf 1548443) (lf 1548443)) (node (lf 102816351084699) (lf 7822239229252087496734) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 1135039055815114828) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056315) (lf 7674692302657953431590) (lf 2056315) (lf 2056315))) (node (node (lf 57728185999397) (lf 1008901984982138926) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042054213) (lf 1116994970222805032) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 1062977062656868435) (lf 15503777959) (lf 15503777959)) (node (lf 17248952545) (lf 8781496952580097933360) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 9445804936808404729936) (lf 4630683653)) (node (lf 3288719405) (lf 8264852997332330070040) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 9297978763947629002798) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084202605) (lf 8560054940210190172174) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981044251920580612) (lf 3309935) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505339063) (lf 1134990677303197720) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973286937) (lf 1008908577555447866) (lf 5973286937) (lf 5973286937)) (node (lf 16980549875) (lf 8560118002699601379364) (lf 16980549875) (lf 16980549875))) (node (node (lf 794649) (lf 878304192522305566) (lf 794649) (lf 794649)) (node (lf 16980091067) (lf 8855337962174994251806) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 9298276037806919712880) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 8707655929791062081578) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1053944579064422562) (lf 1080971125167358006) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8486430125394151096454) (lf 1135020364117164072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 6936714436824497684488) (lf 136904835915977) (lf 136904835915977)) (node (lf 3383707) (lf 8781695110963702595632) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3440973) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 819738698689380376) (lf 12550856883) (lf 12550856883)) (node (lf 15101206729) (lf 9298086850338686091310) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 6936714443421567451156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 3449251) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136297) (lf 86864371712030) (lf 66524279136297) (lf 66524279136297)) (node (lf 614427) (lf 927851479636213832) (lf 614427) (lf 614427)) (node (lf 16712130791) (lf 8707745998485074772004) (lf 16712130791) (lf 16712130791))) (node (node (lf 10773348923200854310916) (lf 95668450738216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015642808479) (lf 9150593953745941037086) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315726437) (lf 950352991003951142) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131196) (lf 9002857878166480322602) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1433647) (lf 954873085252239432) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1008901980485435436) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 7231889363602151653384) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 9445579743632896262200) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9961593105863866925062) (lf 3490133) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443138213) (lf 8855220865286147522584) (lf 16443138213) (lf 16443138213)) (node (lf 119311307415701) (lf 900819986133090358) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347177) (lf 6272640672762163413028) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 89620398538776) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624059232307) (lf 86866519228446) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321741) (lf 9298167929425630068808) (lf 6510321741) (lf 6510321741)) (node (lf 113643749955257345633878072) (lf 8560054953404329705510) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1035927981061849222) (lf 109964249595948) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 499769) (lf 1008901980485435432) (lf 499769) (lf 499769)) (node (lf 15906676901) (lf 1044951123838697520) (lf 15906676901) (lf 15906676901)) (node (lf 2105473) (lf 9445795908718429044778) (lf 2105473) (lf 2105473))) (node (node (lf 61026049777679) (lf 954876383787122766) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 109956263641132) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 7674674271766769500168) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244331) (lf 8781532987974186729532) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 8707800055974254477374) (lf 155655)) (node (lf 105015105872015) (lf 1135039058432458864) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967755) (lf 1135023662652096556) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 8781587002582412951560) (lf 16175194343) (lf 16175194343))) (node (node (lf 1712265) (lf 3178857) (lf 1712265) (lf 1712265)) (node (lf 31339772796967) (lf 900803493458673688) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 9298167919530025418806) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 6936768495413189017636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120958896783508) (lf 1080971123154092056) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150620029082) (lf 9297978755151535980574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589652184) (lf 9150593980134220103758) (lf 140752589652184) (lf 140752589652184)) (node (lf 16980599027) (lf 9002857875967457067046) (lf 16980599027) (lf 16980599027))) (node (node (lf 57727649128457) (lf 1116999921649516590) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 954873077803057192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642313) (lf 1153051261139943532) (lf 66528037642313) (lf 66528037642313)) (node (lf 141303956250849) (lf 7674701315354766327856) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 9445831971600308535400) (lf 2617319431)) (node (lf 62125695672361) (lf 83565836828696) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 9297996778346138517550) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 8560117990604973473806) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 3441009) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 9150512885654113337368) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885013) (lf 7822347331036307374138) (lf 16711885013) (lf 16711885013)) (node (lf 16712114405) (lf 9445561718239270469668) (lf 16712114405) (lf 16712114405))) (node (node (lf 417827) (lf 107212987531294) (lf 417827) (lf 417827)) (node (lf 4228341807) (lf 1008893184392658974) (lf 4228341807) (lf 4228341807)) (node (lf 1925351) (lf 950373879711924232) (lf 1925351) (lf 1925351)) (node (lf 114852565098911132447113276) (lf 6936804527508742930474) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 26941055131685) (lf 1008908577555300387) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 1080987063388209192) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 8707601867903835865096) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293449) (lf 9445795912016963928112) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205152082650513412) (lf 3408207) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308986035) (lf 927825091356885016) (lf 16308986035) (lf 16308986035)) (node (lf 1728595) (lf 9150593962542034059310) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 6789167512429386874900) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 900806791724859422) (lf 8120639513) (lf 8120639513)) (node (lf 1810635) (lf 1117002666804346952) (lf 1810635) (lf 1810635)) (node (lf 2023655) (lf 8707908128071660404772) (lf 2023655) (lf 2023655))) (node (node (lf 88858040197222780681601030) (lf 113260637044776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 860289795624386718) (lf 9298275992726942973982) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7852630117) (lf 950360687853895722) (lf 7852630117) (lf 7852630117)) (node (lf 9445872510601273245884) (lf 7674728333653995716650) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 34637904994343) (lf 1080973874818842696) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906181) (lf 837769590141796396) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 6789194527430081380360) (lf 16846282987) (lf 16846282987)) (node (lf 3260709) (lf 8560226100085774745656) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11745222791) (lf 3490135) (lf 11745222791) (lf 11745222791)) (node (lf 16443220153) (lf 7379517368183718068248) (lf 16443220153) (lf 16443220153)) (node (lf 9003002018649834406036) (lf 8855337975369133785142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347121) (lf 7674593222366639472676) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 972878684850667668) (lf 783715955561054232) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576050203) (lf 1080950779504066590) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389369933) (lf 954876376337989708) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283577) (lf 6936768496512700645414) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 22542605918217) (lf 123156241842220) (lf 22542605918217) (lf 22542605918217)) (node (lf 466993) (lf 837769590141796392) (lf 466993) (lf 466993)) (node (lf 9003074085041038983332) (lf 936849883133509688) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926889525345) (lf 6936804530807277813808) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 97318524510375) (lf 1008922875703066708) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 1080973869248479276) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 9445561702846107680776) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391789) (lf 8707800054874742849596) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 8707908145663846449220) (lf 1204359)) (node (lf 7010555477762724118670) (lf 711652306961285144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416656582) (lf 1117024657037197356) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194287) (lf 9445831918823750402056) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8855337958876459368472) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 900822185156345914) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 8560081973902582349860) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87421510402190) (lf 89620801191966) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548349) (lf 8264979101420431556638) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 8855446078252865290324) (lf 876645) (lf 876645)) (node (lf 2056427) (lf 8707800042780114944038) (lf 2056427) (lf 2056427))) (node (node (lf 32438747504683) (lf 900819991971561526) (lf 32438747504683) (lf 32438747504683)) (node (lf 125358554259650) (lf 116553870311464) (lf 125358554259650) (lf 125358554259650)) (node (lf 108807751488355205487820872) (lf 6272559592575707807752) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3219847) (lf 9002866888664269963312) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 16174686383) (lf 900803493189976088) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540220488) (lf 9150485876150976970798) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 70926084186217) (lf 8781496933888400261134) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14295441557) (lf 3178869) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 9150539907251877609496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 8855392020763685584954) (lf 15101272217) (lf 15101272217)) (node (lf 9298276040563618513108) (lf 8560136017098110894116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1466531) (lf 1008913529518686238) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 8265069173412979130398) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 950352989795991572) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 9002839863767970807850) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 59926403964965) (lf 1116994973108994106) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 1135039055815114792) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 6789149491433807593480) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293455) (lf 8707709977384637136946) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490004103) (lf 3539279) (lf 13490004103) (lf 13490004103)) (node (lf 12685090995) (lf 1116976278525018136) (lf 12685090995) (lf 12685090995)) (node (lf 1990867) (lf 9298276001523035996206) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 8560081965106489327636) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 1008893184392364062) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056403) (lf 8855365006862502707272) (lf 2056403) (lf 2056403)) (node (lf 70926621122665) (lf 9003074047650059616292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88859811120685952352403462) (lf 123158389325864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657559613) (lf 5100634152) (lf 8657559613) (lf 8657559613)) (node (lf 7852564517) (lf 950373881993625642) (lf 7852564517) (lf 7852564517)) (node (lf 17248936127) (lf 8560226092389193351210) (lf 17248936127) (lf 17248936127))) (node (node (lf 34637770743847) (lf 116559171977292) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906121) (lf 1116992771199516716) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 7674638242969750470664) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 9445795916415010439224) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13892968591) (lf 3318163) (lf 13892968591) (lf 13892968591)) (node (lf 12684927125) (lf 8264961083723387158552) (lf 12684927125) (lf 12684927125)) (node (lf 729111) (lf 954863182198439990) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 6494019616045590200356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3959676955) (lf 878304192119652376) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 6862972508620426952734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 1008922871206674508) (lf 16980353237) (lf 16980353237)) (node (lf 141303956054201) (lf 9445525690541763067942) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 57727649128487) (lf 136350381572140) (lf 57727649128487) (lf 57727649128487)) (node (lf 11806492702015303909424) (lf 1008906378532012072) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 7449927719) (lf 1044951124644003900) (lf 7449927719) (lf 7449927719)) (node (lf 8658034801) (lf 8560118009296671146032) (lf 8658034801) (lf 8658034801))) (node (node (lf 105015240155303) (lf 1117009268907638868) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249052440094493458500) (lf 123151745384492) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 138554371817700) (lf 8707709954294892953608) (lf 138554371817700) (lf 138554371817700)) (node (lf 3457327) (lf 8707908141265799938108) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 8781695128555888640080) (lf 1409359877)) (node (lf 8781505959783715618958) (lf 7379409281792660979736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 7379517380278345973806) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 8560027918612425900046) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3162479) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 954846689524023320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 8855337977568157040698) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250566740) (lf 6936804524210208047140) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 855771350710796430) (lf 878297595452440606) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107757) (lf 900806791993557022) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 9298276022413756923988) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 7010555475006696325162) (lf 2072701) (lf 2072701))) (node (node (lf 90068884532266470469812234) (lf 954870335600754742) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 138546787221544) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 6125057697579801018376) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326211) (lf 8560226095687728234544) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 1080947480969150488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353743) (lf 1008901980485681198) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186161) (lf 8781695092272004923406) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3691192343) (lf 3252619) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 9298167903037351002136) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 9150593969139103825978) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 8707718976887310499876) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773096719422698307588) (lf 1134996726899245086) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819325111) (lf 8855392005370522796062) (lf 12819325111) (lf 12819325111)) (node (lf 1990819) (lf 950362886474530852) (lf 1990819) (lf 1990819)) (node (lf 141304224653501) (lf 7674692304856976687146) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 59927477755949) (lf 109964249628744) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135164195684672269221896) (lf 900815587817930796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 8707610875103090622472) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 7010609525898806263864) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885804043) (lf 3375445) (lf 2885804043) (lf 2885804043)) (node (lf 12685041829) (lf 7379481339386699038744) (lf 12685041829) (lf 12685041829)) (node (lf 64327135043605) (lf 8264979114614571089974) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 8707709960891962720276) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 3539325) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399027) (lf 783713199668428830) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 8855392028460266979400) (lf 2056347) (lf 2056347)) (node (lf 113643749955258445950943320) (lf 6936741474914936373286) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 127005875298439) (lf 136352529055784) (lf 127005875298439) (lf 127005875298439)) (node (lf 516145) (lf 131948911886376) (lf 516145) (lf 516145)) (node (lf 15638241477) (lf 1098994318964588586) (lf 15638241477) (lf 15638241477)) (node (lf 140754267586750) (lf 9003056036550084984874) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 61027123585067) (lf 131954482479180) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262138234951729288) (lf 954865381221548076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478765) (lf 9445525674049088651272) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326247) (lf 9445588753031174275132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 927837191354310790) (lf 3473761) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 846777896962130068) (lf 7379535382582227583000) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1777875) (lf 1135007169977614390) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 7231889378995314442276) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579283) (lf 89620398833688) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 9297942726354516951070) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 1080987063388209228) (lf 778319) (lf 778319)) (node (lf 9445854497302812229816) (lf 8560118003799113007142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31339370061861) (lf 900815593925050414) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 102259682132008) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1071972722408276028) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 7231970450385677025328) (lf 17249050865) (lf 17249050865))) (node (node (lf 131404458762415) (lf 1080987068958376032) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 954876376337989676) (lf 1695823) (lf 1695823)) (node (lf 61030076637231) (lf 7231979435594699227144) (lf 61030076637231) (lf 61030076637231)) (node (lf 3211569) (lf 8781713131959281877052) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 7674728344649111994430) (lf 155653)) (node (lf 105015105904783) (lf 1135030259721961539) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465358) (lf 1008922871206674476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503516619794991923246) (lf 8781532959386884407304) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026924169) (lf 3195235) (lf 14026924169) (lf 14026924169)) (node (lf 1098981675520786580) (lf 8855274908481676066840) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2023635) (lf 9298113876334496874550) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 9002776810074652622884) (lf 7852679219) (lf 7852679219))) (node (node (lf 1548437) (lf 1008895936929988632) (lf 1548437) (lf 1548437)) (node (lf 138001260109995) (lf 8264961087021922041886) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345441489) (lf 1135043453861691468) (lf 141302345441489) (lf 141302345441489)) (node (lf 8389615723) (lf 8560136018197622521894) (lf 8389615723) (lf 8389615723))) (node (node (lf 57727112224777) (lf 1008913530592428078) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734143692805) (lf 1135009369000722472) (lf 46734143692805) (lf 46734143692805)) (node (lf 9076870068535266164902) (lf 1062977069569114216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751857) (lf 9002857881465015205936) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8781713156148537688168) (lf 4630814725)) (node (lf 3288719401) (lf 8855148807692109463576) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412361) (lf 7822257252446690033710) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 8707628892800135020558) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243039678052057092) (lf 3342703) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 7822347312344609701912) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 1080966172667117626) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028069) (lf 8707691955289546227748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 303139) (lf 900809546275553310) (lf 303139) (lf 303139)) (node (lf 2072765) (lf 9150485867354883948574) (lf 2072765) (lf 2072765)) (node (lf 1990885) (lf 950352988990685192) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419772) (lf 9002803834970951778346) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 128654538793122) (lf 900827140340645946) (lf 128654538793122) (lf 128654538793122)) (node (lf 1646665) (lf 1008922871206674472) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 7231862342004387381256) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 9003056039848619868208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388627) (lf 837753097467297816) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 8265096203806836424750) (lf 16174948553) (lf 16174948553)) (node (lf 70926083956785) (lf 6494001592850987663380) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12282175639) (lf 3473785) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 783713199668396062) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 954873077803089992) (lf 1007643) (lf 1007643)) (node (lf 16712130743) (lf 8560226089090658467876) (lf 16712130743) (lf 16712130743))) (node (node (lf 15302172834) (lf 100066497314856) (lf 15302172834) (lf 15302172834)) (node (lf 12819292335) (lf 9298167906335885885470) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 950362886608748582) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345000124) (lf 9445579735936314867754) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26941189349415) (lf 1008916278633300040) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 1080959575597105196) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 7674611221371986198536) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 8707718987882426777656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9961593105864873598986) (lf 3359063) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443138197) (lf 9150368770466037219352) (lf 16443138197) (lf 16443138197)) (node (lf 134704470204565) (lf 7600959378354602573878) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 6494001601647080685604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007049) (lf 107212584583192) (lf 119309428007049) (lf 119309428007049)) (node (lf 33539064422427) (lf 927828389891768350) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402717) (lf 9150666034429723279432) (lf 8389402717) (lf 8389402717)) (node (lf 141303956299961) (lf 8707628905994274553894) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8486322024707295297670) (lf 13086851116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657543225) (lf 1080959575597105192) (lf 8657543225) (lf 8657543225)) (node (lf 16443547845) (lf 1062965522348212272) (lf 16443547845) (lf 16443547845)) (node (lf 70926889590897) (lf 9445831937515448074282) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 61027123585039) (lf 1008919579315667022) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772278987) (lf 927851479636181036) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623630630956) (lf 8560117987306438590472) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260715) (lf 9002893916859104002108) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 9445795919713545322558) (lf 155659)) (node (lf 131404458746023) (lf 1135039060579942512) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717255) (lf 1080987063388209196) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 9002947931467330224136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1712305) (lf 3211625) (lf 1712305) (lf 1712305)) (node (lf 34638441930791) (lf 7600959361861928157208) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 9150666024534118629430) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 7010555471708161441828) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 1116999920173121560) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 7379535385880762466334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589652176) (lf 9298167932724164952142) (lf 140752589652176) (lf 140752589652176)) (node (lf 16980599019) (lf 9445579733737291612198) (lf 16980599019) (lf 16980599019))) (node (node (lf 57728185999369) (lf 1135002774548742190) (lf 57728185999369) (lf 57728185999369)) (node (lf 116561655931074) (lf 1008916274136809512) (lf 116561655931074) (lf 116561655931074)) (node (lf 66528037642281) (lf 6936615357632695353352) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157563659344281824) (lf 8560145030894435418160) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 9445804952201567518828) (lf 2617368583)) (node (lf 7583703085) (lf 783709901133512728) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418185) (lf 7600959373956556062766) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202577) (lf 7010609502809062080526) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1220755) (lf 3457393) (lf 1220755) (lf 1220755)) (node (lf 105015642742935) (lf 9298086838244058185752) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 8265069188806141919290) (lf 14564368537) (lf 14564368537)) (node (lf 16712114389) (lf 7010609514903689986084) (lf 16712114389) (lf 16712114389))) (node (node (lf 1351843) (lf 927848736225869854) (lf 1351843) (lf 1351843)) (node (lf 4228341791) (lf 1080950779504328734) (lf 4228341791) (lf 4228341791)) (node (lf 1990887) (lf 936823495659749384) (lf 1990887) (lf 1990887)) (node (lf 114852675792886373586534460) (lf 7231952432688632627242) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33538393350187) (lf 1008908582051905594) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874309) (lf 1117015860944044072) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063176) (lf 9445471630853560107016) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326217) (lf 7674674294856513683506) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152083657170950) (lf 3440975) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 133603213631667) (lf 954846689523761176) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 9298167915131978907694) (lf 696403) (lf 696403)) (node (lf 111225898279994892218925104) (lf 6936741465019331723284) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 66524279021593) (lf 86866519195678) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056413) (lf 1135017065582264392) (lf 2056413) (lf 2056413)) (node (lf 2023607) (lf 8781695104366632828964) (lf 2023607) (lf 2023607))) (node (node (lf 88859811120685952419553314) (lf 123151745089571) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228358201) (lf 95660598984744) (lf 4228358201) (lf 4228358201)) (node (lf 7315693637) (lf 950362886877184042) (lf 7315693637) (lf 7315693637)) (node (lf 17249034479) (lf 8560172049193664806954) (lf 17249034479) (lf 17249034479))) (node (node (lf 26941189316623) (lf 1117002671837872200) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 100060658843692) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 6936768480020026228744) (lf 16040943819) (lf 16040943819)) (node (lf 3309861) (lf 8707908139066776682552) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13892706439) (lf 3359067) (lf 13892706439) (lf 13892706439)) (node (lf 12416491669) (lf 819738700165857304) (lf 12416491669) (lf 12416491669)) (node (lf 9002984002601856041108) (lf 9150485880549023481910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 8560036937906308562980) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822186296669536392) (lf 878297595049787416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94902964506261946789871642) (lf 1116979577059901470) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305045) (lf 1008919572671742028) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 7674638259462424887334) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727112241189) (lf 123151745310764) (lf 57727112241189) (lf 57727112241189)) (node (lf 8657510449) (lf 900819985864507432) (lf 8657510449) (lf 8657510449)) (node (lf 1892455) (lf 1062965522885083192) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 7010591507102250238000) (lf 8658067569) (lf 8658067569))) (node (node (lf 105015240155307) (lf 1008922871206674499) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928820162629) (lf 1117002666804314156) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399416036) (lf 7231970428395444469768) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457325) (lf 8781587031169715273788) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 9445777908613570691140) (lf 1597575)) (node (lf 8781505959783715651750) (lf 6420178589958019465240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936862535504150670) (lf 1135039055815114796) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507191861423) (lf 6272631653468280750094) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 9150485864056349065240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 7600959380553625829434) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250681444) (lf 8707655926492527198244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 104464276209814) (lf 107212987236382) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094124077) (lf 8855274911780210950174) (lf 4094124077) (lf 4094124077)) (node (lf 942181) (lf 9150593983432754987092) (lf 942181) (lf 942181)) (node (lf 2056379) (lf 8781713119864653971494) (lf 2056379) (lf 2056379))) (node (node (lf 90067113590792198824411146) (lf 900827140072210486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 123151745384488) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 6936642379230459625480) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3252619) (lf 7674728336952530599984) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 16107577518) (lf 83567984312344) (lf 16107577518) (lf 16107577518)) (node (lf 12396716473473078771784) (lf 9298059828740921819182) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695761) (lf 9445579720543152078862) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295441557) (lf 3195253) (lf 14295441557) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 9298113859841822457880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 9150539925943575281722) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 8707709969688055742500) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 1080953531370700830) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 8855364983772758523934) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925315) (lf 950352990869733412) (lf 1925315) (lf 1925315)) (node (lf 141304224719085) (lf 9445561721537805353002) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 59927477723179) (lf 1116999922454822970) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874249) (lf 1135043453861691432) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621465800) (lf 6936723444023752441864) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326223) (lf 9445579740334361378866) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110511187370119) (lf 3244369) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416606373) (lf 1134990677302935576) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 7379535399074901999670) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 6936804515414115024916) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910025) (lf 3441021) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 1080950779504033822) (lf 16711622809) (lf 16711622809)) (node (lf 1728667) (lf 9150512912042392404040) (lf 1728667) (lf 1728667)) (node (lf 70926621122617) (lf 9445795905419894161444) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 100617059360903) (lf 131952334995496) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228325425) (lf 113254932512808) (lf 4228325425) (lf 4228325425)) (node (lf 6778560549) (lf 1044951123436044330) (lf 6778560549) (lf 6778560549)) (node (lf 16846282943) (lf 8707800044979138199594) (lf 16846282943) (lf 16846282943))) (node (node (lf 25841409253391) (lf 116561319460940) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 1135007169977434156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 8560081958509419560968) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 7231979464182001549372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 96217938911367) (lf 3375457) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443220133) (lf 8855256894083166552088) (lf 16443220133) (lf 16443220133)) (node (lf 974919) (lf 1008906378532192310) (lf 974919) (lf 974919)) (node (lf 141303419117745) (lf 6789167521225479897124) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302683) (lf 900809545872900120) (lf 1302683) (lf 1302683)) (node (lf 105016045559987) (lf 7379481342685233922078) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810645) (lf 1080980466318344268) (lf 1810645) (lf 1810645)) (node (lf 136904835801273) (lf 6936777503711955402790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833174537) (lf 136352529055788) (lf 31338833174537) (lf 31338833174537)) (node (lf 1597507) (lf 1116992771199516712) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1062952873400885308) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 8707691961886615994416) (lf 8658034785) (lf 8658034785))) (node (node (lf 97318524477583) (lf 1135023667417153620) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531386436) (lf 131948912148524) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 138554573168868) (lf 8781496930589865377800) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506479) (lf 8781695117560772362300) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 9445777915210640457808) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 711652309108768792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 819750794793762862) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 8707601871202370748430) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1008889885857775640) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 9150485882748046737466) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 7010591500505180471332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 253977) (lf 819744752982736926) (lf 253977) (lf 253977)) (node (lf 1423205656064114732) (lf 7600959365160463040542) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 942187) (lf 9150666047623862812768) (lf 942187) (lf 942187)) (node (lf 70926889558125) (lf 7231916403891613597738) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 90068884532267569981440010) (lf 1008906383028650038) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512007) (lf 1008919572671741992) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 6272631650169745866760) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3490121) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357227327522) (lf 1116976278524985368) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101206735) (lf 1116988373153185838) (lf 15101206735) (lf 15101206735)) (node (lf 62129722499121) (lf 6272631656766815633428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691241495) (lf 3375481) (lf 3691241495) (lf 3691241495)) (node (lf 3825655849) (lf 9150666008041444212760) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 9298167921729048674362) (lf 1007709) (lf 1007709)) (node (lf 7986896951) (lf 9445588739837034741796) (lf 7986896951) (lf 7986896951))) (node (node (lf 10773348923201055662114) (lf 1135014319085289502) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 105015911243935) (lf 9150539910550412492830) (lf 105015911243935) (lf 105015911243935)) (node (lf 1597603) (lf 950373881590972452) (lf 1597603) (lf 1597603)) (node (lf 139104664527037) (lf 8560136020396645777450) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 59927477723173) (lf 927851485340483656) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527523827993837576) (lf 95662612267052) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 6494019600652427411464) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 8560136028093227171896) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 12685041813) (lf 783709903146827800) (lf 12685041813) (lf 12685041813)) (node (lf 102762974726248130400632900) (lf 8855274924974350483510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 9445579723841686962196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410057) (lf 3383707) (lf 3825410057) (lf 3825410057)) (node (lf 34638710399019) (lf 819741997224263710) (lf 34638710399019) (lf 34638710399019)) (node (lf 1126020867216195738) (lf 9298113886230101524552) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 113643749955258445950943288) (lf 7010528451209908797478) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 819750800901554310) (lf 138549404860456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8657559601) (lf 136347495268392) (lf 8657559601) (lf 8657559601)) (node (lf 15638241445) (lf 1153037514493132842) (lf 15638241445) (lf 15638241445)) (node (lf 140754267521214) (lf 9445777894319919530026) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 61026049810447) (lf 136352529055820) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769480) (lf 1008908577555300396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 6936777487219280986120) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424553) (lf 7674728343549600366652) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1171593) (lf 3490145) (lf 1171593) (lf 1171593)) (node (lf 1098981675520901284) (lf 837753098675372056) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1777863) (lf 9298086854736732602422) (lf 1777863) (lf 1777863)) (node (lf 9445818464107209818288) (lf 7674611236765148987428) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550660251) (lf 83567984533528) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610995) (lf 6863008537417445982238) (lf 138001528610995) (lf 138001528610995)) (node (lf 778271) (lf 1117015860944044108) (lf 778271) (lf 778271)) (node (lf 9187586568371679461560) (lf 9445561719338782097446) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26940786647049) (lf 900827139535339566) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 954865381221548072) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1098994320172548156) (lf 16040911047) (lf 16040911047)) (node (lf 17249050849) (lf 7674692308155511570480) (lf 17249050849) (lf 17249050849))) (node (node (lf 131403519221903) (lf 1117015863829921888) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 1008919572671741996) (lf 61028331806735) (lf 61028331806735)) (node (lf 61029808201775) (lf 7674701293364533772296) (lf 61029808201775) (lf 61029808201775)) (node (lf 3244337) (lf 9003074060844199149628) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3326259) (lf 8560172060188781084734) (lf 548869)) (node (lf 131404458746027) (lf 1135030264486920288) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929432590) (lf 1080980466318344236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 8560226073697495678984) (lf 16175194347) (lf 16175194347))) (node (node (lf 14027202703) (lf 3228003) (lf 14027202703) (lf 14027202703)) (node (lf 1499191) (lf 9150422813661565763608) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 8855446061760190873654) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 9445498667844487168036) (lf 16443662515) (lf 16443662515))) (node (node (lf 1810581) (lf 1008913529116033048) (lf 1810581) (lf 1810581)) (node (lf 7010609527555859234970) (lf 8855256897381701435422) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214430691536) (lf 8855392031758801862734) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 8389615675) (lf 8707709970787567370278) (lf 8389615675) (lf 8389615675))) (node (node (lf 31339370061833) (lf 1080971124630487086) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 109956263641128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1099008065611399276) (lf 1908841) (lf 1908841)) (node (lf 141304224751841) (lf 9445579739234849751088) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1105927) (lf 3547567) (lf 9003074085033454960744) (lf 1105927)) (node (lf 7583703087) (lf 9150296712871999160344) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 8264979110216524578862) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 6936768483318561112078) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678253408260) (lf 3375473) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 135802102669479) (lf 8265069170114444247064) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1116994970222952506) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028053) (lf 8781478931584518651940) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 319523) (lf 900827138461597726) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 950362884595482632) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658288700) (lf 9445525692740786323498) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128655344099490) (lf 927848738104918074) (lf 128655344099490) (lf 128655344099490)) (node (lf 57729259987013) (lf 1080980466318344232) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 7674584199774221926408) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211529) (lf 8781713125362212110384) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3490125) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16308953267) (lf 900803493190008856) (lf 16308953267) (lf 16308953267)) (node (lf 16175079633) (lf 8855392014166615818286) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991999184976) (lf 6936723450620822208532) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10671546515) (lf 3506553) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 819741997224230942) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 1008916274136842312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023667) (lf 8707800041680603316260) (lf 2023667) (lf 2023667))) (node (node (lf 1368103) (lf 109964249595944) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 9150666011339979096094) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 950356289807319082) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513899808129212) (lf 8707718980185845383210) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26941189349391) (lf 1008916280780783688) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147913) (lf 1116988373152940076) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 8560054936911655288840) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 8707746009480191049784) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9961593105864873598982) (lf 3408215) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12685090981) (lf 9297942723055982067736) (lf 12685090981) (lf 12685090981)) (node (lf 9003002018649834406084) (lf 7822320307239519846454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 6789149506826970382372) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828746454143238280) (lf 89620398571544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67624059232299) (lf 954849988058644510) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241820749) (lf 9298239987019668127816) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456441) (lf 9445498668943998795814) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26940786663461) (lf 116559171977260) (lf 26940786663461) (lf 26940786663461)) (node (lf 499761) (lf 1116988373152940072) (lf 499761) (lf 499761)) (node (lf 16443547813) (lf 1062965522482430002) (lf 16443547813) (lf 16443547813)) (node (lf 70926889590881) (lf 6936777509209513541680) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 91276186993368266130636814) (lf 1117005970372755534) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128656686538946) (lf 954873077803057196) (lf 128656686538946) (lf 128656686538946)) (node (lf 139104396091627) (lf 8707691939896383438856) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309867) (lf 9445615774628938547260) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 8560226106682844512324) (lf 548883)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 1117015860944044076) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058031) (lf 9445669789237164769288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202697) (lf 3228009) (lf 14027202697) (lf 14027202697)) (node (lf 31339772698647) (lf 7822320290746845429784) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004269683425430) (lf 9298239977124063477814) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 68727329415253) (lf 7231916400593078714404) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 4228112399) (lf 1134996726496591896) (lf 4228112399) (lf 4228112399)) (node (lf 9224218816401005428890) (lf 837756397210255390) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589619408) (lf 9298239990318203011150) (lf 140752589619408) (lf 140752589619408)) (node (lf 16980598971) (lf 7674728331454972461094) (lf 16980598971) (lf 16980598971))) (node (node (lf 89462576903014139050622984) (lf 1135014320159031342) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125357748953282) (lf 1080973869248479272) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129453998121) (lf 7674485120582419595272) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162371) (lf 8707718983484380266544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 9445831973799331790956) (lf 2617434119)) (node (lf 7583703081) (lf 819738698689347608) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 7822320302841473335342) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202545) (lf 8560136005003482988558) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14295408787) (lf 3482023) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 8265096191712208519192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 9150512904345811009594) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 7231970443788607258660) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368227) (lf 954870333990141982) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 1116979577060163614) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 950352989393338382) (lf 1892547) (lf 1892547)) (node (lf 141304224768245) (lf 8560118005998136262698) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 59926672416811) (lf 1008908577555374138) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120437257) (lf 1135030259721961512) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465828) (lf 6272640657369000624136) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162383) (lf 8707691962986127622194) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083657170948) (lf 3457359) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 133603213598867) (lf 1008889885857513496) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 9150666020136072118318) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 6936768486617095995412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 3375485) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 927828389891735582) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 7822347338732888768584) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 9445777891021384646692) (lf 2039929) (lf 2039929))) (node (node (lf 88859811084653856798556166) (lf 123156241842216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 100059182366760) (lf 4228358193) (lf 4228358193)) (node (lf 7315693605) (lf 950363986388828202) (lf 7315693605) (lf 7315693605)) (node (lf 17249034431) (lf 8707746001783609655338) (lf 17249034431) (lf 17249034431))) (node (node (lf 61026184060967) (lf 1135017070347386952) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 1008906378532012076) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 7010555456314998652936) (lf 16040943787) (lf 16040943787)) (node (lf 3326245) (lf 9445777902016500924472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11745353871) (lf 3391835) (lf 11745353871) (lf 11745353871)) (node (lf 16443187365) (lf 7600878297068635340824) (lf 16443187365) (lf 16443187365)) (node (lf 9003002017000365523092) (lf 9298059833138968330294) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 8707610890496253411364) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972878684850667656) (lf 819744752580083736) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 94905178124558541550665770) (lf 1134993975837818910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 1080977167783411788) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 8560081975002093977638) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31339370061863) (lf 123158389325868) (lf 31339370061863) (lf 31339370061863)) (node (lf 1056825) (lf 100060658843688) (lf 1056825) (lf 1056825)) (node (lf 7449944167) (lf 950367286131720252) (lf 7449944167) (lf 7449944167)) (node (lf 8658067553) (lf 7231952435987167510576) (lf 8658067553) (lf 8658067553))) (node (node (lf 97318524510351) (lf 1008922877850550356) (lf 97318524510351) (lf 97318524510351)) (node (lf 59929625468997) (lf 1135017065582231596) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957302051044) (lf 7674692286165279014920) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359023) (lf 9002947960054632546364) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597587) (lf 3244349) (lf 9445795923012080205892) (lf 1597587)) (node (lf 8781442908838841073806) (lf 6715326495137909162008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656526) (lf 1135043453861691436) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040943791) (lf 6789140487533087719438) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9298059816646293913624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 7822320309438543102010) (lf 8120901717) (lf 8120901717)) (node (lf 13724918087124272316500) (lf 9002803831672416895012) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 104464276209806) (lf 89620801224734) (lf 104464276209806) (lf 104464276209806)) (node (lf 8389107771) (lf 9150422816960100646942) (lf 8389107771) (lf 8389107771)) (node (lf 827459) (lf 9298167936022699835476) (lf 827459) (lf 827459)) (node (lf 16846315707) (lf 6789194546121779052586) (lf 16846315707) (lf 16846315707))) (node (node (lf 90068884532267570048622626) (lf 107214598144054) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302198343) (lf 131948912148520) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 7674512142180183867400) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3285391) (lf 8560172052492199690288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 954846689523728408) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 927837185985052718) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 8560145012202737745934) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1745045) (lf 3277173) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651826838) (lf 8855446045267516456984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 9298113878533520130106) (lf 14564270233) (lf 14564270233)) (node (lf 8121147507) (lf 8781496945983028166692) (lf 8121147507) (lf 8121147507))) (node (node (lf 24741763391493) (lf 1080971123556745246) (lf 24741763391493) (lf 24741763391493)) (node (lf 105015911309487) (lf 9298086841542593069086) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925283) (lf 950356289404665892) (lf 1925283) (lf 1925283)) (node (lf 141304224719069) (lf 7010609518202224869418) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33538393350181) (lf 1135009371618508858) (lf 33538393350181) (lf 33538393350181)) (node (lf 57730333745161) (lf 819750793317302316) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117024664621449416) (lf 7674593206973476683784) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178773) (lf 8707718984583891894322) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490135177) (lf 3293521) (lf 13490135177) (lf 13490135177)) (node (lf 12416606357) (lf 6715398552731947221016) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 837769591349788726) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 8707691946493453205524) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 3473789) (lf 1677893641) (lf 1677893641)) (node (lf 136351858475160) (lf 1116979577059868702) (lf 136351858475160) (lf 136351858475160)) (node (lf 2056395) (lf 9298086864632337252424) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 6494019617145101828134) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875364007) (lf 131954482479144) (lf 127005875364007) (lf 127005875364007)) (node (lf 516153) (lf 116553870049320) (lf 516153) (lf 516153)) (node (lf 15906709733) (lf 1062965521945559082) (lf 15906709733) (lf 15906709733)) (node (lf 16577847487) (lf 9445669807928862441514) (lf 16577847487) (lf 16577847487))) (node (node (lf 61026049810471) (lf 123156241842252) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 900822184887795756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930667) (lf 8707655911099364409352) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260711) (lf 7674701321951836094524) (lf 3260711) (lf 3260711)))) (node (node (node (lf 113811198697607) (lf 3408225) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443220117) (lf 9150404799263056248856) (lf 16443220117) (lf 16443220117)) (node (lf 974871) (lf 1080963973643862070) (lf 974871) (lf 974871)) (node (lf 9445818464107210014928) (lf 6936741473815424745508) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269907) (lf 900827138058944536) (lf 1269907) (lf 1269907)) (node (lf 105016045559979) (lf 8264925058224903012382) (lf 105016045559979) (lf 105016045559979)) (node (lf 2072797) (lf 1117009263874179148) (lf 2072797) (lf 2072797)) (node (lf 9445854497302812360920) (lf 6936804525309719674918) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57728185999399) (lf 138549404860460) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 1135007169977434152) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1062965523153518652) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 9445561724836340236336) (lf 8657969249) (lf 8657969249))) (node (node (lf 131403519221927) (lf 1080987066810892384) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285802504266) (lf 136347495530540) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999)) (node (lf 3522863) (lf 9003056046445689634876) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 4630585349) (lf 3440961) (lf 8781713142954398154832) (lf 4630585349)) (node (lf 1450033) (lf 7600770210677578252312) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 8264961095818015064110) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 6936723447322287325198) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1080947480969445400) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288921) (lf 9298059835337991585850) (lf 6510288921) (lf 6510288921)) (node (lf 16712114419) (lf 7231952429390097743908) (lf 16712114419) (lf 16712114419))) (node (node (lf 6509813785) (lf 878301993499017246) (lf 6509813785) (lf 6509813785)) (node (lf 1548475) (lf 7822320294045380313118) (lf 1548475) (lf 1548475)) (node (lf 106994141370981130044981282) (lf 9298240000213807661152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889558077) (lf 7674638261661448142890) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 129205167055019) (lf 1008913531129298998) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503843527) (lf 1080977167783411752) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 6493992579054663139336) (lf 136905372803303) (lf 136905372803303)) (node (lf 3449251) (lf 8781587024572645507120) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 1134990677302902808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16174948559) (lf 1135002771931103278) (lf 16174948559) (lf 16174948559)) (node (lf 70926084153425) (lf 6493992585651732906004) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10268893331) (lf 3408249) (lf 10268893331) (lf 10268893331)) (node (lf 3825655833) (lf 9298239960631389061144) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 9150666026733141884986) (lf 761883) (lf 761883)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274378863047984037892) (lf 10939105320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9298113863140357341214) (lf 12819325103) (lf 12819325103)) (node (lf 8929278100447367282850) (lf 1062965521542905892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104127525053) (lf 8707709972986590625834) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11068532865974057410602) (lf 927851487487967304) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 99135754527527676485861384) (lf 927837185984806956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 6789167505832317108232) (lf 7449960491) (lf 7449960491)) (node (lf 3359007) (lf 8707709980683172020280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43433863667727) (lf 3424597) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220147) (lf 7822203197156533583896) (lf 16443220147) (lf 16443220147)) (node (lf 102762089264516544363790356) (lf 9150422830154240180278) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 8707745989688981749780) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84122774184073) (lf 734173610880778264) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 837756396002181150) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 8855446071655795523656) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950812216) (lf 7231889380094826070054) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1035927981531652258) (lf 138551552344104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1056831) (lf 138546786959400) (lf 1056831) (lf 1056831)) (node (lf 16443613413) (lf 950360688256548912) (lf 16443613413) (lf 16443613413)) (node (lf 140753999085758) (lf 8781713122063677227050) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 34637770711055) (lf 138549404860492) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 1080966172666970156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 7674647250169005228040) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162411) (lf 8560172059089269456956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1450127) (lf 3514795) (lf 1450127) (lf 1450127)) (node (lf 1098981675520901268) (lf 7600896311467144855576) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2023641) (lf 8265096208204882935862) (lf 2023641) (lf 2023641)) (node (lf 9445818464106941382832) (lf 8560054952304818077732) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627475) (lf 107212584878104) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 7379517371482252951582) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1135030259721961548) (lf 1843297) (lf 1843297)) (node (lf 9445854497302006923448) (lf 7010609516003201613862) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727649128485) (lf 107214061273134) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 1008908577555300392) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1153037515701092412) (lf 16040911015) (lf 16040911015)) (node (lf 17249018097) (lf 8560136023695180660784) (lf 17249018097) (lf 17249018097))) (node (node (lf 105015105904807) (lf 1117015860944044099) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197523471) (lf 1080977167783411756) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503521126143666995278) (lf 8560145008904202862600) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3162419) (lf 9445795918614033694780) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 8560226103384309628990) (lf 90119)) (node (lf 131403384971407) (lf 1117024662070427760) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 1117009263874179116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 8707800026287440527368) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1450121) (lf 3342691) (lf 1450121) (lf 1450121)) (node (lf 34638441930803) (lf 9297996766251510611992) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 9150593966940080570422) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 6789194542823244169252) (lf 16577880243) (lf 16577880243))) (node (node (lf 1810621) (lf 1080953530968047640) (lf 1810621) (lf 1810621)) (node (lf 9224227824150620029098) (lf 9150404802561591132190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709823844560) (lf 8855446074954330406990) (lf 123709823844560) (lf 123709823844560)) (node (lf 2072827) (lf 8781496947082539794470) (lf 2072827) (lf 2072827))) (node (node (lf 57728186064937) (lf 1116988376039227438) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 927851479636181032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243881) (lf 1153051255569743955) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224686305) (lf 7231979457584931782704) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 9445795942803289505896) (lf 1006706695)) (node (lf 3288703017) (lf 9297870665461944008728) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192783) (lf 9150422825756193669166) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 8560081961807954444302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876947) (lf 3408241) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 8855364980474223640600) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1135009369000869946) (lf 14564368585) (lf 14564368585)) (node (lf 16980582645) (lf 9002839860469435924516) (lf 16980582645) (lf 16980582645))) (node (node (lf 352291) (lf 89620801486878) (lf 352291) (lf 352291)) (node (lf 4228341815) (lf 954849988058906654) (lf 4228341815) (lf 4228341815)) (node (lf 1876131) (lf 936823494854443016) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672121417788) (lf 8707664936990316838954) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1053944579064422562) (lf 954870335869190202) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57729796874311) (lf 1117009263874179112) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 8560027915313891016712) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227913) (lf 9003074054247129382960) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143286557491204) (lf 3359055) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550824083) (lf 83567984345112) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898670280) (lf 8855446057362144362542) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111225898279995991998988336) (lf 6494019607249497178132) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282159251) (lf 3539321) (lf 12282159251) (lf 12282159251)) (node (lf 8120639529) (lf 837756396002148382) (lf 8120639529) (lf 8120639529)) (node (lf 1810643) (lf 1080973869248512072) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 9445669804630327558180) (lf 16577880247) (lf 16577880247))) (node (node (lf 30239724216359) (lf 13086851112) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 9298239963929923944478) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 950357389318963242) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 9445588743135569625130) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 61026184060971) (lf 1080973872671359048) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 1135002771930857516) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 9445615772429915291704) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10671480967) (lf 3424599) (lf 10671480967) (lf 10671480967)) (node (lf 12685090965) (lf 6863008534118911098904) (lf 12685090965) (lf 12685090965)) (node (lf 8117540287063797563540) (lf 8265042165009354391606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 6936723459416915230756) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 972861642219094152) (lf 107212584615960) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115755) (lf 1008893184392396830) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 9298276015816687157320) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283625) (lf 6789194543922755797030) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338833174565) (lf 116561319460908) (lf 31338833174565) (lf 31338833174565)) (node (lf 1056829) (lf 1135002771930857512) (lf 1056829) (lf 1056829)) (node (lf 15369543845) (lf 950362887816708152) (lf 15369543845) (lf 15369543845)) (node (lf 8658067577) (lf 7010564485504485965872) (lf 8658067577) (lf 8658067577))) (node (node (lf 91277957943850287122137102) (lf 1135020368882270286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921925) (lf 1008916274136809516) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091621) (lf 9002839845076273135624) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326251) (lf 8560226102284798001212) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 711652306692849688) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 1135030259721961516) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 8707908112678497615880) (lf 16175194319) (lf 16175194319))) (node (node (lf 114361021612168) (lf 3309929) (lf 114361021612168) (lf 114361021612168)) (node (lf 65424767508519) (lf 8265042148516679974936) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 9298276005921082507318) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 7674638258362913259556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572064459407374) (lf 1135014318682636312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 7822257243650597011486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 9298276019115222040654) (lf 843877) (lf 843877)) (node (lf 2056435) (lf 8560226090190170095654) (lf 2056435) (lf 2056435))) (node (node (lf 89464347826477860678582280) (lf 878304194132918326) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1026937276696404162) (lf 1117002666804314152) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500509225) (lf 8781289765007005958152) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 8781505959779352690736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 11216124826914795126824) (lf 837753097467265048) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192777) (lf 8265042160611307880494) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 8707709957593427836942) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253525) (lf 3506545) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651925158) (lf 8855392002071987912728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 8265096210403906191418) (lf 16711950553) (lf 16711950553)) (node (lf 16980549845) (lf 7674692301558441803812) (lf 16980549845) (lf 16980549845))) (node (node (lf 1400995) (lf 1008895937332641822) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 1134993975838081054) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 950362884998135822) (lf 1892515) (lf 1892515)) (node (lf 141304224768237) (lf 8707691958588081111082) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 33538124898341) (lf 1008913531397734458) (lf 33538124898341) (lf 33538124898341)) (node (lf 57730333745221) (lf 1117024657037197352) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 6494001586253917896712) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244303) (lf 8560136024794692288562) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10268778631) (lf 3490127) (lf 10268778631) (lf 10268778631)) (node (lf 8929061901273685835922) (lf 1080947480969183256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 7010555462912068419604) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 954849988058611742) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 8265069196502723313736) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 8781713118765142343716) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811120682653817520134) (lf 123151745310760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516157) (lf 109955994976296) (lf 516157) (lf 516157)) (node (lf 7852564549) (lf 950367284923760682) (lf 7852564549) (lf 7852564549)) (node (lf 17249001663) (lf 9445615764733333897258) (lf 17249001663) (lf 17249001663))) (node (node (lf 61026184060943) (lf 113262784528460) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 1080963973643681836) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 7231916385199915925512) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 9003074058645175894072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13892837519) (lf 3490139) (lf 13892837519) (lf 13892837519)) (node (lf 16443187349) (lf 7822239225953552613400) (lf 16443187349) (lf 16443187349)) (node (lf 974937) (lf 927841584031563830) (lf 974937) (lf 974937)) (node (lf 141303419314353) (lf 9445480653445977653284) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878684850651272) (lf 878301993096364056) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558541550665754) (lf 6715398556030482104350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843421) (lf 1135020364117164108) (lf 1843421) (lf 1843421)) (node (lf 141303956185273) (lf 8707655927592038826022) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 26940786663433) (lf 131954482479148) (lf 26940786663433) (lf 26940786663433)) (node (lf 1056817) (lf 954863182198259752) (lf 1056817) (lf 1056817)) (node (lf 7047274535) (lf 950373883201585212) (lf 7047274535) (lf 7047274535)) (node (lf 70926621089889) (lf 7674674293757002055728) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 131403519221931) (lf 1080980471888609364) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 113254932774956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554573168874) (lf 8560136001704948105224) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440943) (lf 9445669817824467091516) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 106663500726406) (lf 3350935) (lf 8707908152260916215888) (lf 106663500726406)) (node (lf 8781505959783715651726) (lf 6862900447727854010392) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416623758) (lf 6863008546213539004462) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 6936714440123032567822) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3342701) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 927825091357147160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 8265042167208377647162) (lf 5973385241) (lf 5973385241)) (node (lf 13724936101522781798484) (lf 9445525689442251440164) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 104464276177038) (lf 107212987269150) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570860077) (lf 9297996769550045495326) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 9298239993616737894484) (lf 876647) (lf 876647)) (node (lf 16846250171) (lf 6936768498711723900970) (lf 16846250171) (lf 16846250171))) (node (node (lf 90068884478223274941366282) (lf 927848737836482614) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893181639) (lf 136347495530536) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 8707529810309797806088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 8707746005082144538672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 32439284424723) (lf 1008889885857480728) (lf 32439284424723) (lf 32439284424723)) (node (lf 14027448521) (lf 954858784151928878) (lf 14027448521) (lf 14027448521)) (node (lf 70926084186193) (lf 8781532962685419290638) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1237015) (lf 3309941) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150593950447406153752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 8855446063959214129210) (lf 16711884953) (lf 16711884953)) (node (lf 8121147495) (lf 9445579732637779984420) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528357437477) (lf 1116999920575774750) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911309471) (lf 8265096195010743402526) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 950360687451242532) (lf 1990851) (lf 1990851)) (node (lf 141304224653533) (lf 7231970447087142141994) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 59926672416805) (lf 1135014320964337722) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 837765192095219756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 9445777898717966041138) (lf 3195157) (lf 3195157)))) (node (node (node (lf 109961364447366) (lf 3342673) (lf 109961364447366) (lf 109961364447366)) (node (lf 16443187379) (lf 6862972505321892069400) (lf 16443187379) (lf 16443187379)) (node (lf 64327672045589) (lf 7822257256844736544822) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192074449) (lf 8560136008302017871892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 3506557) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1134993975837786142) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 8265096218100487585864) (lf 1663131) (lf 1663131)) (node (lf 70926621024313) (lf 6789167522324991524902) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 127005338427527) (lf 136350381572136) (lf 127005338427527) (lf 127005338427527)) (node (lf 8657559609) (lf 123151745122344) (lf 8657559609) (lf 8657559609)) (node (lf 16443580645) (lf 1071972721200316458) (lf 16443580645) (lf 16443580645)) (node (lf 140754267586798) (lf 8707908131370195288106) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 34637770743823) (lf 123158389325900) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560226109437932765320) (lf 102259682132012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712109) (lf 9002803816279254106120) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309863) (lf 8707718990081450033212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 113811198828687) (lf 3440993) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443023509) (lf 9297978751853001097240) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038938879508502) (lf 1116992771199696950) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014896) (lf 7010528450110397169700) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1532059) (lf 83567984271384) (lf 1532059) (lf 1532059)) (node (lf 103916399648939) (lf 9150368773764572102686) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1135023662652096588) (lf 794719) (lf 794719)) (node (lf 9445854497302812360888) (lf 7674674288259443916838) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57727112241161) (lf 138551552344108) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 900822184887795752) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1062952873400983612) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 7010609521500759752752) (lf 17249050873) (lf 17249050873))) (node (node (lf 105015240155279) (lf 1080987063388209219) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285802504260) (lf 138546787221548) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856700463) (lf 9445579717244617195528) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178801) (lf 9445777904215524180028) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 2483200005) (lf 3473729) (lf 9445795929609149972560) (lf 2483200005)) (node (lf 26941189365801) (lf 7822131139562495524888) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412365) (lf 9150404811357684154414) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 6936741461720796839950) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243006692703223812) (lf 3285391) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091751) (lf 1116976278525280280) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 954865381221695546) (lf 8120901705) (lf 8120901705)) (node (lf 139104664576213) (lf 7674674287159932289060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 794655) (lf 837759151492251678) (lf 794655) (lf 794655)) (node (lf 16980091067) (lf 8265042151815214858270) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 9298276029010826690656) (lf 1892581) (lf 1892581)) (node (lf 68727329366077) (lf 8560081977201117233194) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102266259726498) (lf 1080963977066709046) (lf 102266259726498) (lf 102266259726498)) (node (lf 13893165191) (lf 1117005965339246632) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 6789140484234552836104) (lf 132506789404873) (lf 132506789404873)) (node (lf 3514795) (lf 8707908134668730171440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 783709901133545496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353737) (lf 8265069182209072152622) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084153393) (lf 6789140490831622602772) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 8120639543) (lf 9298275989428408090648) (lf 8120639543) (lf 8120639543)) (node (lf 1007691) (lf 9298276008120105762874) (lf 1007691) (lf 1007691)) (node (lf 2040055) (lf 8560172045895129923620) (lf 2040055) (lf 2040055))) (node (node (lf 10773348921001831055364) (lf 13086588968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819325087) (lf 8855446048566051340318) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 1153037514090479652) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 8781496949281563050026) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11068532865974057410596) (lf 954873083104755784) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912455614661) (lf 954858784151683116) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181262891) (lf 6936741458422261956616) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 9002857885863061717048) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9961448981879698046982) (lf 3473749) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12013838485) (lf 8264925054926368129048) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632852) (lf 9297996782744185028662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 9445777882225291624468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094462601) (lf 878288798956634136) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064487963) (lf 900806791724892190) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321749) (lf 9150593976835685220424) (lf 6510321749) (lf 6510321749)) (node (lf 113643749955258445145505848) (lf 7674611237864660615206) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1035923583015338118) (lf 109962102112300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094107697) (lf 95662612267048) (lf 4094107697) (lf 4094107697)) (node (lf 15906676933) (lf 950362887279837232) (lf 15906676933) (lf 15906676933)) (node (lf 137455464202430) (lf 9003074050948594499626) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 61027123585063) (lf 138551552344140) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663051) (lf 1116994970222805036) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 6936804508817045258248) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195179) (lf 8707746011679214305340) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1712271) (lf 3539297) (lf 1712271) (lf 1712271)) (node (lf 1098979476094877844) (lf 7822257240352062128152) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1777815) (lf 8855392018564662329398) (lf 1777815) (lf 1777815)) (node (lf 9445818463007429755056) (lf 8707628904894762926116) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269909) (lf 927848735823216664) (lf 1269909) (lf 1269909)) (node (lf 138001528610987) (lf 819741998700740638) (lf 138001528610987) (lf 138001528610987)) (node (lf 8657838161) (lf 1117024657037197388) (lf 8657838161) (lf 8657838161)) (node (lf 9445854496202495295672) (lf 7231970444888118886438) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31338833158153) (lf 954870335063883822) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 1080966172666970152) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1062965524495695952) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 8707709976285125509168) (lf 17249018081) (lf 17249018081))) (node (node (lf 96218744414351) (lf 1117015865977405536) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 1117005965339246636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995246) (lf 7674728314962298044424) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3195187) (lf 9445804925813288452156) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p32901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c2a490c31b2a00246e88129012642dc3c787fd047e0b646fd828d0ab6159c7028dff0c6a0dd444990bc8f2f1a5c0518797116d42de1478e0b014237b48548e070e3e15248618d95116242dc34b50a9825642a2449c5b90ada178c28e889311922202861d09904d63782860c20b1bf51d063a084cb0e9142ee1bb8390a16300f424650af8e1e1a22855c5730b5920b641690a1913e22d284cc0091ba202841af8dec81430a3c70580091ba204ac694827104ca36546f08143212e156c6ff8e0508b2061c36a8b5501422d6a847c03902bd423646487ce9c0715cc37385ac8f271e4c3e9479b8a3a1e6c44348b3a11e370a433c5bb03291fde3a88e0c8f4317a43cec5c30b8a136a3cac7cf11921fda3c8c2f71111180e3e8834b91961f7a004c009069637ec0f8812b0c06050a1a5c0090f3a1e841a54603a14236542b28e0b0012425c2ad83d7217642646f08e050daa14fc28f87bb1b861e746ff802106ea04ac0ae815f004a00e46c680590f2a180c6fd82a71bba024c341800f0d2a1e443c64795850a42846ca85651c16002484b855b07ae42ec84c8de11c0a1b5429f879d069637ec15387948f7704ac0f481430a42068a3cec12b024e04a46e18ddd03d2050c28f852102ba09043ce47a182560b5c3018dc303d2067a301c2db05ce180a3cec1e90341180e3dd8ddc869742846ca90971bfe0a3c70584590a9e42646f0812b0286156c70286d50c060d2c6f682590f2b377434185970d2a1ff43c8c8c911610d2e1a58de08c0742646f082871bba09641a58dec8b2f024c11c43ed8e7617aa1c4c1d10712370a1d7c0f706110e260e081df211900260048e0b051f1594146c12b028500266da812b00120a348588e04851b42ac6ee90991bc209646f681250ade05d414687190e3e1c747038e0d0ac219a42f585b70b82171c7048dc303aa01f46c68059210e1f443c887df03360c5c0cb428da13237840ba856f0daa150c8508d951166165c1d190bb0d3222c43c787cf2132378436a8543214236540ba856f1166165c1d190bb0d3222d43ca882d0b260a3c14683a5071237fa1d2c3770ace0e321c4d0a11b2a0e8c85d90991bc205d436a85430d1634ac6938d2906ea0df401083af074a0e2423b886310ce1e843ce8873109642bc86086031c0e0fb42ef86310a02302470687851805180e44c861d0ade34ac2b085ed0b6e17042e38e091b86380c843860307c21002860d0991bc205d45d350bf9c1a42f63a88e08a177115422c8dff21730ddc2b3838e916742646f086d50a8642846ca888b0f2222cc34c90b788aa11646ff903386ee159c1c848898b8e0692004c0091b691eee12c8dec814312a42354009a142365484c8de1212e37fc1ba854f004211648598e050daa15bc0ba90b70d321c6400487cf0f1e209c44483890b2618742ed85ef1c0d00266f081750ade04946ca814b07ba070400482330c3a164c44587910f6e40cc05047978f2e1eea85bc1750ade049445888b30f1e1e443e7888b0296164c0e090b58c3a08ca859c12b2163156c0a150af89e611b2856c8c90fb942ae09290a11b2a42646f080930d060a2411e87fd0f1e209c45890971bfe0dd42a7802108b21a541c386cd0daa1b4c1d18e051c1a19bc2d950a18256428470390a98ac2050a852c7d111961ffa850d0991bc204ac138825f04ee37b46ee8e0b0e3e04a434185490286147c290855b1c0a1b5434988b10f1e1f3c3fe90a11b6a429411d82d705ba429e0d28dc2a14b0a14143815d03e237ea850c12902ea0a2485050a3820637b2850c3dd001208f284fc4a7213b13cc234482b917220aa84dc1eb033d426684b8dff0256050c135825304da0994290853f0ac236546ee8e0b1bda381c049845902521a0c38f869711621e3c3fe823f05ae0b7416c8dc31bf607ac0d050978256159c0a1509591721f1a849c54d003e0502848c5d10349423e17b8deca11b3824845c5cd0345422627584a50a0d17be2f785210be5421e093802b03a605323dec8db0f7942162b985aaa1070b1c15f82c9145941f6368907ca10300a42b7814ca0ff2ec45d7868f174941f6318871b1a41384634285570d61379e7088de90da2379a708c6d70daa384283dc5c7034d41e645f88c110392b4e5698ac91646162c5905077918641d64568838a0e736d46e881c31b8541c625684410a0d41be50c8a230b122892836c06720d1380e83681d51c120eac701506d9b860eac6e04ad3a0da2b542c48ad2a0db16342c78b448b6b19b42d9c5b50a3e16ca835c17102ca369a834c0f30221419e1e483c1091941962e6861aa0c7173c0d150618e2e1c5429e43dd8ade053a1ebc3dd08f60f5a82fc37708c6158c1c8505d8b96172426d505b81ea005a82cc4b501d9415e43a859b91a2216a2ccc59b0a1e166282ac8d110e9213e1f083f08f3f1e7c4275053872e105a828c7130eb5413e3868746a09b36bc6e481751ba5412e2e681a6a0930b44183c4b701d903be0cf81a301ee173c2e884da81cb03bc23f80e4860b0c1c26c8304a08f16ec2f150458ada16f43005043841a058a820c5570b5540fe294851f0bd940f607d8112a077128c16186dca073189c3118ff0a06b40d45a0811b156d40de0798112a06b048408f8a24a067365406b8de0a063382470386251ba1076609381d905b60652817c1230279) (ReplayFast.packedGroup 6 0x153470582e51c0d1c7604b81310012369412786810d0a096c7058ded0aa20b8c38e87c921421a4a861c05903a6065a860c1d50ae2430a85fc13103e20a9c0ae41998b6e00246d281230332065c16d81c11bf60a9c40448b389d611a20efc12302ce077c0a54549801236940f481eb1b6a37ec0b385488d2f13bc28543898aba0bde27a874283b300246d281af024607640c98e0900b207ec6c640918a2e0542016c091001236941c48e07005a06ec0d888b2805b00246d286970012369412b8e0b0aa202440918141005a370c17b82f91bda0d3c6fd402d8f8623243ee83891c0e00246d2809105ae00b409190a78b760664823c0591a5701f46c64d27a15a1f0a1c4c09101ee0e2244ac1ed034520be84687c2902b07c41194697803e09546ca45e3824605021c4c02d04a237b41c485ef09ea095408443898cd20d9c70641c982d636d2048c131001236941288ded012202960d781bb1b86222470340918012369412b8e0b0aa209546ca801f04a237b40168131024605043e188c90f9e1f740528091049e0a1414d829d1bf636d40e48dc3034a067c1c485cd03da38246c68571063700ac0a841c983a20b6c0ca81930a2e001c0a84091801236940918551003e05043e4889f0f7204c404880a3002a115422c8dff063607246e1431b834a14841c841c988b237fc0048da50246154400f81410f8e22e440a88950bc615642af8e051c0e1c7c823831b039218c416d90be8bc711646ff8455002a0e420e4c61f0bc5029601682551b2a09446f682571c1607243668245001236940918551003e05043e4889f116a0b5406886810a6e148c3dc80a50d2e115422c83911bfd1e461cd8016814b00246d2801f0d1e02920e4c6810a62148c0048da50246154400f81410f92227c45a86930e321c7438f8e0d1c0e19a42f4402d826200246d281231a523744016816502fa36d4702829d0af20584008803d00760724127825504ae148c29886871b2a382c853848d003e15440a086f30f9616c443883a320ce20bc6ff845786ea11641c341c99ba200246d2802d02ca36d414e813102fa38142bc816100723634009815d0382048c16b824904aa094412b8d951bda382c00f8551039206d46e18141033a1f0c29e88c90aaa1f748698e068393048c0d4805903261f8445c87c7028100b66e8802d03920b5c69581c12182370c22b8791001236942be85791c1238142a38d26a183374401681c91a5607f48684d2b853a04c422b815a9a4f00246d281230352071c2de88b70329115e16b80091b4a00e46c682511bda115c3e188c90fba43546e181c500b2433245bc7e111721f1c09d41c9805a0a7409881c9116e14ac0ae48b782620a74127801102b5202609885290a62058c3fbc011049d07266e8802d053a072469388b7007236341288ded08ae1f0c46487dd0fee20246e14d279ba200b414e81c9026200246d281230a5215e48538e05101209442a38dc3027637b41a687c31bf6232410487dd1b1a1fde02c87f6916f00b414e813102c11e463c880091b4a06a414e813108ae1f0c46487dd0fee01646c69043041238246fd81d98b7a0762404cdd1005a07f46fd8251219d1fde0048da5036a048c0cb90cd0b7a0b6c8608e088393070409881c902c6004401c824f1b1a14c40e290ca83930704294857d034e38240e38dc2805b37440988db5005a070483981cd039238246fd85cd05f2069a016cdd1005a23243e184570f2309446f64463826200246d281a9036e370c3c88e0688af00246d281b505c6095c70542e58aba00246d28023003e37fc6ca837708c60e42171c1230aa204ea016cdb51ba20ae411a81310012369409187cf0fba095412882571b2a37b4705801f036a04e43e388b9112a436445b8dc321ae0b9416d82e31bf61fdc016871d1c1a1d4470485710b7a430a016c0091b4a048c00f81390f92227c45a85511a56349c86d81970a2e146c2df814b029a1a4c34b802d0d72115c14b84c51012234443650db801236942a88123000e053428c856f0d2e38142aa80a08fef00246d285511ba206d4703871f208e40c431c87f6916f00246d281231ba237b40da801f02721f1c45c88950aa206942e685c7116e40c67038e092062178e2dc85e2a1b300246d281231ba206d46da82d721ae43546e150d78fba1f3c0ca81930a2e001c0a650d585f20d346fd50d385ae00246d2812310ce370c17c90d185ee37ec867c34d1bd9429e0048da50352429a866c1230352064a865c1a71b854326253848ca18f1bb46f0488d8c9a16ba37fc03d02c11bde37b847d0dfd1fee3fd88b9111943160818d94a187049c3e787dd029a001c0cb50bfa17e37ea85ece09041e363285bc8db117542662de8e08916f1c7c703478d8f1a003a3c7c1c10a9200ac6fd878f0299224e27a87468ffb04940e0814b029a0a440158dfb040636323c7c571040a38222a4c1c1024a0a2c0a581490ae200ac70482071b19041e18e8107020242440d285cf09b5050e191810702021e742f840a188aa116485d8dfe801304ac0a180a10012374409585210ac2381c0d681b91b8637b418e81a4814302846f6828f1c1600246e8812b2152381c38f85491c1a1d0431c81430ab619fc6094549851e382c84c8de10a921a0c3c74549a13237842a4878f84a637722a4d0a9051e382c0508ded1c0e)) (q (ReplayFast.packedGroup 6 0x52c6da81f31b1a01640cd87e111721f1c0fb8181028507de0048da50327048c09f414b800a37ec0168ddd0272381417281c100123694091829102d6064c0a541a7800a37ec0e0802d1bba00246d2812303da07a40f785c71b1a36d470485eb00560a440b5861d07ba06663e988b9113a17fa0cac0051bf600b46ee80091b4a048c09b81af1b8607b40f48d8d1b6a00ac148816b07ba064e417813e827300146fd813521b504de0168ddd001236940028dfb05b2070409181410f8623243e787dd032a43646e18db503da0a4418d8d8c826b199439d85ee81430544003819a800b07040048da50246028409c8dc3000a06a40d881af026e37447038ded03e207dc0fc8db51b1a38240b3816b00b216f42b88de11c0a199409a819b0fc222e44428269005a37740048da50246382c0cc86830a3904d60048da50272370c00281b11c0e06a46e880a103e236d40b58e050cca07e470485710b7a07dc6c68059005606bc6f68137026a07040168ddd0246064c70586830332147444388170fb21e640a88237001d06662aa8d2906e60dd46ff85f3071a0e4439e83c9020611a209cc0a1001236940f581fd1ba205946da4005814200246d28123000a22e43f082fb1ba205946da820b0412432a002c0a1005a37740048da502461f1c4428139034e07c40fc8db51c12059c2de85711bc20014705820f0332381a002c1230d0600140a0420f80123694091828a834f04e440087c7014200246d281231ba205e40b28de11b6a082c1048e091b1a430c3f38817112e069c7039031041e382c145c26f21263652107c0091b4a048c38f90931bda099c6ca41a7805a37740048da50246069c70586830282000c00f823f1b2a0b7485141a780123694091819985ca050209cc801014200b46ee80091b4a048c28985511c1604e46ca8093047e0b746f681931ba205e40a14193814200246d281f11b6a059c0a1c2691bc104e60048da50aa2382c2a9905f1bfd02860048da5024602846da81f103fa082c1048dd11b8638246c681a921861f8445c87c7027102860048da50142370c0a18e070362064a0a1c199028637b20ccc0a11b8600246d281af0325050e0a181938142370c0048da5027214443e18d8d1192083c8608e08828702846e1802d1bba00246d28123035237440fb81f91b1a38242de8571210e1f3c3e888c911961f0c44181431c161544341813f000b001428e41439a5215740a140a1805a37740048da5025e07ac1028dd11c1215c43fe87cf11921f0c09c81b5036e37b470382f5111100b60048da5024600b46f080a11ba205e417981990f8623243e781931b6a069c86a8dfb0516370c101878f1b190a2e86a8dfb034e064c6da82f303321f0c464802d1bc200246d280a11ba205e486085112179069e0c982f3005a37840048da5014237440bc828b20e62d2a0c9c19305e606643e188c90fba04c40048da5024643546fd82a706be20241a981a71b1a370c8618e090afa05721afd0d51bf60bcc0cc87c311921f740048da5024607f410582092196370a1a9c03902b50bce0508dd1001236940da84631bd90a2e0c98131033d064e0168de1014237440c983531bf5077e145857103bd096e2ae85f0833300b46f080091b4a02846e881790271064e179802d1bc237b4050835f1ba102960f5907a8143435c0168131001236940c9909b1b86028405281b11bda381c3438e0d06da3782050c13121ae064c84d8dc3071200246d280a103e207dc6938db48143028412d8e088143435c09881932136370c1c480091b4a02846da85111a55028686b81310326426c6e181991bda0e240048da502460a9c866857d1c0a058c3a88547219e0044706813b0e3a093c3e48d950a461a04342889f1c1622d4050869484b704c486b81932136370c0cc8ded071200246d2812300fa363486187e111721f1c12d4199871204e43e188c90fba435c0cc82fb83f242646f3419980fa0bec7038389032604e43e188c90fba435c09880091b4a048c6c680590a2236d41538199218638242be865302c6004412785230bd90bee1c481390f8623243ee90d70b760bec6f3c0091b4a048c0e081f7032e01646c642fb9a5616ec1c4819302721f0c46487dd0622435c09880091b4a048c02c8511032e36d40ed82a7219a3824702857d02c600446f341938712435c0048da502460b5c17c82f31b8637b40d781390f8623243ee8193214e381a0c9d0d705f2370c0048da505e637b40d782d7071204e43e188c90fba048c17d904703250e2686b802d1bc200246d28167030236d48668e0485f7435c17d82f91b860bcc03e8d8d03b60e242e08e088713076c70486530bde17b43a88388a1bb171c0d150db869e37b286cc1c103d207646e147f78966123239cc6bf09191a1e33487390bdd0aa6098868705521fdc0b050d79bf6435601683551bc1096e0048da50246097412d8e0b1b2a154400f813e814b00240528da4a1a719942aa90d18af216b2867c02d1bc21b5412e8e0aa19b04c4153857903e20572860c5bd2181432e7048d8d218716f40ed8059032d379e01680090262093c3428751050638346f3871ca14307cc2bc908e827300246d281230271349e6c685118056074c0918511029a143c28b813b1a4e430a288c1230f9e1f4446488cb0f861f7c09d8511218504e609d82e30272) (ReplayFast.packedGroup 6 0x1b7c45d88db108e10041ff805b0bee04541a38b4a927b16045ab84ef1a522d342cb8b5b057e1424285847f096241a416a844500da02145ac8b4b044a3dd22c0cd290b2e2d6c49e893f09ee126c0908a29017e144c834805b00de2d4c2c084ab096a2d545a784df08460e54280887311b6211c20083e116a134a62cb8b5b0ec21dc43b98b5916ae349e27788b696bb1c1c3ac48b7888a142a45acb5d0f0e2d62459c33f207922763bd889789da1422446c49f110f162436f4373a0c20dca442c05510f702bc0724867893210bc280485d88a2136a1b9c33506120c2c125837290b7113439d4835809e029a405c0af01d120262578336900710f420b4801889a22ca3ffc8c110151ff605680168fcf13d438683210e851f8e46d8807052d1f8640c83708fbf183c20847dd8e221c3c29e47d588a242ba3e9c5550b5d1f3e0ed8f808f8f1c4c19f875e8f83113423447938aaa17aa232c44d08c91e3e43e887a8e7b13d439f473b816211a238ec5c10c9a024237fc3470d0f18443ae42378b4608da340c5730aaa2232301c6150c2e14f22f9c69d0d5214f22cbc59706ae2d5a2cbc11f0b2e2b022dbc705062a1c922cbc93d127e04841af8a288b03029c2b5c07b01cd152627a87448a371814304853c8a3312dc07443ed896e0fb228bc4b7041d144e064906c8a2313bc0844463896616a437e43ed815e03a41eec0bd0182005a1c8c0af02110e26058810886e7067429e435f896e02fc83680a705a603a2053c0a7002d0d5e2778353895e1dfc284433789de142218dc39707b50bee46888ce85e70ef4172c85b0523234441a428b91822172143c337019640f20f6c4af03d908f605f80e8847715cc3ab4239a0aa233a11bc6bf0b3a14f438886050ead083e06180e883f71a6c351853c83ef21f43e041ed89da1e1428441df90f621f446241d981861b2c15841a7817e40f20d2c4a90df104f6011813c832b129c279846682a30804845414b809205263e788c90f45050e2c0857f09190506389813f8d961d6209bc5430da2164a09ac12d0b021bfa002c5350a5200cc0af40038006374400283591bf502862aa85ac812315542f6400d825e0692001c0051bf607040168ddd0012369409181351c161544341800d05ce0b646e18ded03da07a40f78d8d1b6a382401582910ae205443e787d11192232c3e187ff047a000c049813f1b2a059c1338de0801b00b46ee81351c161a0c0048da50aa200146fd81c1024634a409b8dc3012236d409681f503e605247048d8d00b2066c3f088b90f8e2004442823b047e0a141438003001a37840a0851d036215ac2b68e0702c23814869803d00761b94379848c812304dc6e1802d1bba04d47058683001236940028dfb0382048c148823b1006227c3ea87e3012236340fd8e090b7a15c4050409180b200ac048819a826f00b46ee81351c161a0c0048da5000a37ec0e0812303da07a40f78d8d1b6a3824148802b0ae208ec8528150826b00246d2814b026e14fc2a685471c0e381433281350273171c2f64135829604dc0028dfb005a37740048da51b860b9c0a18d8d03e636d409a82910fc222e409c4135800a37ec0168ddd05ce00246d2814b026e151c702854d1c0e07040ec81351bd904e628981230271050e0028195001236940a581370a8e38142a68e0700b6086c86986ed0dce37840a18e0c832b052c09b850f000a37ec0e0802d1bba00246d2812303de07d40fd8dc31b6a36341738291005601640a886030335052e0028dfb038200b46ee80091b4a048c2db8517029236d414881951c1207bc0fd814b1b86363470382e70056157432981510fa2232c3ef81d907da37b20cac5b70b7a370c097819505ae06920cac1c10012369409181491b6a145c0168ddd000a37ec14885bd1b8607b46c6802b02a21f4446587ff0a3608ea0a4c1e903ea42646e14137800a37ec0e0802d1bba00246d28123026e052414882871b6a37840f481f503e6370c7048d8d05ce15b402c8e0503361bb43f090d31172381c3e381b1041d05262b580051bf607040168ddd0012369409181951c1207bc0fa81fb1b8636d46c682e70ade00ac02c8e050336155c32c87e111721f4c0a48167218e16b20cac519000a37ec0e0802d1bba00246d281230ae236d40f481f31b863634173805903361f8445c8139900208ea09bc1391c0e052c09b8e08829700146fd81c1005a37740048da5024607bc0fa81fb1b8636d46c6814b052200ac3f0879302a104de09c8e07000a37ec0e0802d1bba00246d28d29026e232c3e287df0ffe052c6e1812f032a0b640838dec832b00b46ee80051bf607a46da8291001236940918195037637b42cb90c4832b00b46ee80051bf607a46da8291001236940918239000605020a5c12305ce06c44334143800a0d5c6fd41378272381c0e0889b026e383431085fe826f1f440028dfb001236940a18e050aae19bc37381371bc2077c8688db4826f1b9c33785570272381c0028dfb038200b46ee80091b4a048c2d685791b6a0a440a88001005636340f68dc3036204dc1348dec82871f4409c8e07001236940a18de104d237b40ca801f04de36520a1c0051bf607040168ddd0012369409185490302370c17381b1116e219a09cc0051bf607040168ddd0012369409182e50aba04e470281951bda1cec0d38dc305ce))) (q (q (ReplayFast.packedGroup 6 0xffa465c559071d232606688c1806a123245fc4eb0a0922e60638016915b10842ed88a387de0ffc423883c913f1df487d489989c6233a448d0d321b103be09780ee910712d487a42378efa08da09ec5530279029609780a4910304bc845487d82de41aa412c177210108fe0969042825304a411f414d824a05320cbc127032d066e093819a870b0dd41c2438786ea0e1a09dc1230275100627c840088bf112c22f445b8896116a280c4f70a01043e27d810e880f13e4203440589f210121ffc4f907fd100e27c84029027209440944c590fa131223bc87d08ed20ee43e883a8f4f22e43d3486b919621aa414c8cb10511ede46587b68f8b232c3e24843915a210a3f5c8ad0fd51f6e46087da90e3230445f486591a2219241fc8d1107d1fa646887e890d3236c434480f91b6203a3f6c8db0fd9205e40b88a290df205c4484857902e215a418c8171061215643888548f6321c43d847a990e21ea23dcc89f0f711476464851c8f1b23243c6486d919222623d6c8c90f591476440851c90d7220c28e44c590de1312434c86b0989219643684c488ef21a423b479990ca11da007c799001d053e092814e90cf13dc43350e781e602fc089503b8d7240ea86dc4b721b5438e3c390e6a13f12d4871457f8e0e427a28bc2d10a2d06562268194855315fc15450c3824e430a44ac12f1129423e096908e82a304bc0a85063825e418a825c12f20950e3e1bb838e8d131144344409b88a6026a0b0c12d02c1058e0968162833f04bc0cf415f825a057a0aec12d02b9056e096815a88db11342364467889a119a235c44d08d50f961bd83e487170ddc1c5438d86ee0e321d0c3790741068609781a0834704bc0d14da580123692127c131049d41260619048a0e71c1c83947d58d8a1f52444c12f1111428609690a0a12304bc8485141802e029c05e80e6a27f13bc89ec4ad0a1144ee3b08808a27313bc256843f0a0d44de27784450f02142a89ac7110e1e182411b85f30ded0d0607980cb06820462234c4a909e6113405a8468a267144c03d9131802e44be0629068a25b0e5c21b83daa2570f841f744698d5611a2894c4f50d4e4472893c5a90de9449603680fb06760452891c0f30a262d340845121818a005a88fc0b9053108ee364823aa23b1c1c88dc3230e8544663a491130e89445e350851aa22b13cc3fe81089ba313cc22680b51ba1444e2f28b4aa22315d42d847498bce1ab43a4510f81e6144c886cb4d0b0103a624580e8a2170e5c246510982ee399a883c3c50919441646b884590fa2112881c86111ad44061ca884f21ff0ee4148c291107d43f62ad85aea1f71be437e869d046d43e617283b6a1ef10fc28650f58886015407390f389120f6a467c49b0eca233a160c2c10d721b72467c8cf0e49382e1668e0aa1e341e41b850ef90460dc2385c70b0e1214f2876c4cd21d713643a350e9903a20de4608836a1cb179c872483390660eda873c4ed116d43962f2853ca1c702fc02a80e6a1c310745f850df8e0e0d1c84f50dd89da1e1c28450db8d860b4437e50d98c1e1d5c3ad84870d960d240388802a1af0b0486ac6b90dbd1cee255873a827f0d1409f50d38c1e01bc3ab8487100543461f0841f093613dc2c7837f072a0edc2008833908e20ca22ec44b08b9433e32588bf118222a2866c6fd0aee1232865c777218f1afc37c50c586fe0eda84cc33921311cee357873aa18308c4221808ea17b1a2c37050b78912039a430c87d10c142be2588508908f236c42350a7825e4372852c6f50faa08da851c299100e2062238c47108de0a6284fc7790c221d6a455c8ad1155427623f848b0df1426612081d8a12705a46e4507b8d5a1d1a839c77720db1afc3ac41a7867e069a39dc44d09e21cea826ceed031641323fac8250fe91fc645687f083b30b340ec48cf8dba0abe15788cea0ab0bec40d50479bfe1b72158c489090e0ac281ec4f10e8d40c6308878a9c1b0a0c14e8280916b113427980b511690abe46888bc855b0ab424582ae9c1702c40618e09895603a26f3c4cb099a0c226eec44b0d1e117a6e8c6af08d1050619c814096af12c4405c0c3059a202a560c241059a09f2514c05520b111266e88ac10892046c51444499bce2d5c6ee84b10a0e112406180af0112039a6ffc59b1179379e6e8811f1581378602780169bbb374456084ef023e2d5a6e8c4491b6b03cc6cac0cb068a044a6c6c0f30222144c04180a701cd34ae226909e9a53112c1bf845a96ab2d5414b480791b6201a1c4c4f307112d6e30a8b4a96b317042f64b55a16e201a5a9c08701c92d460578b4f81ee16025a6c0ab002d218e46d886308ed2d2e36286c90a7924fe3a187450b8215742f6493d889a427245ac4ab08d1208e412882290730c4404e81088b2f02bc2c0c4f506460422224cd29169a165c5ad82bf0d72160456084fb0176046c08f8a2916ae12c4277850720e2106c222843b169e2d645a9849f0b120e5436f88bb1186236c4568863107211dc1db844b08920df45aa80b108cd16066948b4d0b2e2d6c15f858116ae22d449e484d915a213245ac4ef01e6165c5ad8b4d0d7241c45a7849f127e42242838b5508fe12c42259069145201bc05c8b5309f20e5423b886311b622ec81d86df0d1e162445a493f8b2e2d6c24f841b088a10ec5ac8b5316a2162427c839507c2) (ReplayFast.packedGroup 6 0x1fe63fc822ea54718a4950c56d0b294a7e01581e125354a7606d8044a53715c40a6528d80b24a3294cc14d252f165494ac86f0fb111d62be908e852b12dc37e4293852a11d41495293896612dc02b529183fe068a947c1a9205f006c81748958b8e2252946c5bd038e08bc1a581968f2b00ac3ca4207840e068a3cac56f039608bc3ca814c9063012441887aaa5170e542118400a513274c4e88016a507122c3ab87590afa082c155816299db4a0c663842319d94a162169284a50f10842128cc4a50b109c2178cc0a507107c2148cd0a5031044041841881bb00c406e8056a4ff12a427886a508c949f61bf842b201d0f361e688ca8b4b015444180e70b4a122493dd0bb07a949e624c84230a0149de24c84e30a01463e05884f30956119c3e08563071a01548c752758ab20f341c652738b1616245c541ef83de068a938c0b108cd49be9378ea11cd605cc6d3526fa4de059c0bf8db6a4df378c0b48ef8a4a722ac43c484f8852213a6d7cdaf02fa05c40c48d989b5f494c0c1816b1b5d494e9298d9ca4db49b479d8eb103523df2936d26d035606d473e526d9d2206bc78f526b850649a604b824ea4cf01f40458412a4ab126c2169254a4cb05ac0b88e88a4c7193405045498e0e1522930c9ff0b12271292fcf191d1606bc7bb525da4ba497c75c81b91d55497e0da81b71fad49767458f8d03763dda92cd25924b6272421689b8a4b710bc21489d8a4b327e44e2842513c5495e49a893724ab1dbc8fa5251a3ce16b2768c1911db53a560c892509d073a0c76881ad1d29077e0ef86dea4a705dc7315251843e39c211fc57d047d493e27584a50a1149362708500a49713842168500a49313842148500a48f14b4299861aa48b148430d524389e61192920c5c507c948fe25383daa47b068c2e685c70cf548ee29485aaa47321c436f4e479b7603547235115a0b64452919c0f92466045a91bcb4b0eb948d60348016a467032400b52318e0a1c92917c51301f2005a916c7dd16b71d645ad875aa45701bc8e0d133011d213e1bf839509be47044278841107e20dc43a83b70da21402914c0fb0229489e23f848907b1044e0db8e7681f303e40628112a1b303e486c52258dba0abc395522381e60422910c595243f012490ec7a9111d100e1f08402a2430324890521b80da045290cc43b0a15485e24a849f151911de23b86dea42b184433b52138e0a176c39350f7895a43da908c5310bd9483e07a920d87ca136a262c4c511ad482e35c91f0a41317843935207835206dc0da8f3ca40b06bc0d88f7ea403126c900520380e2023a900c49509462ab28ffc5770aea123224ecab1093a344a8f3c55723cd47f609381a9027947ee0d781b51e4947e61bf845ca3ef139c2748cf4a3eb1b740efc1df0a0147ce21c850aa3e312548f7c68f09ce460a1a5c34b0ff147b645e82fb0e4a0c4408451d781ee475a8f5c68f0db947a625985a907a544d635f8759226a1d728afc49322bd003e418800ea3cf15543a051e596b21d5a8f1c37b09b547863089050a3bf054c00b51dd8fba1d5a8edc5c10a79476607b824123af1c4c18451d5833a0c2a8e9c17b1ee947468e88a4b093a300a8e8c497092229328e7c5e310621f328e6c4b1066d472e2af838ca393158c1c684eb20e1471e1d0848ca38b12c444e51c3919a1c828e0c4e5109e457422d4dff88b637fc36c51bf8e0a21a223bc4771189204e40988d8a29302c42559148a37b1c4c3af51bb890e0f6a8dcc871106e236a8dbc04101c946d602a80e4a227179c88951b387c221a28d8c47d0916039a8d7c4f50d16446a8d6c563071d46ae1ca88ce80d701ac00b407380e6005a8d4c4f521d508fe01c823ea1d7160419190eaa34f163c86b51a5896e0b4c44f431f8e1a0c7c3a3489f8d7e227a8d1c513014d46863bb8707233f1afc3ab519d817e41a28cdc4c70211384613c8e11050503b624580eca333213443c519787aa0f6c8cac5592175464e0579188a323120c26d518f81ce463606091409b1b02fc6c646158c2e18540fd518b8aaa2d628c4c2d301c9461e1be868b08c94616191874485e70dfc27282f308b9460e823845ea30302d4233517fa2061c828bec83f07ed45ee2458112a2f30fd425f8720a2ef09bc1348108a2eb1a2c22d51738d960d143af516d81ee0c84386916ca2e30cfc8b7c7130eb1456e07b871322b5405622a837f071640523dfc84d0f7d45b63a2874309b615742e285ec8d8f174c1fb42458d8e091434448bf894a22fa181c30309b50b9630c841484870b9422d40c7818e090a207d05d081e0f9286ac2c321a945ae1cb8412a2d3158c85d5167872a10028b2c59310d6222a3c4c4af0f1214328b1c4ef20e122e606688b8a0af415c22d5161907e0fd28afc37f08ba0fbc8aec84310bd456e3ab840909b5453e289914ea1f313941bf90f908b94566252889ca2af0ffc32291558f3e22ba8a9c0b50d61454641f884e85230edc14883eea29f01fc898514d88fe41a28a5c8d30e49090e121809aa29313cc23387c1228f158c1c651459bfe116a8a1c4ed0ef6142a87dc4af21eb13bc2834fc98b123f2286cc0c501350b861708868a1a71c1c3ad48878ede221a821c77b2085422e2ac838c91b7236c36c50818b9a0032835c7650d1e40ea821c6cb16b9236e23983b691a31c1c3ab48cf87c2)) (q (ReplayFast.packedGroup 6 0x4d4a9bcc225045628fa9bbc37120aa12ea9bac5f726e6455432353738bee100a7dad0cf0dbd3eb6116822b08913c9e1a190429e4321144574b5d8ef62d72711c12f002d386e74992051e410b9e7de8f2f05ba3eb216dce2f1c3606bc71142d985b23d147da82dd1fad0b6616d8f3d05b23c9a16dc2e705b63ec29b8cf2f0daa3d7a9b7c379089e1232907c453241d4db62ef8646a28b12548a2536b83ea07c43af518d88fe463297ec06902a64bf29b4c24726c5444630888650ef244429b3c479090a039a741ce8326ce06dc0d48f5ea6cf3e9c0d88f22a6cb148429485b0a6c702f404d53619f2a0d947ee535f9ef23a340dd8f9681d311f4074535d82ae05829adc0c1007d4d668bc84b500aa4504293852f217616b49134fd5826204b41594fd388b239327c4cf8906b20d3c7bc8f7b07d63dfa7c4cfd306ca3e247c683eb1f0d3f4e7eb8fd307d63f5285bc47b216d4d5e9ab836106d23e129abcf7506ca3f027b5cf6b06c20d541b48f769ed74d5c7b583651f714d5e1ac834f1ed14bf61cd803ea2f301548bc92fca22319f433d855522214d5619e82ed206246f2432c7070c221de43ab46db96e2089c5e6424381ea04c4127853720b5013622584e510c9012e24f84e906fe1a3c12183b68003012c000804c88df1b6c23786e085e710ac2c482f2a6a7139424a935290731ae415f868f10714d4e2c4837f228b451437051bf81e246fa391c4950e454d3e1958315269d4d4614182790d0a093a9a7d21311b2208c1b89345045a112248ec91b123a005a029c0c100a6039a9a6c0f7063a0e429a5c4b109de02242835349816224f2363c6c723510ef621583bca68f13cc07b831d22d702d408448c3886e45aa1dec4e506fe128c4468589117a230c2cd907508ba03541de5345862608ac1b8534388420f842ed858926754ce62ed9339097547c65578a8d1546176c2c4842b07c20e548ab4839892a489441c91f0886b12b421a8506a683176c2f08ae8a67f13a41bf9046a67b01441cd83d707b210dc23c920ca2fb1394446837f22fa22f299cc49f0856234c46a887111564ce299dc49f09d21a3c1bf91b910820fba99cc5db0b121b841b4864aa66b13bc99a510389d21a3c1bf85b72206116a99bc43b20ee11ec283507780e2186420b47c18f82130c345837d0dc241dc1db5335894a02d43e053338842191a998c31306e14cbe21d850708f611fc20984d702214cb627291f88193032404a8016a657162c2c48a308f2b05c43ca521389d2484a443c499110d0bce24982f2a1f3124c87c4107825e041a0abc12d02ad33b69428ceca50f109c9434e038aae380a947c17b251d48160d49204893b480424e50d58946435290cc4ef24311cae26f872aa4c715cc931528380764a0a0f7c5cd03dd485e2519216a3b30ce48ec413d824604f284dc12f2135130e25284c2a65309243ea5327882e0e7c00b442f90ce10bc43c93259156192a362c6c90d8a1f7428d875aa193113486450478d1e411c22d51d9863a4762207c40f09b5228e1f088a2915b0f8427488aca6470a0c13c86850d614c8607d8110a63f0ddc8c0c4f323014a2e1f0928aa63b1db43b98a0c8e73113c1bc84b70e714c6e18a9212a43703cc90d53198832111a98bc6a70e81258e4b1897713be177c50551798a5a14942d88daf0b5925be274917892c7258c2ed85e112dd258e4ec85dd12c54c560578516a6271a3c816527189e649c2988c4a509d61192987c377261b12942759180a6170ddc1bc852d0a4a12b422085ad07a54c263479028a60f163c4aa530586ee49c2391c68f0e4543ae27a80b50d5e43aa80cd0171f32189480c53038a6614942f6530189b21d1297fc7070e894bb6485858911e949562709254a4c349844fc4daf88864bd243ecdaf25da21f4735817b1b6d4bf61bb8379096a0f6217ec2fd09b54b9636592e4a5f713d41bd844f139f03dc38684da937b273c20f84291379273e4e78423137149c62559270a5f31c1c1bd844f09ea4bde07984daa5eb0ddc1bc8055096a0f52979c43d25e1169625a85a4a5e30dec1bc87dea5df004c2218056a5db36bc6e98e9102d23bb28f4c37706f247a2975c3230e8144a63ba9128a5d30c8c17b52e7896e113c1bc86c325cb030c24642b581960ad2894c53d0ee227fc3b0876b22522812971c11b1261432e35384b705a6432a8bfc77d233d3c367c98f0d02ca42cc75e472b89221402391c4e722fe117a261c4eb08cd0bb619e916e85d70bb426182ea89771c8c25d872aa5c3177432342078b9a081a96fc5570dce16c296ec55f21754b6e30686070a79262e4c5898d0a792096098812f061904960928824a5b314a40d152d784d6042296ac11b146d4b4e0908a0ea5a304bc0068533002d4b3e290828ca59b4afc0c952cb823e29c2964c12114214b1e08d8ae685eb046c08f8a4c814b0bd405252c5853e4b0e2bc815c82531a0c09452c192a225346f0484f893e213a95fc7a90f954af62d785290bd94aee01992b98afa058295bc6610141055e2968157002d430e2bc8160a15b1f0c85690c2a56b15e42ddc03302c1065e2dd8196a56715f40ae52b18072056a957c3fb20894ab6019815ea55700cc0ad52a98af2057a953cad100ba2e6a417c02700910b86417929e85bf0b7c17046938aa21a0c349529b80524a6a952c57d02bd) (q (ReplayFast.packedGroup 6 0x228e5538aaf07c20e54272837f07fe228c42485d30b3645d439e51f184564db23c3c78723e52ace3e088db8ef648623e0c11b07be458c54a9137157a1f0434593351566236c1bf842b0b12127c52985df04563ed43258473115e20ec1db47c187be046c89b8abd0f82236e1638a3c90bf116c42f859b20ea22f446d47c1a2c62a542158589093e13bc9a98ab3094a203405a87c11555470e2c5846ea2c31c4c185914b8ba20f921efd16307bd20e621085db07c213a4a0685b687bf13a408d84ef226e506c2ed84c307be452c5468a8b08961a3c1f091c31071452e90b85db09d2162421585ef22c24d0c1bf868f267629248dc84bf0632452a8b0d21722c24cdc2ed8713154647c452585f50bee0c6452e833d23060c74537832f1fad4cde53f934314f945862ed84e92636440ca0c8aa287bf130ca0d85db09d2046c277843b266e50741ef8a8d107329e407b883923b229a21efc4ef0a0e11e42ed84e90b1210ac99c8a5d14fe089407b87130c96136c45383df22c14ce69bd868f06c24ce2a0ed21701e20caca0e8a59274e2912a0ec4e92636235445585db0b1210ac881864b044a2972a0dd13702362a44a0d84c3155d506e24f84e906fe1a3c22d828b11a64d84527511789de445aa0cc3e10856503646b884507e94ff63f5881ea7b71dec3f3871309de0c843a2855d0bda45b42e0939989061d5a86ac58921a9478619e91e08f230de43c8536186324e6299ec0f7021148e63bd870725d21ab427783230e8a44dc19b847d23c91b1e41f86c6a30f21c441b86e1230e0eda8fcc37f1969460e36583430ebd45f636583430d0d1f061ca87c0a22f1e048f948438d961d5a406c43b21111fa60d48eb6874f1fa408d93db15721c3427a831d01ee240c48284fb169e4d1c886809d24022ab427291d914e21ae415f832f0176460c34591af063e174c96e83a7156a45f45478051101a0cf4185819d2819203605d86b914be429c1868235052e2034403879f117648e436f911715490e9e2e984e5089617943348661267a2a3c1bf91f926c2216442f886310860e9c1f953db823629342f0811b06321fa49a39201155a1a3c25d91d911a629c443893d98d720afc36e488d8b123ed23f4c11b15024ff44818905149a506455c8707282e2ad43f48a710d720afc9a2881d10e22234547938724024f6c36f47e98236506c365811b149a2a049fe9419157224144818707282e2ad41159345103e22ac3f483430ebe17d430c936d08422a923f4c11b15024ff45269419157224144818707282e2ad49a2881b0fd2177c115831327b150669d288d910465064a0dc2c7146d50661898371044e28da9d2c4e92749500e1959402a82f0c8c27a87790e8a1d268898748a82b5054623822d16c1505611182251751504e8ec8cba8fc708d43f154118d1e1c92a07cb6104421122a06c5ed0aaa4cf288cc7070ef2446443251178b0a10dc1eb47498e0e0c8c27a87790e92445c974540b8d5a1a8430150318eb240c43af53a78e0a13a49d354098bc208849bb540786620cbc60e5405886e414a9b9c589085619222bfc3430afd48e6210805d26e519163229157115211cc91c484d909a217aa01c32f18b14efe30793bea8030cac65753ff82362a029fec32b15014fee08d8ab492df176c4b753dfa7be345a9fcc14302c14fde292852d0b594f8628f93e0a7eb149429685aaa7e7149c29785ac809b13ec078870500990bce06b80db05e54fc6045850aa7df19443ab53ed86fe29fa928c23b24a14fae29085290b594fa62ef8fb4a7cf10dc901526ba4d609ea9dcc4f327714f9629385350bd94f3e0a08cbaa423056c0ae803b0285130e05a84c2900303fc26d44c3894a20048a384c29cab148c90844b9836a3b4a1fbcfbd1ee606d475143f387e612e41fb4d979b2e39529dcd3cf27712e262c58b88a64b4c9446a43c7878e422a6eec4951bb94f8e8b1843b170d4e6e26d905d27354f8629485e8a7bf178460253dd8a4214c43584de59f963a8c0c18de49b2f035c06d8d96a7b7162c51b53d994be4f5e0c881bca7ab1b2c3ae51c38e0a46fc8e153d3a122136c9e8c71100194f3e2ae855f08d9395672a80d51bc9472699a91c9261946fe27d91bea79b125424f8cd6a7973f546f053c987360f6a9e3c5c703414f163c791dea78702d459b53c19556477e20f924c92bb04bc5b3895d23bd445e88b8756a77f10f420a53bd9e863c940da8e84a7770e7c20c53b99a560e3423653b789e6136a9dac19114bd4ece309807108294ec664b858f16f94ebe2c784e506fe451203ac075002d4eb6279846ca75706447a153a98732160a9d3d3a5062e06449d353a58e0a4e92063c0f5018d4dc69b88f56a74f204c17853a5862e48229d1d1a3213d03260649036a74301bc834539f8a26005a9ced38725ba0f5a1f4c0af2739013617d859b09d21254347845b07d2013282bc42906fe415c280539d895645241c4805320b54e6e30c83e4a733178425d472182aa1f721f4c3e90e414e5e02a84b500a645029cacde101c94d6625a805500a64d640735393825609e29c8c68b11694e3e14190a923514e361cd9196a717051c5d45389a0b644329c3c4a71ba14e160c882f0a70701441ed5381855e11ba9bfc225065217dc1b886491156207a8bec42b0b1245f423990f8a6fb01749ba537b8d1e) (ReplayFast.packedGroup 6 0x46e454c844b09ce16dc46688d711a6203c8df886110e20bc417785bf08b6117c36c83810706024c35b86b50a3a1ed28dcd1631512162424f9089261a106c1be91b9148e22a42ee864aa3531a2c347933523514cde99b8b57266e047c057804d041e089c5f85337a5c2046c1ef913723e64cc61168a32a5c3046c08f92c1809a2a6a8fcc01b0325329e64e91f9194d03f607e9368a4133eb45d882271825191696781a283b30d0c8fa81d90e0208d417742858d1e16da107c20f096a382c1428645172547d636583432061305e1988c16a3e7046c54e51af809a31523dac7b5013d083e166820ea35713bc9a651a9809a2a628b0c1f50465440e2778e54909b0dfc4268ddca1d3121c3ab4ddd883a46aa6c0c603230534162738ddc99b70e542258476996b43c42374c8389ce16da5d2cba5198e163c5ca4ba58b1616245c24b8989c62dde24d91f496df18448c1488d8c924554202485f84564b8236ec4e90e4e12fc1f745b5888a1e0428643fd88561b721d3c60f13d101361d3804d09de0ff4838914887fb0e9c02684ef269a2d5c1fe84b10a0e106c8e686cd088210ec22285b516de471427d8b770d7202ec5c4885f1f5a2e949a78c090bbe22325d2cc95196a127c2ed8fb4971317bc66c8ba51a0a4f7c24f858f072a360423b4b77990631fc9a78c5696df0b1c15f8b6e911b336c64186b9093e223242fc5891711213642691608dc30dfc8b043fd809a0e9c8e6877b23521b8434783fd10730b1c15f8b7487fb0e9c02684ef0962141c8e6877b0f0246a4370934d0d1e1254225841b09f6440c41c843b1f5a217c35c832f01760ff42c48fb508ee177c1ca8c0087fb0ff464e485f892a31b463d8c5f17a60dfc2c4839506564d1487483b690731a3c24a845508961b3427d8c8d19ca1ae405d843b1a1a41fc1ca858f08ed1b8602683a7015e2ddc1d3804d09de4d3425885070836217c36e8495220646bc2ed86e1107146be88183a7009a13bc9a684b10a0e106c42f86dd235247343bd8495089631b464e86b9065e02ec21d83fd99aa0ff45f65103a2c6013242fc04d074e02bc42f8b7785724d2c072485f874e0134277934d235247343c0877b09ca1254258850716ee458c42f93af22062dfa42fcc69171a326419780bb10bd2dde22091ae90730e9c02684b109de141c5bb883927c51b86116858b0dc146be67293af17611b76272837f0b121b728d4c04d16ae0e9a8b0c49509ca116a867c707282d1b8686786e0a2af458426d514586fe31f2560c0af063a2b0285ec2c7057e2dc272ac31d267927a636583392379217e35c82c7062a16dc46688d311b2201c4388823053211bc0b883708f7b157c1c746dd893e217a1ddc68f275d01361d3810b0d9a013436e80af0e7601545a791b523620b341dd935887fb03c421084fb268a08ac40c881f0f7a218c455810f07fa4db245dd27106ee463a36ec3a7015e1b72442c22706e11b761d39157074e1cec9e68b4f0b2e03d436e888512de1a2c45d8be7192e319c5c58227235e41e416048bba75e22ea4b7c323169e1c1c8d492e90ef2395412790a9050122ee383844912a225345b894170d722ea42c4842b0bbe3eb47da4885a79a1c1c4f489ed19ae300c63e8ba3282e163c11386b91a2210ac9f446dd8b2e03d419180c30d960b3485e80e51faa4e3c9608de10d164ebc4e246db8ef222421ddc7070ef221941a48758809b0e9c1dd804d05722212026c3a7015e1b341d388bb00aa12d402980e70186451424a91790db601345d68c891976303c11391af103a21c486b85850b16220c68e46db896a014c02a80f70e260c744129140809b1a3c2728495074e12d402a80e7018642dca0186db0d72411c36e837d117a0f5441f82fb009a106c221896f196d1b6e62c86db179a0c542f09376a28b27a44f691409177015425a84f301624d249828e0b268e0394345940304d20fa44d58a0112d247cc4a643bb874e45241dd82bf058e19169e68ba317162eb45b8910321322df21ddc3a7015e4f341d386cd0c8a45143478a05140233845d6837f0b1e303c11383bb103a46bc65d941301ee32249b486b9065e02ec86b88bb1bc2201c8d8829926aa051c62551af86564cc21ddc58f10e220dc86b86df191211cc16683baa28b4f3468a8cd718062e8c18c82270b1e45148ec8c7d065e43c486b5145863232bca0093a5114741541b84645a79a46bc27288a323b245146448ce1175a1ae4322514589ca45145f38c67063217848dbc6b924494516272933f06fe1ae48a2858f16e1228e8db8ce1114632ea8dbd1b7192e2f9c5c5832b23e70c542f0822726ed46de272837f22064ec48a251afa79a345466b8c0317460c642f0858f09760abc37048a389ca440c1bf88a317590eee8db83baa2eb4d642219196a2af0ae416380e512a225340279388a17b27a44f68dff859a031c9ca4ab389d20c64904464586fe163c32248a38b1e45123e0c6ad0d4214f2322c4951bfd0e9e1d38ab30f82046c277916321c61c1c3bd889d249e142c23e848f08361d5c2fa86451522228c5454aa3a1c64f6a451c8f311ea1c1c19192e90e8a157435085d30c062964112937c8c8b228c2c4864515460f841ca91570ba64612551caa306fe0c8c1c583611fc919162c4917507c20e5432283ff0ba6212c39e8871217945d655191af26a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1394834805b28361002857cb81024228ea5c0cb81175642bc08f8ad4a15f2e045d5941d28322e7a5c0d1c509de42bc56a84b10a0e106c5d99071087611145cb8b8f173e2ebc27483e10bb6505c5d3844b06fe0fbc41e91bf269a2e02857c0f30962141c20d90af0ec22ecc05f811100b650645cf844500da2e5c5d78b650bb608949ba541f81e6165aa0ec95912ae048451d9417017e4e8c5d39069171e137c02d8423172e0f84945941b90920fc641f83f0a83301bc5da8bab024250625dac43b176950668ce8a3a80cf0304033811087d322d413483e8a82f255c45d54138126027aa07cdf707623f9295fc39907b10f8e1f18418898b0f8422584c4827b4afc09e41df8936077aa06d40f0446089c5e043f186fe0fc2a01c4ef081d50063838779027d20a62a0856f076618cc2ca47d18a8a04941c288290fa1455e389915690b712ac42d53ef81e6478a7d8cfbd05123ec29f6c4af0a194fa625b86f8a7c700ac0e5814ca7bf00cc02b53db9d0e3a840b88e64a79b03cc08a532f8e0e13b43bd8742a623173c0d0518789ea1c34190874497871b2c3af4bb580de4cbc26484cd082622a62448110906715542d844eb8e261d5a220cbc3177611045e3877b238a227438384ed249e44fc90b847d0a162efc5dc8757083610ec2c4837f0bea2ef46ee8395106511065e18bbb09d2176c3b193cd177e422425284eb083610ec2208bbd17722ed41ca83e1093e162451f829105920df48c393111152234c345864b06ca12ea9e6c76317761a3c1fe916317714e462228788a4ab17440d14bb58ec61c640c68ad9177613a45da8bbf0d1e4f3445e82fb0b6e069c5db4bb59776382c5da93910d720afc2ed84e90ec61c640c68ad924aa2f0427581a7176e0c54912849f20e22ee29e6c7630d1e470c22453cb81861b0c1688fd48b43169c2d087dca773138c3b485be848703dc121531b8ed64c6a9a9c49126a54ec624d93cca65b124c9964053896a014a701c6551c0540561d19014a2db13d48b651358efa44d2880c41d22014c6e274931aa72b0f341c785630df54e4e19e91bca71f18448bf485f884e217a217c58d085d4e0e27184df1a310dce2d483d682ab0cd40aa8372a1d710dc87551e3889e478a8e1c2c723854df67fd8f41035a3e0a9bdc66727dd4da60989392a6b30b24533535389be116a2dfc7050bba16fa9a7cfc11fa206cc799415582aa08629a4c8291115031e05580c690bb14f4830885c8fbf10f43ef5343846248521cec39d10054cfe19186af016a4ee43a0533d872e336a99dc59f07ad3c3e8cc92789c0b381476181691e1d4cde2c4842ea1af466428047d58faa146a43dc2cd10f503b623e80ec9097212c41b88c68db7162c86b40a9817a02a407343bd8e0e1b6a179c2f307791b163628758a0f742ec96e907a904b03dc41246ad864613d45a78109271e03d435686a1051a093c13c53318d164f62994c01b0a9a064a970c37f13ad45d615f82c914e1305e1bf8aac92df4de45308221149d22361978c168583205c3ec40e981d22234160811f009a47145c94749809a2e4a074c2c1111a2d443a4811f111a0b0402691c5058e02bc2cb80f517e233e465089d706260cac07491af0d1625ba3a4c2c1023e22348e287790e0e13d4191804d0e8a275c4ea8748911b45d416092e109da438c3bd850b08761c1c3bd889d08fa1d5c2fa84ed0a16106c1d186cd0b664ca44468fcd06c20c8c7fb488da6520e8c36685b30ef613f416a8f2702360c8c0268ff7153a296c54b8365072a017444653298b12163c08d8a38a5fb4fb453d5175a2ea0b048e292fc81fb02a407e5175a5fa4ca416086cd096a015439d80af216e45d2994c11f009a331297ec11b25c20b04276907109fa47ce0268a8896bb227423e8b5ca3d705bc94d51b99f5a089c5d451af845a162c65a51a98ffa34aa8d3c58b045a1922875c39720ed033602880cd25f90c16098812f060940f6357903ca0eb046c5474cef816a1abc9dc90ea99b701c4309880291f741d443c48f7896216d2463c395083a0ee23dac03902c11b663ab93290a351ade2af855d08c903a616680c301ca03a49e546b58b1211ba2dfc3170e4d14ae3c7886689f719bc3c543df8f224e0a160c2c1031a047c27d84ef009a458c1ef84b116ae141c5cc89dd199622ec63c843b058e163c24f8cf70d7202ec66d8cee87bf047c026818d02362a821c0c02f002d0b060c6811f009a33f2107c49523d5063610782c1031a047c25884ef0a0e01348d59163088a45245d283df057e0cbc35a852b172a2e447d683808a5714ac2df46b5862a0c645eb45bf857e0dc465a881d0d1e21c41788cc28a57089c1168bf287bf2db463a91af18e20b1c7d6832b07070c541c0c68f19690bc624f91a68583083c0c6811f009a2e4c63989d517e20b1c1978319044e0dc440e8871117633c424a868f0581083e0c692e107be4b848b1811b023e29ac54491a9057e0cbc24f913727b22a74463882326620dc418c8a4683b31a3c9ec418d85e22d5c17880af266e0b34072804f023e013406180e90082382c3669099041e328416380f106560c5438283711032207440787db03b20bbc11a82b3028a057c0c6851f0a5604cc358827e85e34b841ef93370236047c8ec913722c629ec47b88fb151247cc078832b062a1c1424f85892352) (ReplayFast.packedGroup 6 0xe162a283ab0c4e0e149a485909f1f311c3b9876d189a468462747e596ce1db45b0419b80b2076c1fd87e503353d9e0fa92a4902f15bc0bb8595252a421a3d9c6230ae20fec0308601102e1eca7a4c12700b2009c3c647d182ee15bc1d8801d0a961f4409285df252d115e0108456829f00a42b78177029d32360b5856f00564a62645c1f502bd04a60498128990b15641c68d2b21750246332809098ff14c42f8479788b2008404986830f2d2236446934498eb1dc4074499f933e4cb25e7cd9509b245ca1a0c06d06812c163b8804c94e71afc85248518d7e1df48bf86f48feb1fd4428499f90b2211c6ee43038d7e45ba180c3010605185630a91a0918f0dfc463493d927a32145398bcf191a267ca0f8b0498b70dfc7c94a73824229ca4d0c6a70e0e1ddc974499f927a047c642493d979e323427a8323133e1a9c645893d14e647340578761244603a4582493d979e24f4646499f979e323419184fd09ea267c26c80f30e862c143b087851916013463a499f979e32342cb8a73127b267c4d0811b221e2c122e5c0b512790f962e583e4979f3d246428c7f14e62f3c62d899f1342047c582851301fa005a7a4cbcf18b631fc8d58a7298ff2f3c62d811b160a31fc727c33f279931fe08d8b05179e316c07b87131166121424587c728063d225e7cbcf191631fc582811f02363214a1a8a7298ff267c4d086f914e6048464284ef095e31a68a78506979f1c6463f8a73013e32140c68b051c9e267c4d093a318d22f3c63a4c7f9c9e3d9c63f868f1906235c4308121190a13bc8388c690dc231d27b3c719031a2c144cf89a11d063d260908c849d07453c8444e4f8eda1d9c642835719152f3ea1e8bce9c731dcc0744e37890e0f526e1c131025a0ab2185c0fb0e260cfc1854d8f9e763c0c0e98e2c826704cc73481771c0904ce09981831c0905360a692950b25332671c8e370762363a5efcf490762370a5e2c3b11d792f067ff8f4303aa3c2a08cc34700ee1d7c26a84d90832122408c4bbd8e3206325abc073040603e2432cb4b10c92bc61bf83f295df0c5418c8bde913b0cbc1958c5c911b41542df409f813e022ca1944b1941624d40c68a068777304c608818d15d102f64b98977031a245a04fc4b1239a50cc3c0809f015e1d8444e943500fe458c044914901ca039c15c92091f5a02f46028c1108922fcc1dd8be8817b027c8e687810442089c5b18955017902a61a390e6813f4d2c05784ef269a12c407380c101524b4404f4787801a14c4127409fa69602bc27791cd013e2d5c9a684b101ce02fc1a48751018202a4a19807f26ba085204fd34b015e12c407380c1239a1e04a1a809f27ee4fcc8a04213911a084c57d832915dd084e193832d15e1027e9a580af01ca027c13488b504ca4d9c0839433096222748e687810bde040407380bf16ae13bc9a694350f0e084c908807f042d084e43e8449042641fc74147878e961e1c26d421384262ef47c58f8f0c3e3e325dec88d158e0c9c562409fa69602bc27781090962039c0608b57239a1e04a1a8243177a027c345828102564634292828c813f2d5c25880af01ce03042778109048603940688bc119920d3c7278dcd1f223e2c049801904da027c5e28e8a999339347be8f831b96024c1368019013e3a245e2c7b903061f245cb4bc19eca0d3c7b34ba5974a256467f858d19912236195888c87bb45241c540bda39a02f41ee875117712ef69fb93f307b902f605e80c107ba388c0968210977715448fc4bb9825a04bc10a48b78e964e6a3c3d05d08120f92286cbc1088311043c084410a1a4e445e2450da49e2efc5dd844121ee2ee43c38bc70d1e1b8442c8847116e132c222850d08fa1d5c2fa860f1bba2ef245bc8b708811e1e22090f71772493c5df8bbb09da43743c387070a1611f45de875726f617d439f868b109911061ab8441178940e60a0931120961d5a3fbc5af0b5a1b0c3fb4feb9fd640e47f3861f1fd13fae7f58ff30c663fe2a23c07d02214816a239207240a3c5aa23ce891d6606b473a54458cb245faa21d4430dae1b4c7fa5443a0021b547fb525182fe05cc73351c78e0e494206fc04f00aa037c8e354418cae45faa1fc70709ea03cc44e877b08f211f423f8757081e41a2882c5e10bb63012394d1050e5150f624c8429274a08e611c924ca877444c32988d0a70b1c1418b9384a87304fc26c8d94880f11cc2035437807a057a8bfc2370e1e45faa1ac77f239950ce25890f48df302fc057851985a614622bac7430dee1be42ba870aa8633ff475b942f83623d0a97bc70709ea23443ad84830d964bdc1a4542d8d52155437b41378c6204daa15c6bf0eb950a60ff8579211d1a662a78698905b0fac1d683848017002c04f469988b2115c41686988d2b116422b882d0d2910c631183fb0861509e23f82a3284550963b68c0aa20f0f448835423826a058401d848ca84328143b389fea83b50743b6876718915076628877318950b861708192a83718b43218639203950663b28b88a82f1dcc0ef418d8ece0632857c2a525692e9e3e487b901452e7e2a8801f032504f600e813d00911f9603087b10fc92e5e2a381929703136408c4ad58ab216c24accb811476046c56a895912ae453c8578bab170228ec8b18b8f02362b545da8b9f172e10741f0839509de42242838ba708fe)) (q (ReplayFast.packedGroup 6 0x2ef449590e7177a24ac19f8db5134a265c18a87050d720afc44c4e098e7202fc6ebc11f1255305607d91e288d712ac2354c13895e4dba607c41b25ea26f2604c5c725213006266930083e707cc84747b38b721eca22bc5430762115a420d059096a43ca1dcc37f22be0fbc420883701aa0ee2456c39506fe22b21facf2107e91d8e3b1933897ef09b437a40b3816638225f6c4f90f3310741ca844b09ca0dfc8a8879897a702fc9d04bc79b4205bc7334aed95da394c06d8d9295db035c06a8dde95c7144c89842118422420410c430f8e260c3a529c1791de12916887835e85e70d7ca1f82f292eb0af415f8a5085e70d7c0f6897509fa06941798adb17a201345e542f386be07b41798a45023647145284a45834a03a2179c1ed15d61ae48718ae90c8e06948e28a110ef6493c57282f315c125d61af877b0e0e04fc4ba84fd1e4e14340d291372432191c0748ae115d2229c57149778b124dfa4bacdb5013e07b48fc48cf89ca440223bc1671ee10d7e23b8bd306be36d4576435f86be294c0d288ce88ef0d7c52981a508ee2bb4467c11d181e0d5c60a804d17ed11de1af8a530172233c6078357182a1ae41618357182a191c24f81a5176a300427c839512ea302422584770b1244dc609497592ee25d474148cf86be4d2a11ec4ab116a02c427980f322ee08f2235c0b308d5229e1ca841d044a17dc9b99155119d0d7e4bb8975231e302404f8c0f023e2bb405f93a3233a4e841af8bed00b630045fb844921a23052323c09f22c6191c89b8be88c8f458c5f0916309fa06946eb8bed0bb6291456f8bb517c61084734850d0bee08945e38647114e0bec98d8e4f17a939a68b18a4515be38a61a3921a948b458c08d8a449baf458c0f68beb09fa06940268adf12be25848874c5b892a1a3c8db4bc78842069402d806d26ea1432260c68b0d8d06960d2876109821f7c6939294927f0d149ea47ff9df238a40e98f2c8fbf1c1c0d284ed0ec20cdc693847d11a20c8c49f44c1a27606920fbc1f71ede3bdc0b28e9e83ef07dc747816d1cd107de0b381791dd5079e1cf935a834b06940fb81e70ec21dcc3ba84c118221afc3ef93e90242293a3efc7750ee61a9c60844c183ee069426089a1034913063b98973235506960fb81a52412437426087610d7e079c2318bed12ea25dc37b93e9288245fca228a530c1e184422482c518022f1c11187de8983069486e81e7241225d44bb84c10dd6227a3efc4231edd13060d281f721ba1d8435f81e7052a4d2a1e6c12114a107de0d28c0f134230340fb8771181507de0d28c0f12da25a486741a5a1c21db40d240cf80260054067936e834b1c64904844903ce1d8426090c709661bdc35f81a50ffe07dc286896d12d245fc30794410cb219345fd8223149a2f9c224804318061f7c1e68bf1210e316a3efcdd70e363752355c6bf0966168437e44c1a14a1ffc526896d12d21afc38c81e70ec21aac8e88c0309ce4824231889f0c122f9c23d919f09aa1f7c5fd84c1089142964b689690e321d848529208a1d33be40be8ee6a14b1aa43ee919f0c0a17ca3ffc7190ffe4822428d2511b651ffe870876d0fe725b44b491a483ef1db40fb871903ce1d844b4896d2412184487086bf22fe0a520fbc76d0e3248240fb87ef85ea2b9a0fbc7610c220d1c37f917b0eb5079e3b091730d7e4a640f387ef24121bfc0fb876d15ce0b4c17a41f78d7e1bfc0fb8c0e8fdf44ec8b9479f9dd238940e98f1683cf45cc1ab929922e6079c16887ef214a4a648b981e705a21fbc3b0876d28724b1a0f3d29922e6079c25b879f0fdf294c3b68a4c8f3f11240f39173253212a4259848f08fe42943b68be71806139c08d8ae720d201bc5fd84c1808644045f841e7a53245cc3b0840703ce14343b68bc6880f4acc90884d1233d079e94c91730d7e112415c876126920c9442884eb067e17d490482230c1e079c3b681f7823e2bb20f3cbcd15ce2fec0a380bb21d2079c3f987ef03ee1e7c3ff810f053213042034851a6924a648b987612412214494c876d22e60b4c9a5c12114a52146224822306921afc4b4896d179a303c5ed8147062a4d2c8cf885122fe1364388896d12d217cc13485831dd21224a23534b981e2f6c18a896d12d21afc30286090be629cc37a82510cb23ba29a4d29922e61d8490493490eda4d2a9a4c6bf0eb21c3ca15897712ea4d229a5c6bf0eb21c3ca15896912da4d2611b851b0d521bd2974c20b25654b463268b58a53326848b95297853e4aca8bdc4d922f546ae4b890cea2e746ac8b950e980b601745fd860f277e200c26a90e88d93057495986c911a146ae8218761239a0b52880c37f2201410e94c87710ee64a5c3b082cd2356349c8218a4f068a046c57451ab92da25a48d55299a52e1d8494c8a51239a3034383813f20fd4a6694b897312e2046c8878aeaa52f4a5c87090dca52f4a543b08d26a087410c94ad29518261dc460a52958ece1dac6085209a412303c3ba8c12a4131daca1251f9a0ba29428b9d0e121ba45cc606896d12d21dc48d5d0cf181545ce87090dd0ee61dd44b88973219e3042870c76d0ece303286ecc0f0ee63052852c121181d421e843842321c1421e5f3841f17c141fe08f8aeaa0bb046c57545eb8aaa19342f54599804e0ec4024921d0b313e460e9802b210e017c2c8c7b10fad) (q (ReplayFast.packedGroup 6 0x282c4f784230ee61cac3478e0910e9017608788ff06ee01744e48a0713f2282c211877309c649dc43a82fb0b6e1a2c23581211211017608788ff0a6614dc29d852d0a4a44a402e89ff13962834213927710ea0bec03cd31b13b50176279805d0a6e14ec29285330a5a44a408793f511fe4c1448288f525da108c223901a80bb14dc29d85250a6614b48948455021e4fd41bb82c909e602d4236807900ba3f3203cc12124c1017602e8377202614dc292915304ae09a41368e5f1f6e3fdc766802101260c4c5d385e280bb0ddc809854f0aa640a41368ecc8097020c087809f0096272c4e488f50ee2017497c811b1249017604f88f51396128c98789cd1382046c3478c83124a234c6da887127b2264a025c10f010623fc1ca80b700ba2d7498784b1084a01e463a8589127624b4025892880f313e4506893713e2276c38284e9263603c4262405d8026027c02b8083021e4fd405b805d070601e42588343013e13bc1bd844f0fbe1d343a784db019e140c9818101017a0c4c7f547df80f213bc28585250a6617a4258884f0116258c05e822b1f510e0e03c84b1109e13bc1bd8533089e14943a8875309b617a40808963017a0c4c7fe407989de0dec22787070ef6136c98181010e8901761928083021e4fd405b809f05ae23fc1bd85330a5a004c30d807900ba1dec97b405d86ee4c3c25887df044a17dc664805d109e237c49b893b125a0b242c48382909f1dac3b88a0c8fbf262463a8918816f13bc9f780b70fbe1d3403f850a8fbf40dc23f807f21e902de83493cd08fe1d3419b4083a26e043c04180b7139627140748925021e272c1bb92f9139a138c0908db511ea264c93886b9057e2704607868f16ed02de05b87df11fe020c24c91df10e6211c945805b021e213c2bf919d121f0484485484f8932477c43988472516016c43a82fb09c2213c834919d08fe4be498f88590e0a0c54392868f1203048448048598242243a427c49923be21cc423928b00b6048408f88df109e0ddc938919d01d224b23efc8ff021e020c3ef80b68fff3d0c7c281ad1ff91f7e21187df13be4be408f89288fbf1c1418a84e324ee21d417d87250d160ddc4ed868f13a61e6605a93ac816f275c08788ff010602da24fd2b50431100683c82f0816f27fc0748931016e0bec97c8a050e0a2acc4b640b781e610741f089ff093e0e5427c88491bba10042fa805b179e04444ce847f016e4c7c35c879913d9020e3ef810f010627fc2bfc11f126d020e3ef810f0a4a14b42d8876105ae14cc0098773284227144a8858f058e1ffc3089343046215fc854911102c2003443e808304291ffe498832b021e0b5c47f85330a5a004c0d0898302be01e402e87ff1c4238d40c8904306911f7e08785250a5a16c416b8533002621643b99421138a254486f94010b1e06844c1815f133a051c77081910fbd21664ff92f926391efe253931e827f0d1409f80cb17011bfe3be917c87e3124482b427f828e3b42087c10f04fe0fc404f89e4821f09fc25789e70dfe0fc447f8859021e1afc067410f91fa0cac078810f0e3214cc29283e109d24e4448485e92636176c466877f1b0e46fa087cc13016e1d843b5890913c645f447e88f511d60f841ca841d00ba10043df810e90b3027c13fc9e70dfe09fc1f888ff06ee113c1bc8905096e375c1f092e5133a432c5028e4f13f236bc3be89c512a2107415d8e5308b649c44f6445b89d2112c1bf8493237e20f442c83ef0e36116a729c37724e227b41bf82d31f8d393e27483772636233493891bf089627b26ebc27f13ad279e13f83f10df20d5c48249e583da243a495c2bb045a0dc237fc27f12620fc404f88de84ff23fc37f892b023e09fc865893a84ff138c3b684b705ae0ddc29b844f002a0de4972824f023e49c4496827f11ae1e3c93c872b124a106c97a427f8a4a16dc34582d3015e0a3413f492b8dfe0fc408f88de8dff0fc447f892b0e721bfc4d2d2f9121d1bfe27187390d7e0b5c1bb853308d224044d2887310ea211c17d89e712121df437f89e511d6068447a88fd1bba4a2c1bf81db1e9d279e9dc88e6934b49e439588f50836109c8f4890892571db41f892f9121e1ce605f873887e30484495913b07e211a44f643f19256269489d83f125f228121f8c5370a76149449585330a5a23fc4d2913b225227e43b082d706ee004c27386bf0dfe06846da898302c6275c1f889e113890fc61f08395083a0dfc42583f1109210040ed81e11db9212e1bf8497133e377406a884a93cb0ddc1bc84b30b5247a497783d893c710fc8f449a592561d844d2876d0236202449849a58236269449d49e1888647a24d2c1ed134924ae08d892b02420d5c49849a5824224c2495c92b06ae04844d249978d7e265a4d2cdb5133924ae1ab82bd064e24ac090896d062a1afc4eb93a511b2208c1b89345044227e44c189978efa1bfa495c35725f2048450248ff93c623fc1ab89e491ff278c7278dd711fe0ddc1648e5312563a0c4d292f913ce36d44cb86b9261a2782741c9e31cd31c4c27780f723c5304e3618c129ca7375c08d88fe93c7375c4f188fe9c9f375c47f8e4f13c704844f14e4f9bae23fc1ab89e50ece279c97c811b125527864f0820f0d1e22f4704c2fb1905375e6eb809f13c5375e6eb8e09283e279a704ce0913ca0ddc93889e10d1e) (ReplayFast.packedGroup 6 0x3ec4d7801501e613bc9f7870105921c1c6ca89b7261e263c3b389a70d7247bc273868f041e02748f642879cd203ec00a92fb140a033c12b89050d9a50841648287133a1ae41dc89ed0d1e083c45e82fb13ae4d844b643b989e61c4c60a4287850e00521aac3b906aa0da47c643b99ee60d647e14257802a069c07d804b013e26ba0ecc46504ee119a07dc015009603ec258804b002a03ec12b80cf093623fc1bb80f324e2269c26f83b9134649e443b887125f236544db81d9131d0ee606786cd22f103ee07d825709fa033c366837706f20cfc3898c1509ba4be4459811508fe122c02d91710f8e1e2c2fa865b0caa0f4c067849b077226f486b405d80ba1f1a1dcc8ff137a100c20283951371095e3b980ce83bf45c402ec48b11650056067825712621dcc0258921077223fc12b893100ba077c2bf8015002611ac48e80cf0936138c280887710e21ae41bb82bf27b2083c34584548aff108c6d7892488d7077c0258921019e2b0497d86cd0a6e149470586b083bf033c12b804b124223fc00a80131262237c97d893b03be476448e41df89c61d9424d81df0a0221dc438837720d640ec496868b0f31017602e804b25f6248202ec57f11be11ac47f8257126224d421380cf009624843668015002624ec0a0805d123915fe2358935019e1dc40258921126a1b341bb85330a6e149493892fb125a17a42bf893b0d624c4a02ec6b905860172235c257019e012c49086cd25f61e2a22ac46b12590ee697d893a84af012c7348920819f0ee402580cf08aa2482067c2570096033c973845507eb046c47840cf87ea0ee412b84af0d7e1dfc8e680ce88ab39a41fac3b908aa095c02589af07ea0ce4498873913390fd622a804b135e095c35f88ff20e60c0c8de87610efa17d44fc871306f6113c07b84db13ae25b44b184dd07c210841fa91f08e73046c48289d701ee14cc292831d0b2e0b4c502895112da17c415d83190bc23ef21dcc45504ae012c1dc8357135d0ee61dc825688ab095c22a83b900961ce4258c12111e10ee689283b888ab095c22a811f126a012c49088ff0e9e1afc25893930bee2462258c74f002a004c3a6891d126a012c49085330a5a149435f84b1272617a42bf891902c63c4c0a389128e9f14dc29d852509fa14cc2968935225223fc494841f009624841bb85f5096224ec09088df24e224b448b872b24a6217a3a6d2e70242237a22ac04b04ae11542f1874c88ab278402588ff0bea1d3408f8929124a13846ee884710e649e497d84548e9b047c49045e38d7e1df4275457f9252176c49d44c589660f62258c5330a5a1afc3bb91a105da186a236c6bf05d911563b6893a87731afc1c192470f8d0e0e35f877d22e1095e12b8383013e27fa1c1c04b1366095c0d3857e84af23fc02589b304ae243c4ff42579216276c1f092fb22c628349878973139647dc4f885e1072a107425083b8843f064408741df883e24a2087c147043e3b5205ec41f0d1e2e2205bcf391e3a06d473d405d926a1dbc24d84e30a0221dc438837724ae221c107868b124a095c496404b821e012c02e80b7017a115498581df12621dc46da8383133a236415f832710464d144b6445583be2c1498589d687074c2c4eb92f9263628120efd30b13f102f602e849b0ee602dc025810f11fe03a48bc80bd03be477c21389d883bf126c3b9924d024223f205ec0bd0f7e240205ec87505f61dcc26f828502420b7a05bc04b017a02dc6d78121023e36d446f40b7817a012c05b9163120a046c6da8930817b0174025810f03be36bc8b1899d120a45d435c89d7070602f450284e900f21efc4f6407980f20a121c1c0bd2841077e02e804b021e23fc05b81df024223ba16fc9a511bd095e253924283bf0c9c15f86b909361dcc16b80150a6e093c27c852d0026048422188fd02c20b5447183e109c2107c8ef8fab03be3bdc6b4887310fe05c416f90ee816f36bc0254083817e28a203cc2af041d0176087805d13fe23fc025890f0f7e27c403c8daf140d01e64ff85330a6e14ec29685252252109c395887505f6047c49b92f900f2283202ed1630097020c1bb92710096017405b8905017b046c97c8930816f048408f92f911bd020e02e804b010602dc05e87710ee627e205ec04b01064964223805d016e043c9fa8377017a27244f789d906fe4c1c80640bd8096020c92c844700ba02dc9d8810f27ea23fc38382570bea17dc05e83770b1240341c1846d24960dfc43b897f10e2460c22a899888db0054009928912fa1cac8c18877132a21c422ac6b9057e221a12bc10f24b2111c9d893f511fe0ddc00a801304ae1624806838308aa4a2439588791156469c4a34455a49646646ee4383a5c227b212bd259138a270439588791156469c4a240bda5f203a449240b7821e27fc97c857e80bb012c087808311fe14cc29b853b0a5a14943c5805d016e44a405e89ff13964e0c506842724ee21d417d85bf12e502f629b853b0a4a012c299852d11fe043c041878b00ba02dc89486b127ea02f49308a05261227b205ec5370a76149402585330a5a23fc08780830f16017405b91290d624fd41bb80bd139a27cc2c490132052116472f80af10b102f647f810f0106012c3c5805d016e109c9d885370a761494299852d2252138c280887505f616dc2df868f12cd02de4e48a0713f2)))) (q (q (ReplayFast.packedGroup 6 0x356437d86d5156211646a7851d2171154600590b31a6513ee0058d3305c609ac6a48d4b09f635148548d55037213ec6a2800b1a6642cc22481871aa51476226848108f240cc1ec44fb801634cc14780871ab213ec0058d331ab2348c240848308f2425c135828d1a9e35242ad8d530df60f6436a818b11b513ee0058d3309f642cc6a944fb9a62002c69990971a9e1164043848508f2039c2408479010e16141ec8d231a9e0ec422680d51519133e2b793e287030eac0448d50869b151c0b5856f0b290b8e269919a80030484000413b839a47aa091c57310f1028e3e28b968017002c051801f898e11e40458506801704ec691801b0246002c1a685510d16028c268844d098e007c3a392dd0326353c3e5808b00fa1ea46a88d2d075a20ba09dc0870145048e051813b1aa6060c091413b8702028c26884830cde08cc9b58d4102d2048e0438d22803f0c8c005c3810146002c6a484cf1aa6007c09184fb1aa20b8c6aa8381014619746ab85b90c6617641a6855109a2120c3be875f0a3a04ec42c8d4b0bae1f0c3e6886d10de17f4211859482770d341af813b0e3e352a28ec00b1a921344241816b03063504691936b053e4aaa171c1231aaa002c6a480a30702133c6a984fb1aa218cc2ec834d0aa21e2c36685870b26222c3e285d71a96216417144fb8116028a091c0a302460e0200fc0a30702007c091c6690bdd007e0058d4901460e042678d530bb20d346aa801f0e3e352c27d851d0baa048c2ff45d98ade15b46a08d570cba45822eac5d50b7217646ab865d1815147634187b682470d341c08551024614744b585dd0efa27da2ffc00b1a92028c1c084cf1aa60d343e185d707021df42c345d7973e21ca2c3c0a309a2120c0b5823326d6350227dcd55069a007c38f8d4b001635240518381099e354c2a88123089a1e2c30e865d0ce6355c2dc856d04a2351c341858710d6226c27d458793fa1a3c4f544fb9aa2028c2fe83fb00fa34b200fcd55001635240518381099e354c1af8859003d133e37784fa803f280c0058d491a960d341af82511a8e099c698801f0d060e043b085510146087409184d1099e120424185870f16187432e86731aae1d7c6a884110b7215b41928d0b0a3a21ac1b883fb0f86226c40c8b970bfe1fb40b581e48b0f1a0c501855102461b343be8693175a347445885d70b0e1472227c16905c10e061a6868b0146134424184c70eae1d640fc83810e7e194c119438189a2120c3ac8757014607e4119800b1a92028c1a684d109061d643ab8d5b0d1611e432986591aaa354c37a87010e361b445d9816b1a810d366ac800b1a92134c26391768147002c6a48d45069a028c1348d58814735140058d49089e06dc6aa80a302fa05940bd8d531a82348c0968579256a4ab41c08879053e085a051c44d25ba353c3c68551069a002c6a481930f921ee412882671a8e34c404984590145113e6a28449001635240be816502f6354c6a08d23256a0a7c1ac8d4c827715440058d4902761f243dc82671a62007c22787b784a2351a227cd4904ce34c422784c708f2024ca0980a3023604843478aeb181a25c4634434d869a354c0be87b6869b352c0da834d1a820594224434d9a9606d40058d49089205ec69192b5053e0d346a6487988a2113c2aa91da8f6f21e46a5478d889a008c96e8d4e8017002c443451589a24e62005c10311de34c400f80d7010e348c0bf807d1a5a009c02287a50a2a1edc005451582461e8c3d287c503262eec28a8d590f1a097413a8d47012634c2478c6d512b123be1b48d4491d7015c471c08907a5236e1d88b8e910f0d846a54879836a1122439c1031a610e0622784530701217e42c8d3d036634ca42cc1bb035e35523cbc47909b50b060b482c08203040c00b8101013518061f58796858315c494f82c10c01214e1fd929f0fae1ec4030484f858e0afc562482d889a4eda415c4931a511f7e673876d19bd1f1e1bf8d188f7f1d9c67e42ff90860d2217ec2ff05f91e5e2a583ad1056214c2184435802a10d421e86d908691b8634786e0886b25f43cb801511b61e5c4c28015131a1efc4c484ef261e10d44bf876312f51efe1ab879793060054090811f11d62f4c48c476f8762381a1c3c3b1070d1d9633285ee8d33008434c474f8916509a3a6c779287512c63b884b088ef139c23b454f8a9e1e5a39cc6cb2071152e2a5882c87e313841f84197835a065a380c20b252d17ae2e085ea8db34bc400a45a5a5e600520ffc1ff211e14a49484155977205522bfc7130db1137622185a489630b1c8d74477892a411a23ac76f266d11ae272915e88cf1dc48e1445589e642ea202c0331ecd100e96e923f239508361068474832f071402c819687eb3aa475086d11d4d0ee675081771cc90a1e036819e82e705cc143904d030e06146db428782e636c477381891df105ce0b9828702de05c46f1428782e637240bb8f7082e705b40ba81731ba50636143818d27b605b40ba8e90850f0a1c874817903023bb2143ce651cc6061c735418d82ca05ac23b41198a9a40ba07dcb3716861a3c5a040cf8c320462025c7070ef21d6a00ac0fb050e0054067804b031a2812025ce6900950a1e97d804a84af11f4468404b80961d8400a80e9019d012e02580fb002a26bc8e683f481f7047c00ac0cf04ae012c14388f10946) (ReplayFast.packedGroup 6 0x3e425abc54719192c9e0ed92ae914f1dc44534133808204ca42dc12f16ad02ce42d826901652bde569846e95e31e441ed4ac1a46a085a45bc141116e27a254ccf0f13fb0f844fe474d8e9a19ac36c4a53957e0af46474a0d86f20dec4b545878b0e2d6a503c1911819280e00a843d11dd27f620e9166933327844cc49f78686460c6e1860292ff25fc882835e93e709744e4457b8af612324f8c6c3059e1bea4f7cc3d18f2051c5cc49ed8342164a4f5c9eb0eea1db468049eb99f21dac67e49e7927a4e2c62349e5987231cc0a38b9293c7104c00a49e1857a0b145b849df8b3a19f24edc0152469276627c91b293a710a486249d185761c3a4e6cfe71d5e05ac78049cb88fe122c37a49c9856627162468143828650da4e0c32712551f2606182cd068a1f2403b49bd96821db45a449b98bee4cca4dbc8d50fd606f24d9c221044e2d92341c395083a43e207cc0f918ba0cb4613433995ee0ca458a42b78d961c4c19c8682856b157c1eb40f986520c9c60f40cf84a20ada03bc6cb068a0ad2039c07701f200540394077868e033c03b848b022d26363ae898d0ebd1f3e71287cf1e2d269e22481a5115126969e592e723490e162b683849333266453849a3859e1df437b859d0b4608dc3ee824493330aec51b46038c32005430149958fba467a3f8c7f1103d264e25986f485130a24772498f89aa467a4c6c7070f15262619e843b0c3241dc24391bc930b177c1af4983887a4eca4bfd1050bbe345a362c6271ef9146e28d86c492fb4c448cf497b89361dd42718705062a0dc440d881d10420bec438878f0e4e1b7c319850092ef0b4436193e8902716fc409938492eb07ec3a1478d84421e324b9d0a70fd125ae20c8014928f1afc3af48f791ee251c59348f792d62a6405f897319ea23dc67890e7068a31c435c82bf12ea33dc27180af213e4e845c88cc319d2163c211941692eb25ac54c80bf13a6274427a85132346488c899810104a203924b9c8f719e236d463889d313a2048454c80bf233a12dc05493a3234636349d08b91256230dc66180e719d2051c111842301023baa4b5c8f7024233c247bc9750efe33d43c08cf30ec223dc593897319ee027c2078a99193e0b2418a8bb522c638a46748cc312d630da4bac69711ee2c9c4e989d1229d25ce4a3943f164d25ae2128976881f0cfc38980f309de40dc02e93cd090a103a4a3c8f7023e33c247bc35719ea047c67888f718ea33ca47bc11b11ee2a624a2c209211d24de0b58db0926b452c17e41d9874a076242ed14b10b9182e095813105010e76305839c920344246d048ff84463e12454cdf71d6e060c7fb45bd8c1e01bc21e84151006135c45444cd8b7a05940b4890e81c7133418640b7816e038c0d788fe81c7240475740df81c6037a496c055096a450445d938c9253006c48c491d835e3c6a48cc0290ade4882487cdcb035e36ea485ce4d0352392a484cf3f039e387a2ccc01d0b3121b61bd886c82db05b448492b512163dd40b28efa9217059c529416d9d523a5c0c2816d1b564ad47374909921237a40bc8dd8921305fc8e94901816e06ac74748ff9e7206a47bd48f580f62ee23f4d3bd11ea1fa47c248f5a3f606ac74b48ef86f20dec208801491b7481446d88ef035606e473f48ef9d2606cc73848dba40a481c0dd8e1a90570de41bd8015087a20aa458c88927a21d12415c411040e184c92a841289cb1394415489da5fa29e244dd3c726221d12011c0230aa60b8234fc69f1d323ca40d48f688d3f1a7c78a81b51ce51a7e0d781ab1d0d13c627887090d3e1d0a44bd08717f62fbc2148be28b7b16f476c81a91dd116f60da81af1da9066e2de819a90db0de44368014910f184c00a92da8397072c76c486d887a104a039c0732465044e089886c90f310ac578487390e6035406b8dbc90e7364406d8e4890db3a2c7c681b11e3121ae2ce81fa8227044c75c81a91e89044e0d6811290b30f84235425784ae225a3e4cbcf041a045a121c27926a2042400882428f8713543a984188d13092434447b98d1e0fc23dbc7070eee1d123c6c22b044e2d8a39fc89d160e0c9c58a46958d2a420c39f426584ca25d45e847699e623ccc3688f2c8e7f0b1415d8a748e3f12cc35f877d224d0c7e27a831e8e1f088c1b84519817e146234ac695210628ea34ac2bd21062dca349c463096609a437a46838ebe19743ac4149808a052494d45ff99ba0dfc68845fd823e2c822ebc5d7188e1dc462445d98ed6312a17bc1fb05ed175e3ba87731899175625983d486971db43ba8c4e845f0054916861a832f06b40e28197069608ba24ec49d2402124424b8ab684731da411c4593a40a06922c3c70f0e22180c91b451b8e1e1c4428d9236847310b411c921289f713ec6d9406780ce005a232c5590aae11920a6c02b0ade072c0a644fb89f63c0a11fc23f1e1515460e981db1e0d14766e581771ef913ee0c18e66899f4d0457043818bb64c9498d4271839e08ba12cc2591b0509961648975148109666c286d51ad503ae69c817d1ae103660b884ce8017002c69990b3001634cc06c84fb04e635646a980eb1a9e1514132827104b235246988d470daa008434183810d2903ae00590971a65036627d800b1a6603641328d4881b315446a98d23001634cc27d82b904e234c406c8479090a03ac226848304e6)) (q (ReplayFast.packedGroup 6 0x3d0c0f78fff003635f420d807d1c66414c01383fb00921e8c3d5908d10ae4a7c2188f0b0bc207a45d084f501dd2326464881691ff1f1499448c983de3ffc7fe841b0c46133c4648fe5211619d45c648c9899e3ff41f58b848e2b1c5440bc08b1fdd1f3630f92a08e2b3adc6fb8d7d0836205c7f28715115205a40bf908b0ab20f241e08f0b1f82465c2bc874f21921b9415285ad0462484238ac54d1bee006c08c87cb0f9a1ea443788c90a3e15647fb83b30c661c542ca80491e1615b40128c8b1ffd23266fb838d07460124013807d1c65205e75b854d1bee006c8e7854a8f6f21bc9518ffe8a2f15cc87e44cf87660eb47fb908b1fc903163729422810303146be808109de473469383372432142c23f916d011601fc83485ef1f0a3ff41ac87b71fb224d43ff84cf05e514161f58fe48743150440b42ab8e261d6c8b7840908fa1412065cc171431020606281df018a032c8f0808084c7124c5f6408184c631a44cc88ff0d7e25dc6be82cf1f82118c04083a10a2e13cc25480ef0dfa19645e082ab1389145e08d8c3c87432d841628a5e8103118c25b80c321b64f2c28b9049219a123446489c90ce2196404b8081164e0e8247fc99918d231fc3a488ff0e92269c7e082c5058e2adc0578b52934f0b34664499984c626642f18713104a4ba478589e517721694a22865f0ca63fbc7fe83eb1fca425c04388811d6e50bc4d3499998d235f40748c4918e63c2c959899898d30504634826299d745146334c7f987201346244c7392b2051c16840cb81960312634cad115ea35f458181471e164ba44ccd21108fa13aa131cfd904c60504a03426395ea0cb40a08b02819735f48b68c7e818b031469382631c52098c4cc8bb9019629ca4ccc263018a266403e8bb9a81a3e12539c0f3288d266628990691c66467423f85a5177226640ad8fc11e1611a46758c6900ae0e2c6fb8fe501aa31cc72d81d304aa09bc7a1812f14e533ae244847f088616a438f83d30d5242ea494c547125131ce61c8c2f06fe310a3e1d40f1fed031613180c5022303cc19b847f022201fc34b40c584c6031463980151c5233ac678807d0f8533c67148233238133ae297812d025e14d44c0861b178133a69438ccf085633aa639c2631c52022c3e1d4151f0903161318513274201bc24480c518e61f0c2094c7389920dec26a801718fe4f943a247c384c601bc07981150f864e822c8c59100c931a64828903222a30f61c583e91fc91f0e24584891afa1f0c3ab840909b613d463f4495857e0af468d86f91569098e1318494982f47cc5494bb98d2a0b547e043e99536305c54742d198e6013464342639a4e0fa45dc8263271e132c26c810904624f4405782f526ae09ac3f4426397720fa46be8cf304c60b449ff4977859e4d5a168c7391e86046c9da82f484c71afc25b897701860b4428b826313912ee61f48931125e2ee4308917f04624d0c33e90a9011222a45684bb9962233cc57a8cf115cd0fa61f480e9177208c47c28959044e30325dcccf5065603c467d8c49177230f21f4cb41126224bc5888c6922fa08c458193570d720afc6748b4300f22cdc1f482d499d313d488c4c9f888624b2634cb2916222bd45a08329125e24c4568870f219e206c5a182fb274a2b9a3a4c74912b12ee627a8c9f113601345dc8f42987b347c9d38c0c8f6f046c6344495987a33a43db849498d303a463447b789da1c1c3a2932f0aba2d6412b4495892a13d438391a10f6e1d0c2e086a30bd91256664849499eb32840268cb8999303a481a449589ea1c1c3a1868b167e2d0424a86cb1991125658884f50e0e1d0c3458b03064e125211fc1c3038a071c11f4cf384260d247ec4ce999d230f2678c739275533a63838d7d09ea1d143a1855d27ca17b45ac85330f3a234407a8de1015e46c224acb3f16822b9c581822b267e033c24a8b3699931d6419284b115a1327e44d8a071e852ee65dc8bf0940f32e45038c48987b30f48e68c7f8bde26147fe4c718b1a256261ecc7f193e2d0c61e8c708e471c8c9e14c9fa49e44fc1c58c9f1fca286c50f837f1431327e89f924f09de0e2c1a98fe5193e17bc7fe934119872c941bf8b3c993f2cac5868b2f11ee2c6459682850b120b24646c68f270131fe074811b18d22a6c55c8ab50bb631c62f78ffc98d344fc9278337071612bc7f28a93153e0dfc5584c5d89de4fc261ecb3f0bb62ca24c2cc3d1a3a261467e4c5b82362cfa61ecc3d1816176c5f84c4fa09e1d1c9e888da987b17742f08cf8986f1adc3d04c1f8a4631fa60acc15157a178454e4c158bba177c55043458992105203bc0cb068a1b2c03b4c138ec21d9c9e74c0fa1aa2c7a11fcfff047e38ca36fc6b9057e1b7a5f7c05b00e227f45984be390e20bc25e9c327065a30925e8cc1d032231625ddc58f19b92ee661c819119412e9e36a8f7c973f1a3c0674b998ee21d9c68e4b97857e4d62387c2c70e1d1b6e3b886db20f224aa5c8c6b900f1033e15f90f127b101de0678076971f1ae415f807989ce01e23d9c1e10f652e2697d90ce964f23bc9934601803a18021c3c545070d0a1627382849053189c593474f890a1d3a38ac1771051095e3bd82568d131c54344454b803a152a5c0c6090c0a183c00a853c80f31d9c03c47b380561eca5b2c4e718b529ce3be8a72850b1d9c1424b5b80b2) (q (ReplayFast.packedGroup 6 0x37d20c2c1871bde06147dd41878312061c6ef40c58af21bcc06241998ece1dcc5d641939212071c0e28e30804b00940c98199001d009600781930b263a240128dcb02d23ba40c18f7d02fe3da40ff8f7706ba003a0bcceb302f23aba1adc1b71fe1064e0c9822700490a961528da103123ac2152c17d02f637ba0ffc1fd258907ce5e3817b02ca36ca012c00f004a08bc6e581999efe164c18d80890cf63dec27f86971309064e0d2800e82730de44b54137a12a064a012c00f004a0dbc7448f7f1f023df400d854d033215b43e6813707460ec409c8f828333028c44541978762065a09cd1471ef10096007859303e619ec09c80251ef63dfc6af8f810c4616e418d819901de13bc0bcc4ff1309009600781f302720694014817903fe04ec3eb87a9004a3fa4759801b009209c61d183ad21163f7a0f9c139045e3a247bf8f810036153403f81f2845f0dbc00741ff9ff206dc75a41f385c238920ccc5710382066494d41cf825e41849e840258b7200920bcc6390c5a3fe209cc00f0b26069409c8e891d663ad473381ff1c2e073c15285792586057c5af80110bc20c6c4ae4139801e06942c9813903fe05e40f98f7f045e07f41ae925c845f357c961819f045e3da407792c5102d07ce00781a50b2607cc13882a583fa0d6c92e4271a0c64b0c962819f053a0eba117c0270036036c02288ff0f4907ce0d281b706d63ef20bcce25036e38ba09ccee9036e3c1208cc02700c102062bc81e9255900ae105822e804b04ec2b881cd0331003e040800f0056021c012402ba1523e1401284fd1d6e02247f7807b1c6604641d1802b0e3a3fdc320817d03e61fa4224402b80f638cc7f78eb71f0a3ffc829862f07f600ac7fb867d02fa2e72015c8ef00a23adc7c28d7d078a0f44015817902ca3f0478590af218604b445c848c8233009403d8e3301123fbc75b8f8509fa472c7f281390e3a3fdc320817d075607cc7a187e9038a04620f9d0a702a207045ab8f0a827301ec7198fef1d6e3e146be8fff0c5e07cc7fb867d02fa17bc09c916d111107ce4778eb71f0a00ac0bc81651f823c2c0968033256a005c02b905b053a03849b1402b8aaa3fbc7c28fff0c5e01ec71981390b8e00ac2f641399f0a3d0c3f4928c805715547f7807b1c663ffc1fd8f85039e23bc09790a70b8e22248e085f101ee1f9c5a7815510d620d495a8cc91e164a7c0158590823347f43e287f8804b42a408c8df71d6e006c0f98fef004a3fdc45483b30a8e01f47198027008f4b34024402583e63fbc6fb8eb7003604646be86650aaa1d94968809127ca04e427a8fff11de17143ce8f4301ea03fc72d80d500fa005c7198415004a0fec0ed805919da01841d187af0f4e011a0f9c08b023342a408c4197803a151409ec82f243a4a8a08ccf851bee35f475b801b02f6065c7f781191fee19041d9854712323c2c096813d07ae0ddc96e855f08061154244839907361e4482d87fd23521e7404d86850a7904f608c8ff71bee3adc00d81971fde0ecc7c2817b0a8e190448c8f0b239604f40f98e3318121fa208cceb71f0a37dc2aa827102321fa409790a70b8e22242f685f101ee167c415933d09ea2172138c555032e37dc6be81f30fd2429c2e388890be203dc27a870d09b6480c8a541f39fde133c27e896112be225c915811f15bd065e6fb8f851d6e05ec00d807f1c66065c7fb8547027a157c8e583a3088620bc5ac87b70f5504f675b85471bee009c7c2817b00363f94a07882f027a1e8c3d587e9211a21bc06c92a31e1605447ff41979d6e3e142aa8663078e17b45ac8fe50b8e3ffc2a98f430fd242b4947411982f61122007c00f010e0462093c2a5091904660078ffd1f0a04640958127011242cc7fb867f02e2061c7858fc1006609b43a0828d04d6258c28f8253002e416c3a7809a824f3e147fe80891fde18ec859867f212e14145ca41199f0a003c6be8eb7023205e40be81651f823fdc7858033256a42bc1519107059a015a08ccffd1f0a3adc0db8448801f37dc08c819721663fdc138817703160a3c84b828d1e163f048008fe50a3e1eec129826b06ea00740f98f431f66396c719812700b2024c22b8027001d09c6859812b1bee3ff4138808b07ae0ddc81984a727924452138c08b00fa3fbc719802704e1065e08c8df701023e140cb818921663fda0cbcdf71ffa065c3ff90b31fee150418d843107463e140008fff110208141ac8fd880034a8c44787a9000110c67fe8ff70a823e1431a87ff1bee0e947f2940f003a246478581510cee331c2f08ce4863713d48c388b084e30e942678fe5003a20c42a541979f0a37dc7fe90b31fee18d40cb8fef0cfe10c41eb9033094e0c6c5f9841f17f9065e7fe8ff70a823e1431a8715074601fc7198795032e3c2c7a181511ffe4a8c3fd82708e2b3e147fe8ff70c6a0e94a07807f1c661e540cb8f0b1e86054433b8be888630e942678fe507d62f8208ccdf71ffa020475b84311f0a1c540db817b02321f2c3d483a300011c566fb843101023adc7c2817b1ffa06dc08c87cb0f521c547c281b702f604643e587a90036020403f8e33004e048402247159fde133c00044319d6e37dc7fe8d7d0e2a06c47a18431115205a40bf8f0b1f8215e40f492c5033e03bc0ae8817853a379a218cffd1d6e1c540d88f431bee232440b83a30362) (ReplayFast.packedGroup 6 0x13b60f781eb0eb641449e841c78012003c0ec81a5039608bc043862109fe13b40e3914721161d041ae84310c7a1412276c3ad198a2e2c1f5859888231f7c3b9876719c10aae70b81691c39075e75781691e01074675a81b11e7d061e0c386f6838f0aac7ef4025804a3f741d98dea804b0eac1d68dee8013075c0078025038e152432c865f03de074420281f50a120a3c84b8009071f0b3c37b400987ae05042088fe700123fa47ed8fed07620e3a208c4ff06d610442768f371fc61b4450344119fe20fac7ee41d1801e075c01281c703de04ac2a486590cbe0a3c14685250c22021c03e8ae308221f940cc81d10dee268c309825306921d4c07b830c8823425c1eb800f0822061c37b941d1b1e13b400481771e0113b627f83ab19c21d9c66f4187a12e09ac129818683af003c01281d7038d11b6716816b1c2d0d762768ff083af07bc2a4865f0c22183c0eb820d256604fc1ae87e5034a08bc23684ff254d0d760eb840503de19643038701034a0d742c941dd810e10c20ebc0870c2207bc2a486590cbe10c43f2807d034a08bc0e5846d09fe074c5d68b930bc23cf20e8c1d71c3a074470f41d783ba075c76c46219b4237c40d88dbe8c2738ac77e81d31e6908be1178fe8838f15240e346078c0e3ac46d0818b1d31181e303817f030237ba303cfbb0306377a2d5cff31e76076c716459982d23aca2c9cf351d5606c47eb450982ba147c14644fb816a40ca1e2c47d1c6d071e1e28025216614220c3c411030e13ec0bb8ff11fea395c0e38fae89f73c147848e45038e3bca218c43109f515c696c815c8acf1d5c27593108aa34144988875a8a9b178c4be43c5801e00941e28509811619d20e5c1cb1e0913b675881b11e7510c6218816b02ee3682236ce2f087f385c0d88e1e887336fc6f981db1b1510c67588def02d23c0a208cfdd1bd605dc77f43cf8a2a4f543ae847d24210f160d282310ce223bc03e83c5079e3fe47f48f3d1c5e13fc0ed941d130245fa1e7c8ef045e13fc1e785a921160aac1f589d522fd0f3ea0e836b0a2a0bb41f5812d25860aac45c86cb20ce422a1e2c087046219c4477812f034649540cf90630a4214a48bf80f70b6213ac416847d090e49ea1b5c7bf19f50bb61768f071db2076c70e42ed85da15440ea8e3085db3cfc0f08e1e85573ab40d88f36845f3ce40d88eae8397399c0d88ed8804b076401284ed25fd00960e581d9045e003c01284ef06a63dfc1558f7d0c6210c42c985cd09de357c1b582ed079d0dae2c9861911010aae2b9836b0b26173417682aa86d7156c2a641cb83b24e4401281d906d619fc21c843f045e3df400786111abe3dfc27783cf074a493c7bc83c51f0609b47b486d7039625621e7c5930b5603dc49a9156878b1b4438d838f0f8e340a1c7c6d10e36339a1b5c02506d607620e5c17503163ba40e58dca83b30e3c1e7800f004a08bc1e2846d1efe1834309860703b219fc7be80150d9a003c2088f830dee1c6c044909704d6372c7bc8e4d07621a62231c5991b950f3e1e7838f801e009411783c508da152435f84631efe3df43188571096612a41c78f7913d625fc1bf850888c70f140078025216611b21e7c00f004a08bc1e281d90cfe3df42368f7f0c42118c1c78f790c1e00543048605082219dc4d192b283b308bc01286571ef63dfc1e2800f08da16a41c78f7907d618840ec88f70cae1b6430285a30ae610447c187d504be3f4a1e2c22f001e00941e283ce883305a46e543cf9efe15b43188f7d0ace3dfc2b686311efa152431b8f7b0b263a2420c861904023ba422383cf1b9605a40cc46779dd2022433b81a50fa2372a33bc88100fe1e7a1e2c0250c2208bc012800f083219dc7be867f078a50740cc88811e2e022403f8dcb1c4a1e7c0c581d71ed21c047bb4677a166106231ccd0f0eda3422310c12b025e164a2d5c5930b9a27b22cfc37f1fb916462c8816502e23ac22c8ce6702fa3c0a284cce50eda3372236c5930b9a2204236800c85db0cdc23e82ed00190aae27785930b9a15cc83289ed01ee0aac3aa86970a1211e48ad42ab8e260aac8c8916e8ae32fdc37e45678ab642aa2a6d13f0b550e3e2b3838e88c71afc38f826d08c510664408592882304ac2f943d18d860b3c23141cb8afa4ab20e1c1cb1c3e070c70e41cb838a072a1c2c3b1105d0dae32b8696804b003c012822f0a9a0dac4048f7f262e3e04310919f07a21414208838504da1afc7c186f50e3612dc68e812115790e167be919f09aa1afc7c08f690dfa0e140c5847b2502372a208c4d50256156c2d087dd074a15dc7bc8571082201fc20c4571888e3dec67683eb19f114165d4876d17610e167be86cd02561aac28283a5088e39347bc8f7b00420fac1c243d194161db44fc436b8a9a08bc7bf800f1f02188401283d11efa16448e6843106d63da436b859f175d10c68e6907d1f0610c42b8859f8dae0b1455d45919efe3e04310856c8ae309b47b4456d8a92152e2a58d1b0eda34822a7d13f0b65153601290b30ced152e3b98b98871f11a41c7450584ee1bda267c34327a9115e23d847d0b0647720ecc4a909e60762218cbb10ece2eba1e8d0b300490f16600874104ee16021bbc18902de3c0a0c3c1871bea364c2a78dda86d709b43a041ff88f61bd20ccc19917561db45d941c78e36153a0c3cdf10e36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c942ef85890856192c7da88af08e620ec1db837d261a330a0ebd16309fa2a8410481d683bb458c27e8abd1a02077467284a31b6a2ed4261893d1a1a345c35c80b917d90a8e193832d185108265da8e29152a2aac4538a6483bb2d1c0268d0083af2af45508b05144d07569d288f6832713a447b418782362d220bcc4e72821050e277914d0a0d049e20b841508f6132428341238912050a050c0270335003e0078009814201f400440a1801201ec0ea8009041a00e405092a902461334152817900fe19f2091c1d50012028410681d681430754004820d099e07540048209025a1ed428f852d0b0d009601285e68057147c23140138546049a004c1d5025a002485480130116021c29b802b214e02840918653030e0bb420c85ab0872060c0ee41878026048c004865303aa022c29b802b025a0aac1e785e3233e13642e18187053e50b42f8418782b60d2401d94468247004c015823281431994119402b802607540fa81f1046211b2009c00921520754096801310da00ac09190a70326028433e8089054a0aac3f240a18246075400980090cc615e405041238056004c4368009215207540968187024619f404482a503bb0aac0cc412380260754004866322fa048a0c3c02b002621b430e80092152075409686cd23c245fc444867d088602248e582a5034a49b41c3837682474ad4047402b802600240ea857d0ca200ac050d2ad011d00ae3088013801200ac85380130326061a009c02b001242a40ea85c10afa186c956815f0026028415285990b8205e42be812d03ba1c0483940a18b82155405086368057002485480090bde075438392830056145426791a111a216648e3847d054a00cc9fc402b8e0e075400485c1041600ac839875923ce166436592bb054902862be812d24c61a04091874f0141118e29485f088333ad470b81db1ce9075e2b688d0824710dc46184b30a6e13240eb40a181421a0409186e50de6442a1c3c36f08c638921bbcead0a963de217bc01d070d07eea168994805715f40968619005507760fd86f683ab07540ee86110012193432982f72152429c03d841903862d841b7850485ef07540ee860f0c220024328864d0ca642a485383770c3a069493680b709fe0dbc5c98b9b1dd23a246e5841d1251077617b8179001213b42c890a903b9164617b85d702f113b60ea80090c6e0bde00490a905ee471c2cc81dd08310bde00484ed21521c1c0ea85c10c86106431e82f70cae01fc2c8895509ea40fc4ba42f7801242a427684190c7a1c1c0ea85c10c32185c00a82f68caf429c0e18b630eea2d82276c4ed0465190e0ea871d001118f64a98775129918de2e087928c2733b466e8cf9083a341a303c4f501ea136a301c6bf1325179e7f38ded07623f6a2c8c5910c8618f47be45d7899a10622c8cf7b0c7e3f9a2bad28519d1152e0d48f368a6f0de41bd89e283ab152c00481d50a6e0d2c35f84eb1111152e00481d5214e478444445379112171c2f6855d0fcd147627a89ce86ef1474774851d06ee36ca0eac1d5099b42a4004446da856434c1a541ff83fe160a1a5c6130a950bb6a0e85910e990aae88988d083af07ec2ba41d583aa075c0bc91a10b31075e0eb81d508da070c10a818683ab075c26682ed05561f941b781d485570bb450180090bca179c8d082ab169614da176c4cd03ae00240f984190aaa198c47782ed069601ec0e142ed8012075c20c866311de133417681c323422344889859193021dcc4c341d59dd23c5c0ea8f80869750742ce834b22fd13360eb8009042a1334501807f0cfa16440cc917f12b61db44a645918cfa15542f291a105562192266c1d7042a11b603d81f28833164477492651ef907ce20c81f31dd10bb60d2807b0832133473342ab929a1dcc4ab41d780fa0bb40eb82ab030f3e3c2eb91a1030d0aae00482ab0fca25043a642ab801219ac3328603139a0aac1fd846d1c390aae00486650cd6273427f8981187e1d3420a898f2839075e118860703ae0aac0438d8a8c0f05e427685998b321dc43ba8baa8b332ea43b98bae83af077411880090c0e021c2cc86370c56075a31bc5990c6e0fec0eb46379a0e18dc3b68d0c83af022c0eb463789da471a0ebc08703ad181e2aa94052579180e7838ff302d63ad20ecc1d92585064e0c987ce830b06147be8f690316372a152c2a51d12372c0c18f7c83b315e4954803d03b1176629081a28adb1b2c3644031806223020e1c1c30f3d14de46881988a3b14740b8816f1bdd141604484ff1ef510660f984191d11071e30381c682f305e428244eda34207e4839434b8a7214d44c5876d1301076601d87f6830f0d2c2ec41798ed61dd45d641398a6e0dec3018138801305e40ec8009046505e6004800f03b205e40fa81f1285615b20bcc1d90116003c0ec8179216613b4004828f0e82021c2b681870a0905e600481d90466003c004856d02f207640fa81f1285518c67948fbd03623a620ebc1d71bd905e600481d902f208ca2b6c56d0a92184e3ba87710ed6347a303c76b0eea28020bcc179011607620b3c16710a23bd20b3c16702d2494474c41679b42059c6ef45999e0e3ad40b48df289db13b47f486311fcd13b631b863d1fe1071e504876d13e905e60ec800f001213b40e381a5039608bc043862109fe15240bc90eb02d22e6c28284211725) (ReplayFast.packedGroup 6 0x51609084cc820f0c743b3808d0622041c5de8b1114422bd4164832904420dc440d82fb274a2ca2083c31d0ece02345de8b1114420b240eb861104620a8c58183270d7201e459b8b29016a1ae4251808d063a2c4418885e1274a13a491288cd0d16201c4238d2b020e0f3c58f814517de0852151c08d125e24c418e91f5018e0d0c26584d109b24f4c56041d7811a2ef451082c9063a2c44382876706221e2c59f822b0bba0aac1518b03064e2d949a29377166e207434588711a56075a151c34327aa035c2fa8b3105462ca2155c09d0e450a8e9d2842111aa22ac8f84107889a041a104c5e1136e4e920eec3332709075e6078b02830f11e407740d78c32133a046c1dd097e0c8c92788091a4e17bc04682f3034a191c06b8c11180e176c80a40d78c8e0bcc6938809249e2ef408884730775023610481dd0646044434b8d270bde20248e681870bc2075c3b5822b011a035a0ebc2a306ed061e0c381d684130774191831d02221a5c20d8d270bde0cdc2479219227e202492791cd062208242f08767055612ec115808d811a3ea2155cbbd08322ce4590854b166508260eb82c9055631d411587710411152e347837f0e0a0f84176452d828e3bba276d04b0aa112fe0ee924f239a13bc191831d0d2e0d4c25f84450a5a042c5de8a9f19fe1dac276452d9a0631d468044bf83ba13bc1a9913f0d2e0c7419191cd249e111421d8015097e04445968a1b15c22c3459587670a9512fe4ee914f165d124e35c820e88c746b446586f688b70f841ca841d10c620f41f743818926233a176c4e90e520fba157c3e1083a116a107c68f09ce083c15792308327139c0c941dd8efe472418e832303ba458c3c0876109fa027c2f7838b03ae0bb425f852d070e1334231822b274a23341c0859918ea305c93e8ab08b33166451242ed8f020c8c04f81dd097e16420ebcabd03ae2afa0eec77f0f0216ac38c85ef023612fc18e81dd23920bb42319163010e16cc7d68ad31f3d0bb68b18b4516422c4c59c828511ae218437082ec8b571dfc08d91630f021d8419182f3097e2d1c5a4822b0592128c10444bf83ba022425f44eda2c613b42a58bf48b230ddc55e456d8bba1784595451584e642cc37d44bf80f6050a156c721055905e6646817888db148491d446b889a30da220c207245110e6996846b051612fc4698ab2879f1ae488f41dd83ba1e043b0877f0872035e06b86470e32027c8b1831d062217bc23680f31b2a38a42618265088214541e78a508a2b08942c485150652164465a868f11ed14565ec876317ad0f3e6038bf50bb60f3a236c64708c60e1c236905d18ea2b84239c76315c9035e2ee822b013e458c18e8311097603cc6ca8bb51c52130c06b856d0a2a16ac2c88a6908e62a322d5ca790ec629fa28aca9315622aa428a8a628adb2a7c47b8a6b08e70afc5b240d78bba08ac239856d274a236441180d7059216449a28329064e306206bd3a511b2208c46b8861045603e41b882bd01ae31ac9968c808adb08ac47b84e70b7e234c46c8871104615b4164868f20764d141948c1a8adb03e463b82bd06e111ce239856d059216ac3b18b6518a516ae64a8ca9114e308a2b6cc9b196632b461385158bee22b2239c8f7194a11cc62a44bb8bba08ac04f9163063a0c4428a84cd097614b42b68c750b33164450c456da74a235c42285dd152621e4558438189d21c1404f9163083610ec1c0906f01d203c45588aa908962762296ca9f18ea286a25dc09f22c64c3499a880d21120df4345841b0976235c46a88451156192c83780e9153e2aa4274912a8a2b1c642f785dd0456458c18e846d0a2a14b42a593a50236235c469886110e215b41648591163a1a3c57b45918b12161e21583808adb2cec591932d08560354703454b91ee139c2df88d310e2046c5968b1905921a3c35a452d8456106c296811b15a60e02296c5dd045623dc27385bf11aa22ac08d864b165a162458c4515a2c613b42828c7516161d8c587450582362c52276cb0d01d2329221cc1dd0e321e043bf809f22c60c742768a4f077630440798d950592130c21c893c89db07743c0877f013e0c743b0831109da2aec5418377153a03cc6ca8e29274a24f44b788d9057e0c9c87744ed83ba1e043bf91630ec20c44276850501e6365471484c3127a0af419385150bc24e9446c882306e208846268b651889145667f8b9111ed14163b0878103ba1dfc38c84ed0bde458c17685e1274a11b446b886102362d1459086e1167113b638c85ef063a0c4465e8ca308320b242f080f31b2a11b449e8b65196113365428bbd142d11ce1648b6488db02d499a82691b2d118e2ed85dd15c22ef45fa443998222f745c88c04883332f45de8b12879f0e8c1bf838b1c02036c7e280d504ce39721dbc83f05f61b721c3ca51177a28421bbca23177a2aea176cb2b0efe2ef467f41dd813e0c8c0ee42a382362d120eec31d054607743b0831105da1dfc6da8cbf191e294c1939163176a38a46738d0f18a208942fb83711032211c6ee8d0285db07743c0877f1a410a8e15181dd0efe061a155c11b168d0a8e19181dd0efe2afa0eec3230f021d84188831d05e6458c07481dd0456075c25182c9041236d45da8e2905560a8c1b8881d103e21c445590d51996335461985df13710aae6368c7918f6229c6104209965e)) (q (ReplayFast.packedGroup 6 0x2e0c5f18c9c83cb089c1108b66834320e43b9849b06e2206440e88210fda211c438878f0342083c0c881e5028e27bc8ef8ba0841f2d9c1788c32834331b463d89fd18f1001658b8ad715f20ca40c882c70e1e206440e880f10e20bac11a800516121b6c36f82f1168e16144418b24800b2b5c36580c3059a0acc51480e5000a00cc9548b250342163c79641d58176058c07c808d14022814625831d044232ec5d683290322075405f87c9233a4e8c9d08c8900b633f46708d0b028e07943fa89fc83ab2eb41638c4b19760ca45028a01168603a43b0834b03aa0d2414b8c8883ab02bc16681d48177058c07c8311015202ec24d877301d20c7449c893b162e041c41c8ad71612089c19383710db620745a3887105e2327c59240bb815202345008a0516860c7407481070ec20d2c64486b9017633f464f8ce12292345413182091a15058e07c8163041e0a24110812114c90a2607c820f063a0a24199c121150d0a2607c8163041e0a246da877309360c440908a6514ee0ca415f837110421e3c19985bd27822a82199c0f9041e1dcc24d8abd24962a82107c0f9011a2ae4164816318960c7465d811b168636d42898191033e3224625820f1759058e07c81631c520a263b980e903af0484513416381f238a404681459572040608d8b4281f30234188810103ae0c7407c80af017e4674059805b028a32e4659876d213e4e8464d8ca5195a10a42f089fd06fe0edc424414583ae03e48738325233a016c18e80a9017e067c0578db5020202341888513213e4e840ad8163051226cc4ac833303220ce415d8147028a0dc219ccc6b287a31da19bc78b04663c92199cc3b287a30c2144cc87140e31245d58cdf19f634240a3810f0bc2107477282330cd219cc78841638eda50740cc841106d618e46438a07028e043c20e8085810a3b7a07cc31d0202023407c8cb902422a1207cc1d71b6a0c74080808d1c52144c19b833309c6048407c85bd15522a7c2f093a5083e0f8446b878f108a49341f7848f093a0df48c040f994c606441108a7501f20234188878b1576067c2ee93b91ec2233446c93e1101e208c0b182eb05120dc2199c31d01f202341888c87156e312415e822106650cde18e81d71b6a04047148513011a1db4a0e819f190e2adc50382bd190e2eac107c2d502b6051c76b41d782020234188831d03ae1db408f9035162a256411383370672083c40584b5164650f459643378202075c046903512b2089c18e811f162a1db418881070e7e083e58382bb06e2206c17d93a51659075e18e8101011a0c4465c8b41065603c40eb90351756089c1078c8705760cce1b8881b05f64e9467d420f820e31249d38cfa83af0234080831d19722d0419589fb13fe1d841a5836f06da40d40cc81d7190e083c5038c4906920a5e0a384ed0a363b6c28f815c841f02bc046834b0ec227ec4ff831d197233ec8c784dd1a2610441578d090413224426a898283af02bc8be82cd140e075639c80e5010e3c520a2c7f103c9040618887670202051424d81d5034e02fc81b80b3015e02a46da8325213e4e840eb88f70412315c6118b7b192a10043874209a87a4e9466693c511ad075e24d868f03ae08249b083f111ae4f14649420998aa2de411380ce83af1a3c24d84e3050a235c469878f10e214049ec81d7287a477c63141d798c2108c63741d5828a126c27181010ece0c4418e80af177a075c0ea82090e0a083c55987250d1622d447b420f909e02bc18888d311b221c4411820f116a1a2c13493d908de46d4562858f15f9083e5808acf064e2212104c921123e463c58741d5977a213c24d868f03aa234c43893d908de2b142c2858b0b1e24f44418afc83af04045de80af063a05143b3880b0d96031c06182cd1c163f5425a80e503ae2c3c58e943d11ed075e5de849b09c61a3c0ea88d70f1e14046f085a524b624920eacc8326c22c32083c0af059a0394405847b01861b2c7ea8107002a022483b414582021d9c0468311028a069c05f9037015e02a46da83250166427ca0690bd2762075c62c8b9f195d02ce27980b2828b023418e8101177a24c44978b1115a20b1c0838b030d7201e48c78b36820f02bc6ff41018ece0c4418e81070412138c24d81451b6a04045cb812114ae299c110832d019e0dc4345868f104229fc3c780b51a56140453c842914f504060838767041205146da83110242144c84181d5041e0ca4110819106e2206440d880f05f60bac9d2823511fa23e48908100841f02d421a88e914b64484a1e810114b2097469541d58622083c52e832904420dc440d82fb03a9083e347820f0d72295453583292811082608380f3063a1d9c0468311028a36d48ba8209150230944d589af18b2128c1108bd30d7202e406783710d161a3c40c8caf100e02d42e5829708fe08d404d939e841302346da9175063a075c05a83330412297a199c513011a0c44194822103220dc440c881b101e0bec17593a5046a275c4ea82aba1b2005a104c513086a260460e8c39002e2f4c35c80b9274a43643f188cc83af0c440eb832904420dc440d82fb274a0a1447b41d7811a0c446218493183905167148107863a1d9c08381d7028a2ef41888121142608840c8820914350a8e11c8a1a83af041c18e8767028a2ef424d8121143650f49d28a1911ae43ac3c791df1439) (ReplayFast.packedGroup 6 0x235446c88ab10460dc41948af5016604fc58f858d0c9610ac59441dd811a4b8a0c7c76b011a4b1c08d8b371606139c19382bd111901de382808501060234188807708d21be45268aad156a1774273876b0e4e23543f5818f1c52297a0c7c08d149a1774115831127ad01de16b8083011a063c3b081a50ed601dc8dc8e290a2608cc62389e7033e056c0c88ed4831f0214234870501060234188818f181634445d491b91b6a139c162893d064e0dc440d82fb130a1c9a0c7c08508d2020c04683111f5a36d4714816d03ba17740c789e106e107760468311179a11244e0881b05f64c6c5f8418f8e0a023418888191036203c17d8727097a139c9c28c4282db0c9c1948c1c821f1634021818e810b020c002808d010a3032041c11f0106043c0ee816d127224ec8d281d682db0c740b6811f1242247c8d2821f8242285a0b6c11f02421db43be86bf0546087c1698295134a464c144808702d9087e090821f063a0a8c113876d0efa1afc46f88dd055a098c0f28a1303223c947a3944506923d6c16789a31e6609cc0c08e8484c7237446f821f0efa4e3c1318a1b287a2862156c32506521a1c50942a3941e244448991a4843f2454508891723490776087831d03ba087c08f8b16843f043c0ee821f0eea047c5a3421f83ba043c04184690622047c0908b3d168e289c26f84b705a602bc4058ad7236a2c244e08b250a5620820eec10f063a020c271876d03ba047c0908b1315ba285c10f85dd05a602bc8da8ac7085e2c2a10fc22b044e2dfa0eec76d021e020c23483110242047c0ee821f096e0b4c057880b054646d4590943d16550a8e057876d09c64ee446b88d90f1e208c43382a3138246d457e42a3a36a2b2210fc3111446287c24882a283bb11a45748ae5092208e4570410f81060c7437c810f043e0ccc041810f043e0d7c0ea831d132e07943be86f90216077409082df121a299453b819109fe144c51e815b028e453c76f41dd8242299453b851303ba28f210fc6f908d20c74188876d0242087c5218a7f092216f453d8a7d0bc2477c20f887505f60edc9b0889d0d161c7a10fc1210eda075418e899703ca1df437c86bf043e041c15681910a26056c77282b3028e29a4a1e8a6a856728c4a1e8a32855b2964a1e8a5a843f1be40ea899702420cdc3b684690622292c51f8a41092216f45248a4723be21fc41189d1089107563be8076821f07541af80830df20c740908db5150e29dc714851314ca064451e823302b6067c08741d581061be418e81211b6a07545418a4f1c52144c119815b033e087a0eacdb50242020c37c831d062238a415682b30bba0bac5338a570a2608cc0ad81d5145d0bae37c84e30eda16fc46c882308d20bac248823914b616fc46a87eb0bba4f5a19bc32706522952175ca6f064e24ac51a42b382421be4234831d0622292c52184910472291a156c12126f109d616986bf0efa146413a93e88107001404281a5055a0d7c271907f233a016c05f93a101062ffc5fa8a9917d50ab6042800507990a5e30885a50462469447a9192851312dc28a421f947224f410f8a6084bb1df416786cb134642747ea413f896604fc4f840b3859e0d0c6e186a904ba0ab4059413f859e0d0c6e185a70b4202ca03bc077027e24fa059c2cf016627da134c44d0952271209fc20d027d098e2d086ab04d2180a122c38b1db9045e08b8e42841f051c0c892b31db508262f090ff07dd07963be904b0a9907760ad814703223b920eac5ef0a59045e1338ee6820f16a434940c381e20772059c69d0489001604683110d9a001408380b3034a045c0ea90990d960b34061850d06be50342248bdb058e0ca41b8881b05f60a14601844d095627cc45a41d5822e1b3400281a50166041c0468311217a14341af8bcd281a112418e8bd30d720dc40a38bdb00f2206440e8c03100e21c445a84712661045e3668005034a02cc083808d022e023418891750a1a29345e6940d08920c7405c8bd30d720dc40a390a2822f293408d8db5034102ce08386cd000a0c4418e81a506be2ef4271811701662b7456c820f065216dc22488d910461c3a059c0bf0166439c192919d09c6069418e849b011a0c44041806f0892225c280887510fe0bec411870f176e0a145df411782422ef418e86cd0622284451f8a4311ce23940798db50e0a099452086b9022e01e444c8a4f14961a2c05a85cb0f3234ac917847f190a472c8a794470cf21d4433f4083a13e099c0414117857e1ae4194822512f5041e3668005022e041c1af4163863a2f6a08bc6cd011a01b41a38115022e13642459030820f02140b181d509c6126c0f28209063a2b7410785b711a621c49ec810715b5083e345868f116a2b92104c085023e07520f2c08503aa2ef496441d5977a06860468ae682c702140d240f9a3c20822042c08d01f2001468f831d197e058c71485131b6a31446478221032202140d080bf1766056c9d0819f1a06051c0878d0f066e107c77286731dbd068604681a11a3d021600280f9063a32fc0b18e2918a206446da8c8f0a26023468f834b0b7a067c6878d03083e06848ce8bb302b6051c042810e8343048455f4163800a03e404680bb9a3e047c5a4400581f20c440b180bb03aa126c3b9831d015e03a400280bf0f924674873909f274220e402d832503ca0dc40d0881d18be))) (q (q (ReplayFast.packedGroup 6 0xc8c60184ef05e60d4c5de8c0686470c8c0908a4a8647047c572919d00b6259c4b281a5274601bc5f288f705322a645fc41c9843a0724175431d837206b479d8f410daa3ca2188c7ff035606e47b0430b87860f2c24642efa8620bbc76981b31d090bbe0d781bb1ec102c6058922285db01643d9427f84fe3e647cf86231f4109fe13f86330c4e3e9213fc27f1f350bae80c862f0c76408a0e4c6290c824072099c1331c0a07246d242df8366384a160cf951ca211647d142b390e6365c0d98aec8563156c84242af80e2276a156c4d123fe1c2a153c2a7034100b6099802c855718cc7be42a383aa025c0d0429989c2137c47b429799722c440268ca0852b03e47fb4293956e4b045104291968633f40268d1e85131d245684139802a01c42928138850712d42d94281826204ac0d0427f8c3e3e72080c27f085a040213fca9d084e2a5a13ec33f00b909eea218fc080bb0174220830a84f303c4935427581e24d42139c5372381099e29b912084c715d4309425188a6181a0cbc189032d09162a087cc848703c4706423781e240f2107c08d0a210826078828083bb03c413e41d581e20a0a0d0c0f104f5064e0788278831f0234997416d81e24da20b1c08900f614dc57141559caa090a0a6ca0d02a905160bb8918827f4bd4496412983c20b0208bc0f120f500160028e1082270014991410f82e20532083c71723a9040620f8aa6801300247c240f98ec20022078c3230009012e3bc870705fe012a061c11b165102ce08f821e810b15f433e4083818e4e7a03bc11f143500160428077000a07540594005811a020c00280851402281403b91a5028902ce0468083000a322404280770efa11a468a831d19760d7c35f899703ca312c0c88bad020e051c670851302b633f41bf824480ef020c002808d010a01dc55c9315010600140468c89175a020c002808d010a01dc55c86bf057602bc16984b708d234548da919319c24e544c28cfd0bde0dfc7e24077800a023404181011b6a0014046808306be3474115831d197632247148c4b03222eb4119814700ee142495592c30ae23a546dd81831e3d01de0cf8ed4800b0214041808d000a02cc18e89ab135e469454080f1011a0c742348caf135e26ac8d28a81092e1df403b86bf16fa041c64b804309ce023418e85bd195604fc65040b381060014042808d018603e418e8a81196e2c44059931518b102ce03b85dd0ed6023418e8469195e0c44197919300aa2df464b892b194202cc40d40f98186020c002808d063a03c608d8b10818700140428083011a030c18e86f91501030e6da800501060c740468e29184a02142348caf09ce125c03b8cb70bba08ac3b589ad13520c4462c80b9057a2f4c9bb83710d1a1a4440c881b103a201c2cd82fb0fb61c9c3818b7d0466051c08782930532325c35e84b30f362014094811708ba4b0c955815d06fa4afa059c42b06fe0eda03bc08d02c500160428083011a0b5c03b877d08d20014059816d01e216940f280f9134a09741e88a21155a297c3458a8f0186204414584e5153503e616b877d0d7e0234109834928564acc07c82d327d20a5413986590c9a044a07cca3714e209fc52f40f18efa1afc34383250dfe0234059816d08d21c14188829701f228845568a37020e29c455280f10896139c1138a8f05762a6c4ec82af0fc105b63f98a4c81670b5c234877d011a02cc2d281e502da031c167825d0d3a1aa408d892f046e227c5c0899508ae056400b416d811a0b5c96382130692046ca158b0315a2083c57a40b3811a4b1c046877d0d7e041c07c81930166046c59b8b1f1662063c59440b382362b42002c08508d201dc3be82d70d7e020c002808d132e09d40ea81e5020e02cc52f8a4d0322023451b8a5f14e2051c526851302b60fa454d8edd0bc21ef477140b383aa1df435f8107011a265c0b68469016627840ea82750efa1afc08382d7132e0794046851302b606844cd89811386253402b81470322010c6d641a183aa265c289815b0efa16f435f810705ae0794234861d0e0a02340d0819103ba08242318ed71e5627940a38cea84131694289826704a20aaa0eec193011a0c444a5894f17462e6c5b88b8b1726112c24b884b09f20e541f080b906fe10742f082910bf217ec22d82ed0d761a448b241a183262d846218c2f187e30e40c7c497008604fe1bf841d072a0f8410440b3811a503418881a518062f345f38449092e0af402183710b7a20745fd8bf1106e231a03bc0850d7e020c0468077031e11a40598ab5096e0b4c5d49193262a01549ca893d057626142f78cf90bfe3f12059c4690e0a0234188876b1f5a068419580f103ba177413182cf262a24145568a3709ce16fc40988cd11aa297c40788ab068602cc177813f046a2a3c158858d0c96106c21290771549098e04681a103ba0cac7d6876b0622098c27385bf11b2208c1b882b90512266c538899d07d90a267d6876b06560c4404681dd09ce16fc46c882306e20ae44e08a37129a25441f642638ed611a4046831118fa2e8c4e0881b05f64c6c47b41dd9f5a1dac526844905a602bc8da8be70b1a161c5f841a18ed611a404683111442068459b8ad1096e202c2738b030b7e41544e0418f80ee0214041808d08d2316c382808d06221dac0c78fad03ba046c0d08b3715a2177427382c50e4e) (ReplayFast.packedGroup 6 0x367c74f8e1500b607bc04081a31d4a3a8c07785210c02115474e40818cd619a444a8e9f1d5238543b0805b03de3a941a081e31d36106c0408675014a0d9c74c408180b607bc752834103c239940408d9f03b209a202dc02d046239cc08c8ea900b6076c0c881d31d4a399432c8653256610147508ea31b3e06cc09183b31d32023427f8141192d016e08c8ea900b613fc1568ea507f607c2156ce73005a08c430e86590ca63a8475181b3010e3a646cf808d07660e840918c2e83e3046475484ff1ce6187475281f10cca3a8482288a110aa10cc1d183ab23963a720f8cea5023239cc02c823108363a8c33a87b3010e39946cf81d903e1046673980590cba0ab475288a107f6076c04387b10232367a1a0c05b005a08c420d8d3724aa07bc752841507f60d0475486691d4630d42f08c410a3a067a1a0c1ef1d4a0fec11892550836016c20a87611a4e13fc61f42ad8cde197475088291d4909a611890a11c2a07c62bc86650cb24b0c9548ea31d4a00ec3008e9d11962b54361826883b3022c74f81230cde199489f81d91d45048e045808707ae425c69b8e9f03e208c415681231d46129c96e41f180fa022c0438ea11a6e3a7c70a83bb07b644b4091813503e207d41a08e9b1d4a04341fd862716650eee750808b1d3e021c1eb847b08063a8c31984ad00fa385442083bb280a3a941fd8aa70242341a1ddc02d03de0eec73942ad80fa022c04383d7212e385469b8d9f1d422104118812308fe12b425384b307860ab475281ef0cba39cc75483f509fe40d49908a06855b425c1fd90bb0bb239cc02c882903b622843d881188247048c1ed41d9802a0f0c2e9807d025a42cc70a8ea7079615641e481d90cde08c432c8ea92552501475284ff0e3600ec1fd8d0b055a1cf20ecc0151c2a34dc09681d903e207d49198e9b280a3a94086862307f62cca1e5c07d216638540438d9f1d3a1804752865922c10f0e016807d010e0a3c1e18d9f1a6e38542ab83cb1d3a1804752865903ea07621e5c57900fa0a3c70a80871b3e45a482f80e51c7e03541e5866f0cb23aa4a028ea509fe0fec55243cb8aae16b43528c148787022c1eb8563051a04b41e18e7303d2068c294815f00222bc425390ba8787022c1eb8563051a00b41ddc1b301e23a621d0cea31ce639947508d9f074238521bec56d06f90ede49e85df0bba31e21c3cd3b09b50df65a385df165d0dee0788f3a861f04bc09880f7061d0de6189802c86ef247c5de89b086db06441898f4286d70484476433786420cda1afc71310490d2e03e808b02850ce646d802c866f1c34412433389de0234911432b8a3e4912191c0151c450c4600a83ec85eb03e47ec4279851a09e211fc6d51f4d04e6078823e802b0dec1bc801524ce03c409c85a526050bce179836506d23ef209cc5330a760bd409c81a285eb00b4292828d11b50bce7bf83611ee50bc624c924885870eac6fe426583763a5a11fc3110ffe3c940d98fa8834b0d9c07c40b1849e0772033c10d16b500b6161802d01e2019c090811f11ce23945288a1104fa36d4058910f14860994520832317220d7a016c067023e02bc22480f101a2019c27e81a5047e0c8c14c849105e603cc13e919d017e507c1998db50152058c84f9447256201bc03f835f01ca0f7400a8897273e140486c887510ee094c01682fb10e23c3417a837f17960bc45fa42f597d60a145ea42f380ce03c4068823f064612440578299034a2bac48a891715c24e5c56f83f106fe10a4345868f249a0d7c36388748587019c16186f9015e0b4c0b6811f122e0fb2161c06708d20c8c24880f1034a26841af8121023e239c4728a1104fa290c52383150472293c3be85bd1492107c8a78fee847f02c448a88ba846b1c4c07b91d7061a0cf407740b181e613cc058810911ce2394056939e817313cc078916a80cf019c05c87810efe08d404f82f30e320e1c1dd905d0c8e0bcc1958bbd0ec62b8211ac09f09de0bcc046840f01e636d40848265013a08d45778c1112e2023432382f30e322ed42f7801517ea2ffc8a784250bb63fa211ac2f3034a0cac682920b05162f240f2c8d3050902e603381110172019c17981a503ca08d4575832b059208fc56d86b9241601e404e910315b908fe179832b034a050456e83150e0a05e4224858f0c8d08d61ab806683cb046c05cc0670172027c27782f306a60e1a05cc09f09de0bcc2079439148629049278353064629441328b9080cf0b0c11a835f00ce293417a8ae701720ce41a58bdb062a03c40d28db51c521df428681e51e8608fc7c242c380ce0bd457380f1046a0d7c526833906962f6c18a89850bde3dfc7149414846b019c4b4896d221e1fba05cc1a5181a0cdc05c851312d225b45a640b992d225b4890851300ce29344b4896d034a40dc1928a4506d6005c06390d9179a08d405c82c30d722d5481d436b92d225b4347832301e20cba033c96912da0694057806717e203941f68163181a0134573434ba58e25a44b6833f245d0ce64b4896d224229ca033c1a505a63034033833781d22b9a033c2cd179a0b4c60686b9057203c44b4896d01e6165c1c4806706be0c8c07e807917b5019e0798066866703c4293853901e602bc1c485810d62182a197c51322290cae19186470746130a191c323180602344b3896509de0cac8918ae48657)) (q (ReplayFast.packedGroup 6 0x183e24084792166238c1ec42e381e20b8a306c5350be1182e1eb92dd08060e6c20046079b4e06bc6e241238b4e06d4091460381e2182c303860301aa048e0918d9c8c17182c30680d51215183648781a91b7d182e72080d51b41181e0da81af1c8d180e71e81ab1c7517fe94988ea8bf715043ce85ec8a831cdc2f7426981e20ce20ecc1d915a504761be8c15023a26120ecc54104d2047493981d9175517e66dc8db3036636b22f9ce0f1bde06cc6e245a19ace23c46bd4279801a148429882788b273b0c0dd9016887f121424084530b410b7e23d847f007d07fe0ff859285b70b6c21f81bb05bd08be11785f3036606ec73d45f39ea606bc76245e79b3606cc6d442df85be0b6a2edcff11be2062c7de45d99e5a3eec0d790a91d41175e7ae8ff9035e3b3a064c0c9066511ce2f782570bde2d642ae818e85fb495417e819e86bb07841ae427b84f6510c7dd86d11f7d0f3e0da8e7683ff07fc0d981af1d7107fe73b81bb1e8902161e784730b3a183404281fe879f1a6c35183cf110e277a239c74308e61d022c3d14b24820ce22a8d32d22ba21e21f4c4f50e0e1ddc1f4874286c70d8c07c44998a72161a20ec49913a507fe36081fe86b71dcc6094353a836154219bc01d06a50c1620e885884970cdc5c44107866a0c141ad8309020e092c1a045cb809e0e8405381088b7f0e8426d456b87da02fc2b5906882ab03c40aa44738e1211ca1e7c473079e1d122dbc039011d038e26580e28b5b0c4c44245ab8a4e04ac29a85f111b5169e4878d9c8adb15b46e745a58d6208222d0c03f002d02162bc80848b3f0eac1d98dc1035e368a2ccc6310b3239cc0dd8f2e8b3306bc0d98ea28b2f165c69a8d3d037234e22cbc597036a06ec6b145979aea06dc6af459190be002c6ba81b11a71161e1e586888b0316047cd40ab8156005a2c1c0c705a915fe2c185870afe36722c3c1b7037236822c1cdd51b5206d46f8458183763a3a2bfc1bb1b9515c60da8ebe8adb06d46d1455b836a3af2191c0ab064514ae2b0852a828728ac090811b16c2050c561413b8052052c09d44099ac2136a1f2c40907c915462a8862f0c7640aa2a8d01f0c4a408221ec43d2481037602b80dd118115363be848a8a9710a420f8b1a87770eec9c9427380da09ca2a0c321023a017229eca1f02422cda29dcb030242285229bc0b3162114ce5de8c868a5b1e742af85f0897b1df4836409b8136005a175c2eb097a3e340d58f44897b06e425e42eb9fae3cd40d68f7684ff048402e41c984fe072431a82ea8a57156c33c45258b060d0228dc6650cd21bda28cc26b04a6436227cc0f91af90d4e2a283b102890d1e3b09215283901760168353144614640788353144601741a3896f0a3617bc60a84f880bb146c1a98a231b6a017449e8a830bde30541938fd68a3700b428d83191579146e1a98a230a33241c2244515867e02021a9c5110a2a042c27783530b2114564d08abb0a2a17d428c8e39064114664d08abb09ea1dec0c79159227a48643458aaf15222a9c4268a9c8a2b047c12b83208a23047c190400f81e2003a035c06b164d1436098812b015e0b4c0c944958f2e0f62190c02d06422cfc24a89f509ff01b42494321a7f633e427f8d1b177a013468e8321196e0c4c284c0f101f113fe4fa84e4892b125468e831901e250542f7898509f308cc7bf4495892a13e459f8b5127f513e64fa8448892b27d427c8b3f089213e459f89f5010624f424a9415188e32dc19483131a3a03c407c837110360bec9d28cf889f332dc18989f502362ad407880f901d2139468d432186420692276c0f1021113a604f878a89bb1374a0f84dd09d22d4458944e989ba1ddc383893309ea03c4057873b002a2ce40168b2b022e2c8456985b30626167a26ec4dd013e24cc3c584e585a60c4226ec09f0df21e2a267c11b1641133600584cd035606a469c44cd9abe06bc69a42418482068225fcfbd0daa3fc225ec1b31e3112ee25e84bb1f3d12f60d581b91ead085e10b84bd03664df45d38f68897b3c8c78a86d51e3d12ee0d98f1e895b13d408490a9051a159487644ab81f23ff2254c1051001128e7f48eaf036e3dea00ac015272d020e00a8082893b00549cf432f802a0cba03ac01500e9097600a825c892f005464f41fb802a07ea22bc01508ad073e00a81ce89270054571448f802a2652245c0150a3511ce00a90e488e30054355406b802a01aa237c0150f81118e00a885a88bb0054a22445b802a45fa224c015221d110600a93a2886b00546c0442f802a502a213c0152711109600a857e8847005488c4419802a433a064c0150191104600a918c881700548864405802a22e2200c01522290fd600a913487df00548a743ed802a468a1f4c0150c290f4600a91a4879f005438543cd802a227a1e5c0150be50f0e00a8de0877700545a543a1802a416a1adc01520c10d0600a853c802f005400b42ad907e21e2134d32b1526163451d40a7802a029a11fc1ab26e1085e7cf823f1ee507c66cf8ddf035e06ec6de90a71bc907860f08ec9035e3d5a0f0c1bb036639f20ecc1d90b1a162c66f41d99776346a0e9c1d31d620d6c7be41d383a606d40dd8f9e83a73b240dc8e90824706ac6cd4119805620ca052c3a30b5d00de00a8037002d0236205821681030054917405b846234dc043808b00fa) (q (ReplayFast.packedGroup 6 0x6cc3b441e781e2220417740e1814e03840f3430ba74a00b2133d3a100de099a0cac0af23624792093c0f1010e02248598339024e48f4308867a824f00b409386e702e9049e0788655010e42cc19c858100f6065424b9365024d0656078802d2166021c19c830b0ef200bc078802d2166021c2cb83390b9e174425485290a4249d40ea85b1032a4f72185c0f12166021c32a833900f6049e0d1800d091a2dbc19e849e80c712a40ea403181e200b4859808700c616040b183390112049c185809f21f6458c186846d00620bca185c0f1010e02248598063024e26143c5814d8dde0bca093c0f1005a128c19c8697064226142558127110208141a7925c824f03c41a98fa50c56191a031c0f1010e16040b1802d21660ce42cb808909ea0c6c20685cb01de1b9c2ab877900c603c401690b3010e165c19c80ef011201ec8b1904108da15e42b9800d0432049c49a406381e21d8485984a3067249d419082930456046c9af8b2907d63e24179834300c50216078812f0112021c03d85550e3a22242e390a701ee17b42f8814d0cc2438c27a80850b960b5407881a526ad02b60788401015a0f7a14dc50d09c909560788892849303c412a83ae839f03dc0cf417582ea1bbc37281cf0cb208c485986710f12159c124427981e20692124c0f1034a0bba120c29b05f21e1a0e7c0f121660ce42c081cf2102116a0e7c0f12166073c10483390b46160417c854c839f03c485983390b3a168c0e785970b0205d437280ff020a12a49e985d109320d020bac0f1216607540ba83390b2e092407f810504824f4a124c0f1216605d419c859d0b46073c2cb81d5050209e40d08249068217442544175850211720a9c17524de054c49b8d9e82a7060c1dc406980d2054c10a43039ef61b147c042c38a4e14d42f48580849b11f48dd41c9978a36920e3c08901cd041e078802d0ec2071c0e4906d09b2132c126810725ae0fd2126c1c9025603c408341c781e21d8483684d9099604241ab90730ec2071c0e4906d285600b4083827704d61bdc2388516839300b43b090730d7e0c0ca1580f10392194c343819f0b561d84181907320da03c40e484d109961afc343819f2856194c2f584d90bae1bd423f848b0ac240dc1c7821306de497a0e4d0730bdd041e3b0906d28561724181800d06ae03e41a881fe813302646fd90030762401a04cc0991bf20ecc8024099875a0b0a04ac12f0b5500c60d1800d01e200c413582531caa0cf46f34031810e04bc0788597020e072437186e90de21bbc2b48031002e10041c5830b0132025410441c9820e147c006812f039211bc18f41c985aa03c40438597001a03dc0d1848d116e13bc8fa410781e2021c00680f7034601ec031814d0c2e041a031c02f0346003407880870b2e0b5407b812f01e21b8c3788031002e018c08483bb040a379c12680990af60d02031c031064500be01780630ba2173c07880870b2e04bc25482d50dc61ba437882090062091c00b4063805e17344f4402f8b9a14a4043807b025e067c031802f0432005c2dd82cf0b05018e0cf85cd010e02241a182d50efa0d5c37781c908c5001e031800700c918d6326808e8c6742cc7f844bf8cee18ca10bc339051a42cc2b28216863b06ac6e342ab863a18ec155431d9fce18d47bd423f9efe3fc43148ff8842f085c33b831d047e12fa319d37d0c663e9a33bd37d037206ac7af463383663c8a292c6330c823dfa246c71327a1103627a8c4e83af075c5a1408d891a136c907840d0119060624084510a4905d6937818102e9197e2f08b288caf219c9258b188c9b081c33c40e78822039a0dfd0d90939053e0df93fd06e1052e014814b029d192e110802c8c8f3ea47c28e97037600b2321cf6d1ee20ec46e4463d937a1dcc3b38b428c7340d407492d315a118de102888088c7017409083208423118c897402f805e00cc1084631864a2f0c1094627815e05b22c0c12b025e0ce2076c6e301d9128e2518581037206d4762407580ea4eec00b4037806e02544594037867e22cc01b93cc8c4b1dec97f45d78aba15343d042ed8bae07440d981bb1d010a760e88e671cea0bb4759421b85360a7410d462386322eca310c70d27a1179e31085e7037606bc6e3444f8036113a30dc4f91a7e06ec6c445a587961bda0cec12f033a0eea17acebb05ea06ec8054131826214e42d245f986260c644da45a189661bd49d483ca83a307442eb44d39f723f0c0dd8e9a884703c427a842282d705ac1aec0f106b905ae269818302d603c42fc44d389a616840bb85e70c2b03c46d045a19cc206cc2a4c0f10a9105d60ba818b1b311526480818302d636ca269ce6d1d9205dc6d4430d982a046c1be430984f60bdc0d987691eb21b4c7ad42f785ee4d3c7e786d11f950bde17b902d0daa409a17bc6d70da64092171ce8721263b9a16ec5cd0b820ce2004c0f100110966078854883bb03c43a34103a152040c12f82e28207134c26381dd09da134c2688103061a0c240f5864483bb00b41ba800b03ba040c13b82590366040c17b8d67216635c416e848308f209dc37d85a085bb062c0438d2484b3120c23c82f721661bec26884c70e8e0dd4005802d1aca09646ba82dd0c270c6465f41dd85ee0a3c0ee4375a59e003217bc4c701e2134c96b402186ea008417b8f49104d183e307844d2065) (ReplayFast.packedGroup 6 0x3c401e8f051efe05bc0b8c20b029905be07880011efe053c01e8f0502a23cf46f88019011e05bc195828c82df03c40c480191c5e009c02c81c507f210dc03083a50f5e3f7c3d3801d0709053e078803d1e0a054419c403d81e200f47bf90b304e905361ac8fd6829303c4138403d81e200647178f7f1fe200f479e81710ade0ce40338fd7029202246f8814d0c7e1d447fe414d81e23fc419b814ba12e3f7a0a4c751002500f60788f7f06b2098200cc07f003100a60b78029039a052200cc019007a458c06cd089071500f607880190026000401e878b09ea1c1c3a3823722d100f6078807d00263fa47bf8001007a3fc43208038807b03c40a68012803303c403e80131fd200642928ff1029a03c47f4807d1efe00643178ff9007a14947f8801300021e2c032c74b1c06095201ec0f11fd201f400c85251fe23dfc3178ff90002458c87d82b1040e0ce200cc013000200648b180388077047c09084dd00b900660788fdf0026000400c80398642118c08f84dc803303c403e80130ec23fa47bf8581000242241ab877b003233646718ce506d22ef45b28b21010624f200cc0f1075a01ec6f8401381e21a5c255400181e200ec7bf807d01e2006401c803b1efe08c49528ff902be14a4009814b00024aa41eb8df11fbe3fa41d68e2f073a0fec61581db03463cf201dc0f1029637c40098fdf00023fa41d68039003a006410e803d1c5e036495480650cf6080401d40d9843a0362032c0f1004e187432a92a91ff207041fd827d105e1e8c3d587ad10ae019408f8432807b03c410e80010032083433c9429007742cc19c400181e2004c7ef814b1be21114221825b09563fc4339865b076215147bf8ff9031200045c5403981e2004c7ef814b1be2006401c8e2f0076111412d84ab1fe219cc32d81d91efd00ee00c80390296023c078814b1be2004c7ef8fe9075a006401c8e2f007a0874118802d00761d84337865d1fe20f5c7fc880307f62e1c61581830316078c0a7403b81e2090a009c0f1029637c40098ff10076425c03e808b1d6638bc7f4801b0306151c01383b3008d00ee00980190076069406cc0d90cf10696078803b003204b42218401071500ee078814b0026006401e803b034a110c1c583a5067209be1c68521268e00320d2c0f11be209bc75981a5067109be1d29033049a4322009c0f1003235d42bc825b211615641e483c1217609bc33782e12186004c179894506a90bce0a5825b0ab242ec137866f011d0b8612d8559217609bc337814b0b6e006213ec0f102f642cc759414b810e02240a581270cf1052e00c803301b31844952401981e23c1400c8df101b23f7c93a814b1efe022433c909704eb0d6419c82618c6e3f5a0a5c0f102963c1206cc0f11e0a00646f88261010e03c47f880191be23dfc06c807b1c5d036607881710a8a15bc00c8df10c3a03643ec886f0b2a0eac0448fe884c303c47828019024e37c20a5c019010e37c200cc0f1003205a40bb86331d650066078801902960e8c1308fdf074a3acc8458ff10766151c7f484450956196c7fc807f05c238ba130c0f10c3a0cdc1d68ff104b63fa200cc0f1003a006c00c8fdf1d6613ec72c414b81e200a430e80490f5621bc13a8ff1069a05140a58eb30a863fec13682611f6109d6078824301e219543378ff902763dfa137c0f1117e12aa12dc0f1088a19b4255424f81e20bca121cd27095508ee07883a307620e347ef41d9832e3fe20d2c0f100363fa430e8ff10cf20ecc2a3814502a23c120cac0f104f906060fe82fc821303c42af83410bda17c485d866709e103d62ae80f50212055e01f85ec821317bc07ac0f104ee03d4084812f0fd209bc34f815721c60d8a0abc1090a6a096a084c55d04ee055c0c081090aba055c1a086a10be106060788451099a04bc2e3834082af00ac39882770aba0654328866302ae10f4254415781e214bc294848308a613340c08157214d065607a819501ea00ac398823a832b182433e40f581e209dc2ae873301ea13342f881098b86171425440f58b8e096a034c0f124be06ac1e7403f821203d400585c10bca14d400b803f0f22069201fc0f10b8e002c044808b021203fc854853501ea005c07b85c10bca170c2988521007e01a413a824f04120fa4399819505a900fe07885e50b8e1704016810901e603dc005808b011201fc29a80f5002e42a407f85c30f1a18c492f834905fe10143998243007d06961cf8257088d042627a879d01e2002c03f808b09ea042401685c10b8e179424084cd07c6183c13b818f088d008e0788d391ada34bc6bc80231a85002e8a1800a826701f404382de8017002c9c392dd0b86171412885e50a6a005c3c880510baa4fac9ce400ba152002a07cd03501d20c4c29b400b8a6a17942e085c30b8a00b42e3825100d613d407c813301fe002c254413381e2069407c85350bca17042e185c50a4200b42e3825100d614c429484f506a21ccc2d781330bf6002e1c381af001504ce07881d5041202dc07980f7049e0b3c1668243010e04cc31c40f981e214d42f285c10b861714290825100d614c429484f501f23fbc6b787330f3a1474254820901e6075412785af059e0b340ec8fe680d701ac131435384a21e421a8c0f11d8e3fbc0d78f54868b03c403d834502110d0e1898612864703c418482f70dae))))) (q (q (q (ReplayFast.packedGroup 6 0x124c08e83611fa1077e0ef85ee83f7149c30641df8462194c3348665010e022c60f802b056e15742f885350e2207ec24586b103be0b8417f42b78056307c32986690cca07540d0851b03be49a44218bcf27aa132c85f850b02a60bda0efc231056e077c275815d08fa054c2da82f7833218e2060c0c1216109ee625809f14c903d67c58dcd07623e1a06ac76109ea1c1c12c911b0aba055a004c3390011028602480098012028407a81cc8143028425c4009801202847d440d3830a01cc25d818b01a9031613d832305ee031406986d5061103c60788302804b03c401242ab81e20aaa04ac0f10129085e0788216876b03c425f43af81e20fda161c0f105850ea607884d2861303c4184439f81e2182a0e8c0f103a10a560788294853b03c414e42f781e20bda1cec0f10b010c6e078831a872303c4218438f81e2169a091c0f102450e260788596870f03c430d42f581e20bd216ec0f105b90e1607883ae86c703c41b1436f81e216421b6c0f107210da607883e886bf03c42f9435981e2179a159c0f105650bb607882ec86ab03c42cc435181e2161a1a6c0f10afd0d0607885d8845f03c4117433981e225ca19bc0f10b95038e07880e283ff03c40ff432f81e213e2195c0f109990c7607887c2862f03c425142eb81e20baa179c0f109590bbe078835e83e303c40f841d381e2074a173c0f106d908d6078823485c303c419742db81e20bba0b3c0f102cd09ee078827a830b03c40c242a581e20a9216cc0f1189d0ac607890ec855303c434f428381e2226a075c0f101d502de07880b6838703c40e1427d81e23faa13ac0f105cd09c607882da84cb03c49af426181e23daa12dc0f124d9090e0788400847f03c48f3423b81e20e2211bc0f11ccd086e0788d70841b03c47f2420781e23cda100c0f11ef107e60788fdc83eb03c47ed41f381e23f820f1c0f11f01076e0788df283b303c47f941cf81e23ffa0e6c0f11d6d072e0788eb4838b03c475641b981e239320d5c0f11abd06960788f64833703c47f3419781e237ba0c4c0f11ef905fe0788f8282f703c4774417781e23a220b8c0f11ef505a60788dca82cb03c470b414f81e23ce20a6c0f11c3d052e0788f16829303c46df413d81e23da209dc0f11c4904de0788fee824b03c4785410f81e237da086c0f11c6503d60db800081ab035418e8dd481ab06cc0dc8dba81a706cc7b140c581e20c8c9a7407380e606cc0d58f728147322418b8c58814306e413240739e2a06e4797406781e23f9c7a881af1d8501860308f4d035e3b02030c1bb036639e202fc0f10dda1bbc3a0405981fa0f0a024c0f10fd222248f08972808f03c43f488890b8e15542f887e701ea2d3a022c55d041100f607892651efa0594758402981e207ca010c0f1039500660d19255033e418c0e785210a6220b42f1824b0d61004e07884ef0c49001e22c8020800303c400980191c5e0004043808b1be23fa4013800721663fc401481770bb608cc782825303d220540fa8f3d05b2066c7fc402981e2004c0438df1000e00a400e814a805303c4009808b1fd2021c6f8800721663fc41d980191c5e009c00080490f46423484b823307ae07045c681251fd607d47824007805203c400980071f7a021c6f88eb30036022c7f480191c5e009c0bf929d0f461eb40e0803d1e7a0164030805f07f604347fc81f91fad00f60788013000e3ef40438df11d66006c00c8e2f004e05fc94e87a3211a07bc0f48ff9253e3c12003c0f100263acc0458fe9003238bc01481c1007a011478280471e7a07bc0f58ff91fae0fec94f810d0fae1ec4003404781e2004c0438df1007a011478281c1003238bc013808b1fd201640238fd703f2214c7fc404780b2006c0138067021a143c02f81370f5d01160788013003238bc0438df101163fa4000812d03d220540fa8f3d1fae3fe408683fb01420b6410d8135082e01cc566403d81e2004c0458fe9010e37c400c8e2f000235d40b481831e0a3fc40f4881503ea15e479e8ff901420b5c16c821b05520314a11828305a900a600980010465004e07880131efe00043c6802c802703c47bf814f06720534078814f1d6600f47fc8f7f002618bc7f480891be2006c0bd862d1ffa08fc000813b00520e8c06d85b30dde3ef2009c0f1029e3acc01e8ff91efe0064717800100263fc40be80451fd20fec5ce9405082e10545c6847b09922e542148507064101160788eb30a8e3dfc0be803d1ff20ce400c8e2f000235cc6bb8d75083602246f880270036065c7ef8b9507e620f409e83a3076a0ea411d838b228e147c2908ffb008e011406a80d31cb2218c23086b30d9e043c782800d13d2508a023c17d01461e92009c0f1029e3acc00c8e2f1efe00f40008171002637c4013801b02920f1c7ef83690aa63ef40c485b30746011a0c4c0f10dde2024255414981e23fe400c8e2f00023fa41fd8b9d280a05245c6401380020224009803b006105c6078814f06723acc7bf8165029b3c140fe814c829f03c47bf814f02df089c016414f81e200f4859823f1fe200647178f7f1ff2053c0b78df1032e052a0b7c0f1000202247f48b8d212e0eac7ef414f81e200f4859823f1fe23fe47bf80191c5e0004a029097173a3f7c1fd81971fd202246f8403d829e42cc0788ff101e200f4782857d1efe05bc0b892ac82df) (ReplayFast.packedGroup 6 0x39205ec01d01622c7c05e81038242286205ec923117500760588073020608f405487c9034e046400e80bf047a46740798767057e1ae405e831500f230b447b802d083e01fca23822102e102f664a80bd1921046664b8c67171e335a081c0b1020636d408c41538f16003a08ccc67024229a2081c0f3057e1ae40ca810100f202e466b81211519040664b812114f102c689b84c3016200dc1648b1d0ece1b340698afd23b22c2c18a87050169034e16484ef0ece1ae49058079013a395458540b595a605e201bc333013a36d405a8c651322341401b828b03ca314a05ac333013a0b243b3920b137e00a2058c09f242e1d9c5468a190d1e0ccc04e8d050b3636d445e93d914d1028e2f0800080e7028c667809f151602c466a807319a60b243b380d316360ccc04e8db518c6482c05a8ccc81ab0004252846a80e7028c66789bb01a601cc58d40d38146333c04f811b151502c60518ccf137607b48718cc119a6334458284491635028e051811f16360484a0f8a8a814733540518c93023e065458d40a38eda047c58d80a319a6126c4dd82e1199a0a1434788d310e236d49ec8c628147047c58d86f902422a2a02dc6610cc6016a04dc17102d20eb41004093807a05ec0be8236810b02dc12d83b302460092037c00d04d1016e106810f075a04da013c3a10135001602d800505aa007408d802680db1c7c30486050795009e08f835714e1007602d800505aa11a415c8027003a01b44768a1514ee29bc04084e7064a29ac0398a71092209e427f8a550446007c1b888210f1e14048ef841b04ce29b2036c12100b6001416a8027003a01bc0368357160501ce1f790fa80db01cc27f893d045a01cc014806c80e7266c1a582c280db0ccc0368c8880df016c00282d5004e00749c88b031912266c27f8c1d044601b64cd802d0a2a067c18c8bd1092601f40a5401f863200b2002c05b000a007c29d805b003e046c965401f800a016c0139163003e472489b893d00da01bc5848aff16022bf43b18b0680df31d406a406d811243ea00fc06d002213bc00f84ed01ee01bc14685230aca02c2037c01f09de055200fd163003a009c02d806d09860274016822700de007c854825f00e644dc87a847922c60e2c27783b700023f1411a83190626329a039c44501160edc7b9406fa2c6016c013801d0d2a0b14404939121f629dc5358a6f14d21d841db841b0871007e01684ef00de022c0ef801f21ea0d5409981e901dd01be113807304c20aa40fe82e280db016c002806d0742016c002806d09de02ac276406d91da046c48d400580b6009c00e8513000a149c297812d0a7223b40b6828122a604844cd916310120d2c02b92df02e5001600280298a2602aa002c05b004e00740b183ef092601b4958807d02e642cc01481f7092601f40378513002e058c199802d05c214541518005050e028c37583cd0c06040202dc027003a016c8ce80850c4e0fb403d80e4810b144c054815b233a1be401680af213e01f403d80950a2a06fc143825304d2046443e405b815e027c013829b0126016c08f891a80b7027c049805b117600540424093991214cc5814085813e047c5848b0115fa18f43dc8b0680b72bfc63b8bbd18f1009e013941f0536024c57f8027013e024c581891b11762c0426f8b070ee602bc00a8afd05e20fc4214837f098221d2013c093004e0b540f6853b08920dac4cd402780b6009c356405b8126007416288ed08922852013c02d09ea0074113805b01a604f41308d5d0626009c74382a90376060412782e3010a0632013c093025642a413b8027063e2bea069c09309ea08c449e80d30256040c12f90a904ee1124158831f15fe2bec9e985df04e9034e118893d0126007406983550116021c03e803f27ca02442498341073e163457e40d383d607a406985c7010e02440a940d387520d3c043816680b7007411384f500e608cc069805b02fe04bc20c417f84660d54043866503e2060c1a040d38466438c049812b089214ea039c13d04c2357417e82a9215201ca049c09301a6027c0f680e901ab046c53a40d38126047c168811f02360a6c53840938126092c06a4093823e48e4284837918b1009e1f78272803b024c5b8802716ea250c00e8b730ee603a42248ac4803b024c5b8811f003a2b12049c02716ea024ca1f8ac48127009c5ba81ed21c62dcc63a893c804f009c5b88357012624f43b5802716e2027c4a18b7305aa1a540749163158a2dac2d98b6d07de10ac7e44093804e44dc5b84027804e047c56240278eda250c0908515145a2da4220802d16da50f45b5401d9286048451684b70ad5001e0a581690312000433c81e3088601fc1d2813b0402009c00e83b103aa034c136825304d605fc0d281b90126001a0bbc169031200041348177054a006c31a844300fe196c09d81e3004e062c13283b103ab487c122418b84de0e2a08ec271045e0fec17640ad894e02b2082c105227250145988121143904164918b271635036e06d810500ba0474249818b15360d842ef8000831710b403b411d920610b447c410581b61d843c1866f06ba062c47084930c71006662e801906360d541b182da803300640828c5d023a0b6c1c380ef03d6003c1a782f4823b317413c4019810e039408e8c5d04f2075411882db03ce006208ec07d18ba09e416d812f001e)) (q (ReplayFast.packedGroup 6 0xb47148195033e044409c90a900110466095812f03f60b6a081d3ed0a9d040601690970116021c85483d7003a00940808103075a40440d98f4b0c8a07ac1a79004820700b484b808701160f5c00e80252152405c0d98f510c8a07ac1a78098820300b484b808701160f5c00e802521520d7c32281eb069e37f207dc26906a21cbc26d40d7871208d206ac4ed00a60e82064c33b0191034e1cb801c8197177404240bf840e053c1d683ab02920dec8598661016901b62d4877d0e3e1afc259840700da1aa42d08529091d02f615086e305a902d6043826881630e3c091861503520522054c6ed02e9021618c800081070c144cf861f0d0501e6042807387ae0072003c50d00e5001609580af000a06fc0b1825301c9001603c8375216642a409580a9083205a4041800501121cfc4ac82eb069218441138343000d02a60958154800b0dd48548079042e094c16682b9051a15941da851f212e49c405790b30256027c3668015000a06fc00e86b90106106c0e3807f011211ec23f802726b605740e0834701d203ec14c94170b1e2b5c563943d1595020e33f86790ea2184410982ea80f302bc8599097025608c4043808b00fa005443d8493003a084c1a4809880e7149c095813080bb0dfc0fa4037863a199c01240298a12083200ec0b5003a00a40548a78805301e402e8029006e44dc13c8083003a02a40be85bd151a01cc544849102f102a6014913702cd01e601491370106007409088f280bb00a401b913704f202d402e877921be13d4016841905060b9c4bc405d805244dc041801d02e500de01480cb124600dc20c8b24806f00740658a19005202f488b8166803b032c00e805d164a00dc0c0405d8196007449180b51616027c13c80290ef200b4211804b20960b9c5794037813e020c26f844b005205a4065801d164602d458584f704f20c5438282850d1e233446b88d511b21e3c43087eb10461cac9a9802d16322b241f583e7058e089c2d6886905d206f200ec02902d2032c05a941f006e327464d85bd003900de014941f015205a406580b500ba16f405880371861017605480b5186600de05f80f3005a511c18982210322067c0a54029819602d401b8c991642035467180d3127a1ae415f802900ba08f466c8079283e3392014c03701962c844e3802881ab0d5c041803704fe00dc06586f91641034e06580371b6a2c82065c0370196056c067c09f02360172065d13702b502d606580b4814717bc18c80a2819744dc01b809f00ba103c26740b5816a00dc04185fd010602d4067816d023102d619f8713061e03248738037016a017406784bd152502d618780c902cd00de016803701a6035427a80cb016a4d3458540d3816a1874873833f283e034c64e4037806e035c05a8101032a29e2080c03706ae059a06bc3570106032c0814037816a032c01b8b0b1432059c55180d58196187459280d38bba0c642f78000806f02d40ca8c9b14f2040407980b50c3a13bca1f8c9d006e177418c80d4816b0b5c0a3817f0106032c04f8a1906ae2c8c49180d7016a130c58e80d3164a063c12b8b5d085e0d220bfc3790196051c0bf8b2513422c8c24d80d7064e1b6c564417f8196051c09083151432060424882391631051e30e814702a6020c09088f3233a507c03e82c282a70d2c016943f0129051e0a380298052059a0a3c1470052020a0a3c44905c2187427e81470ad600b425b831302a5051e5448a8d152a124418a823881af032c05a8afd1322035c041827905c23184632842d0e5621d417d851518a64c6c6368121283e29a206bc0b501962bf44c8802980520cca065c11f0106027c1ab80cb0ee205fa065c08306ae027c085811b019502d60c1818b177a060c0c586cd0ed618746da80d714320b240908083028e47645858705098602d458e4147862a476458540d79b6a248c0c1818b01621b3438c861d013e13a445d814701ae2c745858af30d1e0c5419484b11591062e0c5818d1b6a2c8c0419315020506361ab8db51645062e0ad8357013e05fa0c1c18b2472020c09081828317062c1ab8ce718ea36d4592418b82ce2a5404f81839b6a020c08f8b251246286427a833710f5060649188bb163905fe08d8a9282fb020c090811f05c228620bcd1df10ea0bec185417382422a520b6c08302d2047c0908383143105a628683d082cf048404140cf832a0bbc366824b02b609e40418b250162051c57e80cf15e64d542438cda819f192c196849b0242286445d8b1d0d1e007c067415b823e020a08cc11f1645020e0418b1f023241d2041c083032a325a0a3c141074e1e2a08cc083192e04640d38b1e8233046466f8147177a33820a3c11919be507c58f827901d104660418c9713860a6c547851502362c7a041c11919c2020c4d08cde8107051c190808318ea2c7a0a3c11919c2270c20c411981062c7c08c8bbd19bd04660418b1f053641d2041c9c30106059c67082d7028e08f437c811919bd051e633832702ce338418a850905ae270c54782bd05c2144c7148119198a30bc66f816906421df45c5815b028e04920b4c3152636089445141679386112205ec0b1164602f41ab8b1e817b02c4591829b020502c63b380b1003a2c7c27180bd163a1a3c0b38afd057e1ae45bb854b1631059e00e80b1163e048450c892302ab031c16680af0786) (q (ReplayFast.packedGroup 6 0x10c01b92dd089a157c8e580b10136025405380bf080619848b190b3017902fe02180370886472a053c55f08aa0e6c1d0852c8137010c01b91cb270e4b7201bc09b008611cc0218037088a349c33080f2806f010c2848037003a110c99d8373014e03cc95b80a0817b142405040b18bda00fc2f740438086001434b800e814f42cc07940438086111428480a7000a0282053c04308860e948598043088a1424221801d000a0c72049c0310bbe118a021c39d07de029c0008093061a177c00980318062010a053c09f013700140074093873a0fbc01d830c811b26140908c1480ef11a4015406389ea16fa02ed13d001d006e00d801d1a4e142414a810f076604da00dc3a301e6187469390970a120a540e6810f024a151c00d814480b70d6c65f404381862a6a01cc11f25a900ae3c580258e0e0952005c2070c020532002c023004a001404386730cde03cc1ee80af11050016005839d004a008c0008497005a22ec00e838b000a049c0448679009206b405f805921010016012800b073a22ec01184970716007404f802d005619b401c80af05e6001401e918923624d5201cc02d000205dc0db8038807b02bc01980e480730d340e983b1038900ce002864504a6038c9a6402b805603ca012c023226e0092015c02d0046002c000866f024e42cc04d834d062e06dc1d681c4804b0024011802d001600043bc8118804700ac0058001005a0024019809f0072002c000802b005a002401987610bbe1774012803d15962cbc493841111760a6447b849100462cb438382550d16119c45e88c50b361e3c22f8657013a005201ec11f004b002c000802d0bbe00ac0048033013e1d844ea8b29172610440748cfb0047009401140338ec20c3401d85df0066286c03b80e915361e1454f40338242030c8b18785003a2e942d981970236010c565402b801600040168009010e0e74019802b09fa118c2ef8031824201da015c001005a0024043839d00660c34018802b007748e42314033866e027c27a8985023e0df2012c6ef060d008e0058001005612dc01190490b1a0074012808b07b60f5c09a90970a9100ae04480870555008e25b800b209203b40118101004b0b4c0c2402384360a941c8808b01824ae413e400b804617bc00585550046055a005c025001600ac047802321521d8415280090bde40fc2a093e5007e1cbc08485ed006600ec35b8777003a25640748acb15a62b3c1bf81f880771d8401580250016023c85482a50012008c2f7802d0a824f94397803f207e0424019801d0ba6140c01e88bb096e2564144803b053208ac23a403d804a002c015808f0a061d8485482a50012008c2f7802d0a824f94397803f207e0424019801d0e66118c31c86f1007a135c1f284ed022202ac16f805b0162096c1d886290401016e85381fd04c100f623c90a900c500ce838843724820d4c1ec84c5096a18e2005c02b0046022c005804501e5002e04580230bde002c048402b810e0224015802321521d8401685ef207e01142a093e500161ccc39785ed0aaa016c019822b00120224024801d22c6014431c80170bfe0e5c9074033801200b4044803d045206ac02480f1031205ec00e81510b1600cc2dd92ad22c640d400b83a10d86101410592930119016e0c784628057008c2a093e5066d0096011807b00fe00ac00e91cb004a40fc3e9402b80fe01ec011805b07ae1554015405b80fe008c022c55f005717bc00585ec80471d8433086670cd2008c03d802d0056472c96e839f094e374404a402b806e01ca011c7610c9e19843338669008a05bc04780090046027c02a801d239645240158289023e2b2c567842900b900ae02786670c9e14343c18311066e029c1d0802b0dc6131c1a280de804700b48548022808b016c04781892152024c019812d005a090c00b92dd009202ac213801d002a011202dc08f005a1874854802300b60f74024801c80b7458c004802d00aa42a431c84630b52008a024c17103120eac10040238112021c024864f0ec2002403d802321c61e0c81a863901d2089c16381e302e204ec0c4813d07f6163c2c18104804707ec01191cb25ba014412140238112021c0248009004644e409180b880931a5c13c804880474f7c2f7808700f60224327805b0b8e429c44485f10432157417c83350342082416a80bd0de2037401180eb0355048e38c81fb0bde021c03d8089063244e402882790142005c32780ab008b42a401580c702c2016c2e390a7111217c410c82f90089016e10a81c304b6024c0a1403780b600da05cc1d7023602e208cc1190236048432f81d6823302e42f08077153502e605c8ab8822b03dc1ba411183b607cc1d881d881e70f5c012801c8173047c0eb4081863e09dc5a7402188860072004c0f3005a38a40ca819f010204b409581530172044400485f9012a07ec08c80010042511c043808b00fa08bc1ac827108fe122408a91970ea2105c0e8829d023a15d42dc81288013044404081530a6a04ac2938e2901e600b427a8123073a00243bc93e482471c1c0ca9447011601f42428489022a48341de841716b21d440f3408188920204088c761022209e2040c123005a38a40ca819f0a26090c1f78163092601f409880810ea21274055851901ca42a4159824f182a14ac1464131805a09a42f7866125ba01e2091c49300fa) (ReplayFast.packedGroup 6 0x19c1eb801d17be06bc0e44033806600741d2805d001500e67a890170366066a01bd0b3045d0096012841b003200dc9f280390b8e07bc31081a3001a07a40f58b4f070a025c00b806b026643d201cc039006e009400e803d0aaa157c043800b009601541d68ebf035e3d2a02ac6070015012e2cf800a807b00640588036807342a401bc025003a00dc01e83a52166021c01c403d803a02d40058359075a0ecc1ae908b00c100e6005803d06be012c1d681b31e9500de01c8025003a13d4043807d03de002c31081dd228e016c017c01909ea18848c286e70b6500ae189800a804b106c00c8087004a00fc0174025a2c609e420d808700660164005807d00324e1c01b919500aa00ac396805f06b200949f9813e804b09e402c800901b60d5401282d480bf021c1e284f5025e07bc213875f073607ac0c383d480b30c6c16d40558d4e175402f82b107360a042054037a70e13d41eb8707022d00ce85983d7270e40ca017c5ed01220ad2014c6a70f064bac0168279003242a4050402785de17e200dc4b5003900562bb8573082d004e00988d1033a263439a82fc80230e7400883a10156083c008839d084e0e7400880ab002e006c0058015117611a40178583048e064a00dc269073a004405583a101120c5c00d805705360164037908126ca0d1433c826280370e740b18055005100561ce80110156005c005801b002a00bc1238193041245a4013402f84d2067c10880368037002c1ce8011002e031c13480ab005e01bc0cf93d1210214a41088161006e0a6c8d8875726ca1d8443e862301d2006a017c39d0022005c28a80fd010100460088033005e144c014c029010a02e2008c033005e0044134839d117602bc027829b01ca46c403b82dd27ba12343af8241041101de134806f26aa068a019c02f00220e24134839d09ea0b6418d86a701de1a2c3578761055e00cc9a680af009e01bc8408015216e023c1f18423088d00ce1ce8011055e144c31c8031206a03a429e8033003a014406690c105aa1a5404983ae80674ebc1f882cb052500be04f9163003a00bc87181ed007616cc0e9858918e100be1ce801104d20e2427780ef055e458c261838b003a027c289808d005e002c1a6808f00ee111401983b103a616cc40486e70dde0682017c08d22c6130c04f838904d2022434b90fb013201bc9e890910a4212a40178112813313bc06b408d84d20e2427780ef011a0c044c4914a811b0044134839d00de4f443c385210a6210d2040c037001501de08c84450619009e00b80ab004e160c10486ed244d00e60408374806f0c6405c403384ca06d47604019803219cc337865d0cd208c4016807d000a00cc03b8039025e00dc84d403980fa006432e802d046219a43378673010e001403b9097011a0074a02824d023a0dbc01c90bb094e0f6c244839b138a05ac4a4824280730064334802d04621974337867300fa001403b9097023a021c046801d280a00cc004851f0a4e158c04c816b159a458c09f80388133057414f82a6811b0e8c1c6852103460d6411783b303c101de04383d7003a01dc02d8645007a040203bc08707ae00740368645020201765ef81b300b901b61eb801d0b2601740dd81c880bb1dbc807405b80b60ecc1d58da30376380202dc04b03763afc7658da70c023862025ce0f075a404201ec3b3075638040d98dc0806700cc00c834f000900ce0168087003219cc3378669046200cc84b81ff025e067c01bc1a30a4203dc1c690bb08aa02b42764033813201ca00cc0090462006412c824b0ca6012a00cc02d00320bbc2fc8036803300b40048d270032050401b8033010e21ec07c8033005a349c00c803702820c4c18c805a80670064063825d059e117434e86a9079a2e04247845702b2005a00cc0090462006422e86bf007a4acc30286090b4a0f2c4e586f50066094c1358133004d00ce11880090d7e00f430286090796194c036845d08d200b40f38107069210941c58568803300cc6938009046200b40438019015e46c401e86591102194c95981e702d6066201ec4eb06921d7200cc2d503be0062019c23100661914854803c806708c4016803305a900f66938009046200b4043803d21660a3c0629034806f021c0054029823200b2012c31323b2008e29b80b327fd006e56b8315158d003e7c983b11f31002e01b801b001642cc046400b806e002c0f7809b0cb2462c05380370016026c32c841b001d002e01b801b011a002c00d8037011601f40118231004a19bc0d180010032148429480a90b6243dc2848029021e04dc0868601039d008e01b808b001d002e03b800a801f008c081800e8017017401b81d1011600040d8803700360d640a7807d001501760e5801b038a01dc01b861500ba029e045822e80bb0004300805c8137006c046803680ef006c01b802500ee023604580f280ef1554058405d80fa0592012c01b006e19ac33280f28037006c01b80250462425c02e85090116001419781e705b619d42ac845501dd01760128445000a43dc06c40438e0e0772012c01b0086017485d856300490176021838b003600048b1800f0f160a6c046404389e633bc021805d22c611a43c54043806e022c8a3801b211201dc007401b8abe00dc00d80b10cd61994201401ba396157c01b839b07320f041df80b1046219a40af801a806f)))) (q (q (ReplayFast.packedGroup 6 0xa028c051000500ee01d800280e3020c001403f807e000a022c045000501be156800280cf2c14001406184fa000a02cd36d0005015e7da800280a7219c001404f8456000a023d0b50005010e2ef80028067108400140318856000a014c42d000500962c68002804316240014019804a000a00bc5f70005003e324800280171dc40014005800600fc065400380061d8402982788007015c00180050059000e00180290032010c00484e50171000e0168003000b0c6400280308007003400180090175000e00c8043001200b4006800f001600c41b280b9052222ec001811f015e2cf40088ad7212e42cc14780210b1e0b02007c02d001a00640218009001e02e40278005002e0c4c033400f805a0c64002c0050065000e00c804311764b7404f82792152003c0238061000500ce00c800f011200ca021c043005900ce02c803280931874024406d8c3a0292029cd270065014630e80528077187401d4021804200ca014c0290065007e028801e801f003c0194047808e00ca01fc61d007d011630e804480d74e4c00f4069a69a007a033c0fd003d018e8ec801e80c3199c019405f81ee007a02ec33d003d001e057800680b342cc33f90a9001d006600c803280a7251c3c5404d80e20b92024c5730149008e00c803f0059007e00f8048802713bc009401f86ae007c00485050012007c068802300ae007c08d804d0092063c345877b09ea1dc40048b0d249e004c1fe8b0e809b013400f800902362c5a026c01f0236187438c8052803f007c02c804d00af44dc019404d809a002450b404d8092015c543876b09fa29ec02683571509015e27e8357287e2a1450b8b0514f50126024801f00ad016e27784af0876141a010c02100e5007e04f8009009200b400f804f010e010c00b80c7023e016a00fc02d013e21ec006801f0062317a02dcafb003f012400f805a80af0024059401f803e00240248057043e047c024405780ba015c39d88bb06ee26d202ec46900af002402b82bb0092047c56340578092015c02dc009023e00bc58b40578092015c08f8009123d015e02b80598012008a02bc2790092002402b811f00b22c5435c868f08ee2d94a0c83eb1619016638c83d100a5015e0248009023e2c3a01cc0d300710126004802300ae0024024405782d200b4650800d014632ea02ac0d3082d014e0298009005a028c586405380122c5a028c0c906760c3a019c0090065012e0698412808f1984023404984f20a5a022c00d06f9009e00680268087003404a403f801a17ba01ec3a3071500ee1d185b2803b0f6c00e403987a6007201bc437003900d6259801c806700cc0678511006700bc5a38b2b014600b2018c319001500be006802c804b18743c54013a0e20072001c003214e01e2007c2790141000e1eb801d0016000c01c800f075a374c0da8da6801f15c47ca400387ae0074005800300260ecc2ad800e802715b4005400387560ec4001400d80260034012826909ea00bc13b8042805f004c006802505e609a2012c00d002613d401284ed022a0042012c4f5002618840ee800d04ee0042009c00d09ea00fc00985ed27ca15542af80251112429c31080f7006600bc00e93e722960d4c24a402f806e00cc006801327ca009444490a70c422d3c01a808f001600fc2f6855d0fce027407b855f0aaa14fc85480090ba613d401d803d0b1216341b0834f0c8603d40fe89590f0a00bc0708030807b374c7488e2708120f947d0844f1dda07f41a78f8a807708ac01bc03f002617b42ae802511121f9c01d809f0a22137201ac203055e025c1c2403380264f9427a8337007613d400993e5066e01ec044803f0bda00944448b4f01ee18848538555001a00cc01b8057006a08ac6b0920d082e0814124826080733b0c0da8f9880670094444803f002617b42af93e50ba613d401b801d0b12163419b8b4f013a002401881ed12b100c601890350aa249fc019403780264f9401e4025807e004c2f6855d0abe15549f290a9001a13d412d8037004a022419b80b70076190401c801d007b01442134039816e096c1d58049123a3a3201bc4f522390096854800d007e004c2f6855f0aaa01e412d93e500121d84012923906d200dc01d90350b1618e201bd0a9002648e4397800d06564f9401b825100c612a402984470c3201d201bc4f509ae0db2019c53d023e046c556402fa482111c1a984c4804b48e4854800d007e004c2f6855f0aaa01e412d832b001213d4012803b005e03fc07d8437003a16243bb9034805f002c0048b4f0626008a012d0a9001a00fc00985ed0abe155403c800b06564f94004802507ca1d4428e806910f6084a012c07f09ea02bc27680d5216e135c98c4013a152003487182790ef20282006c0330c42009427a8087001600dc18d81dd01160a3c00686e70d4a45a4036400d80fa00cc043812f0026067c0f4843f2122003427a8621006e0774147808b0032002c01293eb04a2018c036813315e2451a009c08b09ea00cc310803703ba0a3c012800900320c6c043800b03de04bc5a7905f00da1b9c2ab802f027e458c1e280931afe004a01bc087011600cc4448621214e07ac1c281e90b8e22540f7812f09ea03dc21f8b4f012e2c9c9064033804a022c00c8087006600fc0488157008a158401e4033810e022c012822f006e00cc01c403d8016) (ReplayFast.packedGroup 5 0x8ec003811f09ca017200ec00b00c9006e0058017804a012c13c800f00a621d40248065117600ac03080430059002e00e800b003610ec001400b803a002c325800f0062005a00ec09f09fa016408d8018802f01341ca801707fe211c4528055005900661ab80368017002c1ab802280270024032400f805a004c027804304f200fc0078fa900320024019824e801f003c0098029001209e401f80430002022c043801d003201940348027006a039a034c0af00c900ce1698064805300a40198044800b001413d406780e201ca032c00501710186037807280bb0014148405b870201ca02cc06700e5015602c807280a30dfc039404d87c201ca025c4e100e501260028938808f00145004043808601ca019c03300e500c60188072805300a40394045800a342a01dc0051a2900e60028a26806f001455f402f800a2ae2015c005167900960028b42804700145a4401b800a2cd200ac00515f100460028b08801f00dc001c0050012000c009800f00fa021c016804b001a00ac26480690171003e0178073000a000c008800900262d0c014800e800701cc00480110062000c007c02d007e013c0228f9a800701cc00280310012004410e80150bea006c2c280030076155402d8279001e22bc3c782f11686019411f401b804601cc018801b000a0024008802f15ad006e012804d202d00560118073000a00c40048011002a00b4006804515ae009480b401580fa10542648417072611ec00280730b0a002400880150076119402d802f04f22d0c59e82f111f61072008c011004601cc01c876100361614008821d008e00c402485f5001e22bc3c782f100ce01940288005013e016c0364051800a01cc008801b007201240328761008e161410e80310bea003c457878f05e21d4430c8c4b06624024026c0430059012603980470062006c00890b300fa021c016822f082e10540159255090e01aa023c011008e01f402a40478022186402340398022008c03980050d2e09e401c8029021600b4006804301720a4416980488073004400ec073004600b4021901e803701cc00d803100721a5c13c811f2036009401780051759006e002810b0026034c026801d003600bc05c404d810e004201cc073000a00e427e809f00b61dec033806c80730044023802d009a1864006803f09aa0144030831300b900460398005005a003401f804f00863e6c01880290026019c68f8011006a425c859803880db046c55f4015802a01b2039c00900ea0014039407580ea046c0028077005e33f203bc09f000a00bc5504075800a047c039c02f165d01267e8836100010016002802c80070124001406d80da)) (q (ReplayFast.packedGroup 2 0x8416486b900ad002608d800700120052005c02d007e010c1b380008007000c0688012800709e4005802f00120174023800f117600ec0288017008a000c007802d0116010c027803f007a3e5a00bc00f00ce027402d80412311002e004811f002d001e004800b04f2006c0168043007e0004189805f003a) (q (ReplayFast.packedGroup 1 0x13f404f802d008600fc00083130012001400f803900b20062004c02d007e010c0008313009e000c00780310942002c08d8009003e0d5c03180230022) (ReplayFast.packedGroup 0 0xb400680070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32901 : (runProg 6 (evenMask 217) (s32901,get4 s32901 0) p32901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h72 h78 h84 h90 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,Z7796,(R u1 Z3 1)⟩,⟨Z1187,Z4702,Z1187,Z1187⟩,⟨Z2018,(R Z5492 u86 86),Z2018,Z2018⟩,⟨Z2810,Z6865,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z385 72),Z3765,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u90 Z1358 90),Z5007,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2232 107),Z5695,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2893,Z7420,Z2893,Z2893⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4100,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1509,Z5252,Z1509,Z1509⟩,⟨Z2456,(R Z5833 u102 102),Z2456,Z2456⟩,⟨Z3105,Z7533,Z3105,Z3105⟩⟩,⟨⟨Z1004,Z4402,Z1004,Z1004⟩,⟨Z1745,(R Z5370 u84 84),Z1745,Z1745⟩,⟨(R u113 Z2617 113),Z6673,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u127 Z3298 127),Z7657,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7841,(R u1 Z44 1)⟩,⟨(R u32 Z1203 32),Z4932,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2052,Z5530,Z2052,Z2052⟩,⟨Z2842,Z7102,Z2842,Z2842⟩⟩,⟨⟨(R Z483 u26 26),Z3824,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,(R Z5034 u102 102),Z1393,Z1393⟩,⟨(R u43 Z2251 43),(R Z5727 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2979 90),Z7448,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4212,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u78 Z1555 78),Z5281,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u113 Z2507 113),Z5869,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3179,Z7574,Z3179,Z3179⟩⟩,⟨⟨(R Z1090 u86 86),Z4500,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1833,(R Z5401 u84 84),Z1833,Z1833⟩,⟨Z2662,Z6784,Z2662,Z2662⟩,⟨Z3341,Z7679,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3674,Z141,Z141⟩,⟨(R u90 Z1281 90),(R Z4954 u86 86),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u72 Z2093 72),Z5570,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2859,Z7193,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),Z3861,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1422,(R (R Z5193 u84 84) u86 86),Z1422,Z1422⟩,⟨(R u45 Z2310 45),(R Z5789 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3033 107),Z7470,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4258 u84 84),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1615,Z5304,Z1615,Z1615⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3206,Z7603,Z3206,Z3206⟩⟩,⟨⟨Z1148,Z4600,Z1148,Z1148⟩,⟨Z1866,(R Z5426 u86 86),Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z6811,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3465,Z7740,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3713,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1342 90),Z4975,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2196,(R Z5672 u102 102),Z2196,Z2196⟩,⟨Z2877,Z7398,Z2877,Z2877⟩⟩,⟨⟨Z605,(R Z4058 u84 84),Z605,Z605⟩,⟨Z1473,(R (R Z5214 u86 86) u102 102),Z1473,Z1473⟩,⟨(R u45 Z2331 45),Z5809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3078,Z7496,Z3078,Z3078⟩⟩,⟨⟨(R Z986 u84 84),(R Z4336 u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u32 (R u16 Z1637 16) 32),(R Z5335 u84 84),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u113 Z2555 113),Z6474,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3264,Z7629,Z3264,Z3264⟩⟩,⟨⟨Z1167,Z4652,Z1167,Z1167⟩,⟨(R u45 Z1892 45),(R (R Z5473 u86 86) u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2754,Z6842,Z2754,Z2754⟩,⟨Z3521,Z7779,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7804,(R u1 Z9 1)⟩,⟨Z1191,Z4714,Z1191,Z1191⟩,⟨Z2025,(R Z5497 u86 86),Z2025,Z2025⟩,⟨(R u127 Z2818 127),Z6871,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3793,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1362,(R Z5021 u102 102),Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z5700,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,Z7425,Z2942,Z2942⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4108,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1515,Z5256,Z1515,Z1515⟩,⟨(R (R Z2484 u80 80) u111 111),Z5844,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R u109 Z3137 109),Z7537,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1008,Z4412,Z1008,Z1008⟩,⟨Z1756,(R Z5384 u84 84),Z1756,Z1756⟩,⟨Z2645,Z6698,Z2645,Z2645⟩,⟨Z3307,Z7661,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7848,(R u1 Z91 1)⟩,⟨Z1214,(R (R Z4937 u84 84) u86 86),Z1214,Z1214⟩,⟨Z2060,Z5540,Z2060,Z2060⟩,⟨Z2847,Z7132,Z2847,Z2847⟩⟩,⟨⟨(R u90 Z488 90),Z3828,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1401,Z5039,Z1401,Z1401⟩,⟨(R u107 Z2271 107),Z5732,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2987 90),Z7452,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4224 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1574 32),(R Z5287 u102 102),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2511 113),Z6006,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3183,Z7588,Z3183,Z3183⟩⟩,⟨⟨Z1096,Z4533,Z1096,Z1096⟩,⟨Z1847,(R Z5408 u84 84),Z1847,Z1847⟩,⟨Z2671,Z6789,Z2671,Z2671⟩,⟨Z3357,Z7684,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3682,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1287 90),(R Z4959 u86 86),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2102,Z5578,Z2102,Z2102⟩,⟨Z2865,Z7217,Z2865,Z2865⟩⟩,⟨⟨(R u107 Z556 107),Z3866,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1432 32),(R Z5199 u84 84),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u109 Z2315 109),(R Z5793 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7479,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z957,(R Z4286 u84 84),Z957,Z957⟩,⟨(R Z1619 u96 96),Z5310,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2527 49),Z6410,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3210,Z7612,Z3210,Z3210⟩⟩,⟨⟨Z1153,Z4608,Z1153,Z1153⟩,⟨Z1877,(R Z5443 u86 86),Z1877,Z1877⟩,⟨(R u113 Z2718 113),Z6819,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3493,Z7754,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3722,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u90 Z1346 90),Z4993,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2204,Z5676,Z2204,Z2204⟩,⟨Z2881,Z7405,Z2881,Z2881⟩⟩,⟨⟨(R Z614 u80 80),Z4066,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1480,(R Z5218 u86 86),Z1480,Z1480⟩,⟨(R u45 Z2337 45),(R Z5817 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3091,Z7503,Z3091,Z3091⟩⟩,⟨⟨Z992,(R Z4350 u86 86),Z992,Z992⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z5352 u84 84),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨Z2574,Z6545,Z2574,Z2574⟩,⟨Z3278,Z7643,Z3278,Z3278⟩⟩,⟨⟨Z1175,Z4674,Z1175,Z1175⟩,⟨Z1949,(R Z5477 u86 86),Z1949,Z1949⟩,⟨(R Z2781 u102 102),Z6847,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3528,Z7783,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z7823,(R u65 Z25 65)⟩,⟨Z1195,(R Z4922 u86 86),Z1195,Z1195⟩,⟨(R Z2043 u111 111),(R Z5503 u86 86),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2822 127),Z6883,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨Z1371,Z5025,Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R Z5717 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,Z7429,Z2963,Z2963⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4190 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨(R u49 Z2491 49),Z5853,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7553,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z1044,Z4478,Z1044,Z1044⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R Z5391 u84 84) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2649,Z6751,Z2649,Z2649⟩,⟨Z3320,Z7665,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1237 72),(R Z4943 u84 84),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2072 u8 8),Z5556,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2851,Z7142,Z2851,Z2851⟩⟩,⟨⟨(R u78 Z498 78),Z3842,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1409,Z5044,Z1409,Z1409⟩,⟨(R u107 Z2275 107),Z5739,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2993,Z7456,Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1580 32),Z5293,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2515 113),Z6182,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3189,Z7595,Z3189,Z3189⟩⟩,⟨⟨Z1102,Z4542,Z1102,Z1102⟩,⟨Z1853,(R Z5413 u84 84),Z1853,Z1853⟩,⟨(R Z2678 u84 84),Z6796,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3388,Z7701,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3688,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u90 Z1334 90),(R Z4963 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5584,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z7233,Z2869,Z2869⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨Z1449,(R Z5203 u84 84),Z1449,Z1449⟩,⟨(R u109 Z2323 109),Z5798,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3063,Z7484,Z3063,Z3063⟩⟩,⟨⟨Z962,(R Z4296 u84 84),Z962,Z962⟩,⟨(R u32 Z1629 32),(R (R (R Z5319 u84 84) u86 86) u102 102),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 Z3246 127),Z7618,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z1159,(R Z4626 u102 102),Z1159,Z1159⟩,⟨Z1883,(R Z5451 u86 86),Z1883,Z1883⟩,⟨(R u113 Z2726 113),Z6823,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3500,Z7765,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3756,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u90 Z1350 90),Z4997,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2214 43),(R Z5681 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,Z7411,Z2885,Z2885⟩⟩,⟨⟨(R u45 Z634 45),Z4080,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1490,Z5224,Z1490,Z1490⟩,⟨(R u109 Z2361 109),(R Z5823 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3097,Z7511,Z3097,Z3097⟩⟩,⟨⟨Z996,(R Z4358 u86 86),Z996,Z996⟩,⟨(R u32 Z1647 32),(R Z5358 u84 84),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u49 Z2588 49),Z6582,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u32 Z3282 32),Z7647,(R u32 Z3282 32),(R u32 Z3282 32)⟩⟩,⟨⟨Z1179,Z4684,Z1179,Z1179⟩,⟨(R Z1965 u6 6),(R (R Z5483 u86 86) u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2785 u86 86) u102 102),Z6852,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,⟨Z3540,Z7787,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,Z7834,(R u1 Z37 1)⟩,⟨Z1199,Z4928,Z1199,Z1199⟩,⟨(R Z2048 u111 111),Z5523,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2833 127),Z7077,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,(R Z5030 u102 102),Z1385,Z1385⟩,⟨(R u43 Z2247 43),Z5721,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2972 u26 26),Z7444,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z776 u111 111),Z4200,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u32 Z1534 32),(R Z5277 u102 102),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2496 49),Z5860,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,Z7570,Z3158,Z3158⟩⟩,⟨⟨Z1067,Z4492,Z1067,Z1067⟩,⟨(R u107 Z1818 107),(R (R Z5395 u84 84) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,Z6779,Z2653,Z2653⟩,⟨Z3327,Z7673,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1275 u26 26),(R Z4948 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2083,(R Z5561 u102 102),Z2083,Z2083⟩,⟨Z2855,Z7164,Z2855,Z2855⟩⟩,⟨⟨(R u43 Z522 43),Z3854,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,Z5049,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z5744,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),Z7464,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z904 u26 26),Z4246,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u127 Z1611 127),Z5299,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2519 113),Z6314,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3199,Z7599,Z3199,Z3199⟩⟩,⟨⟨Z1110,(R Z4592 u102 102),Z1110,Z1110⟩,⟨Z1859,(R Z5422 u86 86),Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6802,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3417,Z7733,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3707,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1338 90),Z4970,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2175,Z5658,Z2175,Z2175⟩,⟨Z2873,Z7261,Z2873,Z2873⟩⟩,⟨⟨Z579,Z3879,Z579,Z579⟩,⟨Z1467,(R Z5208 u86 86),Z1467,Z1467⟩,⟨(R u109 Z2327 109),Z5803,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3073,Z7492,Z3073,Z3073⟩⟩,⟨⟨Z982,(R Z4304 u84 84),Z982,Z982⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (R Z5323 u84 84) u86 86),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2551 113),Z6442,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7625,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨Z1163,(R Z4636 u102 102),Z1163,Z1163⟩,⟨Z1887,(R Z5458 u86 86),Z1887,Z1887⟩,⟨Z2743,Z6828,Z2743,Z2743⟩,⟨Z3506,Z7775,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3761,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u90 Z1354 90),Z5003,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2226 107),(R Z5685 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,Z7416,Z2889,Z2889⟩⟩,⟨⟨(R u109 Z657 109),(R Z4090 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,Z5233,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5828 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3101,Z7526,Z3101,Z3101⟩⟩,⟨⟨Z1000,Z4386,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5365 u84 84) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),Z6590,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u127 Z3292 127),Z7653,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1183,Z4696,Z1183,Z1183⟩,⟨Z1996,(R Z5488 u86 86),Z1996,Z1996⟩,⟨Z2803,Z6856,Z2803,Z2803⟩,⟨Z3546,Z7791,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,Z7797,(R u1 Z5 1)⟩,⟨Z1188,Z4703,Z1188,Z1188⟩,⟨Z2020,(R Z5494 u86 86),Z2020,Z2020⟩,⟨(R Z2813 u63 63),Z6866,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u72 Z386 72),Z3767,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1359 90),Z5008,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2233 107),Z5696,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),Z7421,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4102,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1510,Z5253,Z1510,Z1510⟩,⟨Z2478,(R Z5835 u102 102),Z2478,Z2478⟩,⟨(R u45 Z3113 45),Z7534,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1005,Z4404,Z1005,Z1005⟩,⟨Z1746,(R Z5371 u84 84),Z1746,Z1746⟩,⟨Z2626,Z6674,Z2626,Z2626⟩,⟨Z3301,Z7658,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7843,(R u1 Z45 1)⟩,⟨(R u32 Z1206 32),Z4933,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2054,Z5536,Z2054,Z2054⟩,⟨Z2843,Z7103,Z2843,Z2843⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3825,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1394,Z5036,Z1394,Z1394⟩,⟨(R u43 Z2252 43),(R Z5728 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2983,Z7449,Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4218,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5282,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u113 Z2508 113),Z5978,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3180,Z7576,Z3180,Z3180⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z4520,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1837,(R Z5403 u84 84),Z1837,Z1837⟩,⟨Z2665,Z6786,Z2665,Z2665⟩,⟨Z3351,Z7680,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨(R u90 Z1283 90),(R Z4955 u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u72 Z2094 72),Z5572,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2860,Z7203,Z2860,Z2860⟩⟩,⟨⟨(R u107 Z548 107),Z3862,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1423,(R Z5194 u84 84),Z1423,Z1423⟩,⟨(R u45 Z2311 45),(R Z5790 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3035 107),Z7474,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u84 84) u86 86),(R Z4266 u84 84),(R (R (R Z932 u66 66) u84 84) u86 86),(R (R (R Z932 u66 66) u84 84) u86 86)⟩,⟨(R u127 Z1616 127),Z5305,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3207,Z7604,Z3207,Z3207⟩⟩,⟨⟨Z1149,Z4602,Z1149,Z1149⟩,⟨Z1867,(R Z5427 u86 86),Z1867,Z1867⟩,⟨(R u113 Z2712 113),Z6812,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3488,Z7744,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3716,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u90 Z1343 90),Z4976,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2201,Z5673,Z2201,Z2201⟩,⟨Z2878,Z7399,Z2878,Z2878⟩⟩,⟨⟨Z611,(R Z4060 u84 84),Z611,Z611⟩,⟨Z1474,(R Z5215 u86 86),Z1474,Z1474⟩,⟨(R u45 Z2332 45),Z5811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3085,Z7497,Z3085,Z3085⟩⟩,⟨⟨Z988,(R (R Z4340 u86 86) u102 102),Z988,Z988⟩,⟨(R u32 Z1638 32),(R Z5336 u84 84),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2556 113),Z6478,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3275,Z7632,Z3275,Z3275⟩⟩,⟨⟨Z1168,Z4656,Z1168,Z1168⟩,⟨(R u109 Z1930 109),(R Z5474 u86 86),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2756,Z6843,Z2756,Z2756⟩,⟨Z3522,Z7780,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7814,(R u1 Z12 1)⟩,⟨Z1192,Z4716,Z1192,Z1192⟩,⟨Z2034,(R Z5499 u86 86),Z2034,Z2034⟩,⟨Z2819,Z6872,Z2819,Z2819⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3794,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1365,Z5022,Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z5702,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,Z7426,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,⟨Z1516,Z5259,Z1516,Z1516⟩,⟨(R (R Z2485 u80 80) u111 111),Z5845,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨(R u109 Z3139 109),Z7538,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1009,Z4414,Z1009,Z1009⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z5385 u84 84),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2646,Z6739,Z2646,Z2646⟩,⟨(R Z3316 u96 96),Z7662,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7850,(R u1 Z100 1)⟩,⟨(R u32 Z1216 32),(R Z4938 u84 84),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2061,Z5552,Z2061,Z2061⟩,⟨Z2848,Z7137,Z2848,Z2848⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3829,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1403,Z5040,Z1403,Z1403⟩,⟨(R u107 Z2272 107),Z5733,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2988 90),Z7453,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4228,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1575 32),(R Z5288 u102 102),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2512 113),Z6007,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3184,Z7590,Z3184,Z3184⟩⟩,⟨⟨Z1097,Z4534,Z1097,Z1097⟩,⟨Z1849,(R Z5409 u84 84),Z1849,Z1849⟩,⟨Z2675,Z6792,Z2675,Z2675⟩,⟨Z3359,Z7691,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3683,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1293,(R Z4960 u86 86),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5579,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2866,Z7218,Z2866,Z2866⟩⟩,⟨⟨(R u107 Z557 107),Z3868,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1433,(R (R Z5200 u84 84) u102 102),Z1433,Z1433⟩,⟨(R u109 Z2316 109),(R Z5794 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7480,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z958,(R Z4293 u84 84),Z958,Z958⟩,⟨(R u32 Z1626 32),(R (R Z5313 u84 84) u86 86),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u49 Z2528 49),Z6414,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u127 Z3239 127),Z7613,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z1154,Z4612,Z1154,Z1154⟩,⟨Z1878,(R (R Z5446 u86 86) u102 102),Z1878,Z1878⟩,⟨(R u113 Z2719 113),Z6820,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3495,Z7759,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3733,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u90 Z1347 90),(R Z4994 u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2205,Z5677,Z2205,Z2205⟩,⟨Z2882,Z7406,Z2882,Z2882⟩⟩,⟨⟨Z615,Z4068,Z615,Z615⟩,⟨Z1487,(R Z5219 u86 86),Z1487,Z1487⟩,⟨(R u109 Z2356 109),(R Z5818 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,Z7506,Z3092,Z3092⟩⟩,⟨⟨Z993,(R Z4351 u86 86),Z993,Z993⟩,⟨(R u32 Z1643 32),(R Z5354 u84 84),(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨Z2575,Z6554,Z2575,Z2575⟩,⟨(R u32 Z3279 32),Z7644,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩,⟨⟨Z1176,Z4675,Z1176,Z1176⟩,⟨Z1955,(R Z5478 u86 86),Z1955,Z1955⟩,⟨(R Z2782 u86 86),Z6849,(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3531,Z7784,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7826,(R u65 Z27 65)⟩,⟨Z1196,Z4923,Z1196,Z1196⟩,⟨(R Z2044 u111 111),(R Z5504 u86 86),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2823,Z7069,Z2823,Z2823⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z5026,Z1381,Z1381⟩,⟨(R u43 Z2244 43),Z5718,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2968 u26 26),Z7430,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4192 u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 Z1521 32),Z5264,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u49 Z2492 49),Z5854,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7561,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z1063,Z4480,Z1063,Z1063⟩,⟨Z1784,(R (R Z5392 u84 84) u102 102),Z1784,Z1784⟩,⟨Z2650,Z6755,Z2650,Z2650⟩,⟨Z3322,Z7667,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u96 96),(R (R Z4944 u84 84) u102 102),(R (R (R Z1249 u84 84) u86 86) u96 96),(R (R (R Z1249 u84 84) u86 86) u96 96)⟩,⟨(R Z2074 u8 8),Z5557,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2852,Z7144,Z2852,Z2852⟩⟩,⟨⟨(R u90 Z501 90),Z3843,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1410,Z5045,Z1410,Z1410⟩,⟨(R u107 Z2276 107),Z5740,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,Z7457,Z2999,Z2999⟩⟩,⟨⟨Z883,Z4238,Z883,Z883⟩,⟨Z1586,Z5294,Z1586,Z1586⟩,⟨(R u113 Z2516 113),Z6298,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3195,Z7596,Z3195,Z3195⟩⟩,⟨⟨Z1104,Z4544,Z1104,Z1104⟩,⟨Z1856,(R Z5415 u84 84),Z1856,Z1856⟩,⟨(R Z2679 u84 84),Z6797,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3390,Z7704,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z176,Z3691,Z176,Z176⟩,⟨(R u90 Z1335 90),(R Z4964 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5654,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,Z7248,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z570 16),Z3876,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u90 Z1455 90),(R Z5204 u84 84),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2324 109),Z5799,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3065,Z7485,Z3065,Z3065⟩⟩,⟨⟨Z979,(R Z4298 u84 84),Z979,Z979⟩,⟨(R u32 Z1630 32),(R (R Z5320 u84 84) u86 86),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u127 Z3252 127),Z7619,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1160,(R Z4628 u102 102),Z1160,Z1160⟩,⟨Z1884,(R Z5452 u86 86),Z1884,Z1884⟩,⟨Z2734,Z6824,Z2734,Z2734⟩,⟨Z3501,Z7769,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z343,Z3758,Z343,Z343⟩,⟨(R u90 Z1351 90),Z4998,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2222 43),(R Z5682 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2886,Z7413,Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4086,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1493,Z5226,Z1493,Z1493⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5824 u102 102),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3098,Z7513,Z3098,Z3098⟩⟩,⟨⟨Z997,(R Z4360 u86 86),Z997,Z997⟩,⟨Z1678,(R Z5360 u84 84),Z1678,Z1678⟩,⟨(R u113 Z2602 113),Z6585,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u32 Z3283 32),Z7648,(R u32 Z3283 32),(R u32 Z3283 32)⟩⟩,⟨⟨Z1180,Z4688,Z1180,Z1180⟩,⟨(R Z1966 u6 6),(R (R Z5484 u86 86) u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2786 u86 86) u102 102),Z6853,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,⟨Z3542,Z7788,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,Z7836,(R u1 Z38 1)⟩,⟨Z1200,(R Z4929 u102 102),Z1200,Z1200⟩,⟨Z2049,(R Z5524 u102 102),Z2049,Z2049⟩,⟨Z2836,Z7078,Z2836,Z2836⟩⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,⟨Z1387,(R Z5031 u102 102),Z1387,Z1387⟩,⟨(R u43 Z2248 43),Z5722,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2973,Z7445,Z2973,Z2973⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4206,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5278,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2499 49),Z5863,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3169,Z7571,Z3169,Z3169⟩⟩,⟨⟨Z1068,Z4494,Z1068,Z1068⟩,⟨(R u107 Z1819 107),(R Z5398 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,Z6780,Z2654,Z2654⟩,⟨Z3328,Z7674,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3658,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1276 u26 26),(R Z4949 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u72 Z2084 72),(R Z5563 u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2856,Z7189,Z2856,Z2856⟩⟩,⟨⟨(R u43 Z531 43),Z3858,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1418 32),Z5051,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u45 Z2300 45),Z5745,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3015 43),Z7467,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z905 u26 26),Z4248,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1612,Z5300,Z1612,Z1612⟩,⟨(R u113 Z2520 113),Z6326,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3202,Z7600,Z3202,Z3202⟩⟩,⟨⟨Z1113,Z4594,Z1113,Z1113⟩,⟨Z1861,(R (R Z5423 u86 86) u102 102),Z1861,Z1861⟩,⟨(R u49 Z2688 49),Z6806,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3418,Z7736,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z300,Z3708,Z300,Z300⟩,⟨(R u90 Z1339 90),(R Z4971 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2176,Z5659,Z2176,Z2176⟩,⟨Z2874,Z7264,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z582 16),Z3881,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1468,(R Z5210 u86 86),Z1468,Z1468⟩,⟨(R (R u109 Z2328 109) u111 111),Z5805,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3074,Z7493,Z3074,Z3074⟩⟩,⟨⟨(R Z983 u84 84),(R Z4306 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u32 Z1634 32),(R (R Z5324 u84 84) u86 86),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2552 113),Z6446,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7626,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨Z1164,(R Z4640 u102 102),Z1164,Z1164⟩,⟨Z1888,(R Z5459 u86 86),Z1888,Z1888⟩,⟨Z2748,Z6830,Z2748,Z2748⟩,⟨Z3510,Z7776,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z3762,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1355 90),(R Z5004 u102 102),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2228 107),Z5691,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2890,Z7417,Z2890,Z2890⟩⟩,⟨⟨(R u109 Z660 109),(R Z4091 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1505,Z5247,Z1505,Z1505⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5829 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3102,Z7530,Z3102,Z3102⟩⟩,⟨⟨Z1001,Z4388,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5367 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z6594,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u127 Z3293 127),Z7654,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z1184,Z4698,Z1184,Z1184⟩,⟨Z2006,(R Z5489 u86 86),Z2006,Z2006⟩,⟨Z2806,Z6857,Z2806,Z2806⟩,⟨Z3547,Z7792,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3561,Z7798,(R u1 Z7 1)⟩,⟨Z1189,Z4704,Z1189,Z1189⟩,⟨Z2021,(R Z5495 u86 86),Z2021,Z2021⟩,⟨(R u127 Z2815 127),Z6869,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u72 Z389 72),Z3769,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1360,Z5009,Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z5698,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),Z7422,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4104,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1513,Z5254,Z1513,Z1513⟩,⟨(R Z2482 u111 111),Z5839,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u45 Z3115 45),Z7535,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1006,Z4408,Z1006,Z1006⟩,⟨Z1754,(R (R Z5382 u84 84) u102 102),Z1754,Z1754⟩,⟨Z2628,Z6694,Z2628,Z2628⟩,⟨Z3302,Z7659,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7844,Z88⟩,⟨(R u32 Z1210 32),Z4934,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2055,Z5537,Z2055,Z2055⟩,⟨Z2844,Z7109,Z2844,Z2844⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3826,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1395,Z5037,Z1395,Z1395⟩,⟨(R u107 Z2269 107),(R Z5729 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2984,Z7450,Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4220,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5283,Z1572,Z1572⟩,⟨(R u113 Z2509 113),Z5994,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3181,Z7577,Z3181,Z3181⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z4528,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1840,(R Z5404 u84 84),Z1840,Z1840⟩,⟨Z2666,Z6787,Z2666,Z2666⟩,⟨Z3352,Z7682,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3677,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1284 90),(R Z4957 u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u72 Z2095 72),Z5573,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2861,Z7206,Z2861,Z2861⟩⟩,⟨⟨(R u107 Z551 107),Z3863,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u32 Z1430 32),(R Z5196 u84 84),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u45 Z2312 45),(R Z5791 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7475,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z936,(R Z4280 u84 84),Z936,Z936⟩,⟨(R u127 Z1617 127),Z5307,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2525 49),Z6402,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3208,Z7608,Z3208,Z3208⟩⟩,⟨⟨Z1151,Z4604,Z1151,Z1151⟩,⟨Z1873,(R Z5428 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3489,Z7750,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3718,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u90 Z1344 90),Z4977,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2202,Z5674,Z2202,Z2202⟩,⟨Z2879,Z7401,Z2879,Z2879⟩⟩,⟨⟨(R Z612 u80 80),(R Z4062 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1475,(R Z5216 u86 86),Z1475,Z1475⟩,⟨(R u45 Z2334 45),Z5812,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3087,Z7500,Z3087,Z3087⟩⟩,⟨⟨Z990,(R Z4346 u86 86),Z990,Z990⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5337 u84 84),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2557 113),Z6518,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3276,Z7634,Z3276,Z3276⟩⟩,⟨⟨Z1169,Z4664,Z1169,Z1169⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5475 u86 86),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2762,Z6844,Z2762,Z2762⟩,⟨Z3524,Z7781,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,Z7818,(R u1 Z16 1)⟩,⟨Z1193,Z4724,Z1193,Z1193⟩,⟨Z2035,(R Z5500 u86 86),Z2035,Z2035⟩,⟨Z2820,Z6873,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z398 72),Z3795,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1368,Z5023,Z1368,Z1368⟩,⟨(R (R u107 Z2241 107) u111 111),Z5703,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2952,Z7427,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z732 16),Z4114,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1517,(R Z5260 u102 102),Z1517,Z1517⟩,⟨(R (R Z2486 u80 80) u111 111),Z5848,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨(R u109 Z3141 109),Z7546,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1010,Z4416,Z1010,Z1010⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5386 u84 84),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2647,Z6742,Z2647,Z2647⟩,⟨Z3317,Z7663,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7851,(R u1 Z102 1)⟩,⟨(R u32 Z1219 32),(R Z4940 u84 84),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2063,Z5553,Z2063,Z2063⟩,⟨Z2849,Z7140,Z2849,Z2849⟩⟩,⟨⟨(R u78 Z492 78),Z3830,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,Z5042,Z1407,Z1407⟩,⟨(R u107 Z2273 107),Z5735,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2990 90),Z7454,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4232,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1577 32),(R Z5289 u102 102),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2513 113),Z6118,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3185,Z7592,Z3185,Z3185⟩⟩,⟨⟨Z1099,Z4535,Z1099,Z1099⟩,⟨Z1850,(R Z5410 u84 84),Z1850,Z1850⟩,⟨(R Z2676 u84 84),Z6793,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3382,Z7693,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3684,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1299,(R Z4961 u86 86),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5581,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z7229,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z558 107),Z3873,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1442 90),(R Z5201 u84 84),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2317 109),Z5796,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,Z7482,Z3052,Z3052⟩⟩,⟨⟨Z959,(R Z4294 u84 84),Z959,Z959⟩,⟨(R u32 Z1627 32),(R (R Z5315 u84 84) u86 86),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2529 49),Z6418,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u127 Z3241 127),Z7614,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z1155,Z4616,Z1155,Z1155⟩,⟨Z1879,(R Z5449 u86 86),Z1879,Z1879⟩,⟨(R u113 Z2720 113),Z6821,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3496,Z7762,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3735,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u90 Z1348 90),Z4995,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2206,Z5678,Z2206,Z2206⟩,⟨Z2883,Z7407,Z2883,Z2883⟩⟩,⟨⟨(R Z616 u80 80),Z4074,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1488,(R Z5220 u86 86),Z1488,Z1488⟩,⟨(R u109 Z2358 109),(R Z5819 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,Z7507,Z3093,Z3093⟩⟩,⟨⟨Z994,(R Z4352 u86 86),Z994,Z994⟩,⟨(R u32 (R u16 Z1644 16) 32),(R (R Z5355 u84 84) u102 102),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u49 Z2576 49),Z6574,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u32 Z3280 32),Z7645,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩,⟨⟨Z1177,Z4676,Z1177,Z1177⟩,⟨Z1960,(R Z5479 u86 86),Z1960,Z1960⟩,⟨(R (R Z2783 u86 86) u102 102),Z6850,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3536,Z7785,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3601,Z7829,(R u65 Z32 65)⟩,⟨Z1197,Z4925,Z1197,Z1197⟩,⟨(R Z2046 u111 111),(R Z5506 u86 86),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2828 127),Z7072,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5027,Z1382,Z1382⟩,⟨(R u43 Z2245 43),Z5719,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2970 u26 26),Z7432,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4194 u86 86),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 Z1523 32),Z5265,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2493 49),Z5855,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 Z3150 109),Z7568,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1064,(R Z4484 u102 102),Z1064,Z1064⟩,⟨(R u43 Z1789 43),(R (R Z5393 u84 84) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,Z6758,Z2651,Z2651⟩,⟨Z3324,Z7668,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R Z4946 u84 84),Z1254,Z1254⟩,⟨Z2080,(R Z5559 u102 102),Z2080,Z2080⟩,⟨Z2853,Z7147,Z2853,Z2853⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3847,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1411,Z5047,Z1411,Z1411⟩,⟨(R u107 Z2277 107),Z5741,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3002 43),Z7458,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z895,Z4240,Z895,Z895⟩,⟨Z1609,Z5296,Z1609,Z1609⟩,⟨(R u113 Z2517 113),Z6302,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3196,Z7597,Z3196,Z3196⟩⟩,⟨⟨Z1106,Z4546,Z1106,Z1106⟩,⟨Z1857,(R Z5419 u86 86),Z1857,Z1857⟩,⟨(R Z2680 u84 84),Z6800,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3412,Z7708,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3694,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u90 Z1336 90),Z4967,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(R Z5655 u102 102),Z2155,Z2155⟩,⟨Z2871,Z7253,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z576 16),Z3877,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1464 u84 84) u96 96),(R Z5205 u84 84),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨(R u109 Z2325 109),Z5800,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,Z7489,Z3067,Z3067⟩⟩,⟨⟨Z980,(R Z4300 u84 84),Z980,Z980⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R Z5321 u84 84) u86 86),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 Z3255 127),Z7622,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1161,(R Z4630 u102 102),Z1161,Z1161⟩,⟨Z1885,(R Z5455 u86 86),Z1885,Z1885⟩,⟨Z2736,Z6825,Z2736,Z2736⟩,⟨Z3503,Z7770,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z345,Z3759,Z345,Z345⟩,⟨(R u90 Z1352 90),Z4999,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2224 43),(R Z5683 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2887,Z7414,Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4088,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1494,Z5230,Z1494,Z1494⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5825 u102 102),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3099,Z7522,Z3099,Z3099⟩⟩,⟨⟨Z998,(R Z4362 u86 86),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5361 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u32 Z3284 32),Z7651,(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩,⟨⟨Z1181,Z4694,Z1181,Z1181⟩,⟨(R Z1967 u6 6),(R (R Z5485 u86 86) u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2787,Z6854,Z2787,Z2787⟩,⟨Z3543,Z7789,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3616,Z7837,(R u1 Z39 1)⟩,⟨Z1201,Z4930,Z1201,Z1201⟩,⟨Z2050,Z5527,Z2050,Z2050⟩,⟨Z2840,Z7086,Z2840,Z2840⟩⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,⟨Z1388,(R Z5032 u102 102),Z1388,Z1388⟩,⟨(R u43 Z2249 43),Z5723,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2976 90),Z7446,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u16 Z784 16),Z4208,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5279,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u49 Z2505 49),Z5864,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3171,Z7572,Z3171,Z3171⟩⟩,⟨⟨Z1083,Z4496,Z1083,Z1083⟩,⟨(R u107 Z1827 107),(R Z5399 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,Z6781,Z2659,Z2659⟩,⟨Z3333,Z7675,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1278 u26 26),(R Z4950 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u72 Z2085 72),(R Z5564 u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2857,Z7190,Z2857,Z2857⟩⟩,⟨⟨(R u107 Z542 107),Z3859,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1419 32),Z5052,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u45 Z2301 45),Z5747,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3019 43),Z7468,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z906,(R (R Z4254 u84 84) u86 86),Z906,Z906⟩,⟨(R u127 Z1613 127),Z5301,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2521 113),Z6334,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3204,Z7601,Z3204,Z3204⟩⟩,⟨⟨(R Z1119 u6 6),Z4596,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1863,(R Z5424 u86 86),Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z6808,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3460,Z7737,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z320,Z3710,Z320,Z320⟩,⟨(R u90 Z1340 90),Z4973,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2177,Z5660,Z2177,Z2177⟩,⟨Z2875,Z7274,Z2875,Z2875⟩⟩,⟨⟨Z593,Z4054,Z593,Z593⟩,⟨Z1471,(R Z5211 u86 86),Z1471,Z1471⟩,⟨Z2329,Z5807,Z2329,Z2329⟩,⟨Z3075,Z7494,Z3075,Z3075⟩⟩,⟨⟨(R Z984 u84 84),(R Z4308 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (R Z5325 u84 84) u86 86),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2553 113),Z6454,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7627,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨Z1165,(R Z4642 u102 102),Z1165,Z1165⟩,⟨Z1889,(R Z5460 u86 86),Z1889,Z1889⟩,⟨Z2749,Z6833,Z2749,Z2749⟩,⟨Z3517,Z7777,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z3763,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u90 Z1356 90),Z5005,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2229 107),Z5693,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2891,Z7418,Z2891,Z2891⟩⟩,⟨⟨(R u109 Z663 109),(R Z4092 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1506,Z5249,Z1506,Z1506⟩,⟨Z2435,(R Z5830 u102 102),Z2435,Z2435⟩,⟨Z3103,Z7531,Z3103,Z3103⟩⟩,⟨⟨Z1002,(R Z4392 u102 102),Z1002,Z1002⟩,⟨Z1731,(R Z5368 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z6598,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u127 Z3295 127),Z7655,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1185,Z4699,Z1185,Z1185⟩,⟨Z2015,(R Z5490 u86 86),Z2015,Z2015⟩,⟨(R Z2808 u63 63),Z6858,(R Z2808 u63 63),(R Z2808 u63 63)⟩,⟨Z3553,Z7793,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7803,(R u1 Z8 1)⟩,⟨Z1190,Z4712,Z1190,Z1190⟩,⟨Z2022,(R Z5496 u86 86),Z2022,Z2022⟩,⟨Z2817,Z6870,Z2817,Z2817⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3774,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1361,Z5010,Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z5699,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z7424,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4106,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1514,Z5255,Z1514,Z1514⟩,⟨(R (R Z2483 u80 80) u111 111),Z5843,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7536,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z1007,Z4410,Z1007,Z1007⟩,⟨Z1755,(R Z5383 u84 84),Z1755,Z1755⟩,⟨Z2635,Z6697,Z2635,Z2635⟩,⟨Z3304,Z7660,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,Z7845,(R u1 Z89 1)⟩,⟨(R u32 Z1212 32),Z4935,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2057,Z5539,Z2057,Z2057⟩,⟨Z2846,Z7113,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z486 78),Z3827,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1397,Z5038,Z1397,Z1397⟩,⟨(R u107 Z2270 107),(R Z5730 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2985 90),Z7451,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4222 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1573 32),(R Z5286 u102 102),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2510 113),Z6005,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3182,Z7584,Z3182,Z3182⟩⟩,⟨⟨(R Z1094 u69 69),Z4532,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1843,(R Z5405 u84 84),Z1843,Z1843⟩,⟨Z2668,Z6788,Z2668,Z2668⟩,⟨Z3353,Z7683,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3680,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1286 90),(R (R Z4958 u86 86) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2096 u102 102),Z5577,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2864,Z7215,Z2864,Z2864⟩⟩,⟨⟨(R u107 Z554 107),Z3864,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 Z1431 32),(R Z5197 u84 84),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u109 Z2314 109),(R Z5792 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3041 107),Z7478,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z941,(R (R Z4284 u84 84) u102 102),Z941,Z941⟩,⟨(R u127 Z1618 127),Z5308,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,Z7611,Z3209,Z3209⟩⟩,⟨⟨Z1152,Z4606,Z1152,Z1152⟩,⟨Z1875,(R Z5429 u86 86),Z1875,Z1875⟩,⟨(R u113 Z2714 113),Z6814,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3491,Z7753,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3719,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u90 Z1345 90),Z4991,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2203,Z5675,Z2203,Z2203⟩,⟨Z2880,Z7402,Z2880,Z2880⟩⟩,⟨⟨(R Z613 u80 80),(R Z4064 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1477,(R Z5217 u86 86),Z1477,Z1477⟩,⟨(R u45 Z2335 45),Z5814,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3089,Z7502,Z3089,Z3089⟩⟩,⟨⟨Z991,(R Z4348 u86 86),Z991,Z991⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5338 u84 84),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2558 113),Z6534,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u32 Z3277 32),Z7635,(R u32 Z3277 32),(R u32 Z3277 32)⟩⟩,⟨⟨Z1173,Z4668,Z1173,Z1173⟩,⟨Z1944,(R Z5476 u86 86),Z1944,Z1944⟩,⟨Z2771,Z6846,Z2771,Z2771⟩,⟨Z3525,Z7782,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7819,(R u1 Z18 1)⟩,⟨Z1194,(R Z4921 u84 84),Z1194,Z1194⟩,⟨Z2038,(R Z5501 u86 86),Z2038,Z2038⟩,⟨(R u127 Z2821 127),Z6874,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3799,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1369,Z5024,Z1369,Z1369⟩,⟨Z2242,Z5705,Z2242,Z2242⟩,⟨Z2958,Z7428,Z2958,Z2958⟩⟩,⟨⟨Z750,Z4116,Z750,Z750⟩,⟨Z1518,Z5262,Z1518,Z1518⟩,⟨(R u49 Z2490 49),Z5850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7552,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z1014,Z4472,Z1014,Z1014⟩,⟨(R Z1781 u66 66),(R Z5387 u84 84),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2648,Z6745,Z2648,Z2648⟩,⟨Z3318,Z7664,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1224 u8 8),(R Z4941 u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2066,Z5554,Z2066,Z2066⟩,⟨Z2850,Z7141,Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3831,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1408,Z5043,Z1408,Z1408⟩,⟨(R u107 Z2274 107),Z5738,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2991 90),Z7455,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4234,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1578 32),(R Z5290 u102 102),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2514 113),Z6134,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3186,Z7593,Z3186,Z3186⟩⟩,⟨⟨Z1100,Z4536,Z1100,Z1100⟩,⟨Z1851,(R Z5412 u84 84),Z1851,Z1851⟩,⟨(R Z2677 u84 84),Z6794,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3385,Z7700,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3686,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1306,(R Z4962 u86 86),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5582,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,Z7230,Z2868,Z2868⟩⟩,⟨⟨Z559,Z3874,Z559,Z559⟩,⟨(R u90 Z1443 90),(R Z5202 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2322 109),Z5797,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,Z7483,Z3054,Z3054⟩⟩,⟨⟨Z960,(R Z4295 u84 84),Z960,Z960⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (R Z5318 u84 84) u86 86),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u127 Z3244 127),Z7617,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z1158,(R Z4624 u102 102),Z1158,Z1158⟩,⟨Z1882,(R Z5450 u86 86),Z1882,Z1882⟩,⟨(R u113 Z2725 113),Z6822,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3498,Z7764,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3739,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u90 Z1349 90),Z4996,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2213 43),(R Z5680 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2884,Z7410,Z2884,Z2884⟩⟩,⟨⟨(R Z617 u80 80),Z4076,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1489,Z5223,Z1489,Z1489⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5821 u102 102),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3096,Z7508,Z3096,Z3096⟩⟩,⟨⟨Z995,(R Z4356 u86 86),Z995,Z995⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z5357 u84 84),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u49 Z2579 49),Z6578,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3281,Z7646,Z3281,Z3281⟩⟩,⟨⟨Z1178,Z4680,Z1178,Z1178⟩,⟨Z1964,(R (R Z5481 u86 86) u102 102),Z1964,Z1964⟩,⟨(R (R Z2784 u86 86) u102 102),Z6851,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,⟨Z3539,Z7786,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3613,Z7833,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1198,Z4926,Z1198,Z1198⟩,⟨(R Z2047 u111 111),Z5521,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2831 127),Z7073,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z5029 u102 102),Z1383,Z1383⟩,⟨(R u43 Z2246 43),Z5720,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2971 u26 26),Z7433,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4196 u86 86),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1528,Z5266,Z1528,Z1528⟩,⟨(R u49 Z2495 49),Z5858,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3151 109),Z7569,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1065,Z4488,Z1065,Z1065⟩,⟨(R u107 Z1815 107),(R (R Z5394 u84 84) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,Z6760,Z2652,Z2652⟩,⟨Z3326,Z7669,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1266,(R Z4947 u84 84),Z1266,Z1266⟩,⟨(R u72 Z2082 72),(R Z5560 u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2854,Z7155,Z2854,Z2854⟩⟩,⟨⟨Z512,Z3848,Z512,Z512⟩,⟨Z1412,Z5048,Z1412,Z1412⟩,⟨(R u107 Z2278 107),Z5743,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3007 43),Z7460,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z896,Z4244,Z896,Z896⟩,⟨Z1610,Z5298,Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z6310,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3198,Z7598,Z3198,Z3198⟩⟩,⟨⟨Z1108,Z4548,Z1108,Z1108⟩,⟨Z1858,(R Z5420 u86 86),Z1858,Z1858⟩,⟨Z2681,Z6801,Z2681,Z2681⟩,⟨Z3413,Z7726,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3696,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u90 Z1337 90),Z4968,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2174,Z5657,Z2174,Z2174⟩,⟨Z2872,Z7260,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z577 16),Z3878,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1466,(R Z5206 u84 84),Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z5802,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3070,Z7491,Z3070,Z3070⟩⟩,⟨⟨Z981,(R Z4302 u84 84),Z981,Z981⟩,⟨(R u32 Z1632 32),(R (R Z5322 u84 84) u86 86),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7623,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨Z1162,(R Z4632 u102 102),Z1162,Z1162⟩,⟨Z1886,(R (R Z5456 u86 86) u102 102),Z1886,Z1886⟩,⟨Z2738,Z6827,Z2738,Z2738⟩,⟨Z3505,Z7772,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z346,Z3760,Z346,Z346⟩,⟨(R u90 Z1353 90),Z5000,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),(R Z5684 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2888,Z7415,Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4089 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1497,Z5232,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5826 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3100,Z7525,Z3100,Z3100⟩⟩,⟨⟨Z999,(R Z4364 u86 86),Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5364 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),Z6587,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u127 Z3291 127),Z7652,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1182,Z4695,Z1182,Z1182⟩,⟨(R Z1969 u6 6),(R (R Z5486 u86 86) u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2797,Z6855,Z2797,Z2797⟩,⟨Z3545,Z7790,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3617,Z7839,(R u1 Z43 1)⟩,⟨Z1202,Z4931,Z1202,Z1202⟩,⟨Z2051,Z5529,Z2051,Z2051⟩,⟨Z2841,Z7098,Z2841,Z2841⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3823,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1391,(R Z5033 u102 102),Z1391,Z1391⟩,⟨(R u43 Z2250 43),(R Z5726 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2978,Z7447,Z2978,Z2978⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4210,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u90 Z1552 90),Z5280,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u113 Z2506 113),Z5866,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3176,Z7573,Z3176,Z3176⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z4498,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u107 Z1828 107),(R Z5400 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,Z6783,Z2660,Z2660⟩,⟨Z3337,Z7678,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨(R Z1279 u26 26),(R Z4952 u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,Z5567,Z2092,Z2092⟩,⟨Z2858,Z7192,Z2858,Z2858⟩⟩,⟨⟨(R u107 Z545 107),Z3860,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1420 32),Z5054,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u45 Z2309 45),Z5750,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7469,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4256 u84 84) u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u127 Z1614 127),Z5303,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2522,Z6346,Z2522,Z2522⟩,⟨Z3205,Z7602,Z3205,Z3205⟩⟩,⟨⟨(R Z1121 u6 6),Z4598,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1864,(R Z5425 u86 86),Z1864,Z1864⟩,⟨(R u49 Z2700 49),Z6809,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3464,Z7739,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3712,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u90 Z1341 90),Z4974,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2178,Z5661,Z2178,Z2178⟩,⟨Z2876,Z7286,Z2876,Z2876⟩⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,⟨Z1472,(R Z5213 u86 86),Z1472,Z1472⟩,⟨(R u45 Z2330 45),Z5808,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3077,Z7495,Z3077,Z3077⟩⟩,⟨⟨(R Z985 u84 84),(R Z4334 u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u32 Z1636 32),(R (R Z5332 u84 84) u102 102),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2554 113),Z6458,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7628,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z1166,(R Z4644 u102 102),Z1166,Z1166⟩,⟨Z1890,(R Z5461 u86 86),Z1890,Z1890⟩,⟨Z2750,Z6839,Z2750,Z2750⟩,⟨Z3519,Z7778,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z3764,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u90 Z1357 90),Z5006,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2230 107),Z5694,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2892,Z7419,Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4096,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1507,(R Z5250 u102 102),Z1507,Z1507⟩,⟨(R u16 Z2455 16),(R Z5832 u102 102),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3104,Z7532,Z3104,Z3104⟩⟩,⟨⟨Z1003,Z4400,Z1003,Z1003⟩,⟨Z1742,(R Z5369 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2616 113),Z6658,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u127 Z3296 127),Z7656,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1186,Z4700,Z1186,Z1186⟩,⟨Z2017,(R Z5491 u86 86),Z2017,Z2017⟩,⟨(R Z2809 u63 63),Z6863,(R Z2809 u63 63),(R Z2809 u63 63)⟩,⟨Z3555,Z7795,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32901 ok32901)
