import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s16909 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634085131775761973300) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 8560181037701221892104) (lf 97318390292645) (lf 97318390292645)) (lf 9076770979996205891734) (lf 3359079)) (node (node (lf 81605370723245044590002182) (lf 7822338323837052616762) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974220161190) (lf 8191237156723686408214) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15772442819) (lf 918834388602028086)) (node (node (lf 14563860629) (lf 8855392030659290234956) (lf 14563860629) (lf 14563860629)) (node (lf 13356277955) (lf 7674737338654227218470) (lf 13356277955) (lf 13356277955)) (lf 140203773485263) (lf 8264916049926136627228)) (node (node (lf 8265006124671624773776) (lf 7453160220494521352200) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14027432133) (lf 140204243271870) (lf 7822284272944942678060))) (node (node (node (lf 1335443) (lf 7896044233139708969014) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 7969732107153134878732) (lf 12819243183) (lf 12819243183)) (lf 1777877) (lf 3391859)) (node (node (lf 1187857) (lf 1035933474257174592) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 7969849211738563002400) (lf 105015911211163) (lf 105015911211163)) (lf 108203214782563847118569510) (lf 105562176782400)) (node (node (lf 12550660251) (lf 8855446078252865290324) (lf 12550660251) (lf 12550660251)) (node (lf 116561924366530) (lf 7969786166841337839658) (lf 116561924366530) (lf 116561924366530)) (lf 132507192074417) (lf 8264961085922410414108)) (node (node (lf 99517413499043) (lf 6125057697579801018376) (lf 99517413499043) (lf 99517413499043)) (lf 16040714443) (lf 3195157) (lf 8264961099116549947444))) (node (node (node (lf 13221666949) (lf 100062269603894) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 7010456384819777716246) (lf 864788446912544912) (lf 864788446912544912)) (lf 69825498701911) (lf 774704907143184412)) (node (node (lf 14027202705) (lf 1008911876358930496) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372719) (lf 8191237164420267802660) (lf 106115691372719) (lf 106115691372719)) (lf 7047274569) (lf 1008918476045942860)) (node (node (lf 4228112411) (lf 8634112172065223917654) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 7969885260326791331908) (lf 57729259987013) (lf 57729259987013)) (lf 1728691) (lf 8265060165114212745244)) (node (node (lf 1035927981531652230) (lf 8191102041038283653128) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1080987069898670284) (lf 3522869) (lf 8855301945472603127860))) (node (node (node (lf 614411) (lf 8855401025763917086774) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 7969741119849947774998) (lf 12550824083) (lf 12550824083)) (lf 6510223393) (lf 819754097288069172)) (node (node (lf 12147925139) (lf 1144030862041055304) (lf 12147925139) (lf 12147925139)) (node (lf 9371806279240076607646) (lf 8781442903887011250214) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1974507) (lf 1035945571099918422)) (node (node (lf 10625612834976808796176) (lf 7231754255613330292744) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175202411205714526218) (lf 8191291228506517274698) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16577781943) (lf 8855446047466539712540)) (node (node (lf 129205167038635) (lf 7231979435594699227144) (lf 129205167038635) (lf 129205167038635)) (lf 12544182333624451366932) (lf 3211601) (lf 9371864822732938641460)))) (node (node (node (node (lf 548883) (lf 1053941275965554740) (lf 548883) (lf 548883)) (node (lf 11879686309) (lf 7969930263337716285448) (lf 11879686309) (lf 11879686309)) (lf 53332287348821) (lf 3359083)) (node (node (lf 1433745) (lf 8855392020763685584954) (lf 1433745) (lf 1433745)) (node (lf 4362526773) (lf 7674593216869081333786) (lf 4362526773) (lf 4362526773)) (lf 1603338648727339044) (lf 1008906381149601846)) (node (node (lf 10805747849) (lf 8486511192379956658252) (lf 10805747849) (lf 10805747849)) (node (lf 13624729795) (lf 8781541983078813581350) (lf 13624729795) (lf 13624729795)) (lf 8855513644349823500462) (lf 7822230220953321111580)) (node (node (lf 11476967587) (lf 8559964864919107715080) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 3350935) (lf 8265096202707324796972))) (node (node (node (lf 872488965) (lf 864791188845625398) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 7674593209172499939340) (lf 16040452267) (lf 16040452267)) (lf 14899888330) (lf 3252619)) (node (node (lf 5435957261) (lf 8265060184905422045248) (lf 5435957261) (lf 5435957261)) (node (lf 102816283967642) (lf 7674593222366639472676) (lf 102816283967642) (lf 102816283967642)) (lf 131407277777063) (lf 112159514787912)) (node (node (lf 15944730714125) (lf 1080980466318475348) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561924366468) (lf 8560145030894435418160) (lf 116561924366468) (lf 116561924366468)) (lf 16174948529) (lf 7822257242551085383708)) (node (node (lf 94569074278532) (lf 7674584199774221926408) (lf 94569074278532) (lf 94569074278532)) (lf 1712209) (lf 3178785) (lf 8855256909476329340980))) (node (node (node (lf 319495) (lf 8265060179407863906358) (lf 319495) (lf 319495)) (node (lf 1080969475564880016) (lf 7010501420816051503126) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15101321375) (lf 954848892238331932)) (node (node (lf 1812127763) (lf 9371954901322555981888) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117023) (lf 8560289139485441769508) (lf 140200686117023) (lf 140200686117023)) (lf 7584161865) (lf 1008922873824018516)) (node (node (lf 6375858207) (lf 1144037459110953056) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 8560226106682844512324) (lf 44535120453641) (lf 44535120453641)) (lf 8523800663) (lf 9371864809538799108124)) (node (node (lf 401447) (lf 7231889363602151653384) (lf 401447) (lf 401447)) (lf 1080987069898653840) (lf 3473723) (lf 963869282075738164))) (node (node (node (lf 1663115) (lf 8634085132875273601078) (lf 1663115) (lf 1663115)) (node (lf 12148162724) (lf 7010528442413815775254) (lf 12148162724) (lf 12148162724)) (lf 123709622460577) (lf 963869285364187188)) (node (node (lf 14295474325) (lf 1053965465221333064) (lf 14295474325) (lf 14295474325)) (node (lf 4362477601) (lf 7674701309857208188966) (lf 4362477601) (lf 4362477601)) (lf 1974445) (lf 123154631262304)) (node (node (lf 123705863954589) (lf 7969624018563054534664) (lf 123705863954589) (lf 123705863954589)) (lf 15772262603) (lf 2015464) (lf 810742495758942252)) (node (node (lf 8633859947400709554314) (lf 8560145008904202862600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1761367) (lf 3490133) (lf 8486457135990288580660)))) (node (node (node (node (lf 1335429) (lf 8855473082258443518004) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 8191327221019652587528) (lf 4228259887) (lf 4228259887)) (lf 123709622509781) (lf 3539307)) (node (node (lf 1695883) (lf 1008908577824047162) (lf 1695883) (lf 1695883)) (node (lf 171528109342772) (lf 7305649331493499338784) (lf 171528109342772) (lf 171528109342772)) (lf 1892455) (lf 1080963975187660854)) (node (node (lf 87970997764232) (lf 1035940071327170636) (lf 87970997764232) (lf 87970997764232)) (node (lf 15235375299) (lf 8191291208715307974694) (lf 15235375299) (lf 15235375299)) (lf 1974385) (lf 8633886960198017777692)) (node (node (lf 12013887651) (lf 7969687068957837836296) (lf 12013887651) (lf 12013887651)) (lf 6375989323) (lf 3260681) (lf 1008900881242652716))) (node (node (node (lf 9463472261) (lf 864791190724673590) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 7969759128750899150860) (lf 1450033) (lf 1450033)) (lf 122059885199514) (lf 3416479)) (node (node (lf 10805715085) (lf 8486457142587358347328) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956087) (lf 7969759141945038684196) (lf 69823350956087) (lf 69823350956087)) (lf 9076870068535266164902) (lf 117657073008712)) (node (node (lf 87971467575444) (lf 9371981933915436531796) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217785703672605851654) (lf 8781541988576371720240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811091) (lf 8265006121918684200988)) (node (node (lf 3691372583) (lf 6272640657369000624136) (lf 3691372583) (lf 3691372583)) (lf 62128917192777) (lf 3244331) (lf 8264979113515059462196))) (node (node (node (lf 1368199) (lf 954863183272247350) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 8781388851895389683734) (lf 3959857203) (lf 3959857203)) (lf 17114587343) (lf 1144000076588236828)) (node (node (lf 12013723795) (lf 963882476215304264) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866543) (lf 8560054953404329705510) (lf 140200551866543) (lf 140200551866543)) (lf 61030076604459) (lf 1035944471588290644)) (node (node (lf 14966595743) (lf 8855491120846208843872) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 8191264204709729747014) (lf 57729796874309) (lf 57729796874309)) (lf 7986667575) (lf 8486457122796149047324)) (node (node (lf 303113) (lf 8560054936911655288840) (lf 303113) (lf 303113)) (lf 1745107) (lf 3547567) (lf 1053941275965325364))) (node (node (node (lf 81000833945388945089052676) (lf 8855491097756464660534) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228309031) (lf 7453340372176197894166) (lf 4228309031) (lf 4228309031)) (lf 123709555343520) (lf 1035926879402246196)) (node (node (lf 7822230220957683957892) (lf 1080990361923141704) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953567408) (lf 8781505954281794551846) (lf 12953567408) (lf 12953567408)) (lf 62129856929895) (lf 1080987064931844192)) (node (node (lf 12953329821) (lf 7674512142180183867400) (lf 12953329821) (lf 12953329821)) (lf 8634004080183119200394) (lf 2089087) (lf 8633886968994110799916)) (node (node (lf 26941055131685) (lf 7969876220142187741192) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215151174) (lf 3490135) (lf 8265105214304626065460)))) (node (node (node (node (lf 1597575) (lf 9372026952319524274228) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 8781695088973470040072) (lf 4228243495) (lf 4228243495)) (lf 15101272279) (lf 3441009)) (node (node (lf 1433759) (lf 954868679756546112) (lf 1433759) (lf 1433759)) (node (lf 1414164371814629402) (lf 7674593220167616217120) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61029808136231) (lf 105562176553024)) (node (node (lf 118757994430600) (lf 9371909876321398472788) (lf 118757994430600) (lf 118757994430600)) (node (lf 55530505183301) (lf 8781623047872106397734) (lf 55530505183301) (lf 55530505183301)) (lf 1657386792259289136) (lf 7084369465202851627036)) (node (node (lf 3557138469) (lf 7305631303900850290696) (lf 3557138469) (lf 3557138469)) (lf 14966989007) (lf 3211535) (lf 6863008549512073887796))) (node (node (node (lf 10000375941) (lf 918834384642572342) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607919) (lf 8560036929110215540756) (lf 132504104607919) (lf 132504104607919)) (lf 696397) (lf 3441023)) (node (node (lf 11879456905) (lf 8265105220901695832128) (lf 11879456905) (lf 11879456905)) (node (lf 106115691405495) (lf 7969849213937586257956) (lf 106115691405495) (lf 106115691405495)) (lf 57731273498697) (lf 126452897726536)) (node (node (lf 2214846491) (lf 1008923970986836054) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575395639430) (lf 7969876249829001691198) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023635) (lf 1008892084880998428)) (node (node (lf 127005875364007) (lf 7305658325498614562824) (lf 127005875364007) (lf 127005875364007)) (lf 132505178595533) (lf 3457325) (lf 8265006135112823734324))) (node (node (node (lf 79174032212100) (lf 9371900852629469298742) (lf 79174032212100) (lf 79174032212100)) (node (lf 12148170915) (lf 7231871356900223533078) (lf 12148170915) (lf 12148170915)) (lf 6510338129) (lf 1008900883859898412)) (node (node (lf 1220629) (lf 116554944118856) (lf 1220629) (lf 1220629)) (node (lf 9371810785588751548590) (lf 7674638259462424887334) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15772246187) (lf 1144030862645379156)) (node (node (lf 12819095703) (lf 1080992560946430052) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 8781587036667273412678) (lf 48933703852041) (lf 48933703852041)) (lf 2023607) (lf 8265105201110486532124)) (node (node (lf 860169) (lf 7674638242969750470664) (lf 860169) (lf 860169)) (lf 14430134467) (lf 3260743) (lf 8265060178308352278580))) (node (node (node (lf 6346382602072256233604) (lf 8265006138411358617658) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015642841255) (lf 8560145016600784257046) (lf 105015642841255) (lf 105015642841255)) (lf 7181492323) (lf 1080962875676033076)) (node (node (lf 14429905047) (lf 8265096220299510841420) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 7969876236634862157862) (lf 1597507) (lf 1597507)) (lf 140203907735783) (lf 1144046255808168048)) (node (node (lf 123708011454621) (lf 6493929528659879837704) (lf 123708011454621) (lf 123708011454621)) (lf 44535388872717) (lf 1720444884563509310) (lf 7527091331768779194412)) (node (node (lf 1351106279510458404) (lf 7453376393276635529224) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 119311441649815) (lf 3424613) (lf 8855401024664405458996))))) (node (node (node (node (node (lf 548869) (lf 8855446060660679245876) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 8781541966586139164680) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061472918) (lf 3408231)) (node (node (lf 1187979) (lf 8265060181606887161914) (lf 1187979) (lf 1187979)) (node (lf 1107989974220161174) (lf 8191246163922941165590) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15772442787) (lf 954863185621057590)) (node (node (lf 10805764233) (lf 9371900864724097204300) (lf 10805764233) (lf 10805764233)) (node (lf 13624713411) (lf 7969885243834116915238) (lf 13624713411) (lf 13624713411)) (lf 140203773452495) (lf 774704904525938716)) (node (node (lf 1335331) (lf 7674521149379438624776) (lf 1335331) (lf 1335331)) (lf 936861435992506508) (lf 140204243140798) (lf 8265006130714777223212))) (node (node (node (lf 1597587) (lf 8264979114614571089974) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 6494001588452941152268) (lf 16040468655) (lf 16040468655)) (lf 1843417) (lf 3424627)) (node (node (lf 1140957193) (lf 1080969471201968192) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454634) (lf 8560181050895361425440) (lf 104466155454634) (lf 104466155454634)) (lf 131407277777123) (lf 1035933476472012864)) (node (node (lf 6862900449933387776138) (lf 9371954912317672259668) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 954875284410613892) (lf 7674728333653995716650) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507191877809) (lf 8486322014807327686684)) (node (node (lf 99517413499013) (lf 6493992579054663139336) (lf 99517413499013) (lf 99517413499013)) (lf 14966972615) (lf 3227925) (lf 819754094939258932))) (node (node (node (lf 13221798021) (lf 1035927976699035702) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880044) (lf 8191048005539336503318) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15101321431) (lf 837755301926486044)) (node (node (lf 1543675923) (lf 8486511185782886891584) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372703) (lf 7674737337554715590692) (lf 106115691372703) (lf 106115691372703)) (lf 62129454227529) (lf 1080976070084001868)) (node (node (lf 6375596059) (lf 1035951066443448416) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 8560181070686570725444) (lf 40136939708425) (lf 40136939708425)) (lf 135255098540210) (lf 918820092602056732)) (node (node (lf 8486322024707295297670) (lf 8560036922513145774088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1008921229322190992) (lf 3227961) (lf 9371810779537410097204))) (node (node (node (lf 1155211) (lf 9371909859828724056118) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 8191102048734865047574) (lf 1482805) (lf 1482805)) (lf 123710025179345) (lf 864790093561856052)) (node (node (lf 14295408787) (lf 1008923970718318664) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 7231979452087373643814) (lf 1581121) (lf 1581121)) (lf 1925325) (lf 1080981567373705302)) (node (node (lf 10625756967207516225552) (lf 7305541231908302716936) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175328513094792527882) (lf 8781650092559614853200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577650871) (lf 9371954881531346681884)) (node (node (lf 102816082649251) (lf 7305766411889671651336) (lf 102816082649251) (lf 102816082649251)) (lf 118761551708356) (lf 3342673) (lf 7896161325630509187124)))) (node (node (node (node (lf 1106053) (lf 1080962874132430900) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 8191291192222633558024) (lf 11611185293) (lf 11611185293)) (lf 48934106603593) (lf 3391851)) (node (node (lf 1695889) (lf 9371900854828492554298) (lf 1695889) (lf 1695889)) (node (lf 450613) (lf 7969741122048971030554) (lf 450613) (lf 450613)) (lf 13134550210374361710628) (lf 1008906381418037302)) (node (node (lf 14563942549) (lf 8634085144969901506636) (lf 14563942549) (lf 14563942549)) (node (lf 14161600707) (lf 8191264187117543702566) (lf 14161600707) (lf 14161600707)) (lf 9372026984762365821102) (lf 8264952078723155656732)) (node (node (lf 11476983971) (lf 8781325793804024987656) (lf 11476983971) (lf 11476983971)) (lf 6376005711) (lf 3482023) (lf 954857685714108460))) (node (node (node (lf 4630585349) (lf 7822284278442500816950) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 7969741114352389636108) (lf 12819226791) (lf 12819226791)) (lf 14899888282) (lf 3449251)) (node (node (lf 2214731785) (lf 7896161332227578953792) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 7969741127546529169444) (lf 1564735) (lf 1564735)) (lf 135805324288167) (lf 116557292929096)) (node (node (lf 18143888187405) (lf 1144030862041186388) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 7674728336952530599984) (lf 1630279) (lf 1630279)) (lf 132506789224625) (lf 8264979100320919928860)) (node (node (lf 98967120789636) (lf 7969732104954111623176) (lf 98967120789636) (lf 98967120789636)) (lf 53331750395977) (lf 3211553) (lf 9371765743541136310324))) (node (node (node (lf 581639) (lf 918834386253217846) (lf 581639) (lf 581639)) (node (lf 1080969475564863632) (lf 7231862349700968775702) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 14967038159) (lf 1008892087498440732)) (node (node (lf 10134659219) (lf 9371981922920320254016) (lf 10134659219) (lf 10134659219)) (node (lf 105015911309487) (lf 6494019617145101828134) (lf 105015911309487) (lf 105015911309487)) (lf 16175145191) (lf 1008922874092453972)) (node (node (lf 10805829787) (lf 8634112177562782056544) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 8191327254005001420868) (lf 48933166964745) (lf 48933166964745)) (lf 8523800631) (lf 7896161312436369653788)) (node (node (lf 319497) (lf 7305676339897124077576) (lf 319497) (lf 319497)) (lf 1728595) (lf 3522875) (lf 1008905279020531764))) (node (node (node (lf 1155085) (lf 8855446061760190873654) (lf 1155085) (lf 1155085)) (node (lf 12148162708) (lf 8560081966206000955414) (lf 12148162708) (lf 12148162708)) (lf 123709958062288) (lf 963869285632622644)) (node (node (lf 12147925125) (lf 1080987063388209224) (lf 12147925125) (lf 12147925125)) (node (lf 1441187619047604256) (lf 7969849215037097885734) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1679533) (lf 1035951068658057312)) (node (node (lf 12953329823) (lf 8559919828922833928200) (lf 12953329823) (lf 12953329823)) (lf 13893198019) (lf 2015448) (lf 7822230229749414133804)) (node (node (lf 8633913990596238000266) (lf 7305793433487435923464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 52232775721031) (lf 3359063) (lf 8634031088580233429044)))) (node (node (node (node (lf 1597573) (lf 9371981916323250487348) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 8560262102494514708488) (lf 3154468903) (lf 3154468903)) (lf 14564384981) (lf 3285391)) (node (node (lf 1302663) (lf 8855446063959214129210) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 7674584212968361459744) (lf 1531963) (lf 1531963)) (lf 61029942616135) (lf 1144014369970962486)) (node (node (lf 118757994446996) (lf 1080976068271964236) (lf 118757994446996) (lf 118757994446996)) (node (lf 8338874188302428700867) (lf 8560226090190170095654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792662138960) (lf 8855247889082935050268)) (node (node (lf 15235113123) (lf 8559982879317617229832) (lf 15235113123) (lf 15235113123)) (lf 6375989319) (lf 3195149) (lf 8486511174787770613804))) (node (node (node (lf 10000343173) (lf 8486367065097252634678) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 7969786150348663422988) (lf 7583703085) (lf 7583703085)) (lf 794709) (lf 3359103)) (node (node (lf 11879456909) (lf 8634031095177303195712) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705591) (lf 7969786163542802956324) (lf 69823216705591) (lf 69823216705591)) (lf 9076870067985174806694) (lf 123154362794056)) (node (node (lf 87971467575436) (lf 8855491114249139077204) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768159698950) (lf 8781623053369664536624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 679987) (lf 9371810766343270563868)) (node (node (lf 6912663591) (lf 6494001586253917896712) (lf 6912663591) (lf 6912663591)) (lf 101553310987325458780586000) (lf 3375405) (lf 864790089333997620))) (node (node (node (lf 1630343) (lf 8486457137089800208438) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 6272640665065582018582) (lf 3959873587) (lf 3959873587)) (lf 17114587295) (lf 954857688062918700)) (node (node (lf 14161207443) (lf 1008918473160097864) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866527) (lf 7231916401692590342182) (lf 140200551866527) (lf 140200551866527)) (lf 1630363545429098570) (lf 1053958870097805396)) (node (node (lf 10671579287) (lf 9371999954911015813216) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 7969930297422576746566) (lf 44535120437257) (lf 44535120437257)) (lf 2089207) (lf 8634031075386093895708)) (node (node (lf 860197) (lf 7231916385199915925512) (lf 860197) (lf 860197)) (lf 14295916739) (lf 3162439) (lf 1080962874132201524))) (node (node (node (lf 81000834017446539126980612) (lf 9372026953419035902006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309015) (lf 7674701301061115166742) (lf 4228309015) (lf 4228309015)) (lf 1859683) (lf 1035926879670681652)) (node (node (lf 10256632915856606773254) (lf 1144040757645852744) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953567392) (lf 7305793449980110340134) (lf 12953567392) (lf 12953567392)) (lf 69826572574827) (lf 1144037459715145824)) (node (node (lf 15100813469) (lf 8559955857719852957704) (lf 15100813469) (lf 15100813469)) (lf 44535388921925) (lf 69826438225983) (lf 9371756731943835041836)) (node (node (lf 26941055131661) (lf 8191237149027105013768) (lf 26941055131661) (lf 26941055131661)) (lf 103367511432038939215151126) (lf 3514795) (lf 963869283015376948)))) (node (node (node (node (lf 1204363) (lf 7084387493895012302902) (lf 1204363) (lf 1204363)) (node (lf 7449600047) (lf 6124994649384040972300) (lf 7449600047) (lf 7449600047)) (lf 1777879) (lf 3457393)) (node (node (lf 1695903) (lf 963875879145504832) (lf 1695903) (lf 1695903)) (node (lf 1414162721943142426) (lf 7969741125347505913888) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 108203214782563847118798918) (lf 954868683179196480)) (node (node (lf 1269787) (lf 1008922871475208276) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 8560289140584953397286) (lf 55531042054213) (lf 55531042054213)) (lf 16175194345) (lf 7527091322972686172188)) (node (node (lf 6778363941) (lf 7674566185375712411656) (lf 6778363941) (lf 6778363941)) (lf 16040730831) (lf 3244303) (lf 7084369478396991160372))) (node (node (node (lf 11074117765) (lf 954863182198407222) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766673) (lf 7305793440084505690132) (lf 106114751766673) (lf 106114751766673)) (lf 696349) (lf 3473791)) (node (node (lf 14026940553) (lf 963875880085143616) (lf 14026940553) (lf 14026940553)) (node (lf 106115691405487) (lf 8560145024297365651492) (lf 106115691405487) (lf 106115691405487)) (lf 7047274597) (lf 139647037456456)) (node (node (lf 2214846487) (lf 8634085150467459645526) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575865442438) (lf 7969885257028256448574) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2023603) (lf 1080949679992668188)) (node (node (lf 819750800901554310) (lf 7453232278088559411208) (lf 819750800901554310) (lf 819750800901554310)) (lf 132506252353741) (lf 3522861) (lf 864790091213045812))) (node (node (node (lf 106507) (lf 963870382527004726) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 7305658333195195957270) (lf 12148170899) (lf 12148170899)) (lf 6510338081) (lf 1035922481624170540)) (node (node (lf 46732801187861) (lf 1035944469373550664) (lf 46732801187861) (lf 46732801187861)) (node (lf 9371810785588751548574) (lf 7969786164642314584102) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 131407411962059) (lf 1144030862913814612)) (node (node (lf 14966579351) (lf 1144046255204073572) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 8191327255104513048646) (lf 57729796874249) (lf 57729796874249)) (lf 17114783975) (lf 1008892085149630492)) (node (node (lf 1400875) (lf 7969786148149640167432) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 3342663) (lf 8486421107193269551156))) (node (node (node (lf 7527046280383705464964) (lf 8486367067296275890234) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841239) (lf 8781505945485701529622) (lf 105015642841239) (lf 105015642841239)) (lf 15772475619) (lf 1144013270459334708)) (node (node (lf 7896026205551422750854) (lf 954875277900152908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 8191237165519779430438) (lf 4765294659) (lf 4765294659)) (lf 140203907735759) (lf 6641602571436743295004)) (node (node (lf 12953329809) (lf 7010438362724686807048) (lf 12953329809) (lf 12953329809)) (lf 114912724082885) (lf 1720444884026638398) (lf 7822239236948668891180)) (node (node (lf 1351106279510458380) (lf 7674737322161552801800) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 9076798002144061571270) (lf 3457381) (lf 9371909858729212428340))))) (node (node (node (node (node (lf 155659) (lf 9371954894725486215220) (lf 155659) (lf 155659)) (node (lf 11611234469) (lf 7674755336560062316552) (lf 11611234469) (lf 11611234469)) (lf 9076798001593970114710) (lf 3424615)) (node (node (lf 1187975) (lf 8265096210403906191418) (lf 1187975) (lf 1187975)) (node (lf 1107986125593821334) (lf 8191291199919214952470) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1053968771877191842) (lf 954863185889493046)) (node (node (lf 14563942551) (lf 8265105227498765598796) (lf 14563942551) (lf 14563942551)) (node (lf 14161584323) (lf 8191246172719034187814) (lf 14161584323) (lf 14161584323)) (lf 9372026984762366017742) (lf 6715425576528734748700)) (node (node (lf 2886000675) (lf 7969669054559328321544) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 140203706269886) (lf 954857684640268332))) (node (node (node (lf 1597603) (lf 8486340043499488362550) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 7010510422517748121612) (lf 11745452199) (lf 11745452199)) (lf 14967005339) (lf 3506547)) (node (node (lf 2214731789) (lf 1144019866924679232) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454618) (lf 6494001601647080685604) (lf 104466155454618) (lf 104466155454618)) (lf 135805726957799) (lf 1080969472745799744)) (node (node (lf 18143888236565) (lf 1035944469373681748) (lf 18143888236565) (lf 18143888236565)) (node (lf 112163408068740) (lf 7674737340853250474026) (lf 112163408068740) (lf 112163408068740)) (lf 16175145169) (lf 9371765730346996776988)) (node (node (lf 810742502000967812) (lf 7231862342004387381256) (lf 810742502000967812) (lf 810742502000967812)) (lf 16040714439) (lf 3227927) (lf 8486322028001467220020))) (node (node (node (lf 73735) (lf 1144014369366540342) (lf 73735) (lf 73735)) (node (lf 1080961229026328720) (lf 8560009908611962896406) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101321423) (lf 85770967253020)) (node (node (lf 1812111379) (lf 8634085138372831739968) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117047) (lf 8560181053094384680996) (lf 140200686117047) (lf 140200686117047)) (lf 7584161893) (lf 963886877550231636)) (node (node (lf 4228112407) (lf 1053965465221365856) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 7969930296323065118788) (lf 48933703852103) (lf 48933703852103)) (lf 2023543) (lf 8486421093999130017820)) (node (node (lf 3288653861) (lf 8781397851398063046664) (lf 3288653861) (lf 3288653861)) (lf 1080978823360118928) (lf 3359035) (lf 918833285130944564))) (node (node (node (lf 1269899) (lf 1008906378800791606) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 8560036930209727168534) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123710025179297) (lf 98965106786356)) (node (node (lf 10537312389) (lf 123152013983816) (lf 10537312389) (lf 10537312389)) (node (lf 4362592305) (lf 7305766428382346068006) (lf 4362592305) (lf 4362592305)) (lf 1925293) (lf 1144031962157006934)) (node (node (lf 10805829789) (lf 7453115184498247565320) (lf 10805829789) (lf 10805829789)) (node (lf 13893214411) (lf 8781695136252470034526) (lf 13893214411) (lf 13893214411)) (lf 16577798361) (lf 6715425585324827770924)) (node (node (lf 129205167022243) (lf 7674701293364533772296) (lf 129205167022243) (lf 129205167022243)) (lf 118761551708308) (lf 3375445) (lf 8265096207105371308084)))) (node (node (node (node (lf 1138821) (lf 1144013269855141940) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 8560226073697495678984) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332287348809) (lf 3441003)) (node (node (lf 1302667) (lf 8265105217603160948794) (lf 1302667) (lf 1302667)) (node (lf 532535) (lf 8560036932408750424090) (lf 532535) (lf 532535)) (lf 1603336999258325028) (lf 100064618643510)) (node (node (lf 14563844233) (lf 8855446073854818779212) (lf 14563844233) (lf 14563844233)) (node (lf 15235342531) (lf 8560199068592405823526) (lf 15235342531) (lf 15235342531)) (lf 9372026984762097385646) (lf 810733701544968220)) (node (node (lf 12013854883) (lf 6125012661583527231496) (lf 12013854883) (lf 12013854883)) (lf 7449747535) (lf 3178761) (lf 8634031084182186917932))) (node (node (node (lf 1409392645) (lf 7896071254737473241142) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 8560036924712169029644) (lf 16040452263) (lf 16040452263)) (lf 14899822746) (lf 3187075)) (node (node (lf 5435957257) (lf 8265096213702441074752) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244535) (lf 8191102056431446442020) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266394310) (lf 116557561364552)) (node (node (lf 88521223397525) (lf 8634112170965712289876) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 7674737344151785357360) (lf 56630687899719) (lf 56630687899719)) (lf 1085498367650955440) (lf 9371783744745506291740)) (node (node (lf 810742502000967812) (lf 8560027915313891016712) (lf 810742502000967812) (lf 810742502000967812)) (lf 62127843418185) (lf 3244321) (lf 7822257255745224917044))) (node (node (node (lf 1122439) (lf 7896161326730020814902) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 7674584207470803320854) (lf 1466419) (lf 1466419)) (lf 17114587351) (lf 1008892087766876188)) (node (node (lf 10403094675) (lf 9372026958916594040896) (lf 10403094675) (lf 10403094675)) (node (lf 105015911309471) (lf 7010528451209908797478) (lf 105015911309471) (lf 105015911309471)) (lf 16108036326) (lf 116557293060180)) (node (node (lf 10805829783) (lf 8855473106447699329120) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 8781623064364780814404) (lf 57729259986953) (lf 57729259986953)) (lf 7986798679) (lf 8265096193911231774748)) (node (node (lf 860199) (lf 7674611221371986198536) (lf 860199) (lf 860199)) (lf 5839167571) (lf 3244351) (lf 98962757976116))) (node (node (node (lf 42334217805837) (lf 9371954895824997842998) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517749035156) (lf 8781442895090918227990) (lf 99517749035156) (lf 99517749035156)) (lf 123709958062240) (lf 1008905281637974068)) (node (node (lf 14295408773) (lf 1144037459110920264) (lf 14295408773) (lf 14295408773)) (node (lf 106115691323553) (lf 8191210143922015158310) (lf 106115691323553) (lf 106115691323553)) (lf 131957100478636) (lf 1053965467167572064)) (node (node (lf 15100813471) (lf 7231790284410349322248) (lf 15100813471) (lf 15100813471)) (lf 15772278987) (lf 16510681304) (lf 7896017206044386557996)) (node (node (lf 8633913991695749628042) (lf 7453367386077380771848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 48934106488855) (lf 3408215) (lf 8855392017465150701620)))) (node (node (node (node (lf 1204359) (lf 8855491096656953032756) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 8781623031379431981064) (lf 4228243499) (lf 4228243499)) (lf 14564384981) (lf 3375473)) (node (node (lf 1433735) (lf 9371981919621785370682) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 8191093047033168429088) (lf 34638576050203) (lf 34638576050203)) (lf 61029942616103) (lf 954865384912748602)) (node (node (lf 118757323341960) (lf 8486466160781729382484) (lf 118757323341960) (lf 118757323341960)) (node (lf 1613893) (lf 8191327237512327004198) (lf 1613893) (lf 1613893)) (lf 1657386792662138928) (lf 9371756723147742019612)) (node (node (lf 8338730055520019054755) (lf 6125039683181291503624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448523) (lf 3244301) (lf 8634085127377715462188))) (node (node (node (lf 11074084997) (lf 8633941017687197483062) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 7674728317161321299980) (lf 62126769446957) (lf 62126769446957)) (lf 794701) (lf 3383707)) (node (node (lf 14026940557) (lf 8855392024062220468288) (lf 14026940557) (lf 14026940557)) (node (lf 96111964126363120197550110) (lf 8560081973902582349860) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1908841) (lf 123154631229512)) (node (node (lf 86321998758028) (lf 9371999948313946046548) (lf 86321998758028) (lf 86321998758028)) (node (lf 963883583311200390) (lf 8560289146082511536176) (lf 963883583311200390) (lf 963883583311200390)) (lf 1666396739890462770) (lf 918820090991411228)) (node (node (lf 88859811120685952352403462) (lf 7010510420318724866056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 101553901350691461298487312) (lf 3391789) (lf 7822284277342989189172))) (node (node (node (lf 1122313) (lf 8634031089679745056822) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 6494001593950499291158) (lf 12282405043) (lf 12282405043)) (lf 9371954918370892693662) (lf 954857688331354156)) (node (node (lf 12013756563) (lf 1035940071326974024) (lf 12013756563) (lf 12013756563)) (node (lf 140200551833759) (lf 7305703377987562766374) (lf 140200551833759) (lf 140200551833759)) (lf 1630363545429098538) (lf 1053958870366240852)) (node (node (lf 12819095707) (lf 9372026976508780085344) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 8191291226307494019142) (lf 48933166948361) (lf 48933166948361)) (lf 2023655) (lf 8855392004271011168284)) (node (node (lf 401417) (lf 7305703361494888349704) (lf 401417) (lf 401417)) (lf 14295916691) (lf 3211591) (lf 1144013269854912564))) (node (node (node (lf 112710479126669) (lf 7822284280641524072506) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691307031) (lf 7969849206241004863510) (lf 3691307031) (lf 3691307031)) (lf 6913040483) (lf 1053941277911760948)) (node (node (lf 10256777031044682629126) (lf 1144042956669141064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115624206496) (lf 7453367402570055188518) (lf 106115624206496) (lf 106115624206496)) (lf 69826572574823) (lf 126452897726564)) (node (node (lf 106113677893777) (lf 6124994647185017716744) (lf 106113677893777) (lf 106113677893777)) (lf 44535388921869) (lf 1720444884563640414) (lf 7084369473998944649260)) (node (node (lf 24741897609229) (lf 8560172030501967134728) (lf 24741897609229) (lf 24741897609229)) (lf 122610110881991) (lf 3375461) (lf 8486466143189543338036)))) (node (node (node (node (lf 1335435) (lf 837769591081353270) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 7231799293808627335180) (lf 11879702699) (lf 11879702699)) (lf 15101272277) (lf 3482023)) (node (node (lf 1695919) (lf 1008911876090298432) (lf 1695919) (lf 1695919)) (node (lf 105015911276715) (lf 8560036935707285307424) (lf 105015911276715) (lf 105015911276715)) (lf 108203214782563847118798886) (lf 963875882433953856)) (node (node (lf 10671595675) (lf 8486511196778003169364) (lf 10671595675) (lf 10671595675)) (node (lf 117111747289283) (lf 8781650069469870669862) (lf 117111747289283) (lf 117111747289283)) (lf 16175194289) (lf 7822239228152575868956)) (node (node (lf 6778429477) (lf 7969714090555602108424) (lf 6778429477) (lf 6778429477)) (lf 13893198023) (lf 3260687) (lf 819754093060210740))) (node (node (node (lf 13221601413) (lf 963870381587365942) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 7969885233938512265236) (lf 132504104607917) (lf 132504104607917)) (lf 630813) (lf 3506559)) (node (node (lf 11879587985) (lf 8855401031261475225664) (lf 11879587985) (lf 11879587985)) (node (lf 106115691405471) (lf 7305793448880598712356) (lf 106115691405471) (lf 106115691405471)) (lf 62129454243913) (lf 954875280517398604)) (node (node (lf 6375612447) (lf 9371954913417183887446) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 8560181067388035842110) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 7822338307344378200092)) (node (node (lf 1035923583015338118) (lf 7674593206973476683784) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 123709085556881) (lf 3375413) (lf 8486367063997741006900))) (node (node (node (lf 221195) (lf 8486466144289054965814) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 7453232285785140805654) (lf 12550856883) (lf 12550856883)) (lf 53332690018385) (lf 1053936880133685292)) (node (node (lf 10182836931262867980292) (lf 1053958868151468104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9371810785588751483038) (lf 8191147093527231856678) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407411765419) (lf 1008923973335646294)) (node (node (lf 14966841503) (lf 6124949611188743929864) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485877828) (lf 8560289158177139441734) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 17114783959) (lf 8486511165991677591580)) (node (node (lf 58827831877675) (lf 8560081958509419560968) (lf 58827831877675) (lf 58827831877675)) (lf 1728659) (lf 3490121) (lf 8633995059783214399540))) (node (node (node (lf 7527046286980775231620) (lf 954865381221662778) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322647) (lf 7305793441184017317910) (lf 135802505322647) (lf 135802505322647)) (lf 15504007363) (lf 864791193073483830)) (node (node (lf 10805764245) (lf 8486457149184428113996) (lf 10805764245) (lf 10805764245)) (node (lf 5033730115) (lf 8560172046994641551398) (lf 5033730115) (lf 5033730115)) (lf 140203907735727) (lf 7527046286976412385308)) (node (node (lf 15101075617) (lf 7231799291609604079624) (lf 15101075617) (lf 15101075617)) (lf 13758980293) (lf 140203773386943) (lf 8264961094718503436332)) (node (node (lf 1351104630041640972) (lf 7969885227341442498568) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8191327264458147414166) (lf 3506533) (lf 1008905279289163828))))) (node (node (node (node (node (lf 548875) (lf 1035926877187637300) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 8560199052099731406856) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3457383)) (node (node (lf 1302673) (lf 954865382295502906) (lf 1302673) (lf 1302673)) (node (lf 1107989974220062870) (lf 8191327228716233981974) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1603338648727339076) (lf 963870384875814966)) (node (node (lf 14563860617) (lf 1008918473428697164) (lf 14563860617) (lf 14563860617)) (node (lf 15235326147) (lf 8560181054193896308774) (lf 15235326147) (lf 15235326147)) (lf 9372026984762366017710) (lf 810733699665920028)) (node (node (lf 11208532131) (lf 8191029983444245594120) (lf 11208532131) (lf 11208532131)) (lf 5436465227) (lf 1148553160883421374) (lf 1008900880974020652))) (node (node (node (lf 7158066364012550996100) (lf 8855274924974350483510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 7231871351402665394188) (lf 12819226795) (lf 12819226795)) (lf 14161633435) (lf 3539315)) (node (node (lf 3288473613) (lf 7822338327135587500096) (lf 3288473613) (lf 3288473613)) (node (lf 104466155389082) (lf 7010510435711887654948) (lf 104466155389082) (lf 104466155389082)) (lf 131407277777095) (lf 1144019867529101376)) (node (node (lf 18143888236557) (lf 1053958868151599188) (lf 18143888236557) (lf 18143888236557)) (node (lf 116561454579844) (lf 7969849220534656024624) (lf 116561454579844) (lf 116561454579844)) (lf 16175145137) (lf 7084387479601361141788)) (node (node (lf 98967590576290) (lf 7305649318299359805448) (lf 98967590576290) (lf 98967590576290)) (lf 16040845519) (lf 3277079) (lf 8633895980591412068404))) (node (node (node (lf 188423) (lf 7822338321638029361206) (lf 188423) (lf 188423)) (node (lf 8855301943827497320592) (lf 6125057705276382412822) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 17114603743) (lf 954848891969896476)) (node (node (lf 5570207763) (lf 8855446067257749012544) (lf 5570207763) (lf 5570207763)) (node (lf 140200686117039) (lf 8191291207615796346916) (lf 140200686117039) (lf 140200686117039)) (lf 7047258185) (lf 963886877818667092)) (node (node (lf 6375596055) (lf 1080987063388242016) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 8191291225207982391364) (lf 57729796874311) (lf 57729796874311)) (lf 8523800679) (lf 8633995046589074866204)) (node (node (lf 319525) (lf 6494019600652427411464) (lf 319525) (lf 319525)) (lf 1080987069898670224) (lf 3440955) (lf 954862082686779444))) (node (node (node (lf 1400971) (lf 8486511180285328752694) (lf 1400971) (lf 1400971)) (node (lf 99517816152213) (lf 8781397859094644441110) (lf 99517816152213) (lf 99517816152213)) (lf 123710025113761) (lf 954862086109429812)) (node (node (lf 12147990677) (lf 1035951066443415624) (lf 12147990677) (lf 12147990677)) (node (lf 4362592289) (lf 7453340380972290916390) (lf 4362592289) (lf 4362592289)) (lf 1974477) (lf 123154362826848)) (node (node (lf 106113677910173) (lf 7674476113383164837896) (lf 106113677910173) (lf 106113677910173)) (lf 13758980291) (lf 16510681304) (lf 7084360466799689891884)) (node (node (lf 6862972516324592599178) (lf 7969849198544423469064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 118761551593620) (lf 3473749) (lf 954862083760619572)))) (node (node (node (node (lf 1204357) (lf 8634112153373526245428) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 8781587002582412951560) (lf 3288719403) (lf 3288719403)) (lf 53332287332425) (lf 3457387)) (node (node (lf 1433739) (lf 9371909862027747311674) (lf 1433739) (lf 1433739)) (node (lf 532533) (lf 8191210137324945391642) (lf 532533) (lf 532533)) (lf 1603338648727093284) (lf 1035927978913873974)) (node (node (lf 14563942537) (lf 9371954907919625748556) (lf 14563942537) (lf 14563942537)) (node (lf 14161633475) (lf 7969930279830390702118) (lf 14161633475) (lf 14161633475)) (lf 9372022478413690945710) (lf 8486313007608072929308)) (node (node (lf 15235080355) (lf 7674539163777948139528) (lf 15235080355) (lf 15235080355)) (lf 5302214727) (lf 3227913) (lf 9371900847131911159852))) (node (node (node (lf 4630618117) (lf 8265006136212335362102) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 7453250294686092181516) (lf 16040583343) (lf 16040583343)) (lf 14094516378) (lf 3219847)) (node (node (lf 9731940489) (lf 954868680830386240) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 8560036937906308562980) (lf 69823350956091) (lf 69823350956091)) (lf 8781695141208057757862) (lf 117656804573256)) (node (node (lf 88521223348365) (lf 8855473099850629562452) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 8560181059691454447664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974947) (lf 7822284264148849655836)) (node (node (lf 98967590576260) (lf 8781388844198808289288) (lf 98967590576260) (lf 98967590576260)) (lf 62128917192781) (lf 3227943) (lf 7896044232040197341236))) (node (node (node (lf 1237127) (lf 8265096208204882935862) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 8560027923010472411158) (lf 3691421747) (lf 3691421747)) (lf 14967038111) (lf 1053928084040663068)) (node (node (lf 10403111059) (lf 954875276826345544) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866551) (lf 7305676356389798494246) (lf 140200551866551) (lf 140200551866551)) (lf 1925227) (lf 116557561495636)) (node (node (lf 12819112095) (lf 9371981940512506298464) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 7674755370644922777670) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 954848889621086236)) (node (node (lf 401445) (lf 7969759126551875895304) (lf 401445) (lf 401445)) (lf 14430150867) (lf 3522881) (lf 1035926877187407924))) (node (node (node (lf 80999653353768227677749252) (lf 9371981917422762115126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148048020) (lf 7305766419586253045782) (lf 12148048020) (lf 12148048020)) (lf 123709957996704) (lf 98965107015732)) (node (node (lf 14295670933) (lf 1053968763756265544) (lf 14295670933) (lf 14295670933)) (node (lf 106115624206496) (lf 8560145025396877279270) (lf 106115624206496) (lf 106115624206496)) (lf 1957999) (lf 1053965467436007520)) (node (node (lf 10805813393) (lf 7305577260705321746440) (lf 10805813393) (lf 10805813393)) (lf 15772246211) (lf 1900760) (lf 8264952087519248678956)) (node (node (lf 1417261) (lf 7674728314962298044424) (lf 1417261) (lf 1417261)) (lf 52232641372183) (lf 3424599) (lf 9371900851529957670964)))) (node (node (node (node (lf 1335431) (lf 9371999930721760002100) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 8560289124092278980616) (lf 7449468971) (lf 7449468971)) (lf 15101272279) (lf 3408241)) (node (node (lf 1695879) (lf 918839882200711232) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629418) (lf 7305658338692754096160) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 57731273252903) (lf 1008908580441292858)) (node (node (lf 118757994446984) (lf 8634040113371674230868) (lf 118757994446984) (lf 118757994446984)) (node (lf 46734412161093) (lf 8560262118987189125158) (lf 46734412161093) (lf 46734412161093)) (lf 13577312605488242360368) (lf 6863008536317934354460)) (node (node (lf 1351717) (lf 7231844327605877866504) (lf 1351717) (lf 1351717)) (lf 14027448519) (lf 3162383) (lf 9371954890327439704108))) (node (node (node (lf 13221568645) (lf 9371810780636921724982) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 8560181039900245147660) (lf 7583834161) (lf 7583834161)) (lf 794653) (lf 3408255)) (node (node (lf 10805715081) (lf 9371900858127027437632) (lf 10805715081) (lf 10805715081)) (node (lf 96114251527134608588390430) (lf 8781442902787499622436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 62129454243941) (lf 9060515912)) (node (node (lf 87971467526284) (lf 9372026969911710318676) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035941177349128326) (lf 7305793463174249873470) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023651) (lf 954848888547246108)) (node (node (lf 127005875298467) (lf 7231871349203642138632) (lf 127005875298467) (lf 127005875298467)) (lf 123709085573325) (lf 3440941) (lf 7896071253637961613364))) (node (node (node (lf 9740205138888510980100) (lf 8855392018564662329398) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550840499) (lf 7010510428015306260502) (lf 12550840499) (lf 12550840499)) (lf 1843297) (lf 963864887586111532)) (node (node (lf 14161240211) (lf 1008922871206674504) (lf 14161240211) (lf 14161240211)) (node (lf 7084410014100092207262) (lf 7453277330577507614758) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1630361895557480490) (lf 1080980467862077524)) (node (node (lf 14966579355) (lf 1053968763756265572) (lf 14966579355) (lf 14966579355)) (node (lf 57729259970569) (lf 8560226107782356140102) (lf 57729259970569) (lf 57729259970569)) (lf 2023639) (lf 9371900838335818137628)) (node (node (lf 860209) (lf 7453277314084833198088) (lf 860209) (lf 860209)) (lf 1761491) (lf 3227975) (lf 7822338320538517733428))) (node (node (node (lf 112710479093893) (lf 7896071256936496496698) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 8191210135125922136086) (lf 34638307581975) (lf 34638307581975)) (lf 7181475939) (lf 1053941278180196404)) (node (node (lf 10256777044239291965446) (lf 1144046255204073544) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953452704) (lf 7674728331454972461094) (lf 12953452704) (lf 12953452704)) (lf 69826438324327) (lf 131950455947364)) (node (node (lf 123705863938193) (lf 6272568599774962565128) (lf 123705863938193) (lf 123705863938193)) (lf 42336231399437) (lf 1720444884563640382) (lf 819749695013699628)) (node (node (lf 26941055082509) (lf 8781532959386884407304) (lf 26941055082509) (lf 26941055082509)) (lf 122610110881943) (lf 3391845) (lf 8634040095779488186420)))) (node (node (node (node (lf 1597579) (lf 7822257256844736544822) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 7305631306099873546252) (lf 11879702695) (lf 11879702695)) (lf 15101272277) (lf 3359091)) (node (node (lf 7600842271574581133446) (lf 105559827742784) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276699) (lf 7969786161343779700768) (lf 105015911276699) (lf 105015911276699)) (lf 108203214755541699262988326) (lf 1008911878707740736)) (node (node (lf 12550643867) (lf 8634085149367948017748) (lf 12550643867) (lf 12550643867)) (node (lf 117111747289221) (lf 8781695105466144456742) (lf 117111747289221) (lf 117111747289221)) (lf 132507192074449) (lf 7896026204447548293148)) (node (node (lf 55528894341157) (lf 8560009900915381501960) (lf 55528894341157) (lf 55528894341157)) (lf 14966972619) (lf 3326223) (lf 7896026217641687826484))) (node (node (node (lf 11074183301) (lf 1008906378532159542) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607889) (lf 6125012669280108625942) (lf 132504104607889) (lf 132504104607889)) (lf 1826911) (lf 3539327)) (node (node (lf 14027071633) (lf 9371909865326282195008) (lf 14027071633) (lf 14027071633)) (node (lf 140200686117051) (lf 7674728330355460833316) (lf 140200686117051) (lf 140200686117051)) (lf 7584161895) (lf 963882479772155980)) (node (node (lf 2080595991) (lf 1080981565830103126) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 7674737355146901635140) (lf 48933166964805) (lf 48933166964805)) (lf 1859763) (lf 7896125283639350624284)) (node (node (lf 1035927981061849222) (lf 7969741112153366380552) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 132506252353681) (lf 3473717) (lf 8633941016587685855284))) (node (node (node (lf 352267) (lf 8634040096878999814198) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 7674593214670058078230) (lf 12550824099) (lf 12550824099)) (lf 53332689952801) (lf 1144008872681259052)) (node (node (lf 10182981046450943836164) (lf 1080980466318344264) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9371810785588483047582) (lf 8560081975002093977638) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1071985919098699946) (lf 117656804687958)) (node (node (lf 1318945) (lf 6493884492663606050824) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 8781650087062056714310) (lf 1663051) (lf 1663051)) (lf 17114783927) (lf 8634085118581622439964)) (node (node (lf 90068884532267569981440010) (lf 8781442887394336833544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5704933397) (lf 3195211) (lf 8855355988668131672116))) (node (node (node (lf 647215) (lf 1008908577555415098) (lf 647215) (lf 647215)) (node (lf 855784546461073558) (lf 7674728322658879438870) (lf 855784546461073558) (lf 855784546461073558)) (lf 15504007331) (lf 100064618414134)) (node (node (lf 10134659209) (lf 8634031101774372962380) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 7453376409769309945894) (lf 5033746499) (lf 5033746499)) (lf 140203773485287) (lf 7822194192156302082076)) (node (node (lf 123708011454609) (lf 7305586267904576503816) (lf 123708011454609) (lf 123708011454609)) (lf 13758980237) (lf 140204243271902) (lf 8855256905078282829868)) (node (node (lf 1351106279510409228) (lf 8191246156226359771144) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 9076798002144061571222) (lf 3539301) (lf 8486511179185817124916))))))
set_option maxRecDepth 524288 in
private def p16909 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16720dac47d0ac2150a0c2c215030a09dc0da85af056d30060a980cf01f50fd61fa85d387460cea07bc13b0ba603da125c1550542089c16b4243849602241214bff857209741514bfd84420b82313c62705ed2fee211856e97cf05f45f346278c4e11c25fcc27314c12fde23a848897eb12745f9c6010be92efe23a8bbe97e3039c1354bef8a7609aa066c0cd02452fb6279857697d7089c16f4be9883a2f825f3c47108da0bdc31382f286532f8c1f143218642004c19440b5816a01ea5f2c5570ad52f8e29c856a97c30f441f24bdf8ac610121e7c3cf07c92f3e30485b295cf05e4179436986d210a2547c11f085529c61e8842882d305a42374a5d89fa13ec04f8169077e11ba0bbc4fd013d05a60bb8169013d290e11e82f69483095c15145d594e2297413a8ae689af11dc26b41a5801e06922ccc599093905260a4813f0ba905260a48a41028e2a3a0a4c145028205245214467817e119a2eac143028229da2c9c5930ba9180e0a880bf0c050cc60158343066216362c6805694e329745384b8188960f5c2144b6182a6033c0914b5181aa095c0914b4f817200de01b8b7088870f5c221842887ef03ec1fb8118890703340a5812d024501ce0d381a904b209aa017c0a9005e0de403940d78246035c214448189061202186c30d07160e4c5a7430d96c20e245a8430b861a0c2c2a1471789f615fa31ac25504d118c60278159013d18ae11185210489119e23381808c5314ac1e346278442057438b40dd82ba03722d1c2fb065d032e06580fa860b0c14193427d84fa09ec2a140dd845e2e02037c06f01ba16562d185948c4b094414b4623804a0c9229ac5cb0a69187616b822f0afd17c62f88624815f02bc5b8430786020c9a182c307060a150a03cc20b00f109fe13f853b050d100e0758402876702b41d9460582762f3a02bc04500ad01ce02d80728663012c198406f80b601ba197c04b065d0cce0258332836b01240da40f5808e03d207bc04701ed0d86030836080e3016c03841df80be077a1b1c06106c517e631586228be718ac30245ef8c5617ba2e8c62b0bf116d631885b48b8718a42e145a38c52168a2e7c5d10b9d172e2e885ca8b8317442e045bb8ba216ea2f8c5f30be117a62f985e88bbb17cc2ee460f8c3a183a303c61d0c0d17ee30e85fa8c3f18d430f46098c6a1822300c6350c0114d631385348c4b189429a461f8c3e14d22d4c0c9008e16a2112c067044901f6031807c80f7018c03d41bb80a206ea1b8c06906e1070e02881c2837f01440df41bd80a206f20e0c051038107b603381ec83cf019c0f341e980ce07a20f5c06703d50cde029833681f7013c07d407980c601e2091c06502450ce602983388677014c19d433580a60cd22b3c5550acd2e0e1848b8297bb02ec5dd4b6980a22da2240c481004d16e630e85b888d311a41e34bdb88aa2f661eb842e93af07244eb45af8b5e18a42e649d78396275a52ec27104e629725ebc06502ae1c5a5eac023001e0c9a5b9c03516e52f060c381a88e4f0d1c5e047178182180e1cc809e8b431c5c15887268b1b16842c645998c42180a040c0810bbe1662317c5d50bbf18bc2ef4bd380ce087404f4003808a000a2cec0810b3a03d2001c05700060cba1d9c353076523d627888f497a3022c1244bcf808a03d2310c6310c4214d22cbc0810b2e058a5e1c08704812ede0288bb680b301340198058840f018c05982071785178e0be84708b1316242f14bb7843e2eda31ec5f10be618f25e6c25105312f2e42a843310d12f262a484410af104be058812e8b1f18a42c745c58c6a17125e3c09b05c125061f789408b2718bc2c94bc596da17d25dfc4890a6a2efc2fa4bc3807601e22edc10305ed167e2ed8589810216242cf459b8b3602025e0c0810662166c2ebc6290bad03ce02380f2977700d45b8462d80d20e5404f45d38b3a0202079c0f30101169631485a48b3b1694314859a81e716742d380f2825f018c0978bba8b5705c417b45a9827e03ca2d0c62d0ba5165e2cb85a882c3058406e85ab0c5e16825dfc6350c3d2ef60bc846e8c1718dc0d7c6310c15069e0d38011035d165e3168596977700e403c4bb980a208ac5dbc18703750f261e485768c37014411581870379162e2c5861a976b00dc5b742db8172091216cc2db01320b620c7c17d05ed06360c6818f0a852ece2a98bb1884215aa5d7c0e717552eb62a6832d07e12eae12a826a975315642b54ba78aae106c2b54ba58a9615e25d1c0e71743095c1354415879e10545cfc0e907c92e7612b8b9b81de09aa5acc4f5065a2d62311c6230a692e662a98580972f132c5cac5550ad1159e2658566972717942f5c6350bd52e4615282a704be07a2242c4850a852e3e11f8239013d1216010802309092e3603a817702652e2e0ba80750265089611281e88c6715d41e4c5130c6618d430a43c18782022c1e44b89854a0aa4309c0670312089c0f445a78c26169a5c3c25704d12e160488097004d2e0e029839d06692e061d3809e96ff15542b64b7d8aa615aa5bdc399078d2de604c818096ef13345bac5550ad52dce0268059817201625b8c04d00b1100e07081a1004d0ff6201853907f92dbe02680bb00b117de31885f696db18d43194b6b87a60f540134b69831608940e1435d881a0eac1ae4b67846a07e21aec32d06b9) (q (ReplayFast.packedGroup 6 0x28461a48347142d1bd62ab85688c5318a40c2805300a2013c02686f514222a1c58a8b5b04ea0d245d4867e945315645424629830a014c028804f0dea0ff43148ac1160a28a45314629809e014c1fe804d039627fc31483450d5d0cc617d833095d3198c0ce86a09583014c028804d068a0d644dc4aa99552102420786ae95531acc20586dc950319f411b86908dab025c04985570da9297e34481b30dd518a6029804f009a28444c383ed13fd06160c2805300a2013c02686f507fa18a45088987138227fc13a83ed17521a1a514c3ed0d5d18a60c286f50ade025c042805103960754588862915b91bd604b80930ad62f9436ac55308a90f0e04b8085078e139c1e14497892e1a3a24ac097012a014c02884910a1a0a1c58d8b0509262c72143c28716ba12545af4287892e12645b2418588361b545148185012e024c028804d08aa1bd41438b11138214ac0ea8adc850f28a40c286d50126025c22a86f50922297c32c852b08420a1a52fc04d0396282a37ac491012e0254042805300a20f1c2868b1116aa12645b146d5945215940c2809701260214028804d0842106c22a86d50dea0f1c50581cb16211bd600c800b002e132c34786b90da21bd41938a85063606ac338819d15811b5604b808500a2013c00c800b0daa0f1c26586b90da21bd4193831b15f609d454046d580a2013c36a4a2988422a645148093030a025c20d8455150610842b4855514be2a9c1968a68954f10845394a8380a601440278a8304ea2c1254cc5590ad12a261008240950b01440278255050929ee18d868c830b154c029804d0032002c210841b0ad206142bf865914162d541938b47068629ca53bc05300a213041968b0694531a242198682830b154c2b48097010a30a40c24a1d865a1b6e18d8af2850f00640058327009a0a1c36d86d10dea0c6c0e481cb13a51b6e02686db093207240e589de8db7014c02681c903962752143c053009a1ae40e481cb13be12644ea41858aa60144027818517321b6c14382c5050a09545148a1c94e71aac21986b294d31bac21986d094bf1b7451ac4330d8917c62a685f1175928a6026800b002e071c0e581ab1351287651a8699051e199236dcb9900a60144026801900161b6c58089bd143a014402689bd0126013c146828b03aa074434c866515b22aa415f82ed02222a6407380cd040e1914544812714511b6e027804d04ea072c4c14287809a0064005867f0d06297c346832703960c6c4f741858aa615a42b88051009e15f414386db0cfe1a1c0c28a5e93cb0cb418d8b3e830b02540428053009e01340e481c7039627ec4c189e513b226a419681450c5614841008249139a0b8c0c24a5f8cfe28d60298051009a00640058b01137a28761a1832715ed1b6e02886db04e609d457446db80a2013c52f827114e51b5658882751509196604b80850cb11646028804f058a09fa001c5910bb20d2400146c784ba0a9235fc2fb067e0cba358c55f0b0106360c681ba8d2f0104192469586ca2e020bfc17f0d29136e1d084db06220dc234ac3bd08dd13e627c868b8ab615fa32fc31b08ee121a32ec55f058a160a32dc14f056d00e60998131007201ea32bc4770bea1824269465585e208c428a46518aa6193e26685688c9b174430c4643879610ba036c06d0c9e1a5c208864308761932327c4330c9b305434a464989a22b82320c273154d110e0be82f287d329ec1388a6680db110c03684110c920fa4320856b0d62193432e46418c82107421d86548c9b133c6098091011e02342aa85530cb6143c170865f09ee0acc53d827515e10fa632484111826023c046806707d21afc32781dd084615ac2a982e10ca20acc32643e98cae0fa40ee868b0d7f3094358c091011e01a403385370aaa154c60e468b982a10ec36a46578566305460c843b0db50fa63248c13011e023403383e90c9b2b3413a8a6887d33064170406d981e30540368c210c9901b61f484430c92304c031801f001a2f6434586570d8e15a43588c2b0d7e01b418b8323143a09d451346cb80d2019421643e9981e0fa235eca7704ea2bb232cc51f078d1926047801d03750fa61f48c150d16192432c84330ca919262b48c2b0122020c031801f001a0f0c1918c1f0c921b2c35e86ad00da0eac51a83190d9d307e2198c1e98570244041806900c6007c0068327070630a629283c6983f10ec326468b8122023403480650a72154c22a84308887110c3458c15183d309e2a98c25884615aa611c41717c9110e048808f011a01a40328443183210b421782e10a7215ac60682f2984310cc3244c1f88661a12607c06300ca303a60ec4df09c2143260bc5fb0b7d10460318065182d0f3e20883ce983711dc2444c1980d20194223842c982f05e40994c1580d201941e8842e8b93183c2e44c13811a006c5ec80fa982308241224bd980d201945ec4c0f82e204ca317c17105e514c610f8187037900f601e807a87e314bc29883f0832706440c985428667150c0c982a885ff0e3c17f83330c5e0d8a606c46508a9302e0648214840702cc101807a9813151c2bb4c07829e027a602c0bd02a2027a601c3a50675277610e82010312079a4c0c98113ba072c56f498183ae07240ea89c28b5f0f5c547459d856e027c03282a88b1b163419742b780ce089c04f4277931613444c04215808e) (ReplayFast.packedGroup 6 0x10cc390470b88ee12d426584890e161d42607c47909ee261a606c4370fc9302e21b892297eb15841424427884e150a385c5f50c120daa2b1c4330e1501d603a816f02650ffe2b180f907fd0eee1dd846e975b2e3c17b4b93877611aa35fc18b0d7d2e162a9857e91eb0a2442346b98ba21ae424446d78e920dac3a246d582fa11b2363c53b0ad10dae23c84f709a5064636a86d70d8e062c03486db023e04cc04e809b06d62e1421581351722064429c80fd02e223d236ac02100461b523a0c74117021cf421a874c970310dc21e88f88e8310e4219843b0e812d9647f843d0ea52d8e60b826496bf0ea42354b59872a0dc25aac2ab05e11e9e167855f0b050e763d3881686130c241ce83708d8b1b142c1437b86f60ca25a8c55509652d1e1ca846a964b026c16f46f988420f8a371c6f90de211043714b23823604ca58ec15f02652c460b2809e95db0b3c57643fb8aae0fea576c55f0b0d2ba60e3849c8f4f0ac43d34ac1817e0f1a2adc2bf0ab52a9e30b85129507151c27a857494f724cc27a892c91e313cc27b88f0947705ac179494d89e613dc4a6492f89e613dc4974a1189e613dc408499b8aa61c5a4ccc28910a919e633c8116932f13c44984987865a126a4b7c335096525b6144886891eb0a1416f48f38c1e18ec2bb48ef89ea302207bc04701ed161620784090f91156e2c285830ab61372386c5530b051c0e40b88150fa2203c3fb83b116b119c6114850a87ef056c1fb459f896e167a0a1c393028516562a38594800702b40014629875219c224bc34d092d05460a88c0c870f010c31442fd870e0bf237dc4b717ed119e0a88466815f00c405746f7964a2c8c1a189cc8d8f1b1c36b807a8db70dc4012830f151e07aa36bc01100261b560f4809d06e10a862bf85850a720a8421546d1823e10b2366c11f0856150415446c78112022c0f4802506e11b1629d82a283fb067c0fe45f1823e17c235fc25d05011ae625a85688d630b1435846ab8976066c5fb421f843e07020c3c187037d1a7e2a082848d03095c15246798196046226ec3a104521374284467186920d6a337c66f11ea23ca337c4f509e623ba332c0b90491194e24786458c9a1452314c2010bf706240d445f187a210aa1b0c47f004d0bf617e837306c1089615482e08317062c11245ed8bda1bec0ce87028bdb06640cd870c8a0f056416f45058a0a0274283459f88ea2fdc27a8bf48287017402583eb0286167c35f45e5867a282a2ecc01900160df4192435b86b60d4c1ab8b5686b72cfc1ad8b4280e300b405280708baf265c4cd833d13311626029804d0b1227ac4fd83511401162624b89f5067a283224bc347092d0ed62c483b48b2b13d424d44b18a8214ec20244af865a2c0a1bbca0506ee259a07ac11f0d8d00162ec85d70b4e166c00280f4892f0d044f74495896214dc2574071825601c2143c0970032061209fc13f1815037e0cf848e80e301c42ca80de830b139c270837081b72bb43444079892a18a41438079030a014c00c800b002e125c210841b01b61a7c33e869b0d3a0ec451486a509960c9c35081ab15d21a8c18d832d1579036e31484970836108424a8287030a014c028804d0032002c14785e50d121a0c34383b10d22132c347868d064e0cb418d80db13d51796314841b084212541438565080e0614028804f14520a1433686670cd209341d883cd0cf2132c337867108ea17c224bc6290842125414380790c52061402980510032002c146869f0d360ec420d86a50d3a132c35183270d420cb40d986da892b2a9c3144287850e01e43148097012a024c028804f08e62a6416f86bb0cfe1a64158841b08aa1af2239c5530ad101e6314842100f10a1e0c285690daa284203cc18500f22a642b485550aa61b5450886b90cfe2a0c2398051050e076458d4287892a025c04a8053050e1384287447380a2013424b89c080f301e406c84730bca17b426584330dad17b603c80d908e617942f684330d9917b603c80d908e6179456080790c52042c20d80d9030a11cc2f2801900160c9c029804d002e10cc36886c50dae0cb452181a90ca6066c55e8353134d179e1e68bac8bcb18a420386b30d921b9c378841b0636132c36e86eb079a2eb45c983e088e70614314807901b2159425a840700a601442f686b30d921b9c20d831b0dba0f341f085e70bca17ec2f5865f090e2eb4376847307e21bac259834909fe1bda2f6c3b1158101e603c81850032002c539832712d901e603c81cb14e60614029805106920d4c5438af281b7072c57940798c52024c027804d0d021aac20d81110d5e05c41e6864501b61994514826b04de093429f8b510bda0214028804d00162634094807912b917b6357867f0aa218a42b28407012e024c0298051009e013413a8271130e0fcc35b897b08aa17b42be8621096611d435c46f7812e024c02680190016115419389f28d0318a40c2809701260144027804d150e106c4b789f312fa26dc22a82750b221a241d583b10d02139c37b496f830a025c049805300a2013c026833d13fe25fc4dc827508aa164453d868292db014c4b6834906a628ea4b6c053009a25bc19e896c8def013c02686d70d221bdc18d827512f92bb61d88690958310cc3554a878032002c1934497809e01344c38a1704ea125a508c053009a28445ae835b13fd))) (q (q (ReplayFast.packedGroup 6 0xe9c1d1857b16a224ba479c24f0aa217e2381c6d30262097c0f183cb0a7214f42a083d107ba1c0c2b4885b82e21e3e29382f68e07047c3a180170552062c15282bd09da2e2c15b83650da20e9c1d18b510e061cf621989348e07304c15282bd01f62e2423b843312321e3c49b88591262067c1278551096e13c42cc827514a11b4e09886d31746097c08f81e30a7a15041e88905054a0aa43a180170e06139c3eb47038316076c15e82ab023e13b45c582b706ca1b4421f80dd07462d4421987eb142215ea369c25f183e078c1e8869788661fba2eec5dd0bf919c627984c50aea2f1460d460f82e2022c01c460b88ea18822bdc4530c1615ea26ec5490a96216a269c8f308a711dc26a436b8ce225ba072c0e5183504c612f811f02620ccc2ab8bd90b5e0f5c227844b085e0c44184837104ba004c3a480b1011201ec20d813301fa1002199c11f03c614e42a08743055200440c580b10322266c22a8b91011601ec142826181fa04ca098c11f0262155c5ec85af07ae10fc217807906ce0c4403bc07704c10c4619987428263047c12f837f0a721504154818b0622266c5c88be3050a041408081308623047c12f837f0a820f445d18075054a0aac15481db085a0d7c188873d06ca13741e3836b09a6047c229842c89a710cc49586091249114e219845286d72e0c1b5870288a70c441af84530da6135c308860f0b7618ec2698bc90c1224520c8c11f032210b20f1c11f151e10bc4cd81e281cb16ec2ff407781ca01dc09a44538fde1fac30487e885a7047c4828b9102ca0dec169437f823e10bc547836513361152169c42d054f0dfc099425f8d2e08a608f8c2905a61504114842f151e0a9c034837f087e114c168813300f205bc04f422984be0a741144c2b83661272169cc29120a1d0c15482a5002e089c1698075013d30a622888f586ca10b234bc697023e1bf234bc435086630ac614811f0d2e190c47a4c299852229a615cba30fae30a608f869787a210bc210869684532e6411481e88c0710343e340b5816a180c0994c218116115260fc11f183b095c5c48b8697d711045414be7887e10125c8c2a917d60a92321c2cf0d7d12b623c84ad0bf20d7c32149238c021852487c9230872243a486c43912192e06278894e8faf10cc21a87d696cb1f9421c87d88dfb0afc37e4ac3873e0dc239fc1890e7d02c60988135016201ea55ec8cf086a235a526c44d0b5d134e3c789370466134a525c23303f1266e046837a93330c3c0f1c39f08a9065600b819503c6027a482c065003a1d0a3d3c0e908422f823c6c39f07422e123afc47909e213523acc06500ce0a9a130c25f04c2009a3a3c06500c604d237ec2a7054a019c29d86fc8e8b0afc179473f843a07a237ec2bf17220a9c1148580874b0afc2c142f5884215ba0bac17505e90df61d2833486f702640ae8b9086d70df418786fd06d60dec21988b3023e2a3c2a082a5059e266237ec37d0dfa10cc369c78d126a249c0cf86cd03221b4c3c6830f1266047c2d786cd06ca10ac48b81db0a820a941558bc900ea18dc15b85b5057a2d9c45946fd861e0df448f89450dfa10e448546fd8dfa0c6c47446fd8f2a254437e84b712961cf62aa811f0b5e1b341b383650856062c338853d12dd1bf60cf86ed01be17fc2dd811f0d9a0d9421581db0a822d9c15288c505760af45c5859c8daf1b5c21984370ea51b5e48f843b0ebd1afe12e85590d7d0df618786d706fa13b236bc3d10df11b162f886c506a60cf44d346c5949a0fbc56145f1957a0fbc525455b865a1652209c3b10a8e13d425e84410c650fee15c82f2872b042c179437b918a1e9c4b6436b8ab61b12187c3110e7a0c4418784e70be20dac2f88437086a1d1a1b5c90b087a1d7a187c311061e1074235839506f60dc41e8830307c50c3e1b584e7061d0dae5cb831107a2139c18483fb06be17c437e85f10dae104c21a84370e6a1cfc1b587448827104c21e87590eba0dac39c4413920a24241b588d287f7104c1fd46bf8d7e0a8a23fc56108fe150a3a4c2df172106de29e8539036d1d0e15482a5044e07a20dbc1b709651cf6273873c86d7152423b84f706d60cb425c860d0be6126a39ec41f0d2f0f4434b470b883e2f9a076c0ed004d1a5e1f18be106061a5a37ec6fd086a10dc3a146fd920e10f43ad46d78dae243c21e87628daf10d421b87488c1313dc1b5860b1811136e12e85590a85134e0cc81f8895b0dac305848d89ee151c2ba431189ce0c3c26d84e709d212b45b286d709d2139c25684db0dfa1d5c273873d06221cbc21a86d50e990c461af874f09d21bfc0cf870b08ee139c39e8737063212342fa860906d6134c144875109de0c4438e46fd8dae136c21e84e7051e229c36a8b808daf13a427384ad09b61f5c21e870889b7139c18786d685431b3436d83a105410c3e2a9870d133615fc1b884db061e10ac14f85428d8b0afc36246d789ce13a425686d7087610e43a346d788721b5a36ac4230da91b5e37e84e909ce12b421d835f172e139c3a187450dae18342e886aa8dfb13a427384ad08721bf2609c25d17fe0ae42ac818b05011bf627384e908761bf2296c4410ae912b60c886cc8623139c18484e9092a0c440c58bfe86231584273830909d212b424a831103720dc40458395048214b2090c12105a610ac29c85828e43) (ReplayFast.packedGroup 6 0x14c028804f0af22d442aa853f0ad60a14344828b0cda10845f886c90876192a2bcc079087e2e14379805300a2013c37584f50af2299c58483ef174e1b722bcc079087e014c028804f009a297c0e58559050a262c501854107de2f7c36e4577975606aa2b9c5470b3d0c3621f830c800b15646124003808e0012000c0030692169c302800900021632287c5530afe08bc386446388c615aa191c041064513f620f83e482ef13ec0bb44dd81ae10b226bc2c70b02160c17982f109a7088c60242c785920b1c04f44ad8112022c285430980ca01a40468bdb0d950ba61848b2705d22a8223fcabd086610e446941b584aa06d20fcc1dd03f111f60748be88897112c59c41f586ca243a0f8c1f1164228cc0fa8ab283e311f40f881f7146111f651081f31561113e3c084330f050906041808f0481112e5a585731699100604c8bc283d706240f541a580420692186c39106190ffe117850e827f0fbc09f43fd93b22cac1a18b2c87b3047421543cb84b2096c01343bd82b6045a1c7c9d507de25e21bfc98907de28021bdc83509ee20ca1b2c433086a240a19bc5850c061f8a07cc0f907fe0ff41ec833686c3039c13743338a820a02188c2af05622082184c2e505ce2a7a180c875056620aa175c98103b2075c0e689b282df05bc58842d3951e1b44168c3db06e10b362798632856f29fc4be834914f90a9e044808705bd0a1e29d856a83230c0419c40b184420b7a03bc0750162150403b8191023e10bc143841102f22a3c224844517590646273854103220ada03bc0b109da150403a807702f2047c153842e80ef15040c8825d0a8201d408f8a8f085e11240348749012a01da0c8c19100e90ade12e854100ea047c547842f089201a43a4808902e600e2101c4390fd506462238a8e831713c44c341218bee2a9a05ac38f066102c609082b70162047c03a81790e860aa4099801104060bda058c11f05520b345c88075023e1d0c00880b1054a0aa4113818b004a005c482819102e6111405a847106e20404217853905090b3603a809b08921b6c36842b782420b4415b42cb8bbe178215bc11f05a60a9416582cd056d0b4608f82a505760af415bc90500ea047c3a18b8d002e027c1b284450da10a86211847084c329742bf425f877a0edc04f412180ea241408f8447054a1d0c09086d105a2005c1508b8d1852027a11bc433115d08a623e836083f711fc01341e3823e0a920bac0250351059631e83f2826310cc3b540e581ca2d9a03dc4fd171e05d404f4075826201d403d87a7123501ee03d811f02ca30741144165826201d4273894700f6304c4328945023e1bf460e89490ffa152c279824f174e047c37e894917162514373893906fe0f3429c853d0a820a9415482ab057a062c15b857706ca18dc368862107460e9c23c84b3128501ee03d81650c86078a03dc13100ea23043c884e7128e08d44a2811f00f624e40b2864304ba1afc4a482a9055613cc2a481db0aee18dc31f85b50b9e07ec175806b1639059603a813110ca230460f82890ff901d660f807502ca08a608f86fd09da2e9c307416580ea04c40b2811f0dfa2e9c1bf822907a2247a114c165026201d46098869023e1bf44a9854b1716307c400824f0dda1bbc49d837f079a14f42a082a505520aac15e818b056e0d94368843f01ba0e8c5d28b510c6e182c4a54075826205944628c1f100201d411481e280eb04c40b2807b1276047c4628795183e20040cf86ed09ce254411a823712a60dfc2a4854105520a940ed8227055601d40fc82890b6621a45b682cd0af2167421f88f4846f04c40b28c1f100208a6321896c83c701ec19941b7898a08dc3228c1a832b187c2fa8c1a826b154c09a8133021615aa0b2cba702c901ee2d7843f00f20f5c08f8557062209742258a4d089e2f6c5ec8749011216bc22583d7023e155c1888bd9083601dc18483710802004c058807b04c101de08f836700ed059608f84770262059460986fd183a183c0f184ed079614f42a08b8b120a0a94154874305560af415d81db0316005c04f83650da210fc1d383a316a20dac2bd845310da24f440288f30c1905963d3825f023e04c411481e3066614f42a084e7120a0a94154874317120aac0ed818b044e01d40b28749032a0d94368843f074e0e8c0db836b0af6114c3cb8955129e18340cf85d10df50dae4a68b8112a9059608f81e30a820aa40c581db054a0aac482833309ce097c1ed853d0a7204c404d816506f60dac099842d00d60d7c26b86110b7607f43cb86090f2508a6098825f0c8608a4256843911520a2442444ad909e0a24456425f8f4e047c098825f03c60ccc2a084e7054a0aa415581db174620143f888030a9213cc269425f82622e8c1148b6482632e9c3698ba30262304c12f811f03c6183c29e854107a213b448282a517120aa43a18b8b05560af40c5819506ca1b4421f83a707462d4438184dd086615e43f3892710a2249431c824f09591c0e219892a8da71c0c36982630262304c12f811f03c60f2c29e854107a224141528b8905521d0c15582bd031610cc30784ed12322e2c48b8855032a15245e4824f06ca18e42fc86d108ea0e9c1d18b511259183e08f81e30a820a9415e899909ce1b4430784549233047c154818b03b60a9415e82ab0e862e2448284ed171606541b286d1087e)) (q (ReplayFast.packedGroup 6 0x1436a87bf073a205c2a48415077e00f440a83c909ea203c2118b74882b12d45fd43bf87520efc388846b035b107c0d643bf82e611ba1cdc4230e1a11ac23686430cea19dc5c28203873608ba01ec03d03ee1f7201ec03d077605cc388843d09ce1f720fbc43d086a10e4388880108fa1faa0d6c43b0fd504b623a84b9093500f627384e910121f743b8812d082a1fdc3e88319040611c42b38529077e149440785d309720cb45a18b2f007a188c51b81ad03ee2b12101c41d0405105627387dd087a1c4420a8202825b119422284e70fba10e421e87eb0e220ca41e88be1025a10bc18181848b0f173c5a945018c860f1423543a58912305c13241ed873607b2125c09f08a21404216842901ae14e429e83a515da161c12584de904311d454185b50b2907f627a81fc84cb09441324287850e09a2140c2c505010e9e1d385828dff10dc37f4797832e0d821b4c44d07ae0da230ecbab0c6a03ac5e04581855e2f2224fc8210f2d00061c4800087e312e41968b5c845b12a411643a785e60bc41d3858086eb15341f8849e861727bc1ba89ec860b0c2c19a404180820c122e4c0b70cb5135630e858283f713542e48296836b09540da81fa904b0c4441646af8d5e1fc2410c1cd0d791e5e35e81cb038e26b2224c44907b11e56010800f03511e0e4cf845f142d1e0620f80ef02311d3e01f803502290a0612a863517560a043a4c03f1781173e377835313f907f625b84750b9d0796128819f03ca07740fe812904c91d0e27884bd0a251cbe29d8bf08e57057422a422f845e301a37ec21d0df91ca610e8a888447148411182488b3702fc28f839b08d104fe1c9813e865f0e3410d859a8007000c1974727831208040f445a3867a168a0f6c523078d064e0c981ec8e07026c04383c68dfb080412246f982b203ea379c04d0172027a378c45f11c50bfe1f782fe8ddf1bbc4f8834916891bbe19e8343141119463288895055a21ba10ac65105620abc41240f1808203c2004c2150006002419746bd8d7a2abc0ec89a08d7b07440e989c28b1b163435e46ed8552055415140d581aa048a375c85911160ab445b46e7911e218c15688be8dbb0d2419e89f486b71ab421986b48613024418442d7896a0d341ad408d811e023403682d68db72fbc2b4427784ee25da36cc341136d1b4e4d884d113891b2e0348065096a10bc29c85688097012c05487268d931d64359415782ae1cac219872882af10dc21d88848047008c1ed842f02ae10a2363c8ad086e1cba362c43708661d3a2ecc4c30bb11afe5c38ba1007e078235dc7b508661ee2359c4e900d91abe3fc83b10f911a9e08282828d131ff40cd876e8cf706740cc8790853705e423641e584a2077414d41e183c207940d4466d8a9e30aa334cb8316a109e6259866704f2150a072c1dd01c9199e115818c8cbb0afc17846238022188a1d6c3ad157d196612c826889a70b1432e86b105e60bc41d3c3a709a5062e25e818a808f0114023420f842e084c1078ae0808f011c025897e82cb0f342a48bc9088210240b24427884e0aa232ac3a70a150cce29c83328ca3232c43d82b3106506ee11581ba8c9b0e5c19d464b8c96075c0e981cd1549192e32581c7039e2b7a325cab503922aba323c2c70b05191618c84868c8711ac05f846c8c7b008c07d450b845e142a310c02900ad034e06980fa864b003c192415782ae048a192c0230649037e5b180de8c2309c4523460f84e2286a306cacd09a22bc21e1c2750785182e146828b0f7118260d38bc104aa00fc1354605888e10aa116c22d0381180e2228b47085106b602181ac8be31b1c13443cb8796009c070826a8bc312d454c45df8aba11342bf412189e6048460d45b389ea2fdc2d985f70556185c32a45d9875a0c642e7c5130c9a121a161c16b05860bba2dac6070c7516ce4778bc50df5052e0a581228b23005c00a85b316fa1084219828b0d061644147869a8b6700542d98bb30ccd16ce2198016894306cc25040158b66005c00a8421146916ce00a801700f210842c4c4410b1116762208078802b15ac03c80150b5e005c2d985530ab2155c2ce82890cd116ce00b8441002a16bc2a985590cf60a2434945af802e01e42a985570d4e110434e45a7886610dc323459f89d201d22c4c4330db10f0e1398ae4802b167c2ab80790aa600542b2801700a601342d383c3150e16241ad8629092e16161a18b48802b1564049804f009a005400585850cf1169e35784410d75167e2ab85390aa6025c04984550852176437c459d8d0e1104349458d84e609c45314585822a05c4078457980a2013c29f853705091436128861e894b2fcc24f401780a6014400b8689051619b45d386b30dba129429d855517361bac52f86c9065a29dc55485651605129600b8ba70dba1294359805300a2006400585691762132c36483270dd6297c50e86e6802f01e421f805300a2013c00c800b002e28a45d485590cda06ac3738285033a1acc2a08bdf08421b743648327063617c2252c4a50cda14342bc8053009e013400c800b002e01e42aa8b95174e2ec437381ab0dba067432c86b3064e1b12252c50d172a15e428684a50dce014c028804f009a00640058a850d1201e45d38bb10cb21acc19386dd0d920c6c15b827507de2bca286c579012e0254328850c8af708c417845798de2) (ReplayFast.packedGroup 6 0x1e340538bbd01ad0a0643e8c27086621fa0fec5530e1a11441dd41818302306a0c5c55f050106062c385fe81b7002c26940bf8da2136436640858a86002c24040518016111c60c80bf00a101e61f786f0809f060433c404d858a18ba017c55307b2135200bc3ef005d00561858960801707f403c843f002e002c2028269009e021417b804d002902162028017050e042c137404d880a005c134853b0ad201e421f8085170a18ac03c843f080a005c134854101b610a200bc1fd174e005c2c8401986862bda00bc1fd002e013400c84210b4d00660fe8079002e2df42e4858900162dd45d386e116fa1b942b784b50ad614e40fe8079087e065c36f80190b661b8a04bc4790315024e28c86111491006604b8019030a10a2029cba102161d1200ac00b0126005431a8b8717fa0bca027c053009e12c206dc097003213942758370809b002c027804d02e2036a0fec4230016013c026817d022d078e12b852c80070fbc00140db81ce044204ac25703c50146223857e8017002c51482dc8017002c146838e80170e7434980950cfe0e3c00c800b0d1a0fc419386830636014406d8b750d1d025620d84230d0e167400b40518cfe0e3c028828f0cc21a341ce83f10d060c6c00c800b064e1a4c04a809305be014c027804d022a045c1cd8be501ce147c23386870816112a06dc68d0cfe014c026869101b607f41d4839a87e3013c0268421022a03bc1478660878711d4196848717e6165206dc67f0d1a025c04280530032002c20d842108461a1c1938683078e036c4f2439d96fa108400c800b00a20f0c1938095010a132c1248b7d012e108c1e3839c87872df402883c3084601e421f851b17090f0e2668050873b0e3c029804d051a19fc06d8a8107f905465368b3107da2cca028c095012611cc16f838f00a60144027839d02a20fc42d78469069a0f0c537446980a2013c02689b504ea25ea1f8c05300a2013c026862704e609c44ba834d14b505461c78095012611cc16f81510d190e7635b815182a215bc210842314e505462b785690aaa155c0a88421084629a20a8c473012e014c25c839d05ce189c3498687065a2a8c0a883f10846110400b439d80a616bc59e832d0d0d0b7604a809300a2013c2ac827f073a15e426d82dd16fa108c029804f0b222f9c03c438f871e198c145867d000a10165d38590871f1a6420286a5012e0254042805300a2013c02682490c5211a420d84230d3a005c1e3807907620e3c0e489bc88d318a404a8405010a092434c809700a6014402680190016072c0ea8ad506920d0c56c8ad3078e11a43c083268c6707244d146298c5210145bb4469812e02142344629880a02540428051009a0924175462780a2013c311c27304e229922d7c051009e11162228aee880b0254049805300a2013c34c840518461a742d785530aaa156416f86a30cfa0cb4310c3c314de09c452d45af984a101634c805300a2013c00c800b0b5e01e42b58569087e132c35086a308421a6c193831b0c4219f4514839d080a1642310c05300a206cc579832d08361a722f3c4f10a2516ee23a84b7090d07962fa85ff0b8a16ec2e081e48b0b010c0394347868e28342c28b568bbb2b440e589d08b9f2e6c29d8bb08b9303bc5cd854107c9064e11381928013027400443478c520d1c50045a3816e043c01b83e684fb09f45ef45a1928a077444845938cf61a222c3c5bb03f100262bf82e0800f2dcc23182f680070024003800280c3017c02d8061145d04fe02e813e85070954141457d87ba0f6c0134247817a0bb412340bf8b0611b405f846a8acf15645d84389928e24fc220895a86ff0dfc50b429f86d62542017c3890b2600ba06ac155053e035220cc8d511fa0c6c48842ad88320ab4396447d88ea067423e452d857e0a8a28cc2750c8112fe09e81471489111613a8a78880310f421c8736829b2e845d582d8814f1114216406f805a029c0f9806e825305640a682f3080101be062812900dd128606083c6891702ac0518a1e890b12e423a8644860b0c14259447d8976122a232c28b10550ebe1d7851888c702dc5dd4451829e135220ec043060d10662d082ad855a1ccc1598718882f302c3ab42ad855e0ab4392441581aa121409143c98d8e10ec2198730840722c427b88b2832714ec2a0819281db034437c40e381c603b205fc0bf04050a8627182a0877f12dc41043678a9214b21a3c3470db9008e1b3802283db03040f643b7809a17221c4c3890b450ece2be86548723028c31042fd8aaa25ba165c39106e6117c17e82cb07650e7629c869e87370e6c377834b068a0cfc4f7439b87360e741aa834f13f50e7659f835913d50e6e2c38b40845708ac0e0435d8bba0d72150c4eb00e906b626082a081f3114438b403d807a200421987eb086e1e9c388403d81f200f438881ad0ad50a862a8832d094103e62ab839b0fed00f607c8447007901ae0358b22807b00f4407855501f2118c0b982a0807b205c0b980f9087e00f440a8a830c7217bc1ce83a908e2101c20e84170fd61fdc2f387d0873b00f440a80f9087e205c2a384f5097e18ca1cdc7d101f210fc01e88150aa6155440b880f097a0cb4410880883ef189c57340f9877e00f440a839b102e07dc3ee841508ca1fdc20c846b08da0edc0be87bf16ea203c07c854709ea0e741e444658736)))) (q (q (ReplayFast.packedGroup 6 0x14d229ecbb90aaa01cc03680130a6a08bc17e453585c2002c34583a304f114b60e5801980320d4c1a48af280330064580451b92c2259c19e8962827f25744de80a9027d14660ea81cb0a1f2b2c3248ad687fb07540e583fd06a62b4a09fc975131a26e409f89c0894719bc25145098da626ea280c9c5043626d21a3c4010315058e05581628683136428183410a010b5e16b83468a0727244fb84d113d914064fc8a0309a2272a037c9d9131e2734037897089f30a1c086826e80131c0c2b282f705e2042c5d08bab0011136e5078a0509a2273226cca0713a2134450c44d7873211b226ac5d318062e12269c19b030112c62a48c0e894723c447b4401831e0014211828716e6100224bc213027d0b8604e8bc682bb0574395809d05c1121e42a81b31259120646e843311d100265bd83c70b3600221cbc951086624ca0c6c70317ba03ec088859b158202741cb818d09650c7617b82f317fa088418e44798e2a10ec3f74469860610ba233c02f0fa90f3e3bd84330ef90afe15f84390866242a08ac3cf0229114623c84f70cd9113622688a7086a22b2226c433087222a21f3c74b0ea20cb439b43e58ed610cc3b743d5886a22021b0c7ad08661ec208ac41f07ce04542d1836086530c541944115883e0f9408c811507aa05b407d444b886e1c62224c82f086620aa15fc8ff086a247a14ec3b10bcd09ee01788e081a30344135408d857e0232000c0ab0001014e5d18052848f08841234193853a064a076c27b01d9012e02d804a812f153404b4447918a10cc459400b8a06002a21ec31b108d10b618d83191101106e435843310ad105639e8952882324ac2198948880b2144219886483fb07f41514039810e00e2201c7ff08661fa2200c17d0886056633c8159022d0fc61f8843308761d721f8c91d086e1d42168c2d10eaa10dc49042d1886610ec3b04215842a194211bc23711810476168811d120d033606a8155019a09aa1eec7d716c90f661ec88490872213a1ecc4350866211a1ebc8c9086622da1e9c719087620aa1cec39d109e10dc38e42bd857a29021e5c3cb108e10f438e43cb887610e438d42c98d8a0b2448d42d785ae125c4f5835113f50eee21c87de874f10ec2198762873b10ec390438f886623021bbc9290866251a07cc2f105e605ac07c416f82de04da16ac2d5181a1c220b3c167121210e448e437186e2248421a890086e310cc48643698866237a1b0c119176a11c218fc099063b021c1224167886610d447e411d8872246a01cc167023a00e2185c113022e00cc5b74305883e178a071c087184102fe05f83e507c60c7407140bf87a602fc071831f07cd0b76318811685ab10ec2b141b983720912169c43312510b4621a843311f50b3e06c826485931b1421d875a81eb09545d580f504d10a6e3e384330f950a26219883a814f029c14441958f9610dc383418b832a10ec0c54195832a1cda0fbc83b086620fa0bcc179082207dc14d402f976600ba163c43711d509f60778baa849702245bc4015802a0ddc1b9837912c90236162808d04bd07a6124820c83c714f42a0830480a70afc3ac805303c6157413e41e3857e1d6412b80db03c61a041348c010cba1d145d082010e9e062410e816b02f6038401381e906de092a144c401119d002e00584d68503002c2be40e38016038a125c00b049507de00581f684fb002c1d34229801608a20dac00b03690986005862c845f002c117425f80160b1a129c00b079505de005817682df002c0b7407b801601ea126c00b0cb507f60058bd282d3002c38540dd80160372091c00b17ad03e60058b8e81eb002c201409f8016027a013c00b004d02fe0058b6a80ef0b3c07a402f80ee309c46b827d017e00ba03bc077184e065203bc02f00ee02fe150847e80ef00bc03b8447017d01de03b84470da21e34169407789d601462718076805f048c0288737005e138407c818a824701440178169032a03e62a980f9088e160c27c812309ce07f2091c15502460f7420a41fd888e1814168842c82d313840174051805e154c07c84e902d20144273847e82d318bc0b482c500d905a600581710c5e0b245d640518016154c07c8447183213842c182610a1e01440aa844902d207f421683db16b1062e21b88d6814f10ec21c873480a3002c2af858305aa0982017c28100a200bc46c825f014e235c13e84eb0f0a237c2a984e311ba11dc0ee818b0f8e067c35c85b71495062e00584eb0f0a138c46e81dd0d5a154c0c58473074e20ec25a82ab04a60a5c2e383610ba2093212fc02f11b201441408c2711ae097c13ec4370e6d097e46f889909d61e1411a84e311ba09f43e3819f0512097c0c0427d89d61e1444c88df046a11cc25a87970301097e2f0883a805f002c028802f09c6029c2758553050210cc47286b50f0e23a41d3847703ba0aac162883f174e094c4718297079a154429a424d832e306a053cc19014d00be613802f032b10ec2198738805f309c0178433113900be0288c27032a11cc017843311c500be1eb844d06d21a542ef802f0a1e1c3428484a7094609f20cac051184e05fc1e68473096a10cc0ca828f0f9506565d78bf106c2138c41f824d032e23a42a884770329014623f8423088e014428085390c0505fe21988e481af07544db40a78016154c223850f0e1a05fc164864704be) (q (ReplayFast.packedGroup 6 0x125423783a30352009419a40138202002417982f7040e08fc5218613007e000c1718b9508e614c4009835b090214a40158c0301ba0ffc1d0838500c2000403cc1d9039a012e4ca89b912ea26f403c89c08003028c0e58b13160e2c6c54e8a6507de0002015c1750352009419c802b03b207344ca89b9136e27144ae8975136226f417d838d0926085c09d804a8057139c06a8ac3030a0e142ee805f0146072c5898b1b153a117c25f802a8027002417b8003172a14c42b48539153208e4103823f05e6290c309803f0026055404080f91706174c21440a3938627444cf896b13120dfc10980a504ea03da040c065013e0e1429181230c9a0ee4130804701560c8c17c80810146073426c898906fe09d442f40a3938627044dc89c512ea142424989408103072c03080a3069a296c54b8b0915fe2b3c245813b0101028e0308a2d16362a745868ad1163e028c09e808189a20d8c10b8080815704441a0812f090e02ac4fa8a0114320c5c09f412f93861b644dc4111839604441a6835715e5044657e8343160d004e00482f700062e5454c82f31486099c01f8b89002614a407cc17505ad02ae26384c112ad000e003800280af03e44df402b8156058c2d6858f0722015c0158a2681f32be41a98b0e802f02942cb40038012000c137825f050d004e26a82e10675000e20086d70012132c0098407175215ac100853b04d600fc00182f705e205ec07e84e9035205d42fd812f003a009419c80f90222147c06e822f0742005c0e48383039625e400a82751071005e1c1801715b22b4c56a8a5515ae0dcc1f688d08223132c088852509ce07240e589d313b227544ef895f06f204fe24c84188223011c28881110a4a139c0c28ac3070a04fc00bc1d5136e25744e089bd137225d44d881f3002d04fe56c8ad31366288c52a8acb15ba02b422e837900b6083c0a383b4822314240ea850e81f3101c0ae407380e626f41a289b880e70d2c1ac8b008007101c2b5853b04d600fc5d48201032e132c25a8231047a14842958111040e0bb40d481750bf603f436480f914820094241833907360b4c001827104ea072c4bd4003880e0e6c1c280730baa0e7c0a4858d0006140409f4003800609cc3078a3f07d2296452d80a30436050a001cacd15e2085c00140738c1a09cc1f484d114a5004e0cb80090996004c5d4856b040214ec135803f09d2064c0d481750bf603f4012833900e605ae0b581c90396276a0b5c9bf03aa2b6a0aec525073502360f689be80e712d4118852b05da0e6c52082d3007700ec13a827114e900ee5fc8aea803326fc5818349161d004e0cb80090996100425a856500321e54105820104f22e8413580730d6607ac2a08585002600ec19c82ef05ee0bc40b5817b020a052c0ae8177005e02342bf878d07320e0c005852d0a0609dc12d8015085a09d40e481810ef105760ae842a85df149c0044003944a295c57280a300050b4e3bb88410302207213cc00904bf042c3c7425b84ee005413a884a803313a4004400b8032002a004c401001108ee176815884532ddc2b7417582ea0c9a105cbab04aa1824080828484032edc5dc82f08013002436b41ed95f20d0c581419382b2044417740a785ae029a0c6c2010e7d04a60ac82f28223045c094867881ab06341144009800e00242b4853b04d209ac01f8a99172a061c23985050ade1004085839505ee088406a8111032607b41058727045313640e6850883db0b5c5c1833b01161bf426c84db06a2140a0c9c505094628640e689c4822300fc282811103da184c0c9420b86060c9a0f6c2010327064c19383030319064e16b8b83031b07640e585dd163e134458641118a0a128c0ec81cb163d035611083c1018213ac1224007800e13e2004c009099903360ea81d103962a92036c9a713520cf44d2400b841626f2004c00904de0a1c13482590a7e14ec2a08b870c6a12d420080eb021604041ca82f7044203540c98667019a13bc25381ed0766002c122806d063a0284129802f08d20c4c088835f031a0ec4168418d8a5a125c10581c707f9002e1d9823b0a6a142c005806908610336004826f050e042c17b82690a8214ec1ca822101d6100429f827917060c1c0668245018202cc076c3830e810336134853b0a7e150413c8b8305ee18d433380d5170e08ec29a82fd003e097c0ae8430801313342aa856b0802002406682f3072a02f41358bab0a8214fc12d8bb7031a03b4104862a81db081c2aa84b3170610741c1820909d903361a3800905da01bc07580e1099a15542b5810104ce10040cb84b501da020c043808b0142030411d82290bf62f040d48285004a0c9c19a82fd09de12b41d98053019a13741af811107fa125c1d882d2892f14b4105879110ca168413a897687fb195c60d420b936e0cf44dc41118dee14b44de8983131e27ec24b8a0a81db00241108c1080df09ac0768110801313342aa856b05ee0bc40bd810b174209ac5d585410a7e064c5dc8535001200bc2858279170614640378508801315542b582f7021609ac178817b17422eac2a0853f0a7a2ee4066820b001101be0e489d713be13444e340098aaa15ac17b810b04d61544178817b17422eac2a0853f0a6a1004004826309d61574253822f07fa01a428d801500de1b041d886c28abb09e45c1842e8aa313ac19045358122) (ReplayFast.packedGroup 6 0x39623984b50866044414783dd07ca0b543f682a101ca1eb2088c433086a0f2422788a7116a01dc11988750302082a063c111018e04cc0abc28f07ba0f9416a880300a21ec4072c0e503d504ce44e88ad089e0f5c463831b087208cc32988a909e6046e27188c4822310cc088828f07ba079c3f687c7024207aa088c433086a0f5c45a88a71132048410540c7898a131c3e9828f1145013621988988047156454c8ba9096a101c5d8802302e201342d5862f07f60b040638527055608c40b88001034e2e9c02f84a1048a1cac059811102ae05bc09980d90236062c18d87870f9621fc03582648317123c2fa85fd0b8a17a41f08533079a0a644464157910a24843c488d70302247c271832100c20eb447c411182e20416082845b08b22a4a082ca9508c22b1a063c00100fb15645d8813080e3151c2a489148047036c03e810507f600042ac8bb1153212d40c58b970046031c0388110818f1ce421d88d680e301c418d848f0bea17fc2e083f102ae0b5423a854704a2064c13240718e9a22143f287890352138448f4023972e2ea400083fb034e15645d88ba7080e2a6425a811107e210d40ab82d50e8210dc0f4843308ea2fdc2a3825100460f9c3a583a50d7217d45df8339088216dc2f58601018e2a441ba8071039207fa0c5c001096a062c0ab82d505a21d040f2843b0e0208cc0c081b883cb1d040ab874d0f1206a40dcc4e30dad062e088818b05a21d0421b84330242138c3a941058002079203ec559176201f4273874080fb2ea40878001034e15645d88a99099a036c08282ed019a12a40f2807d0dae044416884f3135e075455b4105975204140bd827f03720bc2098c5930336067409841e583ca164a005c19b038e06740058768819b08bc0668633134108be0e781c703a226ca090c4c3024101ae2df85bd0b7217140ff806b1799086e2a684b90cbe2fcc60740278972009a10bc31906ba12120d4c19f0351084e12e82b90d4e0fea107c4eb0e81082e27188b2812f025c14e4201896e130c47341f38a1a21e204bc923012d04861d8812083db2f142c041eb89c600f20f4c4330dfd03a60748be083cf1a5c40241e5886e17b20f1c61b050906ae00e800d0355077e18d8319114d070e4638433116906ee0e48572836b10dc39141a983ca306a0c9c3df0c3d061623a85d10be62ba45fb418388ee13cc2ec87ca82ef2d54312417588ea156a05dc0bb078904fe23a813e82df1d1c0b7407b89f601ea0b3c36d14e1058e26b847082bb1fb4219880282ab08841244149850a04045d54147850206d20a1c06700c6020c04781e8827f153c0d984bb094a1aaa097c1bf030e196204dc3f109e21b5a013c32d0135001e0138281000d048e23a849c82230e9c20b410b887e2d7a07cc433112103de44984331111037643c843310e9035621c888481a70a8c37682de816b02740e1407981a602d403c40d3966e27841a58b38818b0ef433c40b586aa0cfc4f140ab813a2c92053c1f502ce13dc15f409b88ea126c5f9848880df026c219829f06d601bc20a409b813624bc53d40a38dce2094159831110ed026e49b899712690206301833a809f022c04d804e80ff1bac18082af0562207a03ec4e30e8101e64f38343167501be27a894a80db1aa421c86ac80c30c6418d88f880032e9c000405780be1282009c01300ad017e04e808b0489012e06281608087010c0ba402b87260e2c4fd4001809600ac000826f16e616aa025c0e7000100ae000817101ce00aa000c5cf0001011e041808f04890106296806c802b26e419f89b68027004c4de835515ed004e1ac834f136d001e1b783128003001c0004003942e072c58d40018006138400082690a7615a4266800104de0a1c1ca810b05ee0884134853b0ad2096429f8b870006004c5c184a709be13940f34013800209bc1438395021609a412c863503762e1c29d853f000612cc27f808080030054000806f00262e82000c06f00062e8401f8015172a13940d48025067200545ca806f00a60bcc15d82f700062e8401f86bf09ca091420080e30352060c27183c1040e2a6410f856f02020a4c26782e304c6010403c85dd00be000403f81df0b62163c2e18291008e012c13a8988808f072c1c88a2c8083138c19083c105ad005603782570006133c17184cd092211ec2aa8ba10d7e15ac2a1803f0082290415e82a917fe034c21282bb1772138c200810b09ca109c1ed807d07820bdc26f837d048a02840238061002a233c21988d280c3072c0308afb160a02d45854061861a01841988a9716020b2c57f406195e6296417f8af4808f0184005852d002a146c2eb804713e617944ff4047808e04f418680a3014e06c413a801708be260a053c43d1095028e15b89eb05fe27b2037c06f000615bc2b48473153214ec135810b0103139418e406f96ee01bc0408003099a11ec178817b02162eac135854109ca14f2040c00313ba02f4040810b16ed02065d5826b176e14fc272862b09be19a4266406f85ee2ddc00182f30aca00ac2668221007e099c23d854309ca09145e0820b0116078c27f831c801304241374003800e000c2f8800300121b6a015c06f05e5002600180090027042c2b74009800615bc00482f70026000c5218529005600fc273846f07ea05d4053402b8012000c52182f700261d2401f85290a3a))) (q (q (ReplayFast.packedGroup 6 0x47c04a825705761afc11240638132026c0f7806d023a0354076825100c6026404d81ef023a035407684e300ca07742738377082201bc159800b080901be279829703f6172c297863f17d901964a28433124d018e04c806301b60a2c202406380ca018c09a406d8132026c0f78105096a1b2c54c806d00720f6412784c506e213842cf809d00de0aac15981f500f62e62037c2bf08ee026c0cf81dd0c4a07ec2e386b90aaa154c053406d8136067c0f7809901aa138c27380f704a2044423b81dd00da0aac31281fb0b8e1ae42aa855300dd01b627384e30af601b2088c4c5072d03de26280f680db026c0cf847700da07e427785b717321ae42aa806e820b0414271800b05160f62082c09b033e07bc04c8075020a0afc04e8c1b03ba06042fa82310b8a05da082c099013607bc03a84e700160414145841b0136067c1458233030203e2082c28b179503e640f8433104503d6119819b098a0602076c0f9110d034e3fe84330fcd026e07680d300020f94145809a81db13ac069800b07b20a2c072c00107b9034e069844f00160a341e740d589c601d2069c4eb018f031c00583d8818f0a34226409d813a0354441409d88660f5204dc00b079d026604c82d500160e74146800107910266005828b07390026231800880e7095c069400d84ae0032014c029005a25ca026c623088900660398018805f00bc000800b012e026425a809b0f3a01342aa8b75080e119c2a58ba71762309404387c70f960f3422080c7013a186430a85ef16da0fcc1398bc8818f00040058ba7010e119c2aa8c250f9611043ce854b0f9a073c11986710ed202de272803c813b0ebc28a87c509e607aa026c02f0136026404b800100161e743e784b508ce1f3427a804d0c2a145411885ab031e065204dc09b174e021a04dc09d16ea108c21080b70866026a05bc00b051620fa04ec097005e026414584b50016210c0638845016e027442040c79766309c0fb40b795062fac21f86d5107d027627a84750a9a18dc31c863b0bee17cc2c586fb093a071428a4099805e000417a8bfb01320a6a04dc00b051620ea04cc2f5172a025c04c827b11b2009c46d409997f611cc04c843311d902665fd85690aae021c5ca817f079a002c219883f0402239c12784750131013627a854b16da180402688ee813313d42a585f90b3218e413888ee809b09c4091402f801600bc048883f009a21145d98288809b002c0178091107e025c4208027009a2dd4421404d80161084144402f851a025c44f802f004e22842aa8c25113a15ac210804c812f024447580970e761e9c1b44097858e02462118228810f021c3e4800b051620f2043c00b0002226c146883c810b0a9c0aa4037816e00da03ec00b0f3901de0e681d9136901c657181cb13c101b60ee81f9179e114a035c099010e0922034c2090485007e04e8bd0801b034c1108a4080170014006800b0dd2305421986ce801b01a4006806b01c203ac036801f01e901b6006806b00d2158412a807100da2fd2038c61d001901b6080856a80d72eac0064069801a01a45d580770c6901a60068559175601f431a405788820142006c005001a002c2b3811c801b13ac002800c80a3152424685b5181d008e25e8096801b003400580230ffa0a3c4604023801a002c2198567046e0a3c3f3400d81b6002c0288ba90ab2084c5d88b97001a2e9c01181710b5618bc118805f00ae0aac1608455013e02cc03487fd0b2622443c8813700d60b3a034c1a7086604143f381990f15014654c805110b6008a020c3ab1225008e2ac800b17620b2200fc025028d00760e48b34801b0c7c161400b8ab2008c00e800d011e002c12a801f172e15ac0de8285020215dc136401f800a002c13e8baf004601a4006801f064e018c0418091078e03b2005c023011e020c006801d0356002c0208b9716e206f406684e90481010600580230356050c2b380050262031a005c567004606ac048808f010601a4031801f001a007454c8ba716e20cd4193807109d22e5c0de80cd0a560e0c005804100d901c654c8005004601a403284cd061210bc35882c509520cca011c005004501860ce819b0ed1008e0308bab0c6a01dc0388061004618d40d08197175600fc12a8559175e03d400080e107920b441ed8147010a026c0db86d680e309f4030c02309d20394011856700c201c421c84eb07ba0a3c45440619532036c272820f0b5613ac25a823106e207d415f83dd08fe13cc0ce80610ca5039601184e91752008c0728433086a108427588a7051e1f5a072c55901b62ec427284eb06e211fc3eb82bf033a04841b240778ab22e5c2b5810100ed00be01788a480fb01dc08084cd0ad901de12a81e3050501c63f2828f115901462ac864e804f13142a384f5030a186428a81cf0375008e01185590ad609542ac861d0291008e011807d0ace031c5cb8ba7004e00bc02880710f72230c45683c9089e22e423a86ab00ee0f342a681f30be9014603884330ab215a425a88b11156085c27388a6804f009c0288071851e139c1ee4051913a230c45683d71172086c21c88c509c622a2013c433004e0a3c1ee83e508060b540f387e300a21aac0f687ac804f10cc21a83d71132229c45888ab00e2009c2718202818f031c23984b501ca055c45683c9089e231c21c8077046622a443c81810235) (ReplayFast.packedGroup 6 0x2aac2e984af00c100ee3d1809903660cb42068b030ba62c5201bc0230002006c0228b7d17521f543d5880d065a04fc27487728047000400d8ba900461e8c01b801b16fa2ea401187ab008a2f943cf803b00b21e74196805d02160efa01dc01b16fa2ea43d5804517ca1e7c209879c8047006c01b80450ade12d42b585450a762dd45f28ba9004613d4020866b010e015c3d7805305560a8c152844305e628ec17881db16d2087460080650d5e05ec118809f0076145c19b86170c2a06bc5b6875f0aea00f421f816680af2f9402080870046006c01b80450566014e04a87f28083008c0178037008a13d400d841300b21b5421f8a830c7217cc0d64023808a006c5be8be50ff61f5401b880d0082019402d802303d61f82020c01b16fa05e40298478806f000400d880b008200f45be8819006e01142b784b5012e086c02b806500a61fb2020c01b0082173c3d380530e2610dc0324041803600043f684e3077500de00d8be500021fe200dc56b0a72006c002806c8037098c2b78b751752006c01b84e9034e149c05b80cc803701a40468263008a02b42b784b516ea2df45f28191013224fc4ad832d003602d451e80bb128e0e2402b8b5b12b2038c5bd84e300822d4a05dc17900a603c205acbe5127e1034205894700a624a2034c08d04c60114056856f096a15ac29d8b7517ca2ea423a828b00d202d43bf819f074a209c01b80b7034e033418f805f025208ec0bd81fc816b02341458ba900d22f944308b7d10e60c54022847d0bea2db4272887109ee0d9c05a886a80d313a45ba8ba9006e098c0d380b700d2033200dc01b064902d65f28ba90daa05f401b80c4811b14441144015811a00541aa834b15e5009619c833b004a02d2022c56b0a7200140368045017615bc5d48b75096a02b40028315017a0a2c01981b4817b219c4a18793049e067c06f40bb8ade2dd427484cc80a7014c2b5853907c605f4182811702c60e0405d400597ca0012022c0010089014e2b5853909fa2f945d480cb02b61b52022cb7500a601143f4867302d1014e5ba800100ca014c21a87da80a7000403280bd16fa2dd440984410ad615143e7880709c6139c01e8053102102f60228b7517ca1fd42e78914808b00045ba804502f210cc03240ad815a02e604e8038806f2d3c01b82f6800b05f400240b7845602da019cbe5175205c4317812905ee02e401940b7843e0bc2056c0d917c101ee613807a804300844e981cb15a500860e480d68037008400d80bf17a90256261809511dd02a600584648147028c03c808680b712e410b401780b6005a053c173001d02760be800f974e0016211800508e211b40628b6f0616003c0ad80fa80ef01dc4f481cb15dd026604d80990f99026e005884100020a3444f409980160a2c420406580b20194401405980b202dc3fe803901322ecc40240998132060c3ec409989d6016204ac47509ea18dc31c863b0bee17cc2c585bb0b2a0cf4289406589d201663e587fd012a200c03287ff174e1fc401c8bb308422014194805880cb1554032409580161e843b78b970ffe2e9c3f887cb065a04fc3fe408989761aac5f9845080f7018c5be40758016182c417828f0f4101be5dd8b8680db0f8c01c40658ad6018e210803880bb130c27a81751246144a02cc4c30785014e1d884c30599011621d870e806300c40088aeb00a601640e38b73157100fe0188011008a019401f806301fa0172034c5270add00fe008803100ca014c022803f16fa039c0af816b055a01a44df81d11556081c08b8a2b16c2049c5454069838e09c40e5881b135627744e7829513222d8408b4065808a00c400880ff00bb00ec07380ef07a5016657581c9164d01160188011008a05ac08482e8808b016401f80310022014c17380e100c603f407382e700c6052c0228065137e07440ec8aab00ba2c5a032c1c7039a072c4d58a1300bb14ac034404585ce018c05e8045038e07340e589ab1322284c103822300ca25a2022c2e700c602f41468b0f137e2a2c53080ad008a076402e81410b522c5c2d28223065e2c62032c14100ba0a3410c81cb142a2614504838d019202a407940639536072c4ce405395d6072c4f3403f806229045c38ba1007e014c0f0818c80a700c40298b2700222b6c1388ba104ae05ac08482e9173a2fc41e9405383922e8401886810526098c0088aeb05ca0844029803100222bac01d8a61028a0ad42e685c30521014e0a98be5019500c60088b7d054e0b640188b87006a2eec0b540358e520032018cb7d054e018c018803397ca2dc400780330df2044a018c06316fa0a9c05583b7029e0b7c1108b71006200d410681f100ca0a3c02940658ece0a2c3ba40638022018c110816a80c72df416f8507029e045a008c065002207540e88063156501965ba821e802301945ba81bf038200440448b7080cb276c0e789ab00c72dd40c3405380160a343b2403980a6139c04c809b03de01b403a803900ca03740e1806301ea08da032c28d00c901b6271805280cb014c04d81ef0132002c06a80f900da019420d8235080a131426984e3179501b6005803908910196273805280c700e42234053818e00e603180e50072026c27384e300c6000401e815d01ea034a01cc0630132026c0f7803901aa00041b040398132026c0f78039013a0f74005807500a6)) (q (ReplayFast.packedGroup 6 0x107c0028c2317f6309400787c10f861edc11681150a7212ac0b680cb02120f8c10f81870f7a064427a8151039e07544d740038172000c00d8009000e0a343e0807b001a1f0a001c555184a000a006c7bd004e1eea000c009000200342108b76801b002404880388007001c146801b0d7500060048007000207340e481c704e20034009800300ee2dcc5944003801200040e681c7000e09c4006801304ea072400182eb14d603fc00a80d1034900560018001039a0724003827514d6002c37a86f88007002400081cd000e003413a81cb0442090c18f805f008e091c12286f3014202cc060898912d6000c0808004800700040e581cd133e001c146801b12e600a40958003132604e40254003800207340e58a0d133e001c13a898903620124146800b1802033c1fb811900061e0c1fc813d0056005a009c64b093e2aec11082da801b001c000827504e2071c0e68009001a192c24f8abb149e0884332810700090036003800104ea09c40d9828d0036003400987bd08e61bd45fd8b7f0f861edc032842102ca1ed2009c00d000e000413a81c9039a002c03d80150026053417580ff14d50056003800104e20734026807701fe09ac083853b0ad90036003800104ea072c0e481cd001a29ac5b98988801b08242ed82ea8003003402a86bd05d6082400680550d7a069c000800d00aa0bac004800b00d6005423980b0802b003402a800703b2013403d82eb0012007c0358243008a1af4146801b0dea2fec01087b708aa01943e1844116350036003828d0036002c00689c3002a007423986f517f61f0c3db806508822c6c011804d01fe041c58b8be108121ed2011c0ab0e55007600a800d1386001c005807b003a008c00586f51801008e03d8015001a270c0058a8d0046040c07f8a9d174228e416c812515de0ab4083872f0ad9008e03d8015001a270c003800b003b013416c82a700dd005600689c3000e0a3400d80af145a0014083810f021a299454e8a390276030c052812b005a0582006c0150012001c146801b001a008c006847303a6001c005801d170e0b6404980ff04dd007600684730012001c14686f517f600bc5dd84c901c622f446688c70882007200ac0070d7a0bac00a807704e625d400686cb0012001c146801b048601ac01080238f8213243d94021801606840d186f50c7a094a00ac2eb0012002c2398085001b002400d8b95005e000426084c9102100260068001001200342e7803a802701ec16c82a70069002601880230aae00342e78b9700f6001c146800b0aca00cc00a800900420cec2e981910c9a00940558b930026077c13880708043003400a80090046159401980310b9e2e5c0068007051a002c09784e703be0c841cd852b004100560118565001a002c29d855704d600fc01985cf172e01ec003828d025e09a400a8bbb01fe022c15380e30676163431083eb1156103c45c4015801a008c29d826900162e5c09785650aae00cc5f885cf000e00dc01e833b002a13a4021403d8016013a01bc07b00160b6415380ab006e05641258072802b005413880788067001c146800d0b9e226421c84e7112d00c6006809b000e0a340118557117600342e788af0a76002c205803108460172018c007051a0e3a011c00d0033173c020400d800e006c14680230f761ecc5cb8ba70f7a1edc196813f09d21d9a003c007001a139c017400d801a173c0058039014e0f2a006c007003601f2003c00b00b2115c02d8571000e308c02b8bfb184a108c25a85390aaa00143d2879b001a1e7c01e84f70962014430385f3087e18ec30c8c0908d610a415783a90f321d0c18787a8801b01642708090800f0164611800100b615c40058c250846173c2aa800d10ba214c003840b0022006410a8030801b016402d85710012309429d85550b9e108c6118001001600cc195832d001a006416c80a300c209a200cc0090b9e108c000800b17422e1c00c803f054e0cfc01a802100c31544021403380b2309429d8bf10b9e308c0058007109a10ec38f4019984a14ec13580eb08460a1c0198a40801b002c097400780b200246128555001604bc00340098012003a003c059184a155429c84231846020402c842317f6001c0ea81cb00322b542958090800f016461285370b9e108c000805b0ae2002c4fe89b9081607240e3868513aa269c0308ba1001a03ac070818d070e0624003406185b201fc4f1405b80b2002c02d807b0002308c61284230b9e218c29d88590816017601f826a80b7002c02d801b0f55016e61380598072006c00584210b9e019421b80e90e09006e03d805900ae115c00d405980ae0a2c147800b086602a421083d1173e112a02bc28b051e098c005802300ea20dc2118c25184615bc29c85450aaa20b40078173051e002c145883310520cb45bb83d3051e002c1458833106220a41f1831508fa17d4300812d09c20dea029c4210009007602981cd038e007456440539636074c0ec81d7155a27045b98adc803b000c58d8b7300390116041808f04910106612803880772fec01c4037844e019c12682dc806708142fd4023813a006e0318005808a008c000801b17ca00143f98ba90f3e2df43fd84e90eda0224270803c800b00dc0118001003601145ba8be5175200140198065088213a40d380b7007606542068041036610dc3824041962a) (ReplayFast.packedGroup 1 0x58001000604bc2aa80188007006c00280650006001c000828d0016014c210801117ca1edc20687b2800b000c003801b00f60004004828d0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16909 : (runProg 6 (evenMask 217) (s16909,get4 s16909 0) p16909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h94 h100 h109 h114 h124 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s16909 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,Z6867,Z1103,Z1103⟩,Z2239,Z3784⟩,⟨⟨(R u7 Z317 7),Z5532,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1389 u92 92),Z7269,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 Z2550 121),Z4326⟩,⟨⟨(R u76 Z576 76),Z5714,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1689 65),Z7613,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2865,Z4930⟩,⟨⟨Z808,Z6758,Z808,Z808⟩,(R u118 Z1962 118),(R (R Z3259 u125 125) u128 128),Z5237⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z6955,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u124 (R u76 Z2284 76) 124),Z3835⟩,⟨⟨Z334,(R Z5593 u100 100),Z334,Z334⟩,⟨Z1487,Z7457,Z1487,Z1487⟩,Z2638,(R Z4446 u114 114)⟩,⟨⟨(R u109 Z641 109),Z5771,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7639,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2911,Z4959⟩,⟨⟨Z895,Z6793,Z895,Z895⟩,(R u71 Z2019 71),Z3413,Z5320⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5448 u100 100) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1229 u84 84),Z7179,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2407,Z4056⟩,⟨⟨(R u71 Z370 71),(R Z5632 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1584,Z7543,Z1584,Z1584⟩,(R u20 Z2676 20),Z4528⟩,⟨⟨(R u7 Z719 7),Z5807,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,Z7799,Z1821,Z1821⟩,(R u121 Z2963 121),Z5005⟩,⟨⟨(R Z968 u84 84),Z6815,(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2077 u100 100),Z3570,Z5349⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5478,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z7223,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u46 Z2469 46),Z4254⟩,⟨⟨(R u76 Z469 76),(R Z5671 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1605,Z7587,Z1605,Z1605⟩,(R u126 (R u118 Z2800 118) 126),Z4602⟩,⟨⟨(R Z779 u12 12),Z6723,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1893 u45 45),Z7834,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z3059 121),Z5039⟩,⟨⟨Z1058,Z6848,Z1058,Z1058⟩,(R Z2160 u58 58),Z3690,Z5372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5404 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u118 Z1115 118),Z6874,(R u118 Z1115 118),(R u118 Z1115 118)⟩,Z2243,Z3801⟩,⟨⟨(R u71 Z321 71),Z5548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1395 28),Z7327,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R Z2582 u54 54) u58 58),Z4342⟩,⟨⟨(R u76 Z583 76),Z5733,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1698 65),Z7617,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2874,Z4942⟩,⟨⟨(R u65 Z843 65),Z6762,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),Z3328,Z5270⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5431 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z6966,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3854⟩,⟨⟨(R u7 Z338 7),Z5601,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7496,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2646,(R Z4472 u100 100)⟩,⟨⟨Z657,(R Z5776 u114 114),Z657,Z657⟩,⟨(R (R Z1764 u100 100) u114 114),Z7703,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u118 Z2920 118),Z4969⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6801,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2030,Z3469,Z5324⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5457,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1233 u84 84),Z7206,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u109 Z2431 109),Z4084⟩,⟨⟨(R u1 Z398 1),Z5637,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1589,Z7564,Z1589,Z1589⟩,(R u20 Z2685 20),Z4562⟩,⟨⟨(R u7 Z725 7),(R Z5842 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z7810,Z1825,Z1825⟩,(R u57 Z3030 57),Z5011⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z6821,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R Z2082 u100 100),Z3594,(R Z5354 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5490,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7229,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2498,Z4278⟩,⟨⟨(R u76 Z479 76),(R Z5689 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1623 28),Z7600,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u126 (R u118 Z2813 118) 126),(R Z4652 u114 114)⟩,⟨⟨Z788,Z6727,Z788,Z788⟩,(R u109 Z1905 109),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R Z5196 u100 100)⟩,⟨⟨Z1072,Z6854,Z1072,Z1072⟩,Z2189,Z3713,Z5377⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5409,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z6878,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2269,Z3809⟩,⟨⟨(R u71 Z326 71),(R Z5566 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u60 60),Z7404,(R (R u28 (R Z1417 u12 12) 28) u60 60),(R (R u28 (R Z1417 u12 12) 28) u60 60)⟩,Z2613,Z4358⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5738 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1704 65),Z7624,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2878,Z4948⟩,⟨⟨(R u65 Z854 65),Z6775,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1992 7),Z3355,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5437 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z6978,Z1182,Z1182⟩,(R (R u109 Z2347 109) u125 125),Z3875⟩,⟨⟨(R u71 Z362 71),Z5612,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1560,Z7508,Z1560,Z1560⟩,Z2664,(R Z4480 u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5782,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1788,Z7717,Z1788,Z1788⟩,(R u57 Z2945 57),Z4984⟩,⟨⟨(R u20 Z922 20),Z6806,(R u20 Z922 20),(R u20 Z922 20)⟩,Z2047,Z3521,Z5333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5467 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1242 57),Z7214,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u109 Z2441 109),Z4120⟩,⟨⟨(R u65 Z427 65),(R Z5654 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1594,Z7576,Z1594,Z1594⟩,Z2735,Z4570⟩,⟨⟨(R u71 Z740 71),Z5847,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,Z7820,Z1830,Z1830⟩,(R u57 Z3034 57),Z5016⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z6827,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R u121 (R u109 Z2115 109) 121),Z3620,(R Z5359 u100 100)⟩⟩,⟨⟨⟨Z269,Z5503,Z269,Z269⟩,⟨(R u28 Z1346 28),Z7259,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2506 u110 110) u128 128),Z4294⟩,⟨⟨Z491,(R Z5699 u100 100),Z491,Z491⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7604,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2826,Z4662⟩,⟨⟨(R u76 Z796 76),Z6743,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1920,Z3211,Z5204⟩,⟨⟨Z1077,Z6859,Z1077,Z1077⟩,Z2210,Z3722,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5416,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),Z6883,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u76 Z2275 76),Z3828⟩,⟨⟨(R u71 Z330 71),(R Z5588 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7418,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2632,(R Z4422 u100 100)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5760,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1724,Z7629,Z1724,Z1724⟩,(R (R Z2904 u54 54) u64 64),Z4953⟩,⟨⟨(R u20 Z875 20),Z6786,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u71 Z2012 71),Z3384,Z5313⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5443 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1217,Z7105,Z1217,Z1217⟩,(R u62 (R u46 Z2365 46) 62),Z3883⟩,⟨⟨(R u71 Z366 71),Z5618,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1580,Z7535,Z1580,Z1580⟩,Z2669,(R Z4494 u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5796 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u100 100),Z7772,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2956 121),(R Z4995 u100 100)⟩,⟨⟨Z961,Z6811,Z961,Z961⟩,Z2059,Z3531,Z5345⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5472,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 Z1270 121),Z7219,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u46 Z2456 46),Z4228⟩,⟨⟨Z440,(R (R Z5666 u100 100) u114 114),Z440,Z440⟩,⟨Z1601,Z7583,Z1601,Z1601⟩,(R u118 Z2755 118),Z4586⟩,⟨⟨(R u71 Z748 71),(R Z5857 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,Z7826,Z1836,Z1836⟩,(R u124 (R u121 Z3048 121) 124),Z5022⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z6834,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R u121 Z2123 121),Z3647,Z5366⟩⟩,⟨⟨⟨Z294,Z5514,Z294,Z294⟩,⟨Z1378,Z7263,Z1378,Z1378⟩,(R u57 Z2518 57),Z4302⟩,⟨⟨(R u76 Z529 76),Z5710,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1659,Z7608,Z1659,Z1659⟩,Z2856,Z4726⟩,⟨⟨Z800,Z6753,Z800,Z800⟩,Z1937,(R (R Z3234 u61 61) u64 64),Z5211⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6863,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2224,Z3778,Z5387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5400,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z6868,Z1105,Z1105⟩,Z2240,Z3786⟩,⟨⟨(R u71 Z318 71),Z5535,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1390 u92 92),Z7275,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u121 Z2551 121),Z4330⟩,⟨⟨(R u76 Z577 76),Z5716,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1692 65),Z7614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2868,(R Z4931 u114 114)⟩,⟨⟨Z811,Z6759,Z811,Z811⟩,(R Z1972 u110 110),(R (R Z3260 u125 125) u128 128),Z5240⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z6960,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u124 (R u76 Z2287 76) 124),Z3837⟩,⟨⟨(R u7 Z335 7),(R Z5595 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7472,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2640,Z4450⟩,⟨⟨Z646,Z5773,Z646,Z646⟩,⟨(R Z1760 u100 100),Z7662,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2914,Z4961⟩,⟨⟨Z907,Z6795,Z907,Z907⟩,(R u71 Z2021 71),Z3415,(R Z5321 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5449 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1230 u84 84),Z7185,(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u109 Z2428 109),Z4068⟩,⟨⟨(R u1 Z389 1),Z5633,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1585,Z7547,Z1585,Z1585⟩,Z2678,Z4544⟩,⟨⟨(R u7 Z720 7),(R Z5838 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z7801,Z1822,Z1822⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5006 u114 114)⟩,⟨⟨Z969,Z6816,Z969,Z969⟩,(R Z2078 u100 100),Z3583,Z5351⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5480,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1288,Z7224,Z1288,Z1288⟩,Z2485,Z4262⟩,⟨⟨(R u76 Z470 76),(R Z5673 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1606,Z7597,Z1606,Z1606⟩,(R u126 (R u118 Z2806 118) 126),Z4610⟩,⟨⟨(R Z783 u12 12),Z6724,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1897 u45 45),Z7847,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z3060 121),Z5041⟩,⟨⟨Z1060,Z6849,Z1060,Z1060⟩,(R (R Z2183 u110 110) u122 122),Z3696,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5405 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1121 118),Z6875,(R u118 Z1121 118),(R u118 Z1121 118)⟩,Z2244,Z3803⟩,⟨⟨(R u71 Z322 71),Z5550,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7328,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R Z2584 u58 58),Z4344⟩,⟨⟨(R u76 Z585 76),Z5734,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1700 65),Z7620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2875,Z4945⟩,⟨⟨(R u65 Z849 65),Z6763,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1986 7),Z3335,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5433,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),Z6967,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3861⟩,⟨⟨(R u7 Z339 7),Z5608,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,Z7497,Z1553,Z1553⟩,Z2648,(R Z4474 u100 100)⟩,⟨⟨Z663,(R Z5778 u114 114),Z663,Z663⟩,⟨Z1765,Z7707,Z1765,Z1765⟩,Z2923,Z4972⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z6802,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,Z2041,Z3470,Z5326⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5458 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1234 u84 84),Z7207,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u109 Z2438 109),Z4094⟩,⟨⟨(R u65 Z415 65),Z5646,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1590,Z7567,Z1590,Z1590⟩,(R u124 Z2697 124),Z4564⟩,⟨⟨(R u71 Z733 71),Z5843,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,Z7812,Z1827,Z1827⟩,(R u57 Z3031 57),Z5012⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z6822,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2083,Z3596,(R Z5356 u100 100)⟩⟩,⟨⟨⟨Z247,Z5491,Z247,Z247⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7246,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2501 u110 110) u128 128),Z4280⟩,⟨⟨(R u76 Z480 76),(R Z5690 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7601,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u126 (R u118 Z2818 118) 126),Z4654⟩,⟨⟨(R u76 Z790 76),Z6729,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u109 Z1908 109),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z5198⟩,⟨⟨Z1074,Z6856,Z1074,Z1074⟩,Z2194,Z3716,Z5378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5411,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),Z6879,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u124 Z2271 124),Z3823⟩,⟨⟨(R u71 Z327 71),Z5569,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,Z7406,Z1447,Z1447⟩,Z2619,Z4366⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5740 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1706,Z7625,Z1706,Z1706⟩,(R (R Z2899 u54 54) u64 64),Z4949⟩,⟨⟨(R u65 Z856 65),Z6777,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1995 7),Z3373,Z5293⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5438,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1195 20),Z6988,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u62 (R u46 Z2360 46) 62),Z3880⟩,⟨⟨(R u71 Z363 71),Z5613,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1566,Z7518,Z1566,Z1566⟩,Z2665,(R Z4486 u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5783,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1791,Z7729,Z1791,Z1791⟩,(R u57 Z2947 57),Z4990⟩,⟨⟨(R u20 Z926 20),Z6807,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2052,Z3527,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5468,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),Z7215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u109 Z2443 109),Z4214⟩,⟨⟨(R u65 Z428 65),(R Z5656 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1595,Z7580,Z1595,Z1595⟩,(R (R Z2740 u54 54) u61 61),Z4574⟩,⟨⟨(R u71 Z742 71),Z5849,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z7823,Z1831,Z1831⟩,(R u124 (R u121 Z3045 121) 124),Z5017⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z6831,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R u121 Z2117 121),Z3642,(R Z5360 u100 100)⟩⟩,⟨⟨⟨Z270,Z5507,Z270,Z270⟩,⟨(R u28 Z1347 28),Z7260,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2507,Z4296⟩,⟨⟨(R Z514 u12 12),(R Z5701 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7605,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2827,Z4670⟩,⟨⟨(R u76 Z797 76),Z6746,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1925,Z3231,Z5207⟩,⟨⟨Z1079,Z6860,Z1079,Z1079⟩,Z2212,Z3763,(R Z5384 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1149 7),Z6904,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u124 (R u76 Z2278 76) 124),Z3829⟩,⟨⟨(R u71 Z331 71),(R Z5589 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7419,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2634,Z4430⟩,⟨⟨Z599,(R Z5768 u114 114),Z599,Z599⟩,⟨Z1726,Z7630,Z1726,Z1726⟩,(R u118 Z2905 118),Z4955⟩,⟨⟨(R u20 Z877 20),Z6788,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u71 Z2013 71),Z3385,Z5314⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5444 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1222,Z7145,Z1222,Z1222⟩,(R u62 (R u46 Z2367 46) 62),Z3884⟩,⟨⟨(R u71 Z367 71),(R Z5619 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1581,Z7537,Z1581,Z1581⟩,(R u20 Z2670 20),(R Z4510 u100 100)⟩,⟨⟨(R u7 Z710 7),Z5798,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u100 100),Z7778,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2957 121),(R Z4999 u100 100)⟩,⟨⟨(R Z964 u84 84),Z6812,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2070,Z3534,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5475 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),Z7220,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u46 Z2458 46),Z4236⟩,⟨⟨Z459,(R Z5667 u100 100),Z459,Z459⟩,⟨Z1602,Z7584,Z1602,Z1602⟩,Z2757,Z4588⟩,⟨⟨(R u71 Z749 71),(R Z5861 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,Z7827,Z1837,Z1837⟩,(R u121 Z3055 121),(R Z5036 u114 114)⟩,⟨⟨Z1023,Z6835,Z1023,Z1023⟩,(R u121 (R u109 Z2126 109) 121),Z3651,Z5368⟩⟩,⟨⟨⟨Z296,Z5516,Z296,Z296⟩,⟨Z1379,Z7264,Z1379,Z1379⟩,(R u121 Z2544 121),Z4310⟩,⟨⟨Z545,(R Z5711 u114 114),Z545,Z545⟩,⟨(R u1 Z1663 1),Z7609,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2859,Z4921⟩,⟨⟨(R u76 Z801 76),Z6755,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1951,(R (R Z3235 u61 61) u64 64),Z5212⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6864,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2236,Z3780,Z5389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5402,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u118 Z1109 118),Z6869,(R u118 Z1109 118),(R u118 Z1109 118)⟩,Z2241,Z3787⟩,⟨⟨(R u71 Z319 71),Z5544,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1391 u92 92),Z7284,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2556 u114 114),Z4332⟩,⟨⟨(R u76 Z579 76),Z5718,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1694 65),Z7615,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2872,Z4937⟩,⟨⟨(R u1 Z823 1),Z6760,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,(R (R Z3261 u125 125) u128 128),(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5426,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z6962,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u109 Z2334 109),Z3840⟩,⟨⟨(R u7 Z336 7),(R Z5597 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7490,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2644,Z4458⟩,⟨⟨Z653,(R Z5774 u114 114),Z653,Z653⟩,⟨(R (R Z1761 u100 100) u114 114),Z7668,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u118 Z2916 118),Z4965⟩,⟨⟨(R Z911 u84 84),Z6798,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u71 Z2022 71),Z3425,Z5322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5453 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1231 u84 84),Z7200,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u109 Z2429 109),(R Z4074 u100 100)⟩,⟨⟨(R u1 Z392 1),Z5634,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1586,Z7550,Z1586,Z1586⟩,(R u20 Z2679 20),Z4554⟩,⟨⟨(R u7 Z722 7),(R Z5839 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,Z7808,Z1823,Z1823⟩,Z3018,Z5007⟩,⟨⟨(R u20 Z971 20),Z6817,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2079 u100 100),Z3589,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5488 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7225,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2487,(R Z4266 u100 100)⟩,⟨⟨(R u76 Z477 76),(R (R Z5687 u100 100) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1611 28),Z7598,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u126 (R u118 Z2807 118) 126),Z4618⟩,⟨⟨(R u76 Z785 76),Z6725,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u109 Z1899 109),Z7852,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u124 Z3105 124),Z5193⟩,⟨⟨Z1067,Z6851,Z1067,Z1067⟩,(R (R Z2185 u110 110) u122 122),Z3707,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5407 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u94 94),Z6876,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2247,Z3805⟩,⟨⟨(R u71 Z324 71),Z5552,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z7330,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,(R (R Z2585 u54 54) u58 58),(R Z4346 u114 114)⟩,⟨⟨(R u76 Z587 76),Z5735,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1701 65),Z7621,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2876,(R Z4946 u114 114)⟩,⟨⟨(R u65 Z851 65),Z6766,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1987 7),Z3351,Z5273⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5434,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),Z6969,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3866⟩,⟨⟨(R u7 Z341 7),Z5610,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1554,Z7498,Z1554,Z1554⟩,Z2660,(R Z4476 u100 100)⟩,⟨⟨Z679,Z5779,Z679,Z679⟩,⟨Z1773,Z7713,Z1773,Z1773⟩,(R Z2929 u128 128),Z4978⟩,⟨⟨(R Z915 u114 114),Z6804,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2042,Z3471,Z5330⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5464,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1235,Z7210,Z1235,Z1235⟩,(R u109 Z2439 109),Z4096⟩,⟨⟨(R u65 Z418 65),Z5651,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1591,Z7569,Z1591,Z1591⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z4566 u114 114)⟩,⟨⟨(R u71 Z736 71),Z5844,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,Z7814,Z1828,Z1828⟩,(R u57 Z3032 57),Z5014⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z6824,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R u57 Z2086 57),Z3609,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨Z267,Z5493,Z267,Z267⟩,⟨(R (R Z1339 u94 94) u122 122),Z7247,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2503 u110 110) u128 128),Z4286⟩,⟨⟨(R u76 Z481 76),(R Z5692 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1640,Z7602,Z1640,Z1640⟩,(R u118 (R Z2821 u114 114) 118),Z4658⟩,⟨⟨(R u76 Z791 76),Z6740,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u109 Z1911 109),(R u124 (R (R Z3121 u92 92) u122 122) 124),Z5199⟩,⟨⟨Z1075,Z6857,Z1075,Z1075⟩,Z2198,Z3718,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),Z6880,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u76 Z2272 76),Z3826⟩,⟨⟨(R u71 Z328 71),Z5580,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z7408,Z1461,Z1461⟩,Z2620,Z4384⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5756,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1712,Z7627,Z1712,Z1712⟩,(R (R Z2900 u54 54) u64 64),Z4951⟩,⟨⟨Z859,Z6780,Z859,Z859⟩,(R u71 Z2007 71),Z3375,Z5294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z7011,Z1197,Z1197⟩,(R u62 (R u46 Z2362 46) 62),Z3881⟩,⟨⟨(R u71 Z364 71),Z5614,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1574,Z7520,Z1574,Z1574⟩,Z2666,(R Z4488 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5785,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1813 u100 100),Z7730,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4991 u100 100)⟩,⟨⟨Z943,Z6809,Z943,Z943⟩,Z2054,Z3528,Z5342⟩⟩,⟨⟨⟨Z141,Z5469,Z141,Z141⟩,⟨(R u121 Z1265 121),Z7216,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2452,Z4216⟩,⟨⟨(R u65 Z430 65),(R Z5658 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1598,Z7581,Z1598,Z1598⟩,(R (R Z2741 u54 54) u61 61),Z4576⟩,⟨⟨(R u71 Z745 71),Z5851,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z7824,Z1833,Z1833⟩,(R u124 (R u121 Z3046 121) 124),Z5018⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z6832,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u121 Z2119 121),Z3644,(R Z5362 u100 100)⟩⟩,⟨⟨⟨Z288,Z5511,Z288,Z288⟩,⟨(R u28 Z1349 28),Z7261,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2509 57),Z4298⟩,⟨⟨(R Z515 u12 12),(R Z5704 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7606,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2830,(R Z4674 u114 114)⟩,⟨⟨Z798,Z6751,Z798,Z798⟩,Z1928,(R (R Z3232 u61 61) u64 64),Z5209⟩,⟨⟨Z1082,Z6861,Z1082,Z1082⟩,Z2220,Z3775,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5419 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),Z6909,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u124 Z2280 124),Z3830⟩,⟨⟨(R u71 Z332 71),(R Z5591 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1484,Z7421,Z1484,Z1484⟩,Z2635,Z4434⟩,⟨⟨(R u109 Z629 109),Z5769,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1743,Z7631,Z1743,Z1743⟩,(R u118 Z2908 118),Z4956⟩,⟨⟨(R u20 Z879 20),Z6789,(R u20 Z879 20),(R u20 Z879 20)⟩,(R u71 Z2016 71),Z3386,(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5445 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1223,Z7154,Z1223,Z1223⟩,(R u62 (R u46 Z2368 46) 62),Z3885⟩,⟨⟨(R u71 Z368 71),Z5622,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1582,Z7539,Z1582,Z1582⟩,Z2672,Z4516⟩,⟨⟨(R u7 Z714 7),Z5801,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z7780,Z1819,Z1819⟩,(R u121 Z2961 121),Z5002⟩,⟨⟨(R Z966 u84 84),Z6813,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2071,Z3563,Z5347⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5476,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z7221,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2459,Z4240⟩,⟨⟨(R Z461 u12 12),(R Z5668 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1603,Z7585,Z1603,Z1603⟩,Z2761,Z4594⟩,⟨⟨(R u71 Z751 71),Z6718,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1839,Z7830,Z1839,Z1839⟩,(R u121 Z3056 121),Z5037⟩,⟨⟨Z1032,Z6837,Z1032,Z1032⟩,(R u121 (R u109 Z2128 109) 121),Z3658,Z5369⟩⟩,⟨⟨⟨Z298,(R Z5522 u100 100),Z298,Z298⟩,⟨Z1386,Z7265,Z1386,Z1386⟩,(R u121 Z2547 121),Z4318⟩,⟨⟨(R u76 Z573 76),Z5712,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1666 1),Z7610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2860,Z4926⟩,⟨⟨(R u76 Z803 76),Z6756,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u118 Z1956 118),Z3257,Z5215⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6865,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2237,Z3782,(R Z5397 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5403 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,Z6872,Z1114,Z1114⟩,Z2242,Z3789⟩,⟨⟨(R u71 Z320 71),(R Z5545 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1392 u92 92),Z7287,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2581 u54 54) u58 58),Z4334⟩,⟨⟨(R u76 Z581 76),(R Z5732 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1695 65),Z7616,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2873,(R Z4940 u100 100)⟩,⟨⟨(R u65 Z840 65),Z6761,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1981 7),(R Z3263 u125 125),(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),Z6963,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u109 Z2339 109),Z3841⟩,⟨⟨(R u7 Z337 7),Z5598,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7492,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2645,Z4466⟩,⟨⟨Z654,(R Z5775 u114 114),Z654,Z654⟩,⟨(R (R Z1762 u100 100) u114 114),Z7701,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u118 Z2917 118),Z4966⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z6799,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R u71 Z2023 71),Z3427,Z5323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5454,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1232,Z7202,Z1232,Z1232⟩,(R u109 Z2430 109),Z4082⟩,⟨⟨(R u1 Z396 1),Z5635,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1588,Z7558,Z1588,Z1588⟩,(R u20 Z2682 20),Z4556⟩,⟨⟨(R u7 Z723 7),(R Z5840 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,Z7809,Z1824,Z1824⟩,(R u57 Z3029 57),Z5008⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z6818,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,(R Z2081 u100 100),Z3593,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5489,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1322,Z7226,Z1322,Z1322⟩,Z2489,Z4274⟩,⟨⟨(R u76 Z478 76),(R Z5688 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1612 28),Z7599,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u126 (R u118 Z2812 118) 126),(R Z4650 u114 114)⟩,⟨⟨Z787,Z6726,Z787,Z787⟩,(R u109 Z1902 109),(R (R u124 (R Z3118 u122 122) 124) u128 128),Z5195⟩,⟨⟨Z1070,Z6852,Z1070,Z1070⟩,(R (R Z2188 u110 110) u122 122),Z3712,(R Z5376 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z6877,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2253,Z3806⟩,⟨⟨(R u71 Z325 71),Z5558,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z7367,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,(R (R Z2586 u54 54) u58 58),Z4350⟩,⟨⟨(R u76 Z590 76),Z5737,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1703 65),Z7623,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2877,Z4947⟩,⟨⟨(R u65 Z853 65),Z6774,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1990 7),Z3353,Z5276⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5436,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),Z6976,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3868⟩,⟨⟨(R u71 Z361 71),(R Z5611 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,Z7499,Z1557,Z1557⟩,Z2662,(R Z4478 u100 100)⟩,⟨⟨Z689,Z5780,Z689,Z689⟩,⟨Z1787,Z7716,Z1787,Z1787⟩,(R u57 Z2939 57),Z4981⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z6805,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,Z2044,Z3501,Z5331⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5466,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1239 57),Z7213,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u109 Z2440 109),Z4108⟩,⟨⟨(R u65 Z424 65),(R Z5653 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1592,Z7571,Z1592,Z1592⟩,Z2719,(R Z4568 u114 114)⟩,⟨⟨(R u71 Z739 71),Z5846,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,Z7818,Z1829,Z1829⟩,(R u57 Z3033 57),(R Z5015 u114 114)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z6825,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u121 Z2112 121),Z3619,(R Z5358 u100 100)⟩⟩,⟨⟨⟨Z268,Z5502,Z268,Z268⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7258,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2504 u110 110) u128 128),(R Z4290 u114 114)⟩,⟨⟨(R u76 Z482 76),(R Z5698 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7603,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2825,Z4660⟩,⟨⟨(R u76 Z795 76),Z6741,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u109 Z1914 109),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z5201⟩,⟨⟨Z1076,Z6858,Z1076,Z1076⟩,Z2207,Z3719,Z5381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5414,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1145 7),Z6881,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u124 Z2274 124),Z3827⟩,⟨⟨(R u71 Z329 71),(R Z5587 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7416,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2623,Z4396⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5757,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1723,Z7628,Z1723,Z1723⟩,(R Z2903 u64 64),Z4952⟩,⟨⟨Z864,Z6785,Z864,Z864⟩,(R u71 Z2010 71),Z3382,Z5297⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5442,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1200 20),Z7020,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u62 (R u46 Z2364 46) 62),Z3882⟩,⟨⟨(R u71 Z365 71),Z5616,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1578,Z7521,Z1578,Z1578⟩,Z2667,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5787,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1814 u100 100),Z7769,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2955 121),(R Z4992 u100 100)⟩,⟨⟨Z958,Z6810,Z958,Z958⟩,Z2058,Z3530,Z5343⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5470,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1268 121),Z7218,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2454,Z4220⟩,⟨⟨(R u65 Z431 65),(R Z5665 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1600,Z7582,Z1600,Z1600⟩,(R (R Z2744 u54 54) u61 61),Z4578⟩,⟨⟨(R u71 Z746 71),(R Z5853 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1834,Z7825,Z1834,Z1834⟩,(R u124 (R u121 Z3047 121) 124),Z5020⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z6833,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u121 (R u109 Z2121 109) 121),Z3645,Z5363⟩⟩,⟨⟨⟨Z291,Z5512,Z291,Z291⟩,⟨Z1358,Z7262,Z1358,Z1358⟩,(R u57 Z2512 57),Z4300⟩,⟨⟨(R Z518 u12 12),(R Z5706 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7607,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2836,(R Z4682 u114 114)⟩,⟨⟨Z799,Z6752,Z799,Z799⟩,Z1931,(R (R Z3233 u61 61) u64 64),(R Z5210 u100 100)⟩,⟨⟨Z1088,Z6862,Z1088,Z1088⟩,Z2222,Z3776,Z5386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5421,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),Z6939,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u76 Z2281 76),Z3833⟩,⟨⟨(R u71 Z333 71),(R (R Z5592 u100 100) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1485,Z7440,Z1485,Z1485⟩,Z2637,Z4442⟩,⟨⟨(R u109 Z635 109),Z5770,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1756,Z7632,Z1756,Z1756⟩,Z2910,Z4957⟩,⟨⟨Z882,Z6791,Z882,Z882⟩,(R u71 Z2018 71),Z3390,Z5318⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5447 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1228,Z7175,Z1228,Z1228⟩,Z2401,Z3886⟩,⟨⟨(R u71 Z369 71),Z5624,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1583,Z7541,Z1583,Z1583⟩,(R u20 Z2673 20),Z4520⟩,⟨⟨(R u7 Z716 7),(R Z5804 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z7798,Z1820,Z1820⟩,(R u121 Z2962 121),Z5003⟩,⟨⟨(R Z967 u84 84),Z6814,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2076,Z3568,Z5348⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5477,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),Z7222,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2463,Z4252⟩,⟨⟨(R Z462 u12 12),(R Z5669 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1604,Z7586,Z1604,Z1604⟩,(R Z2771 u125 125),(R Z4598 u114 114)⟩,⟨⟨Z758,Z6720,Z758,Z758⟩,⟨Z1871,Z7831,Z1871,Z1871⟩,(R u121 Z3057 121),Z5038⟩,⟨⟨Z1049,Z6838,Z1049,Z1049⟩,(R u46 Z2143 46),Z3663,Z5370⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5525 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1388 u92 92),Z7267,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u121 Z2548 121),(R Z4322 u100 100)⟩,⟨⟨(R u76 Z574 76),Z5713,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),Z7612,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2862,Z4927⟩,⟨⟨Z804,Z6757,Z804,Z804⟩,(R u118 Z1960 118),(R (R Z3258 u125 125) u128 128),Z5219⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6866,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2238,Z3783,Z5398⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16909 ok16909)
