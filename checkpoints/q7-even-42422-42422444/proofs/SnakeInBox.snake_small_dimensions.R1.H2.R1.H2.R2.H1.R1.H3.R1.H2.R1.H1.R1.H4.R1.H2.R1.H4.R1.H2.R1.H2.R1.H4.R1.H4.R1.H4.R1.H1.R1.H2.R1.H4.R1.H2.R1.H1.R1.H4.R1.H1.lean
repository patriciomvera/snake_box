import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s36836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 57349) (lf 57349)) (node (lf 2080595991) (lf 1035953267949748324) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 1103475376589717516) (lf 58829979623499) (lf 58829979623499)) (node (lf 6778806307) (lf 7453376399873705295892) (lf 6778806307) (lf 6778806307))) (node (node (lf 1122437) (lf 3244363) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 1008892084880850972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418129) (lf 1103509463195516966) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528037642341) (lf 7674755346455666966554) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027202705) (lf 3457393) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 128657088397396) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 7305586267904576503816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040943823) (lf 7674755370644922777670) (lf 16040943823) (lf 16040943823))) (node (node (lf 48930482233353) (lf 475147) (lf 48930482233353) (lf 48930482233353)) (node (lf 11953868503918561476612) (lf 1117019159478976566) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 122610379350219) (lf 8781316788803793485836) (lf 122610379350219) (lf 122610379350219)) (lf 8121147497))) (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 94568200896536) (lf 10805813401) (lf 10805813401)) (node (lf 1679437) (lf 747680009770287126) (lf 1679437) (lf 1679437)) (node (lf 1876069) (lf 8560009908611962896406) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127554490237064) (lf 131952938975276) (lf 127554490237064) (lf 127554490237064)) (node (lf 15101206673) (lf 1103496269726875696) (lf 15101206673) (lf 15101206673)) (node (lf 16712016101) (lf 7453376406470775062560) (lf 16712016101) (lf 16712016101))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 125359358771296) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 7674566185375712411656) (lf 135804116066455) (lf 135804116066455)) (lf 1085498367919587504)) (node (node (lf 972865490711134356) (lf 15033171979) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125907840311429) (lf 8265096220299510841420) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305037) (lf 8559982881516640485388) (lf 15101305037) (lf 15101305037)) (lf 1941725))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 87650737709102135901454371) (lf 1008889885857595416) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 130306155323533) (lf 1103472079396962336) (lf 130306155323533) (lf 130306155323533)) (node (lf 9003074085041038983332) (lf 7969786155846221561878) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 128654337392778) (lf 14362001462) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134467) (lf 972891876976427088) (lf 14430134467) (lf 14430134467)) (node (lf 1071986469458690218) (lf 8560081973902582349860) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 954848893111279762) (lf 10201686040) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11585104750433446215706) (lf 119852807700534) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 66526426865689) (lf 7453277314084833198088) (lf 66526426865689) (lf 66526426865689)) (lf 111830139851395718072385586)) (node (node (lf 981870491076804746) (lf 16107266160) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15503909063) (lf 8634103167064992415834) (lf 15503909063) (lf 15503909063)) (node (lf 123710025195727) (lf 8560054939110678544396) (lf 123710025195727) (lf 123710025195727)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 1315106069256880132) (lf 9150638986443679940632) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (node (lf 131407143526567) (lf 8781587010278994346006) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 3309929) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 16107044922) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 8559919828922833928200) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856929895) (lf 7453277332776530870314) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117657945956486) (lf 10470088732) (lf 117657945956486) (lf 117657945956486)) (node (lf 13356277955) (lf 1008923970718318646) (lf 13356277955) (lf 13356277955)) (node (lf 136904298930389) (lf 8560262102494514708488) (lf 136904298930389) (lf 136904298930389)) (lf 2007269)) (node (node (lf 10478020867438799912972) (lf 954875280517398604) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14564237449) (lf 1103475376321282056) (lf 14564237449) (lf 14564237449)) (node (lf 1585320401457315872) (lf 7453160227091591118868) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178773)))) (node (node (node (node (lf 548869) (lf 3490079) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1053968765970890854) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1103496267310956556) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181459523) (lf 8560199058696801173524) (lf 7181459523) (lf 7181459523))) (node (node (lf 1253513) (lf 3440973) (lf 1253513) (lf 1253513)) (node (lf 11208532105) (lf 8486484144393913319452) (lf 11208532105) (lf 11208532105)) (node (lf 12396716473473078771728) (lf 1103492970789290026) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1621361844068098148) (lf 8781559990880253329434) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1812111379) (lf 3359091) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 123159664394326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 8559964864919107715080) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856913489) (lf 8560262138778398425162) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929301) (lf 13691347020) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369543875) (lf 981901273039798330) (lf 15369543875) (lf 15369543875)) (node (lf 122610245066907) (lf 7231799293808627335180) (lf 122610245066907) (lf 122610245066907)) (lf 136905708437736))) (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 15100813469) (lf 112160387203096) (lf 15100813469) (lf 15100813469)) (node (lf 44535388872717) (lf 909809595953266710) (lf 44535388872717) (lf 44535388872717)) (node (lf 13134604255219359170596) (lf 7969732112650693017622) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 112710479126669) (lf 3424599) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438747504683) (lf 1035922479140749356) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 1103512762401538096) (lf 5839167571) (lf 5839167571)) (node (lf 2040041) (lf 8191264183819008819232) (lf 2040041) (lf 2040041))) (node (node (lf 46731190509573) (lf 3391869) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691405351) (lf 136354475212896) (lf 3691405351) (lf 3691405351)) (node (lf 9076770979996205891734) (lf 7674584199774221926408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 974965)) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 8634058123372137234508) (lf 56630687883331) (lf 56630687883331)) (node (lf 14832738461) (lf 7453205258689818394636) (lf 14832738461) (lf 14832738461)) (lf 2023647))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 8412670144302153367576) (lf 15235063971) (lf 15235063971)) (node (lf 8707800064226900869260) (lf 1103490771094913056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 57731273252903) (lf 7674728322658879438870) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 3440993) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 15435874358) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1103503968992739416) (lf 1744981) (lf 1744981)) (node (lf 16175177963) (lf 7453250308979743342630) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 954846693215076376) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 131948912001078) (lf 4094124061) (lf 4094124061)) (node (lf 12691900407449987481624) (lf 7453376393276635529224) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 2023651)) (node (node (lf 1286173) (lf 16644137080) (lf 1286173) (lf 1286173)) (node (lf 14564253893) (lf 9150612004428334268512) (lf 14564253893) (lf 14564253893)) (node (lf 15101321423) (lf 7453367388276404027404) (lf 15101321423) (lf 15101321423)) (lf 3293449))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 10469457948) (lf 11611185285) (lf 11611185285)) (node (lf 14027448519) (lf 909817292937314340) (lf 14027448519) (lf 14027448519)) (node (lf 131407143297191) (lf 7305631313796454940698) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3441003) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 119860458373196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 6124985639985762959368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 110620845065368920025317422) (lf 7674755355251759988778) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910037) (lf 954848892238331932) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 1117010363385823286) (lf 13624729795) (lf 13624729795)) (node (lf 16711950553) (lf 5903624713299868942348) (lf 16711950553) (lf 16711950553)) (lf 8121147479)) (node (node (lf 88521223348365) (lf 1117004867103031372) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638077577) (lf 1103492968507588616) (lf 15638077577) (lf 15638077577)) (node (lf 123710025179297) (lf 7453178241490100633620) (lf 123710025179297) (lf 123710025179297)) (lf 3326229)))) (node (node (node (node (lf 548875) (lf 3277089) (lf 548875) (lf 548875)) (node (lf 53328528777233) (lf 1117024658312331376) (lf 53328528777233) (lf 53328528777233)) (node (lf 120410416439491) (lf 1044912087619141644) (lf 120410416439491) (lf 120410416439491)) (node (lf 15369789635) (lf 7305604289999667413014) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 3211601) (lf 352267) (lf 352267)) (node (lf 15637733513) (lf 112161729380396) (lf 15637733513) (lf 15637733513)) (node (lf 15101206735) (lf 1044928579890905130) (lf 15101206735) (lf 15101206735)) (node (lf 16175145191) (lf 7305658338692754096160) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 131955757547606) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 7453178234893030866952) (lf 119311441649815) (lf 119311441649815)) (lf 1657386792662138960)) (node (node (lf 119307817394327) (lf 14228217940) (lf 119307817394327) (lf 119307817394327)) (node (lf 14295867589) (lf 1035953265466703930) (lf 14295867589) (lf 14295867589)) (node (lf 999920078253801626) (lf 8559964867118130970636) (lf 999920078253801626) (lf 999920078253801626)) (lf 1007723))) (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 123155503644696) (lf 15100813457) (lf 15100813457)) (node (lf 1495239061920055308) (lf 1044917585177280534) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 125909316706469) (lf 7674593214670058078230) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 9150593961442522431532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 1103496271203270726) (lf 5839151171) (lf 5839151171)) (node (lf 13355992209000575549482) (lf 8781587015776552484896) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 86321931657363) (lf 3506557) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512780695877238806) (lf 136354743648356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 7674593206973476683784) (lf 53332287348821) (lf 53332287348821)) (lf 974947)) (node (node (lf 50031738724379) (lf 15436177510) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736550504384708614) (lf 8412724220483030745172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332690034719) (lf 8781370831999322030092) (lf 53332690034719) (lf 53332690034719)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3227961) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 8855401009271242670104) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1103500666699710496) (lf 1695823) (lf 1695823)) (node (lf 65427854647335) (lf 7674737329858134196246) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 13690830906) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 1103509466953613406) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16175177957) (lf 7969885243834116915238) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832446984211) (lf 1035911484024225799) (lf 47832446984211) (lf 47832446984211)) (node (lf 1597507) (lf 963886874261880886) (lf 1597507) (lf 1597507)) (node (lf 119311441764505) (lf 8781541966586139164680) (lf 119311441764505) (lf 119311441764505)) (lf 1859763)) (node (node (lf 15944730714125) (lf 119855827861558) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077639) (lf 1103458883646619656) (lf 15638077639) (lf 15638077639)) (node (lf 14967038159) (lf 8191264172823892541452) (lf 14967038159) (lf 14967038159)) (lf 3260685))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 1026915284114751620) (lf 119857237147676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1103512761596231716) (lf 14966972619) (lf 14966972619)) (node (lf 8781695141208057757862) (lf 8781370839695903424538) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715085) (lf 3162479) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 128656551526476) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 7674512142180183867400) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192090855) (lf 8781559999676346351658) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1677910025) (lf 11543085067) (lf 1677910025) (lf 1677910025)) (node (lf 15235375299) (lf 1026943867054456886) (lf 15235375299) (lf 15235375299)) (node (lf 1794139) (lf 6493920523659648335884) (lf 1794139) (lf 1794139)) (lf 7986667575)) (node (node (lf 720662262378037388) (lf 981902375839809622) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1044949476048404616) (lf 1103509461182251016) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1013431976714764496) (lf 8560009907512451268628) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884652056) (lf 7895909108658213191704) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8043708269824413548682) (lf 972858891627593748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504007331) (lf 8781343815899115896854) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 3375445) (lf 1400971) (lf 1400971)) (node (lf 15637815433) (lf 123156845821996) (lf 15637815433) (lf 15637815433)) (node (lf 14027432081) (lf 1103490772168654896) (lf 14027432081) (lf 14027432081)) (node (lf 1908967) (lf 7674611234566125731872) (lf 1908967) (lf 1908967))) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 1450129) (lf 126458467762266) (lf 1450129) (lf 1450129)) (node (lf 118211661586583) (lf 6051252706886319079432) (lf 118211661586583) (lf 118211661586583)) (lf 132507192074449)) (node (node (lf 119307280490633) (lf 14630838362) (lf 119307280490633) (lf 119307280490633)) (node (lf 14295801989) (lf 1080990361923141690) (lf 14295801989) (lf 14295801989)) (node (lf 14832853205) (lf 6125012663782550487052) (lf 14832853205) (lf 14832853205)) (lf 958525))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 131951596797976) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871693) (lf 1103492969715548186) (lf 130305886871693) (lf 130305886871693)) (node (lf 9003074085041039229124) (lf 7453250300183650320406) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204227498147) (lf 9150666019036560490540) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 1103496271471706186) (lf 14698586323) (lf 14698586323)) (node (lf 131407411962059) (lf 7453250307880231714852) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525703317) (lf 774702708119928856) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064422427) (lf 131957099724906) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348761) (lf 7305676339897124077576) (lf 53332287348761) (lf 53332287348761)) (lf 1007699)) (node (node (lf 85232590831888008332066826) (lf 15704612970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14430036163) (lf 9150611998930776129622) (lf 14430036163) (lf 14430036163)) (node (lf 105784551419033653416149022) (lf 7453232280287582666764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404707) (lf 8634103130781108699160) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449747535) (lf 1103512761327796256) (lf 7449747535) (lf 7449747535)) (node (lf 131407277777063) (lf 7969903249436533407766) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 11068316686594672459788) (lf 15033172026) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119311307530437) (lf 5534653800828964536328) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906676909) (lf 8191264187117543702566) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279781031942) (lf 1080947482513244184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6644342851) (lf 1053958868151468086) (lf 6644342851) (lf 6644342851)) (node (lf 16711885015) (lf 8560199052099731406856) (lf 16711885015) (lf 16711885015)) (lf 991349)) (node (node (lf 33537319477269) (lf 126453166161974) (lf 33537319477269) (lf 33537319477269)) (node (lf 15637995657) (lf 1103469878763061256) (lf 15637995657) (lf 15637995657)) (node (lf 53332690018337) (lf 5682272796012252938260) (lf 53332690018337) (lf 53332690018337)) (lf 3244303))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 128653330300956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 1103492970520854566) (lf 16040845519) (lf 16040845519)) (node (lf 1908841) (lf 7453277323980437848090) (lf 1908841) (lf 1908841))) (node (node (lf 11879456905) (lf 3342703) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 5682272789415183171592) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507192058063) (lf 7969903263730184568880) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214797333) (lf 442379) (lf 2214797333) (lf 2214797333)) (node (lf 55530505150531) (lf 1035953265466703926) (lf 55530505150531) (lf 55530505150531)) (node (lf 12765696389844703002650) (lf 7674512144379207122956) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2023655)) (node (node (lf 990879889489035404) (lf 1053962168901124186) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 666609718919331852) (lf 1663051) (lf 1663051)) (node (lf 1013430876934635680) (lf 7453250299084138692628) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162395))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 90117) (lf 90117)) (node (lf 6375596059) (lf 1053967666459263076) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1103478675124649996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181492323) (lf 8560181044298291658772) (lf 7181492323) (lf 7181492323))) (node (node (lf 10268844169) (lf 3342667) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 1053928081825644572) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192721) (lf 792727000757698602) (lf 62128917192721) (lf 62128917192721)) (node (lf 1621357445551800420) (lf 7969903251635556663322) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369121227842879504) (lf 131955623329876) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511432038939215151126) (lf 7453160220494521352200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911055) (lf 7969903275824812474438) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959257) (lf 1138746) (lf 5972959257) (lf 5972959257)) (node (lf 11953940561512599404548) (lf 1080992560946430006) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 122610379350171) (lf 5682272791614206427148) (lf 122610379350171) (lf 122610379350171)) (lf 8121032793))) (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 774702702684110872) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921925) (lf 765694407877148694) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731139264581) (lf 8781370837496880168982) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127555161342088) (lf 136350985551916) (lf 127555161342088) (lf 127555161342088)) (node (lf 16174948497) (lf 1103500667773452336) (lf 16174948497) (lf 16174948497)) (node (lf 1908965) (lf 7674737335355692335136) (lf 1908965) (lf 1908965))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 126458870415456) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 8560009900915381501960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1085498367919390896)) (node (node (lf 972861642219094152) (lf 15033524320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101304989) (lf 6125039685380314759180) (lf 15101304989) (lf 15101304989)) (lf 16376496348))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 1053925882802389016) (lf 11208532131) (lf 11208532131)) (node (lf 130305886822541) (lf 1103473178908606496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1892455) (lf 8560081966206000955414) (lf 1892455) (lf 1892455))) (node (node (lf 647179) (lf 3342687) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 14630469686) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1103503968455868496) (lf 14430134419) (lf 14430134419)) (node (lf 1071986469458493610) (lf 7453367401470543560740) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954846693886673028) (lf 83571943850008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178115550791936065562) (lf 123151745237046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769369) (lf 7453367386077380771848) (lf 66526963769369) (lf 66526963769369)) (lf 2023669)) (node (node (lf 119857237680266) (lf 16643981319) (lf 119857237680266) (lf 119857237680266)) (node (lf 127008023044291) (lf 8855491117547673960538) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321435) (lf 7453277316283856453644) (lf 15101321435) (lf 15101321435)) (lf 3211529))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 94568469331996) (lf 11611185315) (lf 11611185315)) (node (lf 7449731143) (lf 1103490771363348516) (lf 7449731143) (lf 7449731143)) (node (lf 127008828350631) (lf 8560262110191096102934) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 3342697) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 16643981370) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 5534689829625983565832) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856897103) (lf 8560081977201117233194) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117657878806662) (lf 10469212171) (lf 117657878806662) (lf 117657878806662)) (node (lf 13624713411) (lf 1026938369496236086) (lf 13624713411) (lf 13624713411)) (node (lf 123709622493337) (lf 8781695088973470040072) (lf 123709622493337) (lf 123709622493337)) (lf 2007253)) (node (node (lf 88521223397525) (lf 981896878281670732) (lf 88521223397525) (lf 88521223397525)) (node (lf 15637979273) (lf 1103478674856214536) (lf 15637979273) (lf 15637979273)) (node (lf 1585320401457250336) (lf 7969669061156398088212) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195157)))) (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 53328528793629) (lf 1080990363735162982) (lf 53328528793629) (lf 53328528793629)) (node (lf 129206509478091) (lf 936825696562053132) (lf 129206509478091) (lf 129206509478091)) (node (lf 7181459491) (lf 8560226080294565445652) (lf 7181459491) (lf 7181459491))) (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 15637733541) (lf 8634058096983858167836) (lf 15637733541) (lf 15637733541)) (node (lf 14027448525) (lf 909820591472197674) (lf 14027448525) (lf 14027448525)) (node (lf 132506789404901) (lf 8560262112390119358490) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 1369155862660497424) (lf 125358687682646) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610110881991) (lf 8781325793804024987656) (lf 122610110881991) (lf 122610110881991)) (lf 62129856913457)) (node (node (lf 84122774184073) (lf 14227767303) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747289283) (lf 1008926169741606970) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245001371) (lf 7305586270103599759372) (lf 122610245001371) (lf 122610245001371)) (lf 136905708437720))) (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 116558433779736) (lf 10805780625) (lf 10805780625)) (node (lf 1495239061920104516) (lf 1103492969447112726) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13134604253569890156580) (lf 8560027923010472411158) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 58826892337187) (lf 1053936877918666796) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107603027) (lf 1103496271069052996) (lf 6107603027) (lf 6107603027)) (node (lf 1925227) (lf 8560199065293870940192) (lf 1925227) (lf 1925227))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691405335) (lf 126459138850916) (lf 3691405335) (lf 3691405335)) (node (lf 9076798002144061472918) (lf 7231871349203642138632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 958563)) (node (node (lf 17044376608787) (lf 15301959780) (lf 17044376608787) (lf 17044376608787)) (node (lf 56630687948871) (lf 9150593979034708475980) (lf 56630687948871) (lf 56630687948871)) (node (lf 8265136760400524181660) (lf 7674566187574735667212) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1958111))) (node (node (node (lf 2483200005) (lf 3326257) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 8634031073187070640152) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 909815093511405600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 56631493189671) (lf 8560172038198548529174) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81605370723245044590002182) (lf 3473761) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538124898341) (lf 15704342582) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369477) (lf 1103509466550960216) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906726117) (lf 7453277330577507614758) (lf 15906726117) (lf 15906726117))) (node (node (lf 30238650343447) (lf 981868287690473483) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 954875276826345526) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 7674737322161552801800) (lf 123709622509781) (lf 123709622509781)) (lf 2023635)) (node (node (lf 18143888236565) (lf 112159514787894) (lf 18143888236565) (lf 18143888236565)) (node (lf 15637995717) (lf 134699302215688) (lf 15637995717) (lf 15637995717)) (node (lf 122610245099727) (lf 7453376395475658784780) (lf 122610245099727) (lf 122610245099727)) (lf 3326217))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 112160655638556) (lf 15369347237) (lf 15369347237)) (node (lf 14966989007) (lf 1103496268921569316) (lf 14966989007) (lf 14966989007)) (node (lf 135805189808295) (lf 7453205266386399789082) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3457387) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 123158993305676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 6493920521460625080328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13503521126143666798638) (lf 7969903260431649685546) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 18143619768329) (lf 981870490002604060) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 1008926169741606966) (lf 14161600707) (lf 14161600707)) (node (lf 15101272217) (lf 6051198665889813790732) (lf 15101272217) (lf 15101272217)) (lf 8121147447)) (node (node (lf 121506840682645) (lf 963886877818667092) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638143113) (lf 1103496267042521096) (lf 15638143113) (lf 15638143113)) (node (lf 123709890961569) (lf 7969687075554907602964) (lf 123709890961569) (lf 123709890961569)) (lf 3162391)))) (node (node (node (node (lf 286739) (lf 3293473) (lf 286739) (lf 286739)) (node (lf 53328528744465) (lf 6346382606463792283672) (lf 53328528744465) (lf 53328528744465)) (node (lf 129206509461699) (lf 765693308365520916) (lf 129206509461699) (lf 129206509461699)) (node (lf 15369789603) (lf 7453178242589612261398) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 3244369) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 116559775957036) (lf 11879620745) (lf 11879620745)) (node (lf 16174948559) (lf 1103509463463952426) (lf 16174948559) (lf 16174948559)) (node (lf 16175145191) (lf 7453232291282698944544) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013707411) (lf 3539315) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 136353804124246) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 7674539163777948139528) (lf 135804250415255) (lf 135804250415255)) (lf 1657386792662138928)) (node (node (lf 119307280507017) (lf 14362402902) (lf 119307280507017) (lf 119307280507017)) (node (lf 15369609413) (lf 1053967664244621370) (lf 15369609413) (lf 15369609413)) (node (lf 990912328639266970) (lf 8781325796003048243212) (lf 990912328639266970) (lf 990912328639266970)) (lf 1007707))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 1008894837687255184) (lf 125354526933016) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114912724082885) (lf 1103469879971020826) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307766132901) (lf 7969741119849947774998) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 8855464070661142249516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839151123) (lf 1103500669249847366) (lf 5839151123) (lf 5839151123)) (node (lf 13355992209000575352874) (lf 8560262115688654241824) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120623129) (lf 128658296356966) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882133) (lf 8560036922513145774088) (lf 66526426882133) (lf 66526426882133)) (lf 974931)) (node (node (lf 32437673615379) (lf 15704342535) (lf 32437673615379) (lf 32437673615379)) (node (lf 12027736550504854511622) (lf 8855446078252865290324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332690001999) (lf 7453223273088327909388) (lf 53332690001999) (lf 53332690001999)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3277113) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 8855419023669752184856) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 1103503965234642976) (lf 5436465227) (lf 5436465227)) (node (lf 108203214782563847118798886) (lf 8191246163922941165590) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695883) (lf 3391845) (lf 1695883) (lf 1695883)) (node (lf 33538393350157) (lf 14227767354) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308436063486623764) (lf 1103512765488545886) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16175177933) (lf 8191246172719034187814) (lf 16175177933) (lf 16175177933))) (node (node (lf 84022336846697872777953286) (lf 1053925882802143239) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1008922871206674486) (lf 4765294659) (lf 4765294659)) (node (lf 15101272279) (lf 7674755336560062316552) (lf 15101272279) (lf 15101272279)) (lf 1728691)) (node (node (lf 33537051025429) (lf 119856096297014) (lf 33537051025429) (lf 33537051025429)) (node (lf 14027382921) (lf 1103463281693196296) (lf 14027382921) (lf 14027382921)) (node (lf 1008928926708973774) (lf 8560199054298754662412) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1103478676869480486) (lf 16040714443) (lf 16040714443)) (node (lf 9076843046387410583718) (lf 7453223280784909303834) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 3244399) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 131955086458956) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 7969660047360073564168) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194347) (lf 7453367408067613327408) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945346057) (lf 11543863340) (lf 48929945346057) (lf 48929945346057)) (node (lf 8338874188302428700867) (lf 1053965465221333046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (lf 2040055)) (node (node (lf 990879889489084564) (lf 1008926172627337306) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1044953874094915720) (lf 1103512759717183496) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1013431976714764448) (lf 7453223277486374420500) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884619280) (lf 8412417942723020161048) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634004080183119200394) (lf 1103469879702585366) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772442819) (lf 7305631311597431685142) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 3391829) (lf 1663115) (lf 1663115)) (node (lf 96768164659336) (lf 125355869110316) (lf 96768164659336) (lf 96768164659336)) (node (lf 123709085556881) (lf 909823889604427824) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145189) (lf 7453277327278972731424) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 1974449) (lf 128657491050586) (lf 1974449) (lf 1974449)) (node (lf 135804653068487) (lf 6125039683181291503624) (lf 135804653068487) (lf 135804653068487)) (lf 132507192074417)) (node (node (lf 119307817394313) (lf 14630469643) (lf 119307817394313) (lf 119307817394313)) (node (lf 15369543813) (lf 1080992560946430010) (lf 15369543813) (lf 15369543813)) (node (lf 14832853197) (lf 7231817308207136849932) (lf 14832853197) (lf 14832853197)) (lf 208915397509180))) (node (node (node (lf 1089541) (lf 3506477) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 136349643374616) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 909811795379175450) (lf 130306155323589) (lf 130306155323589)) (node (lf 9003074085041039229092) (lf 8560054944608236683286) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 139275) (lf 3539291) (lf 139275) (lf 139275)) (node (lf 94569476931722) (lf 475190) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 1103503968053215306) (lf 14295916739) (lf 14295916739)) (node (lf 131407411765419) (lf 7969759141945038684196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108257235077) (lf 10200743943) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 136355146301546) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882073) (lf 7453250292487068925960) (lf 66526426882073) (lf 66526426882073)) (lf 811091)) (node (node (lf 85232590957989897410068490) (lf 16107044871) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503777987) (lf 9150621006130030886998) (lf 15503777987) (lf 15503777987)) (node (lf 12913153249393488019486) (lf 7231889365801174908940) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3440955) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404677) (lf 9150611964845915668504) (lf 55528357404677) (lf 55528357404677)) (node (lf 5302214727) (lf 1103473179177041956) (lf 5302214727) (lf 5302214727)) (node (lf 135805324288199) (lf 8560199059796312801302) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140957193) (lf 3457383) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 15301640250) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 7231754255613330292744) (lf 119311307530389) (lf 119311307530389)) (node (lf 15906480301) (lf 8560199068592405823526) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879251) (lf 1116976279800709144) (lf 118207768879251) (lf 118207768879251)) (node (lf 5033746499) (lf 1080980466318344246) (lf 5033746499) (lf 5033746499)) (node (lf 14564384921) (lf 8781559980984648679432) (lf 14564384921) (lf 14564384921)) (lf 958565)) (node (node (lf 10478020867438799962132) (lf 128651921014838) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15638077637) (lf 1103472077786349576) (lf 15638077637) (lf 15638077637)) (node (lf 53332689952801) (lf 5903633724897170210836) (lf 53332689952801) (lf 53332689952801)) (lf 3260687))) (node (node (node (lf 1188963496369373188) (lf 3342663) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 131951865233436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 1103496269055787046) (lf 1712209) (lf 1712209)) (node (lf 62129454243941) (lf 7453367395972985421850) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940553) (lf 3375473) (lf 14026940553) (lf 14026940553)) (node (lf 11142328842871013457958) (lf 123159530176596) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 47834326425623) (lf 5903633718300100444168) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194319) (lf 8191264192615101841456) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677893641) (lf 1138742) (lf 1677893641) (lf 1677893641)) (node (lf 55531042021443) (lf 1080989262411497526) (lf 55531042021443) (lf 55531042021443)) (node (lf 12765696389844702937114) (lf 7969660049559096819724) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2023639)) (node (node (lf 2214846491) (lf 1080983766665396314) (lf 2214846491) (lf 2214846491)) (node (lf 50033081294923) (lf 1103466580496564236) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859683) (lf 8560054943508725055508) (lf 1859683) (lf 1859683)) (lf 3195163))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 1080989264223535204) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 909804098395127820) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6913024067) (lf 7674755343157132083220) (lf 6913024067) (lf 6913024067))) (node (node (lf 10268844169) (lf 3375437) (lf 10268844169) (lf 10268844169)) (node (lf 126455045701766) (lf 1080949679992520732) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396644407632502292496) (lf 1103478677137915946) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1621361843598311524) (lf 8191264180520473935898) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497452) (lf 136353669906516) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 103367511405016791359471638) (lf 7674521149379438624776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1080995317913796814) (lf 8560226109981379395658) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5972893705) (lf 13691314252) (lf 5972893705) (lf 5972893705)) (node (lf 13758931139) (lf 1117021358502264886) (lf 13758931139) (lf 13758931139)) (node (lf 121510733373595) (lf 5903633720499123699724) (lf 121510733373595) (lf 121510733373595)) (lf 13872496543863466164312))) (node (node (node (lf 1138823) (lf 3260711) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 10200989720) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921869) (lf 1103478675795738646) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731139018789) (lf 6493992586751244533782) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127555161325704) (lf 94561892745260) (lf 127555161325704) (lf 127555161325704)) (node (lf 8855446076609906966672) (lf 1103503966308384816) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712081641) (lf 7674755349754201849888) (lf 16712081641) (lf 16712081641))) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405347) (lf 128657893703776) (lf 3691405347) (lf 3691405347)) (node (lf 8191327264458147414166) (lf 8781370829800298774536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1085498367650955440)) (node (node (lf 972865490711134344) (lf 15301640199) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630279) (lf 8265105227498765598796) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 6272613637970259607564) (lf 14832804045) (lf 14832804045)) (lf 16577847519))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 1116976278525100056) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 765699905435287584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61029942616135) (lf 8781442895090918227990) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 3375457) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 15033172022) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1103509466014089296) (lf 14698569923) (lf 14698569923)) (node (lf 1062978719843958954) (lf 7674755351953225105444) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 954848892909928580) (lf 83572212285464) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 126450682773558) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691792317210438565912) (lf 7674728314962298044424) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2007267)) (node (node (lf 981870491076804746) (lf 16644104312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8486466157489704943750) (lf 9150639022727563657306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025162959) (lf 7674638245168773726220) (lf 123710025162959) (lf 123710025162959)) (lf 3227913))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 774704901438930972) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 909817292534661156) (lf 7449862223) (lf 7449862223)) (node (lf 135805726941383) (lf 8781650060673777647638) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 3359083) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 116561923440716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 5682263782215928414216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856897071) (lf 7453367404769078444074) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 10470121500) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 1035945568885194806) (lf 14161584323) (lf 14161584323)) (node (lf 16711885013) (lf 5534689831825006821388) (lf 16711885013) (lf 16711885013)) (lf 2023543)) (node (node (lf 88521223397517) (lf 1026932874555457612) (lf 88521223397517) (lf 88521223397517)) (node (lf 15638143185) (lf 1103489669972656136) (lf 15638143185) (lf 15638143185)) (node (lf 1585320401054597152) (lf 8559964871516177481748) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227925)))) (node (node (node (node (lf 155659) (lf 3211553) (lf 155659) (lf 155659)) (node (lf 53328528793625) (lf 1080992562758418538) (lf 53328528793625) (lf 53328528793625)) (node (lf 129206375243971) (lf 972854493581082636) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504023779) (lf 8560262109091584475156) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3490125) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 11543167020) (lf 11879637129) (lf 11879637129)) (node (lf 123709085573325) (lf 1103496269324222506) (lf 123709085573325) (lf 123709085573325)) (node (lf 15638257893) (lf 8781623041275036631066) (lf 15638257893) (lf 15638257893))) (node (node (lf 5570256915) (lf 3424627) (lf 5570256915) (lf 5570256915)) (node (lf 1369155862660481040) (lf 126458199326806) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 122610110881943) (lf 5903651732698609958920) (lf 122610110881943) (lf 122610110881943)) (lf 62129856716849)) (node (node (lf 119307280507029) (lf 14228185172) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907840311491) (lf 1026940568519524410) (lf 125907840311491) (lf 125907840311491)) (node (lf 999920078253867210) (lf 7453160222693544607756) (lf 999920078253867210) (lf 999920078253867210)) (lf 1121531563521933528))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 123705863905425) (lf 117657945423896) (lf 123705863905425) (lf 123705863905425)) (node (lf 1495239061920104460) (lf 1103500666028621846) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13134604255219358924836) (lf 8781388851895389683734) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 112710479093893) (lf 3227993) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 1080958476085542956) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 1103503967650562116) (lf 5704933443) (lf 5704933443)) (node (lf 61030076604459) (lf 8781559994178788212768) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691307031) (lf 128658162139236) (lf 3691307031) (lf 3691307031)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 958515)) (node (node (lf 32437673631771) (lf 15436144742) (lf 32437673631771) (lf 32437673631771)) (node (lf 12027664488512300269574) (lf 8412679184486756958292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1826911) (lf 7969714092754625363980) (lf 1826911) (lf 1826911)) (lf 16510730462))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 8855392002071987912728) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 1103492970118201376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 65428391780423) (lf 8781532967083465801750) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187979) (lf 3490145) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 16107044918) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 1044953869060997208) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906726093) (lf 7453367402570055188518) (lf 15906726093) (lf 15906726093))) (node (node (lf 47830836387863) (lf 1008889888743620632) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450145) (lf 1026932871938015286) (lf 1450145) (lf 1450145)) (node (lf 14564384981) (lf 7969885227341442498568) (lf 14564384981) (lf 14564384981)) (lf 2023603)) (node (node (lf 18143888236557) (lf 116557561364534) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277897) (lf 134701986570288) (lf 13356277897) (lf 13356277897)) (node (lf 14967070935) (lf 7674755338759085572108) (lf 14967070935) (lf 14967070935)) (lf 3195149))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 116558702215196) (lf 15369281669) (lf 15369281669)) (node (lf 16040730831) (lf 1103503965503078436) (lf 16040730831) (lf 16040730831)) (node (lf 9076870068535266394310) (lf 7674566195271317061658) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 3506539) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 125358016593996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834291348) (lf 7305577260705321746440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13503521126143398363182) (lf 8191264189316566958122) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214797335) (lf 1053928084040663068) (lf 2214797335) (lf 2214797335)) (node (lf 15235342531) (lf 1035947767908483126) (lf 15235342531) (lf 15235342531)) (node (lf 16711884953) (lf 6124985642184786214924) (lf 16711884953) (lf 16711884953)) (lf 7986798679)) (node (node (lf 121506840682637) (lf 981901276328181844) (lf 121506840682637) (lf 121506840682637)) (node (lf 1044953874766020804) (lf 1103500665089097736) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 123709890896033) (lf 7453205263087864905748) (lf 123709890896033) (lf 123709890896033)) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3326241) (lf 548883) (lf 548883)) (node (lf 10625473221738958618640) (lf 85772107743256) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129207314800843) (lf 1103478675661520916) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772475619) (lf 7969687076654419230742) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155211) (lf 3293521) (lf 1155211) (lf 1155211)) (node (lf 15637815461) (lf 117659287601196) (lf 15637815461) (lf 15637815461)) (node (lf 15101206733) (lf 1103512761998884906) (lf 15101206733) (lf 15101206733)) (node (lf 16712016103) (lf 7674593220167616217120) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 123159932829786) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 7969687068957837836296) (lf 122609976631495) (lf 122609976631495)) (lf 1657386792661942320)) (node (node (lf 88520954912905) (lf 14362001419) (lf 88520954912905) (lf 88520954912905)) (node (lf 13758931077) (lf 1080989262411497530) (lf 13758931077) (lf 13758931077)) (node (lf 999919527894007962) (lf 5903651734897633214476) (lf 999919527894007962) (lf 999919527894007962)) (lf 1007675))) (node (node (node (lf 1597587) (lf 3375405) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 1103478676064174106) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474179749) (lf 8560036930209727168534) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532266470469812234) (lf 9150611975841031946284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6107586627) (lf 1103503967784779846) (lf 6107586627) (lf 6107586627)) (node (lf 13355992207350703931434) (lf 8560289137286418513952) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 171531867439128) (lf 131956831289446) (lf 171531867439128) (lf 171531867439128)) (node (lf 48934106603545) (lf 8781397851398063046664) (lf 48934106603545) (lf 48934106603545)) (lf 974899)) (node (node (lf 50031738740763) (lf 15704580202) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768159698950) (lf 8412724221582542372950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690001951) (lf 7969732107153134878732) (lf 53332690001951) (lf 53332690001951)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3309881) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 8412724187497681911832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1103509462792863776) (lf 5436465223) (lf 5436465223)) (node (lf 128108608643271) (lf 8560181045397803286550) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (node (lf 11068316686594672508940) (lf 14362001466) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 102762974708232082422267924) (lf 1103512766159634536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177901) (lf 7674755353052736733222) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517438318590189256710) (lf 1053925885017407512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 1026937269984591926) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930391) (lf 7969903241739952013320) (lf 136904298930391) (lf 136904298930391)) (lf 1108019663920054450)) (node (node (lf 33537051025421) (lf 123154631229494) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638143175) (lf 1103464381204840456) (lf 15638143175) (lf 15638143175)) (node (lf 1843297) (lf 8781559983183671934988) (lf 1843297) (lf 1843297)) (lf 3162383))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 125354795368476) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 1103490771497566246) (lf 14966972615) (lf 14966972615)) (node (lf 9076870068535266164902) (lf 7453232287984164061210) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 136353133035596) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8191020976244990836744) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192090831) (lf 7453376415266868084784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5972893719) (lf 442375) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 1080987063388209206) (lf 1613893) (lf 1613893)) (node (lf 50033349713947) (lf 7305577262904345001996) (lf 50033349713947) (lf 50033349713947)) (lf 16712130791)) (node (node (lf 990879889489084556) (lf 1026940571136852058) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1044953874766020744) (lf 666609718516678668) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1013431976714698912) (lf 8560027921910960783380) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326231)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 10625756950164750401552) (lf 8855139800492854706200) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8634058124478226456714) (lf 1103472078725873686) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772442787) (lf 7453205264187376533526) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 127555161342116) (lf 126455380754476) (lf 127555161342116) (lf 127555161342116)) (node (lf 132505178579089) (lf 1103492971191943216) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145189) (lf 7453367399271520305184) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 131956025983066) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 7305631303900850290696) (lf 122609976533143) (lf 122609976533143)) (lf 132507057660081)) (node (node (lf 720660063086346376) (lf 14630871130) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377247941) (lf 1117021358502264890) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 7453178237092054122508) (lf 14832853149) (lf 14832853149)) (lf 2007277))) (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 3422871587) (lf 954846689523843096) (lf 3422871587) (lf 3422871587)) (node (lf 114912724033677) (lf 1103500666297057306) (lf 114912724033677) (lf 114912724033677)) (node (lf 9003056068993060733092) (lf 7231916392896497319958) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 253969) (lf 3162463) (lf 253969) (lf 253969)) (node (lf 128654404575370) (lf 13690830902) (lf 128654404575370) (lf 128654404575370)) (node (lf 14295916691) (lf 1103509465611436106) (lf 14295916691) (lf 14295916691)) (node (lf 129207851638955) (lf 8560054952304818077732) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670533) (lf 10201653272) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104750433446281258) (lf 136355548954736) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66526963769429) (lf 7674611221371986198536) (lf 66526963769429) (lf 66526963769429)) (lf 811059)) (node (node (lf 120407060603027) (lf 16107233392) (lf 120407060603027) (lf 120407060603027)) (node (lf 14430101703) (lf 8486511200076538052698) (lf 14430101703) (lf 14430101703)) (node (lf 12913148743045081579550) (lf 7453250294686092181516) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3473723) (lf 13221666949) (lf 13221666949)) (node (lf 1315075282931302404) (lf 9150620972045170425880) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6375989323) (lf 1103475378200330276) (lf 6375989323) (lf 6375989323)) (node (lf 128108608413863) (lf 8781559988681230073878) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3178857) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 15435874362) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 7453115184498247565320) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855504637150434525356) (lf 8781559997477323096102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83573018345606) (lf 774704907143184412) (lf 83573018345606) (lf 83573018345606)) (node (lf 6644359235) (lf 1117009263874179126) (lf 6644359235) (lf 6644359235)) (node (lf 136903762043033) (lf 8560226073697495678984) (lf 136903762043033) (lf 136903762043033)) (lf 958549)) (node (node (lf 10478020867438799962124) (lf 128652189450294) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14027366537) (lf 1103473177297993736) (lf 14027366537) (lf 14027366537)) (node (lf 53332287299617) (lf 6124994653782087483412) (lf 53332287299617) (lf 53332287299617)) (lf 3293455))) (node (node (node (lf 1188963496839159814) (lf 3162443) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912192639614982) (lf 136349911810076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192783) (lf 1103500667102363686) (lf 62128917192783) (lf 62128917192783)) (node (lf 66527500755045) (lf 7453376403172240179226) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3408241) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 6124994647185017716744) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040943847) (lf 8560199074089963962416) (lf 16040943847) (lf 16040943847))) (node (node (lf 5972893717) (lf 475143) (lf 5972893717) (lf 5972893717)) (node (lf 55531042086981) (lf 1053968763756265526) (lf 55531042086981) (lf 55531042086981)) (node (lf 12765696388194831515674) (lf 8191020978444014092300) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16577781975)) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 58829174317131) (lf 1103469879031496716) (lf 58829174317131) (lf 58829174317131)) (node (lf 6913040483) (lf 7453277320681902964756) (lf 6913040483) (lf 6913040483)) (lf 3277083))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (node (lf 10551960966121102983190) (lf 1117018061242564708) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 99740291233317385788735498) (lf 909804098797781004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6913024035) (lf 7969903248337021779988) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187977) (lf 3391821) (lf 1187977) (lf 1187977)) (node (lf 11879637157) (lf 8265123215508996046876) (lf 11879637157) (lf 11879637157)) (node (lf 12396716465226540220432) (lf 909820591069544490) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1621361844068098150) (lf 8560199061995336056858) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1543675923) (lf 3539313) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 119861129461846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215052822) (lf 7969669054559328321544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1974385) (lf 8781587038866296668234) (lf 1974385) (lf 1974385))) (node (node (lf 84628054144109948558278664) (lf 13690830859) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 14295802051) (lf 981896874993221690) (lf 14295802051) (lf 14295802051)) (node (lf 122610245066955) (lf 6124994649384040972300) (lf 122610245066955) (lf 122610245066955)) (lf 1121531563521933528))) (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 10201022488) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 1103490770423824406) (lf 42336231399437) (lf 42336231399437)) (node (lf 13134604255219359170628) (lf 7453223278585886048278) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 1008900880973873196) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1103509463866605616) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 7969903254934091546656) (lf 1974505) (lf 1974505))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 12013813906) (lf 131956428636256) (lf 12013813906) (lf 12013813906)) (node (lf 9076798002144061571222) (lf 7453223270889304653832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1085497268139327664)) (node (node (lf 972865490711117960) (lf 15301927012) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 56630151012419) (lf 9150548943038434689100) (lf 56630151012419) (lf 56630151012419)) (node (lf 14832803997) (lf 7305631306099873546252) (lf 14832803997) (lf 14832803997)) (lf 2023663))) (node (node (node (lf 2483134469) (lf 3260721) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 981868287690752024) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 1103489671583268896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61029942616103) (lf 7453367393773962166294) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 3408225) (lf 647199) (lf 647199)) (node (lf 33538393350187) (lf 15301640246) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 1103512764549021776) (lf 14698569875) (lf 14698569875)) (node (lf 1071985919098699946) (lf 7969903257133114802212) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 954848893111279748) (lf 918817896196046872) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4094124077) (lf 128649974464566) (lf 4094124077) (lf 4094124077)) (node (lf 12691900407449987498008) (lf 8781532959386884407304) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2007251)) (node (node (lf 119857170497674) (lf 16643981323) (lf 119857170497674) (lf 119857170497674)) (node (lf 14027382981) (lf 9150666044325327929434) (lf 14027382981) (lf 14027382981)) (node (lf 15101321431) (lf 8560081960708442816524) (lf 15101321431) (lf 15101321431)) (lf 3260681))) (node (node (node (lf 319495) (lf 3457347) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 10469425180) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 1103492970386636836) (lf 14027448523) (lf 14027448523)) (node (lf 135805726941351) (lf 8781695096670051434518) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 3391851) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 117661435084876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406036) (lf 5903624711100845686792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13503521126143666995278) (lf 7453376411968333201450) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 18143619768341) (lf 85771235541020) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 1053959967663112246) (lf 15235326147) (lf 15235326147)) (node (lf 14564368537) (lf 5682263784414951669772) (lf 14564368537) (lf 14564368537)) (lf 8121147495)) (node (node (lf 86322065875085) (lf 1080976070084001868) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564335753) (lf 1103490769484300296) (lf 14564335753) (lf 14564335753)) (node (lf 123710025179345) (lf 8781325800401094754324) (lf 123710025179345) (lf 123710025179345)) (lf 3293461)))) (node (node (node (node (lf 286731) (lf 3244321) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 1117021359777448042) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314784459) (lf 1103509461450686476) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772459235) (lf 5903651740395191353366) (lf 15772459235) (lf 15772459235))) (node (node (lf 221195) (lf 3178833) (lf 221195) (lf 221195)) (node (lf 15637815463) (lf 11543199788) (lf 15637815463) (lf 15637815463)) (node (lf 132505178595533) (lf 972870985852846122) (lf 132505178595533) (lf 132505178595533)) (node (lf 15638257893) (lf 7453223284083444187168) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (node (lf 1450157) (lf 128657222615126) (lf 1450157) (lf 1450157)) (node (lf 135804250415303) (lf 7305604282303086018568) (lf 135804250415303) (lf 135804250415303)) (lf 62129454063665)) (node (node (lf 88520954929289) (lf 14227767307) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377182403) (lf 1117012562409111610) (lf 125908377182403) (lf 125908377182403)) (node (lf 999920078253867162) (lf 7674521151578461880332) (lf 999920078253867162) (lf 999920078253867162)) (lf 136905574121688))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 15100813465) (lf 119856968712216) (lf 15100813465) (lf 15100813465)) (node (lf 1495237412451287052) (lf 1103509462121775126) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 128108474425509) (lf 7453232285785140805654) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552966797) (lf 3277145) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831894059) (lf 9150503889449974857772) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 1103509465208782916) (lf 6107619411) (lf 6107619411)) (node (lf 13355992209000575549514) (lf 8560226086891635212320) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10182981044251920580612) (lf 3473789) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7986405415) (lf 131956697071716) (lf 7986405415) (lf 7986405415)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (lf 1007735)) (node (node (lf 32437539397651) (lf 15435874315) (lf 32437539397651) (lf 32437539397651)) (node (lf 12027736546106338197510) (lf 8855401042256591503444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332690034775) (lf 8560009903114404757516) (lf 53332690034775) (lf 53332690034775)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 9150539907251877609496) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898083468) (lf 1103496268653133856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61029808136231) (lf 7453376400973216923670) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 16643981366) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972254741) (lf 1103512765085892696) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906726061) (lf 7453376409769309945894) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447000599) (lf 1026904286984699928) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441952) (lf 1035940071326974006) (lf 1441952) (lf 1441952)) (node (lf 136903762043093) (lf 8560181037701221892104) (lf 136903762043093) (lf 136903762043093)) (lf 1859795)) (node (node (lf 33537319477275) (lf 117657073008694) (lf 33537319477275) (lf 33537319477275)) (node (lf 14564335815) (lf 134704670924888) (lf 14564335815) (lf 14564335815)) (node (lf 14967070927) (lf 7969903243938975268876) (lf 14967070927) (lf 14967070927)) (lf 3244301))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 117658213859356) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 1103509463061299236) (lf 13893198023) (lf 13893198023)) (node (lf 9076870068535266394278) (lf 7969714100451206758426) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731940489) (lf 3539307) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 126457528238156) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 7453151213295266594824) (lf 1761367) (lf 1761367)) (node (lf 13503516619794991923246) (lf 8560199070791429079082) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48930482233367) (lf 11543085063) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161633475) (lf 1053962166686400566) (lf 14161633475) (lf 14161633475)) (node (lf 9150593986187843240088) (lf 6272559594774731063308) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 7986798647)) (node (node (lf 121506572181645) (lf 1053958870366240852) (lf 121506572181645) (lf 121506572181645)) (node (lf 972891882010476680) (lf 1103503963624030216) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 123709622460577) (lf 7969714097152671875092) (lf 123709622460577) (lf 123709622460577)) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3522851) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 702645108646051864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129207314768067) (lf 1103492969312894996) (lf 129207314768067) (lf 129207314768067)) (node (lf 15504007363) (lf 8559982887014198624278) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 3342673) (lf 1269899) (lf 1269899)) (node (lf 15637717129) (lf 119858310889516) (lf 15637717129) (lf 15637717129)) (node (lf 16174948557) (lf 1103489672657010736) (lf 16174948557) (lf 16174948557)) (node (lf 16712016103) (lf 7453250305681208459296) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 125358956118106) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 8559982879317617229832) (lf 122609976631447) (lf 122609976631447)) (lf 1657386792259289136)) (node (node (lf 119307817394325) (lf 14362435670) (lf 119307817394325) (lf 119307817394325)) (node (lf 15369674949) (lf 1053968763756265530) (lf 15369674949) (lf 15369674949)) (node (lf 15101305051) (lf 6051225687487578062860) (lf 15101305051) (lf 15101305051)) (lf 1007677))) (node (node (node (lf 1597603) (lf 3440941) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 909811794976522266) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497435301) (lf 6494019608349008805910) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980976582794) (lf 3473755) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 9150638997438796218412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 1103509465343000646) (lf 14430150867) (lf 14430150867)) (node (lf 130307900137643) (lf 7453232293481722200100) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 86321931657349) (lf 1105931) (lf 86321931657349) (lf 86321931657349)) (node (lf 20938948632) (lf 136354877866086) (lf 20938948632) (lf 20938948632)) (node (lf 66526963769431) (lf 6494019600652427411464) (lf 66526963769431) (lf 66526963769431)) (lf 1007715)) (node (node (lf 85231410240267290920763402) (lf 15704342539) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13893165251) (lf 8855446079352376918102) (lf 13893165251) (lf 13893165251)) (node (lf 12913153249393756520526) (lf 8560027917512914272268) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1071944680097038368) (lf 6376005711) (lf 6376005711)) (node (lf 131407277777095) (lf 7674755344256643710998) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113259362467974) (lf 3457381) (lf 113259362467974) (lf 113259362467974)) (node (lf 11068316684945203691532) (lf 14630469690) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308436063486509076) (lf 5460866824533992112136) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 15906676941) (lf 7969903258232626429990) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 1080947480969019399) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5570601027) (lf 1035944469373550646) (lf 5570601027) (lf 5570601027)) (node (lf 123709622509721) (lf 8191264170624869285896) (lf 123709622509721) (lf 123709622509721)) (lf 2007157)) (node (node (lf 18143888187405) (lf 125353654517814) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564253833) (lf 1103466580228128776) (lf 14564253833) (lf 14564253833)) (node (lf 53332690018385) (lf 8560262104693537964044) (lf 53332690018385) (lf 53332690018385)) (lf 3211535))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 126454307012636) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 891803993939427366) (lf 16040714439) (lf 16040714439)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 3309935) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 8559955857719852957704) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175194343) (lf 7674755358550294872112) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143619751945) (lf 1105974) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412128323) (lf 1117015860944044086) (lf 46734412128323) (lf 46734412128323)) (node (lf 12765696389844703002698) (lf 7453151215494289850380) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 16712130775)) (node (node (lf 990878240020267148) (lf 1035947770391609434) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1044953874766004360) (lf 1103463281961631756) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1013431976446263456) (lf 7453232284685629177876) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 9150287705672744402968) (lf 88521223381137) (lf 88521223381137)) (node (lf 8634058124478159274122) (lf 1103473178237517846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8634112179769926238370) (lf 7674566193072293806102) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881714614408) (lf 128654404042796) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16175079633) (lf 909823890007081008) (lf 16175079633) (lf 16175079633)) (node (lf 16712016101) (lf 7674728328156437577760) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 136354072559706) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 7453205256490795139080) (lf 135804653068439) (lf 135804653068439)) (lf 1085498367919587536)) (node (node (lf 7969714099905612644488) (lf 15033491552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747289221) (lf 7896161338824648720460) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305045) (lf 7969687071156861091852) (lf 15101305045) (lf 15101305045)) (lf 2007261))) (node (node (node (lf 1409359877) (lf 3408175) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 963853888912801816) (lf 6644097059) (lf 6644097059)) (node (lf 121510062301325) (lf 1103509462390210586) (lf 121510062301325) (lf 121510062301325)) (node (lf 9003074083391570215076) (lf 7453277321781414592534) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (node (lf 1053936882281627786) (lf 14227767350) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698602707) (lf 1103500669920936016) (lf 14698602707) (lf 14698602707)) (node (lf 1071986469458690250) (lf 7453277329477995986980) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 702645114753925252) (lf 10200743947) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104750433446281242) (lf 112155286782006) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332287332377) (lf 8560054936911655288840) (lf 53332287332377) (lf 53332287332377)) (lf 679987)) (node (node (lf 85772310036618) (lf 16107044875) (lf 85772310036618) (lf 85772310036618)) (node (lf 15503843527) (lf 8634085152666482901082) (lf 15503843527) (lf 15503843527)) (node (lf 123710025195735) (lf 7969759128750899150860) (lf 123710025195735) (lf 123710025195735)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 8855491081263790243864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731147) (lf 1103478676735262756) (lf 7449731147) (lf 7449731147)) (node (lf 131407143526599) (lf 8560226081394077073430) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 3228009) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 15704342586) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 7674476113383164837896) (lf 121510599237781) (lf 121510599237781)) (node (lf 1957999) (lf 8191327237512327004198) (lf 1957999) (lf 1957999))) (node (node (lf 963853893275631750) (lf 10469212167) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97322144410151951708749891) (lf 981902372551442486) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101272277) (lf 8781587002582412951560) (lf 15101272277) (lf 15101272277)) (lf 2040053)) (node (node (lf 10478020865789331144716) (lf 131950724382774) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15638143173) (lf 765686711295754248) (lf 15638143173) (lf 15638143173)) (node (lf 1585320401457315920) (lf 7305586274501646270484) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326223))) (node (node (node (lf 10268778629) (lf 3195211) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912193109417990) (lf 85765799723036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192781) (lf 1103503965637296166) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528037642343) (lf 7969885237237047148570) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027071633) (lf 3441009) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688749) (lf 126458065109076) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 7231799291609604079624) (lf 65426780905495) (lf 65426780905495)) (node (lf 131407411994831) (lf 8781560002974881234992) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214797321) (lf 1105978) (lf 2214797321) (lf 2214797321)) (node (lf 46734412128261) (lf 1080990361923141686) (lf 46734412128261) (lf 46734412128261)) (node (lf 104576584825607806998102042) (lf 8559955859918876213260) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2039929)) (node (node (lf 6375612447) (lf 1117015862219309152) (lf 6375612447) (lf 6375612447)) (node (lf 50032947060803) (lf 1103472078054785036) (lf 50032947060803) (lf 50032947060803)) (node (lf 7181475939) (lf 8560081965106489327636) (lf 7181475939) (lf 7181475939)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p36836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c34185505b86b6416a7f9cff3019541e617a8fb2a0ef04047fa487f924a21fa7fac09901ad107604d841c90eb018c06587d512461f0403c80071f691f660658ff502a901de06587d50fb2248c48a87c110ea01dc00483aca0df032c3ea87d9124624543e0887520de0eb220fc09b083d41d603780d6a03b01f480e821aa0e71754242507180c641be0048078a0db126406b506b807a0292834d01b105d419e072845b0f693d661858f591f65400622980632001419603183aea0c71184827506181961f54491888f090d417e031800900ed1f7e3ef80ca904b2094417505d80c605ac0aa505b8d5a101a82cc5db1e71415e80d88928f6b018c3da5055858a0c0a829c7d501951f163e28915108a0c2a828c06300f93ebe0658faf0615413e06587d512461f0403c504d89ee3c9a7dacfb504f5412e0b88fc8a0933d64185490b9256242c3a05047911e1212821c0632085411680d88449f5b3eb403e5043808201d2820c16b01c60bc47e4503f80c601da81ec063008601da7fec5db09113f260318ffd1182209c13c8013000e3f227fec0630f921fcc7fe4ff39fe609fa7e6c5db01963f3410d4fd98032032c7ec87b2906723044194fdd81323f7281dc06d0a1a057a436c91510d921ee431887aa07311543ee47d78fae032a79cc0cb09123ce43ea5037a03a085281ad01b0f9d40ce25785af0af121664958858a0631fbc407483191ea20c2817c83311821f4a808c09501e60b7c808502d91821eda815c79b123224ac49450298a5a06442915027878214b23dfc7bf114122ce49588b29237247448d47dd8fba032a44dc92b113540960788fa8a04711b406b502181de207a416c2b101963f64416482b924620aa80fc91510454076407901b922a1f1280ac067202940660b58214a02f01940658ff502b1215e49a88568f630ac441587b11fc13fe64168ff9060d405601f80748f9b24943e64f278e821e6c79389089f7f18a4468c7411f7e2342809c6a70e41404602b80b0a01f0f6414e50038122019c11d900305622084806c92510593fce7f98822a01708a41a74fef80ce400a40fc09500a202c23dcc81f104e1ec43dc87c110f23fba804c7d901951ed606587d50fb21ec43da87c110ea3fbe7f78078a00f245443a5005904e230443c5003847609ea800c35b075d3ffe1ad84fd07693ff603a800502a50c2618480ca9ff7028418187cd1ff324944214ff78136119c06b4ff19fe2032a3f7c9150fdd3fd63f78ff3922a1f627f8c7db1ea6054a184c7dd061221263dc88489fdf00241d74fa9812a07a47d447eb92461faa7f6c0650082038c0b58feb80ea3eb60658fad0f813fa647a87fc9fcf072410a4fe585860c0a7e2cfc5103d3f8e10081529fc321041814fdf9246207a3fdc9250ff53f7612282c090e3248c4384fdb88aa01a410180cb0faa1f643d887b5111e21d424285af07593f6649287d69faf02441778fd581d23f3a7e9c215103e248c4054fd181ae11447e7c21501963f367d6880a8387025c0e14fcb821e0572412c7b50f8a01f23f8c7f111ea20927e4c15300ea3f1e3f58fc592461f027e1c21502563f0640687e3924a1f8a7dfc93512113ef60748fb0857b026415e4f4b81363d2a7ddc04b04b93ee63dc882691cf24ac4734fb781d608527dac82701961ee43ee41c7812e071a7d9c23b04f1071e08b81c69f630c0c0658faf90823eb649187d49f570a541a74fa980aa02c2480c7130f7b1ef44804fa788f611127d2c097038d1e2e3b183910b4a13922a7c7630a9e1e2a7d1c24d049e1d527bbc5a91eed3e863b9875f0d521e227cfc22b1f3b0c641a747bf8f7e24827cdc209069d3e66044819c9f2f083c2f04f958152113a7c9c375089d3e3e0d881da8bc71e6c2f18f8f12513e4612480389f1f24ac4634f8d8ec612dc2a885a70272139a7c5c7770ab23e263af878a921b24343a048019002227648e889c9f0f03fc1a74f859172233c42f4f83913222c649a88b09f031d7c35287869eff15e43a088b5123a24327bec899114b24d44524f7b863e035a7bcc033006a187a7bbc225015207d27bac7710a72053c2814f738e8a3cba7b8c5a50dae0e742224f6f8702006443489230f5d3db6366859b081e11127b5c7850bbe3da648d891d11913d9e3b086390f4213927b2c51d0a2a04827b1c5a1046514ae1b4852a9ec3026c2378369083d3d7e0c48f5d821e04fa7adc00700020bc413d83071eb3207c49188409eaf03441194f5590ee3d4e47a87f08cb7195432d87549ea3034c06a80389e9f1d6c3168f4d8f36235448e892c8493091c12487549e9711c420f4f4980e21e1c3ba877707893d1e38f8f4588f2035a7a1c0f7031e08ca45ec92311793d062d0844e8f1f15a43c74f3f8db61e8a79ec75f0f1d3cee3af87730f153ce6491888e8a57026c23784188a4b14ac3a585249e6f17b43d14f35878e1492799c09b06c610cc23384189e631d1c797c5a90f453cb63c984011e5715dc794c79b11623c9e49a89269e4b092c15d4f238f2610043594f219232234e49588d29e3f1e6c41c8903125d3c763a38f1b8db63c662d087a29e2f1e4c200857c9e2b19a47864f138922128406b41c1823e07025d7cbaf176614cc5db4baf8a6e14f45d74f11897612f401c4f0f8ace28e2786c24b05093c2e3c985af095e15da3c2c7590f09) (ReplayFast.packedGroup 6 0x3adc8678e2f02d2032c0768ed507ce0fa41108edb1dae1e0c6fb83dd1d9a13b42678f3d149d433e02890a10066433c868c2e30f45433e07880b5215e09c2866c2ef058a012c86447d598f2014407890211e3602cc161818f0db638bc3ea80ed1daa432e21f87a2a19308e4158825d211f206c4175089922223342ef506b85e2037c02382d11eb1419e44689109fe70f4c7748ff30e1e37e4185810f1082057c467851d1f523bb27f0c0df05e208dc16882791fbe3f82820d0410561419680f9078a0b7015482d505d81ca3224852903f1bf200ec82dc1e91e35414e0b29050904f09fc4138334a08320bc80f8278a03b0b0c21080b4a00b0bc406080ed1dd20f741f483d31dca3bbc801cee706a6192413f8fffa00a0eba7f9c70f061621144208851119e3fcc22a8eeb07ae3b9a7fecdf9053a0fac1f18eeb09da3b940be8ffb899e28aa7f9c17d1fdb1e0c19a4fdba03601e203ec06300f93ed60478fda9ec7018c80e47b185de1ec27acc08d1ff53d26046908e926b019c7da493380ce3fca498c09320cd24be1788f588f7301a43dc492d83fa3fb2495c0e7090924a622b8ffc924f024c82d492588ba3ffa491c75f1e9124762d48f62922b01c4844491383fa4172487c1fd2081243622a90649207023483548f985ea400a3c7c75f0f1d01e6031807880f7018c03d46b38f221aca35ac7910d691ac63c886b08d5f1e44357457f8f2615fa2bdc7930af515de3c985768c571d6c31541b7811e06da13cc06704f1029604680a4856b024415a42b181220ac20dcc08f037106ee04781ba876301a41d843af80d20eba050c08d014110160498404875b01a41d643b580d20ed21d9c069076509f6033827c8503019c140427b80ce09ea13fc06704fd0566032815882ab01940aa415780ca055a0a9c06502a5100e04984028147023405148f788fe10aa26ac75d09a9135e3ae84d689a71d7426942b781220ada203c093080d0cf63ca833c8afb1e4c2be45798f2615e21a2c79506890d0e3ca834286831e541a0433f8f2a0cfa268c75d09a10ace04882b28c5b1d6c31646278eb6189a314c75b0c511e1e3af878691eb247448648a9923a22a2427c91d109d235648e88d491e324ac48748879256221a46fc91511bd22b648a88ac90a32454428481b922a206a3f2c9150fc9233e49190528f5f248c3d7487d924623c2432c92310f90906432824090c32194430483d90ca20f2403c865100d1fde43287f6840f233c10348cd919e233245cc8cf117122ae46788aa9143233c450488d919e2232402c8cf10090d7e481835e91d7240c47548db9206236a445c9031115235e48188d68f7724d43dd48e5926a2392431c86311f1238e43188e29187218c461489790c6225a437c86310dd230646088f691c3230447048559182215240ec8c1103922fe47a88be915f23d4457485391ea214a408c8f510211ece49287b290d724944354819924a20623cdc9330f352446498879a921f24a43cd4909924e1e6a433c92f0f3520fe496879a8e83244c3a0481792221d02404c90f0e811eee484874086bf219c1af42fb907e0bea120c8170481081e404820680331eec00c47b78f6e00623d9c7b300311ebe3d78018a18f038c03ac06300e941e603390789fc7042c0328fe2a15707ec85550338f2640ca2a7c7770a9d106604d84188173025405c40b5812a02d231dc7610c753c560378f148837026c20d428580de0a12160c09905810aee04c82ba9e4b026479242bf81320afa273c76309cd0576036815c82c301b40b0416380da058a059c095016502c604a80b0816f025405b415f80da057a31cc7610c7119063b086408c7b1d8431e463f8ec218fa276c76309d913a63b184e889cb1d8c27244eb8ec613aa3c4c75f0f111e363af878c8383025c0e041bf812e06fa0e2c09703893c360378f0ca18b01440f481951e35032e0658e74a17b11043d147d581de025410080651d960bbc04890bf1f61032e077806b012a08040328ecb1d920bbc04890bd058a3adc14b8edb217e032c3ea89231082430e18590c18e161c3c76e90231da942fe03590baa17b01ac1778091040201947d890bb88a2035a85cc2ef01221ec280ac1fb202942de028813ea16b0724859c12d216312b479350af8dae1e8a81bc23b05e21ec203ad03700e942b667781d119b93f2e03681891f9542ae0478109039606da80ec5dd203942a630d8038a02b03940bb81cb206e405241cc9031071429e072882580c62092852c0e52029428e30786c49e3703c404a80b301623c6c11950a180da063c0ae4fa988ae11847d4509f8db60b9a3c3c5590f0d427677383cd1dc91e1e3bb8786a137426c0e681cb1aed426e6d481d11bd93ece16487b09f533b9c1e98ee890631b6c2224827861619fc14b8eee903f0244077880f105e085415881c90586207a411c23b0122019c0778fb3104e208c46089150fe620bc0a982b1020e0b0c7d48de880fb039403e43c580e20f123fec8310ff9412e072904aa13308047e4c32d1f91220e43188828ff3248c3fc502d803240b44135097806a0e8a84ac0370745424e1e08528a12311d433b508f85a2037c7d847db8fb6032a846c70f090d422e2b585f8a113040423480d6a10f0404842c46b01ad420e24f85f8a103018c7f5507f8e1a121a83ec8710f813d660318f58a0f7)) (q (ReplayFast.packedGroup 6 0x24452f8e01021205a40be8e5b21d2396402683d71c9e19241a98e07a05a3fba700c06701223784100832d02ea41e47038fb907ae1f7422a8e0098cf192422a893494bf38140b48e5687570a741f590f505860b148128df302fa3b1a171c00b05de0eac06080ed01be0b8c6e68da919ba0fa48948dd322460f744148dc907a621ec6e586490fa70d4c1d742e3875603b406080d900160bbc04a82e31a3e3a9403587d311f23fbc180882910c61ba48118eac8fa70fa4755864907a63a82171c00b0fa6297c86b8d0318ce03b46a980d90442015c5f480b101660b8c8654c6780ae2fa478d81ed0f460b8c8854a5f94be33bc7e5910c94bf4334693495588d20f123e9c0ed01b2002c02887d303d206540598233216e12540878a4a8fa7014407680d900161f4c16182c50602408405a81c903da2554704810914be063c0cd8a4b21ae441c72c4a5fa1ae297a4aac2c3204207b463390bd1d891f4e035809501da0364005823b05de0ac480688430fa625540c78a4b07d24454182511d85c6446e22080b492ab08ec17782b1201a210c4aa83049497435c72b4955852e01ac04a80ed01b244540b08a4b03da255404a80d708d611b4856c77b0f59292e02880b30466247424a89559972433a3e9c0ed0bdb0a741f48e05219a3b121d5c00b04760bbc52583ab1b52347c16482b110661f4c88d8da9213644746f643ab8476019c17780910bda337416488f90562190c41788330fde1f4c4aa8fcb1a06080408581550fba13bc1d584511a920f141a883610f6e01246a1495599ba42b488e8cee8bdb01ac07b85ed032a448414b8955059244967e591288a8f1e0c2a3495584763fe47e5911512723f5c4aa45ed85de44848939125052e43d416491291ba617b48249122a257127c393512381ee01ac89145ed81ee1c1c2f6870f0e1637346ea846d03ee24742525127831e44a41649126a253435c6c6512784760bbc15888330fa6435c6f08d8d008a0744050512581ee01ac11d82ef012208cc14b87b10592374c86b8d8d0bda0c2c422901f22473fbc3238649214237546e5802d129311dc06b45ed9aee03dc035870f1b9a0f9c1ee85ed0922373c2768dc901ae133c4a451218476447e0488fe50f620b246d9511d808a028288ad0d72203440472d4a4b8016292c88a8d1f2237445c86b9119a186387284fc0ef00aa427c05951178316443a88ac23b0122444e81282c30f61443686b8d029497002c11d8a4b221a347a888c4970e4d3fe61778ff90561443e86b8e1ca21b0144077809121ce1ec2525c00b149633bc8668d2721ae340c87a82c32217015c07880b103da02d45f482210f461b5c884d0fd02b943de36687a2949743dc16190210442292a883c23b00ce024421e8e47009a133c09687e10f5e0d4c1e98e4ea20b3d3431551018e1e1c2c72b90231cb9292e00582c500a203c416180b5204207b47048a4b21ae440c869d10114bf03c4869829700a202d481090ff1ee611ec362872714bd44061619100a2070a5c81081ed197a433c72d51018e1e43fe14b80f100a240840f680b521e243ec85090fd806609c287dc3930dae3dcc31c50f1985642f472b4a4b853a43c41f583e307d23b1c2768445099e1b345254e099be638240c78de121af0cb483c87f11fc5382660b806b01e2025414b8e0921ae1c3c70290f98916035a87bc00b21eb08ec85c50f1852e0f8c76150e99cb20f8472348ab9c121c3c3248e0507a63802065c8ab102d002e0058e9301d2032c69790e900c603a40fd82ef012205fc7f28eb700ae43c416190f5039202c407a8ed520a21f043e387c9119e2044424821b08fa0c2a87ac17f01d2085440790f3a0364142878c2ef01220c0c3d88845000e43be80d903ea1db07ec0e5803f218d43ae21e80b4a0d308e402082b120d240fa065c00b1d2603a406590e99b72073416482ef01223d6400387b0a05f11544674fd78d9e0ba2423c0470472028481782b081973a4c0fd809501de032c0b290e90332062c76b8e2f108e0b0c81081c91fad211e08580e903f60bbc1818845108e1fbc428881102aa086c29b8336a1d33a4c02880ef01d207ec1778df70396085440988490606439e16190e5a042438e05a90c18b5207ca7ebc065217e3f5a065c0ef012a01ac07481fb019637dc7f28eb7052e3b6c85f82ef012243041858841119e0194870ce2f2187043c0ae4fe581220b147f240cb81de025403580e903f60bbc0e58179219a085475b8813052e21248618eda8017032c6dc80df05920bbc0058df703a201147ac50dd82f640fa005cdb9001634bc01e80df05920bbc1818fdb10890ace07f82328017437475b819501ee016c06f82c905de024418187b11086002c003900d1eb20acc0e481ad1f6242fc016813ea1bf41a403c50dd81be0b240488fe584721ec21b3c7c910923f921b2c36706ca1d5286dc05705c6110c05a4fe581e208847f250d98406233a86bc7a321a7015c17180b50da61b3452f40cb819634bc0728c7921a63adc86b8df703d2416c86c9052a1af3adc072803f02f640fc86b822121b31f24424805701e20bbc7f2cfe50161435e02b8c791e36072401f817b01ca40fc3e187e321ab042409550d381ca31e41778041058a08e486682b11bee20bc82d901b02ca40fa3eac77b0b8e1eb2065cc79218a37dc3ea81ed219a) (q (ReplayFast.packedGroup 6 0xb47848fae9e0739dc6de8df903a241ac75c4823808a0744084832d1fc61fb43f1812a85c7002c1038e7719120bc402890c50f62208c10082e29ba73f7c4208829112e1c3c183901d090d208e64490c51bf20424028809501ee023c033882304f2001c85f87d720121f8c3f781531c72063c78d81c90255208e07b806b1f7242ec3ee47b199124314028832d05c738e40c78f1b03da433c7fe4207801608ec10382c901be42e2103c00b04760244178806705c63674103816510463c0c074817f030605b40bc87b11a223a0c7098de9058603bc02883eb07ae043c05a83e71d0e39f481d84211d021c3c22a8e8503fe4182411c16518720bc482d8de902f605f46888e8307c20f9c1f583d71cf63a047438e7d08aa22aa103cf9b00160b8c6ce8c3904760bc47358207204a416c16181890562384c289c82f065a4192103c2e31b3a39ac00590371a22144c73980571046031c05e80f104760bc46f490a50f821f2c7ef882b112e41e415882b7065a0ca416182c71c260cfc05880b510be07b42108207211a3a046e981911d06175c242508d83da30e485e5037904602f461c8091218a37a48668e73206e43347398051018e02f40788c3904760bc41969079104220a4806889705620b0c05880b503da108485e8e81052e4234743482398720bc441190c520b634440c480e51f92384a411cc391bd243347398057216203b40728d111046384c0c78f1b03da434487f50b19bd203c404a809105e2019c8588d11214a1f0485acfdf119e41e4228832d1c2642ce03680d6a16337a48668e730122208c81bce13031e0a5c74390370586434a411c2f1065a208a853c18b2185427e387845520c10b8e7cd82e2a0d30cb47f14847859a211a818c4290145002e73a800b1d913ece85d845500e23bd2784d0bb08aa01c4773443f81ea07bc21f80b29e0f215c4844f0385c639aa780c5d909e6085c81881549c13192447c4e0189fa0562603c6470c923bfc4a48ef48e8321843a04a5f83063802317c84906150c1616180b485c7002c11d82ef05c60394182862f1b520b2401e82b1105e406c632903e8c5f0c14171800b0c5e08ec7048a5f02e23f2c6c64a5f84763824892462f860a0b8c0728073001608ec03382ef012218bc0b28a5f058e0b246028c071aee44a4084803f214a1f043e1901b1fbe20ac3d787e304f23fbc15b8605065e0ca47818dcd1e020e9c6e583d105453c0e3028109180e301417780911d863c0680481ad21653b0e321835108a20e9c22b8dcb1ba231a628e83c494bf059452f462f801608ec1718e09060a31a43174e0981ca0bbc0488fb298d305ec6bb462f80160394039823b01221ec488f82c3059244a40ae801f21fa0a8c319862f0d8a28da632c17b1bda0594614c17122310c16182834e982f190c1e247fd836e1ff415b44419d4a116422b8ead0f563aa2182c2e301ca002c11d8091060a444c0bd84408bdb0924138444182ca03947f281711be6378460b80571e3607b407880e500e608ec04887b10f460b0c05a84411ba50c162f6830500ae0394177836700f90c16289823b00ce0bbc04890d71c4e06440c48ec7060a37cc16182c70212429401f87c10f861ebc7ef87e304f23fbc3b783290c0a30a402c8ec3099e04ba614cc6918ca03c485a80b08bdb17b46148fb90f9201f2614c05701e2297c16180b103da072405a9025058e435c61484410f461d848848c2a985308ec177827906523fbc3b790d700e6019c048807d0f821f0c41587e3056e1e546e98de11852042401f87af025a18148584dd382ba43f436b84450c6a0a8a52fc23b05de429c15845ed80e60a6a289c0e505de0b14834430581ca08ec1779069056237cc417901b21490b8e005823b01220b8c18285131b520b2406f87b08a270bbc28980c101da037c66e8dcd07ba37241f48dd307a638246e588290c920d4c43d83ae8a2708ec04885ed0a2633722f6c16505de448414b8f0114be0f741f383d321ea0b246e98dc91b9e372c704835302fa05d432488291aee363443d810f0bda057a780c2ef21ea0b246e9870f2092382611d827922460cb46c64a5f847602446e6851385921ec2182c2e300160bbc1828d1f0a2603040768ea507ba0fa41e98e9d1d563a84455c3530c923ffc7f7451382ca0bbc7f28e8f052e3aac28983dd07ce0f4c74e8ea71d420d4c0be81750c9237b470e8fef021e20a40af887b0bdb13bc1d8451382ca3f9474782971d5603bc028823b05de3a943878ff90586408405a90c122320eae033809104020cb40ba90791d4e3ee41eb87dd08aa3a82182c2e302ca002c07883ab01da0c145f48d5320b633bc8668d2700ae3c6c0f6911d0f450c1607680f1012a01ac02885ed052e0c1416180b521f240947048a5e860b01ac11d82ef11f20ac4289882f201a0f9c1e9901f108609e419683051c0205f44558fcb2201380678486491e0517b607685ed204a07a484f45139e0a19243238f0112923c1a1d5c0f105c6059400583ab17d2416c67790cd1a4e015c78d81ed21ea0b0c05a816902fa340c6aa90bd17d205740b0811b023243f428986d70eaa18c422243ab81e20254005806b00a20eac87a82c3016a43e40289025052e0bbc7008149220638243878ec5209241e2762c33321420c2c87e88450c42237c3444e09829243fa700c23b00ce) (ReplayFast.packedGroup 6 0x3a6c0fd81831df20fac52e420782ca03bc04a806b1dc208ec04782f500ce327482d8dfd021205f477c83e107d60f5c7798efd1dea0d4c0268c071c0d037e0058e791dc23b2c06f8d4121ae38fc1038e9b03f612b41b38dc290131f0482844ad812a038c0fd806d011e0bd403390510f82233c85d80f51dee43b41698dfd06bf043c0b142079dc2435c71f806d05ea081c06c80e701b63bdc6e1809506be3bd42678eff0c9e3fbc2568fb903d21f246fe803f00f5133e0369022895b0bd447c8fef05863ee405887c9007601ea1afc2f507a20f1c77e8ef3180e010c7f78fc500f5081e86b8e3f00da08ec04782f500ce327c64d90510f821f0c7ef882b0f9a1f8c83c8fef056e0cbc1948fcb1bfa042401f87af06a218141038dc303a2211c09680a31d7e1324256842106ee2024779835f00be0e8c32486351df9081e0478067012a03c46038efd040e3bd485d864f119e3bfc1018f451df5081e084808f07aa0f441e58ef91dee3bcc7d984cf119e06b409640df8016037c74d8ecb1dc2081c060882781d6209a103cecb1cf23a6c0fd82071b86073417a88471d7e0a5c77e8dd31dea19247e98fee9ba70f4c1eb83cd1dee3be477985dd0852012410b80a30f9a2032103cecb03f601ac11d808f05ea02540778207052e297677e8c07217624d2103c1fb1d9608ec04782f500ce3afc14e83e307d20fac1ec8ef31dee3be477a804f0bba3ecc1a987d7119e40343d9880b056e06bc10b40df80163b8476582070182037c455cdc301c2209e77b830587ba0c1477947b1859a4322182c2f507d20f4c77e88ab1de9081e0058ee11d9639e486b8e3f01be370c10382031df606ac14b8efd031e03dc0358ecb21420584016851f0a1a14747a28c071df21e3433a878314b906ae765823b011e0bd40338ebf053a011c166884707b20f8c15881ab1dea3bcc41983530f6d0b8e27782d31dee0f741e98ef31dea0d4c32483b085a7115422b8ef50a3a3bea103c0f700d608ec04782f500ce42847e5802d020a37f40e88045108e3afc14b8efd180e3fbc49a88211f661f343f187b31dee028c09683dd06ee3bca06fc00b1dc23b2c73c90d701be38fa0c4c04b0255037e0c78051193a3c6c0f690c51bfa433c14e83eb07c63be42768ffb1de5002e005806705e2081c6448e77011e06240b280df1a7603940bf818502e205ec74b8eeb1c7237e482d810f1b7a057c81d803d0a223bb4773820320c5037e0b280df1d2e05e40b68df9218638e206fc2d301be0b8c6de42d39cee0bc41698dbd060a031c1008e390f623f8475c82971dde374c4138ee89ba70f741e990031dc9209e178870f06162114425901f112e09fc243864908524272182cdbd02ca39dc04782f100ce0c1471c87b11fc23ae414b8eef104e3fcc77348279cee023c32489331f52118c7d78eec8f630bc48508fcb003e37e40e8804502fa41ac7ac8eeb1d720b0c1f583e71dde3ba43878ec4860b023c178806702ea3bac1f083eb1dca3bbc1f383d71dd23b9c214909e85a703dc0b28c8905e2025402890c50f623c6c6fc81ed02fa3ff4775829707ce0f5c7778ee91dce3c243248dd304fd062600582071cee062474b81fb05a634ec1828dbd06cf00f40e690c6860b019c178808f01d207ec84c8e39202a37e41b38ee9025e0c121b3c10f1ec63bac0c6903b1dda115c7e6430581d203d41b381c9042a431c409804310923b94181843d06090d9e07a80b101660b0c21e83031dca211402190ee85a73a5c73b81fb01d20bc480281cd042a41ac40788131d72407c4288849104e39dc74b80e905e20d9c8348e3903f6073410a880f0fca20343fd881310920c0c169905d065240da82ec1cd031637e402290d4a06f39dc74b81cd03f6321c645815d020a06dc80ecf07067940166de80ef012a0bc41b390691c7201ac0fd80e9011e019c80e818b20094076077809500d607ec047815d021e40166fc81cb1fa10d9e0fd80e90fe61fac424880b0606085416181c9039a40846de41898016081c0c480df01ca36f469d82e38f6240120c4c00b040e39dc1718367031236f2781c27b06f7005c1d741899a7600f481f87c30fc60bc484c8e391e0606246fc810906f53c0e1788d3b21323c0c71c4faf8f563bc2781cd3b007a40fc3e187e302ba3f2c0828df906f707440954367840e002c1788e7705c634ec84c8e39025e0d9c1bd4c6988ea31a24adc2f10c8e1c2c374482386be20221bdcd3b025e322482e905b1e361f0c6fc81c90fc6042401f812a825f023c033803b00aa015c02c903f1bf23ae477287c3021208dc3f188190f6604bc1bd826086cf06246fc836721490b8e00582071cee0b8c411820304023bb471c8fcb1e060a5c777818f01ee3224850816102360464286851f0eaa3bac3c6895b0f06298430a8a5c9047081c1718dbd001639dc7d7818f032a38e44118df89f5f081c1718dbd001639dc1788faf07ce0f741e983e91dd63b947738eef0c92407471c8353009242840b08fcb020a13bc6fc83b103a2133c43987e3025940761968fe30fe209fa7d7c0f7040e0b8c0058e771dd23ebc7e5901c92b73bbc03586470c923bc4773847707ae035c775878d0f06256a80ec08f05e2019c71c832d1fc63d4c3ed89451e113ebe7748dbd1cee023c17880671bf2208c71c8f03052e3bbc38780f72142)))) (q (q (ReplayFast.packedGroup 6 0x37246d48d77043606346e78f630bb237346e883c70f56372c2318dd4874f08ec17a8825056241443e08fdf20f20adc3ca883300ce02444678451216600b40b1815d1fde1dbc3e3885310221f0c3f187cd06760e9c1b382cd1896151c6f6818d1d4e3a3c14a8eab0f060cda1d3c2f51fbe3fbc0338091119e08ec6d490ed042a086c6bb81af031a1ebc6e783a70bb2372c28e8dd090670bd48948367106524e61a6809501e60bd4033809120a21f044678451216608ec41582b105861f1c40887eb106624e48768950927303cc02a8fe7016120ce84c8e1c904700f4214903f206a028a3f6c7cb112e12222a3c7f90a8d1f5e36686c48a8f04240e887af0372028c0968605074e12d41bb8822895b000400585471a2212b470987ed0fad207e38087ac8fdb031c1a68e6b03fe3a1407c806b05ea0a4c14c830f1ce63a1c3f68f45210e3a247408647193d1f5e1a68e6b01f201ac17a823b0122019c149830f1ce61fb406b895308a207243eb882d201a367416682b08fdb02546ce82cd035624e40c58de8895b12b40fe8513869a39aa256c4ad069a39ac10a832d0fd912b60e485131b3a0cb4256451385ea08ec81082c30a260ac22a3c54701f203cc07e810119ba347c6a981cd03f60bd40488067042a202c467845908ae356c3d58d568a8f20cc1a68d1f03f60bd486b8d0300da207c66e81cd108e254c693802d052a35640fd82f5042a203c80f88ad1fde191c32481631ab635243d584ef0a22355c6aa85d90a8d207e0fd82f504760244033809512a6035c40f807490670bd4419834d1936255c42382931d1e07ec0358c791d1d255e04e895699370d3417a8c9b108e35026dcc60f0c71350614990d71c4d326e0e6910e92a341a46f04833869a25441a688331b5207ec035895718f3254c044802d02b9301e3648a5d8de61b0a4abd0a7213520ce035809501ae114417a883303f6080c7548f45210e11d47568ea51d42193c7f7882910c61ba438482991d5520ce035809501ae114402882f504760244033882d0fba0724419895305620b0c05a85a903e6043c88b815c92a344a404a88ab00d6254486b8e1d12a70bd404880671fa1254645582f50476019c0e4882c915707ec1008e1c905b01ac04880952042035c40fc2c308a220b23f6d065101d12b625682f504760b3482044ad852639ca050c30f204101d60e490210162347c02a81cb19dd00060058e75000234bc0508db9040e3a4c0fd84ad01b600f403a47d1a1de203a38ec71d0f451ec601e903e895b07341a68e928143002c07980011a5e39d463c82071d2602840cc8041008600fc75b8ecd1bee404415ad0db03de1e8a0ccc1fb218d028607981c9039637dc02a830f016100060058ec9040e00047498db901ba39d40e681fb05263adc14c8239008e0b3476d80a10f9e1f4440d881104be085c3128ecd07c20f744554001801639d476482071d2607ec035809500020a4c75b8239095a02fc06080eb1daa421c76c82b50f62062c0cc8e2f1dae042c2ec84f302aa1fac40582188f630a4c75b805101f237dc02590e721910ad60e481cb204237dc161818b033238bc15a8ed6895b0a4c75b809503f603e403584ad0f620bdc76e881f1bee062c0cc8e2f1dae042c78087ec903f08e4084804b03121f843f387f9103a42ac154825c8f6312b404a80f900d6207c6fb818b1c5e42ec3d8481f847207ec08481890fca207a455ced50bba3b5a256c09503f603e4035808f0392072c81090111bee0b0c75b818b033208e47178ed7095a032417b8edd056a1fb67a28ed8856b042c0fd84f30bb205543f687f5201a230c15a81b10b7112b603282b1201a42ec3eb400180a2025476480f918f20a4c75b8299217e08e476d84ad1bee000405f80eb1daa0f7421f8ecd009e189445582c3217a02d2455c2390562423c12f400181f20a4c75b8ec9012a42fc11c82991db612b46fb81fb18f2000417b8edd1156072404a80f900a242fc03580d71e8a11b476c8ed50bb6085c40a8897090a108418780b49157014407c902101660b840a388278b4a1e8a000c0f905263adc7648095217e08e414c8edb095a37dc0fd808f000240840e487b121c11fa62a684b70f151ec60fd808f00ca3f3a000c23905860b8418982b1105e403440d87d70002255c4a9825f0cf61b1430a8950895b014408481cb009606243f387e9103a225c12e82610586189405a8ecd08420f841ee8ed71daa03ac182c5dd09090b8e1a983ac840f0d3400541ab808a1ec206fc30f2049002e0058e7901be06ac6a0817f02e205ec74d82e31c7d06ae7708ecb0356030410388271d35081e0608ee1040e22aa0d5c1651d963b8411d808f05ea12b46e181ab1d3607ec0bc818302da37f477c8e3f021e40ec0af8efb07d6144477e8ef50c920b4e230893483573b2c0b280f714ba38fc1698c9b1dea06ac01690a083573b2c1828ef700d6023c17a8c07040606ac77d82971e8a3bf477f8649193f1c247f786e910c620a2603c06b04760bd403387dd126a20cc60382b11dfa0b3414b8ebe99370f5c77c817d05c73f2c6fe42d380d60bd41698ef707d20f4c77e8ef50c9242ec7f7802d1052057c43d82e285a70b4c7d9802d02bd297604782f500ce08040ba832d1df241e41f383d71f723bdc81c8ef4895b01ac770823b011e0bd404a80ef040e) (ReplayFast.packedGroup 6 0xcbc028836d0142215240ec2d300022074075816d1cad20760c4823b00ce0244005881d040e347c70e829302163a3c19683d707c241e47508e9d10420d4c02787b2903b0004005834d0fcf38740ba8ea685a7081c16987e70001206e02080788ffb187485447e782fe31923f0c035022604541e2865f8cbe19943aa47b782f605fc6f6461f8c3e1d523a0c0fd204a07a402a82e10166051c289c5a5096b1d8c3d142d38002059410382d31a3e0cbc256c16d2186340a1d5c5a70f450cbe68f817919dd0b4e0c4800100160cbc1698e6b06cf0f9c0c18e8285a70a4c17a836705320f4c1f382d3012a0dac0c183ab039a373a1b5cda91d1e3aac75082cd1c110b4e0b283e707a60a6403582f50476024484382d3030605b48618e5885a73aac7508ea90c92080c169436785260bd41b382b5852603e4028829907a60f9c15a82c306da408215ac2f504760ac447c882f14be206c15a432f8016062417a823b012200040b2832f05320dac7358e811d0e060c0b68e831c260f5c0878e7d2076192422a8e8503fe24d21d5cdcf108e3b1a1b5c00b000206240b2832f05320dac86188aa86d7059417a823b0122430c1b583ab02da0f5c72d8e5718ce393a1d5c36b02da060c72c436b85ea3a941d58e1c865f03e41b5832f03e201441b6c1f1061e438a1b5ce6b02f237a2197c29301f20bd41978367a1360d9c4238df302f23a3a1b3cd7702f236a2197c2f50476019c81082c3056220bc40d82b503f620b215ace8f1f7637b212ec5530b8e17c20c4c001031234bc103817f1d2507b61b6836b0ea906ae43d83ac831300040b28189040e3a4c0b690e08313002c00082931d6e37dc73a8109047202441498eb700960a640be8edb1dae0f841eb8ecd1d9e1894034807586a6098440e87b68003002c03a81ab000234ec07184ac81773f1413d4001835601d405d80bd017e0364000800b03da3a5c06e8dbd031203ac77480dd1b7a322406c80511049062674b8e77190e322c0338df9056a04240e58eb9046e012c0c487e10fce1fe47ef87af103a42ac0dc84b5046e09e413d860504ba0c8c1a3832f0e820cf20f6c1ab00ea030405f8001001607b46de80e11dd20a4c1ee83d307d23ae47728ee71dde08dc32483531ffe09ea0f6c00b00ea03640d58051191202840f682210f460b8405a86cd146d06ae03a800b0356038c28980750356036c071800b06ce0d346d4436780ea06ac07380e301b2002c1b38055069a31344128ea486cf01d40d580010016025407380e3047602ec05f80d900ce0d346f68ea5021200fc88784cf122a3ab4750864f1fde23e441082c30f660d4c74e805921d506ae03a800b035634441b38d9d01ba144a1b3cc3901b201441b3834d1cd603ac4128e8086cf0d341498e731bd2012c05f80d921920b0c1b341ab80ea000400581ab12721ff41a690a7106525460a185a703e924e60d5893917d2015406c834d1a3e03ac6a98825887e20943d14939a14e03641a68055221e03ac525843f104a435c61587a2904b0b8488d41ab904a06ac3feccdd01ba0d3468f41ab847602ec05e80bf00ce0d3484d81b302121ff43ca833b06720a4c0d580dd180a36cc02581890fc21fe47ef87af037241e47f784b50ede181479341ab9b5206ac747485590aa03740758dcc90ab36a40708ea4906744a406e910e904b030405f80d9012a20941a68d1f01d6354c86b8d03099e24546ad8d490c9e3fbc41488630ddd209606c834d061e0d9e02890e4856b014480882df21c506ce6f680dd1aed04be37d87ac80eb06cc005800100ea39dc0978dbd069a3a5c10bc1fb06cd04be41282b51bf239dc04a80f3025e07a474b905103f6023c03387c10f8e406c3f5881120d2085c71c806d2166114480482f91de2133c7a28ee90bb63bb2412ce77039204bc6de81cd095b0d3474b412f856a37e473b8c8901e604bc80880b101663ae417090430f821fac8348e39021e209c0a242b7895615da15ace77069a43b474b4075836600040058d3b00ea39dc6de82b51c720a4c75c834d1d2e07ec0e68215101e1f940c490a71bf10ad61498eb9046e0a64777832d20d21fcc7dc885504fa192477383d71fda3baa03acd3b05323bbc64482931d72014407c8e77069a0c3c74b8075204202d40fd82150b52203c0f987a30fde1b3436b844320d23b9471c8625031629620c4c109031106ce000800b095a06cc15a8d9d007a30ec61b82f5047640fc3e08fdf105641e415b82b1068e110619183a79e0e0cfa15ac0f3036630e41d384410f82410c81f8e73008600fc8088e7b056a37a2220c0f3012a0bd47ef90791fde0d341968e6b1c2607fc8598e8508f211d4744864f1cf90e9e079809510120bd40488067216906ce1d3820303f60bd411d809100ce11041a688ab1b523aa401e903f0f823f7c4158fef056e190c0d987af0f560d44756864f18d23a822a3c475078911061d3834d01e6025410181fb018e0bd44558ea900da42cc7a284751d5a3a8432787b91fdd0e9e49c82f50122019c1a683a7020220cc220803d007e36a46e68d771ec6043c6e7818d207641446e887c108ae233a220c23b05ea209415b809100ce40fc3e087c71fbe233c4088fef08820d9c10a8dcd035e3b0c3d743a785ea024403390510f821f1c467881108a220cc859802d02ba0e9c021803d007e)) (q (ReplayFast.packedGroup 6 0x2722808c8670f7a1c42806c6d505d14016475885c920324044334ffd90ce3fb646b86269dd723ac358483388b620ca6d9c7a112cf026404a8ffc92bb36cc35840259dd600944c1802d02c63fb44b3876b0f421d6404a8099200a3ff44ae500592ce0c8c3ca809b013200bc04b83471f7e1e6c4b688610d8a185419f85fb050a3c9c0008ffb0aea25aa7dfc795068e3efa801c79508813fb67f6898293f306c44fc4fed805a3fb40b18ffb06921d643ca879b10c20cfc0d8899c9ff7026c04b8ffa94bb026c04c8a5c9ffb0c3c1744ffb897e17342ca4fed864625ea775c02d02c63bac0128983133a25ec3ac879506463fb44b24ff98eb21e5429e8fed12d13fce430833e9fdb0d247f3c1b1074d3bae04d8097097e164a740c03d207e40d448140259fe63a04016815d1fce058c7c6898301a6009404a8097044223e47f681f103ea048c2ce897b0eb21e5404d809906461dac4c8898913462674255853d09a6226445087bb1dd617ec36289b89dd71e5404d8099012e10047758e83067224424f9c9ed0a7a27ca7f9c095012e1e840fa8fcb03ed3fb604a80970b46088c0fa4e81805a05747f381631d0227223dfc7bf09a53f9e04a8097031a06440f84fe1861e0d3a7e9c53d095637366e6883e9fa33a142684fcf8de61c8a7e6c7590f0a246446988f10e6e18a22aec7770aba3e226d6c1d11b593f1602c80b49f7f0ab480e425184a2094c3aa4fbb9e1614dc2d788b3118e17827d9c10109493ebe22f835b0c9e0ed27d4c64f07653d6608587d89eab166c7624f1b812611744674f0981fa035a16dc2db1e0f091415d4efb80da3bea780c5ff0c553bfe786829e9dfb10942118d72887f10fc1d641739af605cc6b24efb80e2149277cc4770f593bde07f80f11af120b622a882d0765002e356800a9deb00f4779c42501453bc602d81429ddf19a414241b78402042c0db4eed919a2442774c6cd0d813b9e08e8fa48f671ecc3e147d980ca1f62772c3150db602ac17442b185de08e416282b09dc3118c32283ae9dbb045c0b148038696027c218880303bd0b861708edb81e602d276cc5a9015e07e276bc56b0be53b36766834e9dab15b479e4ecf845e167c74d4ecda10e17e2765c5fd0c511e66254853109a51e5e3cc87970bfa3efa764c59f0f453b1e2cf84e49d8b12fc2c74147822206fa0a0c147003e0502761c3930c713afe1cb86389d731d3c31c4eb789721e2a754c4b909c93a9e3ad88669d3717e42f99087069d3a5e3138e9391aa23a2747c6d10e4d3a2643387bd0e2d3a1e07a80b49d0b22844884e818eee3e2273ec5990972139a73dc89b11a6189c39d84d09cf312e42754e778d3618e26abc0af1aad39d6307826b0c7539ce48488e50d65396618d87209c7f0e5c71cc4b709d138261cb84ec9c0f02240d34dfd896e139a6fcc6d3063644426fbc55f09c937ce1ce863e9bdb183c35f4de98b36103c2c64de191ca22126eac8c70bbd374e1cb8f669ba3184c01c4dcf81120fda6e6c89d09a5372e18d834e912321ac4484dc58ec242ba6e1c3750c4d36f63098611007136ce47289089b3b14f426984d102460dd46abc1f9089e082423d85e49a8312e42c64d3b8e861e8a693c23101ad33be11380d6993f1d7c3d14c9b8d961e8a645c42d0e121aca644c6810f09321e2af85f098f31dec2a585230be231a61e384e498cf0c5c1a74c658ec21e8a625c60f0c7530ee4848857068530e68158784986f0c5c3914c2b8126023452f4c298126024452c4c05923623a252fc47f085929662ff86b4949712ac2be48039116200a4abc06710f2401c7dc9009001e09ea4a9c09308be233a49cc09501e2035a47cc5a91eee035c04a81f49157166c2c9485580b202ca423c0e701b603946e2483386b620be1d7882da0fa01e2412c4750a2a07042c482270ba5208607f9084903b019427e89251eaa05623f3c0430f6f039403c47418c2a1afa2e5c5a303f112b602183af087f41f481f436d80a202ca1b5c11721410d9e2e584bf0b190cbe08b81be85a71b6c22641c18b12070215ac7090c8a1ba2130c56b0bed081e08e81be836705740b1850d034d062608881e3037d037e3c1868681431b2c8514047837e070c08f858c80170b1411c8ff88003002c00080a11d92011c69d80df02fe3a5a06fc0471a7605940c2817102f63bac71c8df9021e057c81d84ef0a223bb477384610e8236f401e80db00f21f0443883b3075a19241a98eef07be3b92023c16505263ae411b80471d2e060c0b681791dd638e46fc810f20760a647768eef07c20f5c7d48ee51dce013c312864906a60ebc03ac87310320982023c2931d7208dc0338e7700ea37e406f8dbd0532011c77781891f9638e20c4c08f00ce042c19681751dd60f841eb8ee51dce19241a9902d04f901d61498eb9011e04240be804b1dd60f8477282931d720a6477783d70c4a01d477340a18002059400582d30142038c1a68c290f6d02861698001040e02846888e6b01d60d9c74040a1840e0b4c0c4800102ca002c05081b3056a12b468f42b585a60624000800b05260a641e983e7056a0dac06e81831b9d0ad6000816505a6036402983e707a6002c14c8189087e430c23d87e714be23e416180b502da43c20d9c32f05260fa41e982b5036605e41b540a1840e0b4c000816500162074861885501b2) (q (ReplayFast.packedGroup 6 0xe0c43587c2a19b01b403590cca1c31dcc3c450db8db21e8a86ad0430f8209dc46750d389521342256c35309594346038806d096e14a2866cddb219a05e4867c16d19c543360368ddb00d6339e67d816919cd376e0bf817b02e2376a0acc2810fe20562729c07100de01b4729832d1da542f685e8f74a19701c403786f70ce9366e6cd893ca19316743d150c580e201bc85fc60d0ce542f645288c480eb08dc03a505f8f8e21dc82f83aca1771aec35e866ca16f0bc449a4fc982e23f223dcc7b904f509563a7875304a942d608e811303e542c62ce81f8a15708dc854c2f904f542960a1813f0b4e13927edcfdb112521b64368880a1371854363509986c610622c4c5891f4906ee2b981baa12f019410287dca0cf0dc43aa50658b1614aa82ec59b08120d9a7fdc5c71df7154c2f88efb1e253fe678985f69eff08c424d85f49d2f07d42e58e4982223e92707c4730d720dc420d4c698b8e152c2f884b718d2148a6e4c86711d61aba6e1c8eb116d36ee0d4833e9b372584093898c9b3301b40af802d01ad363e48c88d30c4d36263c9832303623dfa6c1c6f7141b1de43d64a0b8ece1e124aac3f312aa0fda502c5ff0c4d280e2d185f4899b1cec266862a93eb0d2c4fa49fb8f4227e60fa81f300aa02d24fbc40f08992676306899c93eb027c218c867111610c24f9c5ff1d2e1aba4f8d06711ed27be37086030d5d27b636d80af05d1279e1c4839b0071279600f909693c7016405c48ff91aa23fa000c001130502ee05d807893ab022415249cb824e40aa2bac5a10ae900060008fa113912676346863893231dbc3018f2692e717f43ad8f2692db026c04b859d0b2125ae3b9856d1f1125a64b48d8f084636224b4c425084e39224a6c2f5119d1dd63ba8788928f11fc84445619dda1782240c5611e7506863b985691f1100064bd8973034225340008965202a1d644ce83470f2a11060d88440874f08bc1a7400192e628140d089a312e606844a683a712ca0d1c3ac879500021e6c430909f036241744f6400192e606844a683a7068e1d643ca80010f36218484f905d13f100064b981a1004a25341d389650ed60d1c3ac879501360264050857500021b2447889190902279c4f286810f0a14bc2a0909b128d12063ac83470f2a1e6c4308031003a026c04c80a10aea0e8c84f81b120ba027c1a387590f2a23c448c8911111a026c04c80a1004a0254045809713f627d41be8a0b1b7636242188dc91b36150429982a90216114c24081ad0fb1000604d8099012e1b0c362874f0b261bcc0004575813602543669098874f0c8c4b987591f7e25cc0d08025129a268c2d085970f420c8c3b583470eb21e542ba800114ba0e9a2bac09b013225a44b5896d09562642000c323068e1d643ca8001074f27e41d340018ed61d6404d8095013200bc04b80a10d8a17ec30a82850002275404f883f1e4e272c46a857513da27ec4fa868113c30df431349d593c23c9c25589e29397360c1968d9893231b142fd8f26929b3f4c4ea89cb13223f4c4a689d4902f205c4f5c8a109a127664508816939f1b443d149cb9fa6025404b85a703ea08844a6c333129906864b98095012e06844bd89cf139627642d3822103e927660d08964939f25ec4b285d51322272a4e6c5a90895272e19989409323025404b822103ea07c42ce8123132106864b983470eb21e5401289d913d627343cd8909202a201c45889d3036240cc4e784b70342272c0e485d5019a025c4a28233041e076c0b48e0e939712dc04a80970aa2367c04f878b139506862978543128a1e2c4e5809f03be07740918209034127ae4ec81c90baa25cc1a387590f2a0c8c50188f1123227bc4f88a0b0a6e27ac7fd8ff913e527c6012897313b227bc3ac83470f2a280c4788919107e23543cd88610646026c04c9015067e06c4505852f0a6e27c425b877b0a4e14a43d583c10d8e1b0c4fb85fb0f4219f46e184e494171dac3c286810cfa282a4f7c759068e1e543cd8861064607244f79015214e27e419f49ef9f7e27ba504c2fd05a9280e50190a8940b1d648534a038136026405089aa9403159c27349d992e614f485288a121562764399876b0ed2419426984d1139e049c1ba894513bf022434c855b07820fca4ecc53d0f2a429446683470eb228044eb88f112321e1433c86810cfa277c85a89d8940314f43ca83470eb2026c04c8a09214e280c52e8a0511e224643c2867f21622802504c53d214a23341a387590f2a23c448c90a70f0a19e4340867d1416283450490b586360d3c10486f70bca11ec3924a0b94ba026c04c8a0b2163185437e86c694bb1b2452e50ab92f6026c04c80a121531d644dc90a786463efa852c3470eb2428e3ca8910a13f0c8c19f509d8b2e417284dc22f0112069284cc4950895403604a8099062e40327e9c095012e3f4a847c77d212542362cf854b1bf941ae3cd880703bd41963b5876713b1418e2ff8628a0bb026c04b85c30b2127e64fc896c9fa7168c11481f493230d1c3ca8759134626447e9899ca08310043575039880215da81bc4ab09a5405604d80970b32405281ac9651282049c4c8502d9bb235940e68ddaa05712a429a84d29efb1dc40a78535024e140c7be84d2a03b17fc15684010d69254604a802d003a025c4a881f0a02b12e42c94025804a00b40b1815d0aba) (ReplayFast.packedGroup 6 0x1ee241bc6a70e4920d63d08c86900711fc2ef4775845e422a359c55f0bf115fe1148a028afb0bf41a7457b906e26fc41a857d13521d6c2bd89870db61b344b889b70f2230a42ff88e911ca1dd446a8629059e24222bdc57f0afa26a42bd87a1011e024c046842d110a222c47288cb185226dc36789710d66268441e852f1e76271c29b85430a7a265449f898f097e37f409c84e50246258c1ba8802907b20d417e8f9b0bc91ace049808d0afe10b4444891b0afa26a441b89bf0d6614bc2b48553138e26543b48c888d6715f44d48093011a15fc216888511ca30a44db86cf12e215ec3d0808f0d66263c1be85c30be608bc114893f12c6049c40146b38d9e25c4210857b126e1e84045808f097239f4763812300ba0dd41c3880312c604d411480390bf217cc30e84a1092227ec7a28ff50b161b1a2bfc57d135215ec41b89bf01260234359898708fe26842bf888b085e0dd41be8907131d1ace41a8837137e1c34387875b0126024436d86cd12e226dc3c88c290bfe39cc47482cf11aa18a22bfc91f106a20dc4df870f08f615ec3d0857e8afb15ec41b89bf106a1e84049808d0d961b5c4db89870d4615f447488ed12362234615842d134211ec387857f8b8617c429785690aa6271c4ca87690f0915f641b89bf106a024c04680910d6627bc36f870d135e10b45068779111616b42e185cd0f12232c4d08995138e14dc2ef457b906e26fc41a8093011a02444cd857f130e15ec45b888b085a1c342be88eb124515f641e89a1133623bc4c7855f0f4215fc4c38093011a15ec45b888b085a11ec2fc87930eb6322c4768c29136e1b3c4b8891104520d2c4b1457b933620f44d088ef131e157c3d0808f012615f42bd84a7095e16b47639127132a17c42f98ea79f963cd2645c57f130e20f44d087a10126023444688b9228115fe41e89a1133623bc4c7855f0f42023c04986d70d9a1e2c24a89a9136e129c2f88c290b5a23b445c857e91df023c0498a4b116e23ac477808f0126292c45b88eb111620dc4df8835011a0244217842d06fa1c34491c9a91e461b2c4db483d9336023c0498c8b116e20f4525898e907b266c0478093191622dc78589950ef615ec2d687ad0afa129c41b89bf0f4220f43c584e5130e0e1c291847f079611dc1e0852b12460f1c4d789c70cfe3c12645c837137e222c4758c2b11df261c36b86cd135230a44db483d906a0bf404985650a9a271c4ca8f9b1f7520ee2a684e4906f1b244db86d1135230a4476888d012602343698987085e1b544b8809111de20f441b862510760b5a483c55f227d20de36a89710da226a436489b7185223a446a85ff0c5220d416788e50eb61e444844835811a024441a89bf0daa1b243688971136e26a461488ef107a241a41ac9370116024c0468091106e26dc41a8c8b135e3a9c3598c290d6a1b7c4d485fb0ef2283436c868f0cde19b488e847501ae3b8c0798dc09d4f322c4d78835011e024c47688e7117223f475387130dbe28342d6857b1336170c4d09145130e1b6c41d89709d4f23bc41e88eb106e26dc3c8808d01220b544b886d91d4e26a2645c835106e26dc04986e1227a27ba41ac837136e0234048877513521b6436b8971130e20d4483c2d510770d1c4c04835812602340488835107623944468c8a906f1b2c4d488370eeb19e433d8681135e1dd44e348378d9e25c40468091106e0b541a589630d9a261c36589a90f42024c483837d131e45144d082290abe17e423d8717228610b28a2c47f18561c5c8a1c88d1209241e3678971011a024441b82d50696258c36689870d9626a43d08093085e2224446891b11aa241431387170e6217f423d847f135e268434b8229138e17e42978784906f1b344c386cb13521e84049808d106a20ec41e88b1111a241c41b89c70d021c5c23f89a1228310bc047809306ea0df44c7855f2282139241bc83711aa1b344c386cb13521e8434b89af0bfa19ec313837506fa263c354856509ca1d2c3c646978d2e1dd28a0c4a7097215f44cd513f89723b1a89ec8e711fa1c4a03bc0770006004421f513b865a250a89cc60f0d9618ea89bc16106be069a89ac0f5016d44ce23986bb0e091ee641787b8a26305c403d512f8ef612fc2e68522a25b1734762512980b605125c8c6810cfe2e42780c37d1e0139be29984a90a0936b61a58aa29b3f367c6d68e6ea24f167c2734589823e1622892c06b01de3d12891c5dd09110db6077836ca24312e42c7511f8c3200e2201c3550846100a88ec24b057d446e0bf80e3207d446602786250705445e12182849e731c3c79c511580b202c2854c64f2151444e2d481f8a2231694275510f8e8e1d0c296510d83ca02ca885c4ab09a1442646385e49ddb3bb42f251078b1607126cfc1d70396367a881c20509fa0552880c04503a204b287fc63921fb1d3c27550b78c920bc40748957076a004400b90b69a6f0bc417a8d36a1f308dc13c49038842240a87ac23b12693fbe17a8feea1e31b543d150ef82de07f410d423f9aa6109c66f423d847e08f43dd50ed90ee401c7a99009001a055233ac60d0c7519c633a87490ce143ae20786bea1cf1b6c057844ea1971de4865402b81aa00ac87350e986b6100a7acc2011eb143463bd90d0a1cf1b4c364841a905f005c003882ea1cb1e642f0812304120672871c043207e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8a948c01d02864802922d24512114a3e044856b07ed4a3646888eea1171254845528b8cf61b84165449b8936123406b52898b4e139a6e1cdc31e2d4a1e8ea8ac6975b14dc5d64a0182722802942c333144147fe6e58a38a23f1e448ff46738efa1d5430bc617223d186630c82830ce547d61ba91f4a507225c40a5281946e3e34580527f866628b293ec333147149ee22187a2a4f315346fe4e078ab6381a93bc3c107d949d6260861723b949ce1be91a11e01464e04483f2a0c71bdc6c18721210e1c7a749c5d10f590b2e3ad82cb11e224248c988fd11ca1c4c162926885973a4c47e88d311ce418c1659268a4e3053c7314f218f0a3c8483151e9895e47a42bc526f8fb622fc2dc4ed591aa23ba352c6a51da91e1e34a8786a4db14c48cc4f818eee15647c0526b88fe3bb2749c5ff0e260b1c1678e9324d317fc3584f4d8f223d345024bc38f261e445e14bc18f261e445e04eeb90ce17fc77543b7876e0dca933c39123ed49962e784090b2147a68f48502a4c717441de8524a4c311cc833841ea0db122c836525f9b861aba92ec0711291496e1de8704a4b31004215525783da0f1292ac75b2325494e34f8f3ca4a31a7c3c3524f8236057a926c9050bbd42f685e85dea49713048c75249a3d23c2a7d3c3f91f4d491e26083b906e51076233841c9e533ca49115245916215e25d4c7930f222ea2482c8cd1209490e25785af1ee949061cd863ca47f095c16c523d8726111291dc471083548e63c888f0a46f11ec2d685dea46b18349164e778da239da919c6fb09261c7a918c3c107e91ebe3d78869070548be306863ca45b0f048cb522b8442372a8cec6d1233948a63688640a44f08246e552259116227a911c4ab0af148862558f16977f1e4c3c88bbea43f1ccc7e8521d84da190290dc76b0ece2d5a761c6a31d8548662048444a42f3b740d2521588e211cc8dd5213958a0ccc51852118c061b84358520f8f261e4458d520d8ed61da45605207a40e28e2905c941066625ea904ca3506662b22903c333159948169028a310a762c22902c5430a6e28b2901cedd0339480604b809503ed2f163c987911789460e8c1844ca3ff24244588f16a3fb0d8c20d483b896e169c41d51fb896e20ea6eac5af1baa3c2a8fcc5651e7547de2d381390ace13b28fac4a709c9273e3b089cea2c71b5c8b151f38ec21b5c79751d18f2647428f8c47f013e10b28f7d02107e147b63b3876b16f947ae35090e08a0314048f4c8a91169479e3518638a3cb12bc2bb48278ec61b4c41351e39e421e1261cc7591871478630982650c75477e368860d0d1618e28eec77d0ea9476e2cc84b900be476602d84ea986f1b5461b517ba2f6148a4f5c9eb11b1475e33c90e09f2b16a47ca518da31a1e128eac3331465188e3118f26a3a70df47e851d189563f428e7c37d1cf5473604483f4a39714f45b851c981e202c28e3c7430e8a19b28e2c8e110f146868d088d8a3871d9c5644dd18a7a2c8a1d0c6410c760e846e851c18d3a1c9a7e8c75d1fa1076e0d481daa37f3dec1a751bd8efa0f0429151bb8ee61eb28dcc6a521c146de3d686df0d5d46d602b80b8a36708bc2f9506786de419a5dac5330a7a2ed28d8c47301ad46be3a5858ea35b1e6c04f880703c10b5e04f8f1f05ad46ae04f8911111a10ba8d4c0570165469e33e8a0aa34b119c2f851a384d60b9a8d0c8a109ad467e152836d05d94676306868b0c75452e233914aa2871ddc8a1519b88ce106a742ce8509ad46661be90d2a32f1df4336519586d211bc20d51938f2217fc8c8cf4d0c5137263c885ff1b91463e3bd8754a31b24644598f0aa317034420f518993de30148b351878ace13928c2c3331595460e20f8467089d46062f08f699ed21e128bfc111027d45f63ac875b166106260c485f29bab22cc6ea517b8e9e19b28bcc4c1007145de1b8841e9b3b16a448c8921113623346ce51758efa148a8b9c4950be145c645088d8a2df1de433b516d86e20d8c31c516b84a6091431d5169898600e28b3c67f141545963a787490a45458e1c9899ca2c31834347866ca2bf045c0e2515d86ea26728adc6810e2545662fe867b1ff9455e13586409be3083c6f8515591ce23f43885153861e09ac176515181ee0fc28a7c4c30ea93e0e2558a4b1f061342462c8b1118945363538726a29711cc3915149878244ba8a3c53d09ad44de89b81a4a28b0c5417651438a5e3e228a0c499020544fe24a85f4a27b1d643ae8b04a24b1834346863aa20329ec1a48ae0a1cf1cbc4784e939d2618a286ec9190f0941ee18782eca0bf092c160504b858200cc0df5031822205127ddcc5519a2176c6624cc99992175c2ee8c529f532b6c1a48a749f371e543c88ade9f1f14f42988b12999331442ed8cc89efb2b7c1a48a789ec714f429f8a3a9d2f168c74b4f3581ce3d8a791c0e722453c16073905e9ce703b483d482d81ce20b240ec20510390ad623182b48fc311dc3f04e6f85e2412a497c0e5125d37de3b48e6e9bdb02548924c8b86923e3a644c03f21b931a608491008377080c0dd49f78b3627da614c4631f5103860709030934312a47be482381c2208a494c0eb1251249e22d8926924b01a4492493f8b3e37da201c4530805248e2d490e6920f1dec63448ef8cf63b2a474c6cb1bd9222620e841b09720d8c275483d8c9e) (ReplayFast.packedGroup 6 0x24de37986c091df1664890402b805626344c989770ee226144cf807100da01ac2b381a51e76068c10489c50a6e4afc47783f309ba4baa477c07100d619e434c86a30f0a26b44d38919124217f446988cd126e189a015c97713262614015899f1332280433c85310ee201bc036806b0f0a246434c86a30d4e234c44d89ad134e26f43cc88ef0246095c0ce834d05352806298807100de01ac00d802921c2271415082a3257e0bf418789bd04e243144d691670cfe246448f889b0f7a434c7f88716933325ac4e2498592ee24f419992f092ff1f1c81f4961834a04fa49bd2ef0bc91ece12b829a8c0f0c8c6dd44b3820e12cc281460588c608dc54144f987f21afa27bc1b1206505462d38a0080c31aac382402b933e4bc43bd87430e960354067807100da264c29b8779135a394c2d685af1332018425484f909ee26342cc858d0f460fe401589bd231226d42078985094a11fc72840618ef6264c4cf8e5325e225dc3bc89ad0a6e24dc3ac876500de01b403580611cca246448f891711361ef445281510a0a0ea43028cfd184238cc199893d0ace4afc4c689bd21a61e6433f8043024638d40ce86a307ca08844d38e3112c217f407381250f760c949324605914a1d9429b850511a61de44d6806f00da01ac327864b0c92399c35186a7134e26f4314915b04ae0bf414d41518eca1de44d6897709fa0cb40a7893d02a214dc73289171232226c49b875900e201bc03580611da231dc6968567131a434c021897f06461eec30386050f6644c2729c07100de394c76f87a91da53b7e4cf877b25e2394c4bb89930a6e3b7c037806d095213ec4c692df1c653b7e978899f0ef6264c29b8779135a25dc7328921119a245c4528919113601b40358f75127a3b7c872898c9dbf1dec4c992f1133e14dc3bc89ad12ee399448b88a51eea24f4729806f0ace1ea476f4e65a2ce4afc4de4e5392ee1de44d6806d1ca6193c3d4832d0f4e3992729c9770f52394a96fc56725bd4bc67d089c4a5df0dd423d83eea5d70354067807100d61e2c25283f4a5bf0ccc49e52c3828a068a95fc06f00d60c6c35382a29ccf1e9c73352658f6601e23dfc7bf0f0943b646988e71d9643569348257054e0b9a82dc6d5062e1c827ffc0b305d93fc61ba847b07e126761cb899c9ce71e7482d4e6f85e639ca489c32d1cdd1dde0b389128aab1ddc2aa42d3815e0b4a782c59b24c937e63538df89be71b5c6f949f78d9a27da0dec59d03793aa636c92c299df166475449078b3e241a5c2c06721a926463c8899096df01947f8444980ca43b2223c4490f42111a541c64f1ffe42a2489c1fd257d10fe0b58f051ea6244c00a8005087d280e3ad88f093bb0f042ad83f493b70c5406b41db83b64bac52189dd168e0d245418a030b92276a4eec1db25d627745ac8b678b3e1aca4eec1db25d6290c5b789dd16ce171c2a985f69487165c96f49dd968e33bc2d684a9148627745c285410f2a1d640ed92ef09a6048c0938a830b4607cc0d48f28a5df22845a3879513ba2e143ac891099df12a44ee8b85148615043ca875925d6076c5018a831557049c6e649dd8ad24bba4edc9dd13b62d1c1a48347150633bc55552efa5d6290c0ed85f90bee165c2cf85a30b5a171c5b78b5915062d9c2578535024e134c44c88b10af206c45a345558aaa1e32975c9dd13b63c4a971c55f0be5290e9718a4303b627744ed92ed0ad6124497552ed8faa11b406b8101069d4bae06b80fb226d4ba66c186f70d16421c39052e78c7247844f352e394864b8c3ea81db13ba276c2b5834f0bee44dc2e492e581f2035a971c1db0f5609828f6c0ff204540ae3ca834911e1322e37d80d683b708a4541822f148608c410489dd13b6035c5a385c919161d2c3a1877b0ee62d9c0ed8b849f1310242c641db8a760d247c48b59024e20048158b6f1146165c2c7880703b53e264ee89db0b3e1e8c7898834991708a45418b4706921e544ed89dd0462035c2e4822f1486082409787ad17061c0c239846d1f12011c2f885910a5e2dbc400855f16b12006255812709a620046454f8996fa167c2f58b591f122e142a091ed25c319fc61c51b38ac646ca96fc5c30be94b7623687aca28b029c8a252db8d823c9433b52d9812a026c22652d7812e026c2c952d58e961d3409052d381de02d21c7c611071e18e2966c59d2599480e90181f0a5a3199c3aa52cf8452172a966c36701ad4b2e112834ea59312e425e8fa4a587184c133863a9de307e40fa81111de14a9e02e81429f8313041b9412d9f8204b28a7c38f097613aa75dc77d229d36fe04d92c29b6b36d416282d11b7d36d66da82c91d7506f60de92a6a58f0ab419e40e180920382962c11702b94b0e1b18038a583055400688cea57f041c0aa52bd862e0bb295dc4770a594ae69598aa2a56f0dbc20c517980da046c8bc81629eb313f47ac4f518b3a4ab42c7841b037a3d4295ac11b0ea94ace57182ad16754ac625f92ac939b02bc4e6407780d201da957c113022a1d5210fc21f01ad0b4e2d482d2a55b16742c652ab823214a2954c0a703e933be67780d7014e3a5a953c4c70b1d4a962d187a2a547029c18a82e8a52300b494852a182ba14a294fcedd03e54a7633e868116694a6e3a5878aa533088c2fc52978bfe1aba41bc49f106d49de2a99276a52b1da461c52938dba)) (q (ReplayFast.packedGroup 6 0xfd4077843d887a2152974c7610ebe2cc2971c5fd1ff94b4e073903ca59f1d7c5895201a106264a7b5c0311ed5465e2e8812e9df7171477d4e9ba1061e7c74d503582461e7c3b19201206945fe29e854114ad45b60ae90d580660a12863c7430e8e0ef4291846b07e942363af89c8a1071d0c3a3806d00e214a27c2c02501ad3dae3cf87610ec61e7400e809b08960e8a799c221034d3a3625187269d071e7c10f80d701e607e2077c0f501de0fd273fc22d0bf1385615683429bdf45b420d4deb8dc243544f74de38dfa1b026ecc2fd1f090eae3b183aa9aab1654197852c86df0dbc2c3841e83af1d6c0eb48ab828e22aa6a7ce7b21b9353630a8d1787821bf434c91969a231b7c3884d078dfa19b267dc6d905d933ce13586d90c7533b607b823299cb16941ce84e48d171bdc34586d125d21c7a64dc7790dfa19ba619c063186531a654e8add055a2cca619c06500d234025fec20103f633ea5fdc0e50e1e4c025b3c7a103e910ee21d904295071d8c2cc87a2943f1da42d78f6a943b158c276486d8f420ba21c1c355080a21b41c1405180a24b4a50dc0571d0d28662579038940f1d74515471b8e3644ca4b0c6d70c81256608881150b1d253e04c91ec915f1e7c0f948ad9d6605e470647e58d96479a3d8c64925f11c76231883c8d67169427645498be203fc2f945458eba23c20ebc6811e9907460e88c3303ae2fea0e8c1d103962ff20e0cd7b1bd607346f741779ae635b46ba814988c608dc1a98a82825b4bfc09684e102ee05240b6817f0306341a0ccc10b02a905260cc85d50292037410e880f203605dc104859f025a13842fc92ff072e0f6c1e387b1034a13242ea821d101e22b40e082090b3e420c80385f90a8a3f4c2a489591e2515267e984c90baa0704104859f0bf215244a78f128a931a0433d85491a9a40b46aa4545943628743408f3b143d07066848d610a8a353a0ccc5d50292037410e880f203605dc2cf8209025a13842f985f925fe02743b184331e6647f42df858b03ea066450c8c9b1436420c1ed83c70f1e1ec450e8a1f0d0234246b084f51a9d0666104812d09c205dc97f81a482ef0824096814900da167c27085f90be60d3c8438fd312c904b60cc817901ba4bfc0a4809d259e066426485d5025a05dc1049305043a203c3f28c690abe167c2fc85f303821c7467c41778baa03740cc814902ee0874407901b0f610666104859f03321aca3e8c4712131066697f8149013a4b3c10493050fa2167c01e92e3115e08242f3871d0382378c6ec8181033122be0fe816b218d1f468468209115e179c38e87d1078e33b2457c59f25c51f466798ce302de13d450c471da11a167c2f384e7097a057a0e0c59f0381136612882ba8877411418141c18be60704273414984120d3c2ea80dd25fe136402e84e1140e05245b3930b0876167c10485f308d607340e487630e3a04041cb83db078e1f4401e87b10f8e33944b088af0992344470a93071c2d344698490b31d16026c74188330c8a1eac7464ce58412258473f93091c211f463e88d0f1a02025c088806d1d9e04fa503c1c902ca45fc67247d18b3e08242f9846b020217543c787d112c3025c08890b312c11f4668b8d1519f24c24859878310ee026c80a8a1113fa27a45038d1107f60ffc33d83ae82932d9c10484d909c201740e492ff0baa13240a487d1022225822a2c4f50a891f460fe814900ba073406e8ce50fa2086c407901b115a1ec42a284f5078e343a985c59f09694c2626488af0a8a13bc1af53078f061522672c1cd0392059409f810f19ca1f42816c35b08b60eba672c18102de33e23e8c0dd1a2a385401e81fd02d61f4410d44d989b2157c89344d98412037497f9305211a075c0e681c9013a167c2ea84d9097a17cc0e08ce51bd600f40c0903f0f8e2044877815f20594c162b181a6a3fb119c8fe4b6784122d9a867c1790412376c86753039ae235ac7f28d6e825b041c0964167806e00d4981412d83fa059c0eb8045025a086a981c32706c94c06177830aa5ff167c10483dd07c217e293dc05924f602d27aec11702bd014e0298f5ca5fb11bc1b483c4a5f7191c855882911c61a0a03ac64900ea0eba97cc957075e4bde008801712690dc61b885930b1e18f491dc36324754bd623284590bbd41fe368907e935b1b2c4d652f38daa0b9a978c40f11554bbe2cb85c30b1d4bb6087815ea34b17048d2858ca5d708bc2e392ed0bed4b7e2d785e0a57f017c84a8270a2ab114c243514b80be09c224fc59f093e321a898c08913b944863408fcd8eb63f34398872f23214466962852c86e31d3c2c7859306e248ea883c77b0f5a1734872c471083143562118710a18b0d1c50150858d320a9237ad14b0dea1afa83fc31b0d3a1c8283cc4170b191a8626185288d2f1a5c350904f9e1a0a727f8c0ed08ae3ec27c2c5ff11ae23ac86a86289dd745543574edf80be36fa769c5cd256115e67c285789da31d6c7754ebf8f2a083c1a48eec9ceb03b483f4e6780c6413a732c0ed060e121c44b884a9ca7108c88c4e33865a41e2718c46105c5380627a82e29b7703ec035908498ef116c1ad83ac84a70af415d82530d7d312e08b9106984308147004a018d961a8c62549bd8d9e1a8c73a49ad8c1e1b024d3c6f30e41178e23f85e2933f1b2c30789998d463afa4c6c34d0339) (q (ReplayFast.packedGroup 6 0x18e24bbc13302b615440d1493d8b4a0e7487e8df2915f478c50247fb881217042c647778132026c050422785d603cc05941d18c26099c6f9419b8b9a42b2084c34b11e1012e0258109044e1d7c0cd8b130ab61d7c3bb8b2902460d3c4e28cbf034e332407c81d08eef1e7c2ab85f8833704241a7804b01121e7c084819b0bea0bf4025822702461d843a181a70ab62c2c58487771f76372c5888699187e2c323bbcdcb179d19de14786768337012c0848123033602240d3850d033907462e8897701ad066e025810902463e644c9876116161d8c57b89970b5a048c3cf87450eae1e743a38edd03e629bc0e880f31e8a42cc23886bf0b262c3c58385ff09562b54560920d1b11012e084822702461e7481a819b0eee05a40bd8179219a314460d8bd9069e0fac07c829318aa310402587fb0a1a3d1c5e747fb852631041f58c55189e1e7c3af87630bea314c2b784570a220f846248c470c4a0d4c03a828d18851dde084834f127a1d845198a2d05fa066c81a8109044e1fec01f8bd7115e0a541478c7d144a372c18c876b14721e1448f87bd22b61c5c073903f0f821fac7ef877718860cb460d47778eee307460f90ab0c9e035c1de8c2698fb28b43cf8c81197e17e463e8a3119921474659882d0c9e1eac6674c818ec228cc3a1850d0d4e1a6451c8a35187f459c48f87bd22b630be36f87ac915f00fc5168109044e1e7c62a8ccb22361f043f58777115e30ba5ebc76114661a048ff47fb945a066c08482270ff522be28685f51f7628c23fdc7611466372c51c868102461e7c3fd8bd917e20a3c5ee8a25065a2f5496281f317ae072c50a47fb8ec228cc6e58a390d02048c3cf828d0532320462a8ccb144a0cb461792c50a1a07cc61f85f51f76072c53946f98bb607fc10d419b8ebe28ec084816902f2306c091875f0ec62c140938a7d258a22ba084c2270ebe1d8c1a6819b211a042464b8cd11bda1fec5828a3b02d205ec0938a7d0df232fc1f58bea8df31d7c1148b29090611fc6518bed01ee1be2651c75f15ea1e7c3ce874707aa0fac1ef8be317aa2f9c5f28923089e14341a98aa303ca2fbc17f8bd70b1e3ed458f46f98e861d1c65190830e1a1be26f6cc9703364234115875f138a035c1de85d1187933461a6914c992f066c967410983361d7c589834d0f3a1c9c0918109192e156c8418f84992f325c0cd834d0ebe1fec6688efb17c533463af870f1df62faa64bc19b211a0d34113879f0ec21d7c3b1879d00d603dc64b8cbf19420f843fd8cab0e16331c06b8473088a2cc4657d2bb1609325e0cd834d044e1fec38787091952328c07b806b033642341a6879f0f3a0f8406b8473088a327464b875f08462bd23fdc75f167904260cd908d069a089c6658ca7198a156c2a9902900d603dc1eb83e1196e32bc1a98455075a08cc439887903921fec3e6884901c2303c0f28c3f1cde042466a8ded19a2035c1018473037215cc65e50298ebe2fc477dc17b1475355e20586be991341147374c3d8e861d1c8144c2d8f3a026404a82e9000125de3ce89670001074e806800083370d343ce897703a6156c0cd86790e4e2f3e3b08b0b0d022c420cdc977045e074c2ad802b033606441158165069a2f3c6538cc5185e2fc4076810719121f043e487eb10920554737820519aa265c7a28cd0979f0d348a68977045e074c2ad8b09005608ac104822707be1a645868a0b124223343cf87430f3a265c58885e10bca16b423f87ad01ae4c2c57341d392ee08ac1a68227197e328c90081d301da048c3a1874701122fb40d1802519121f244248e6f0df3333c7a280d7077a148a0e9c227179e25dc110822b024629bc90680890df2068c33c8edd187a074c61c4977985a25dc81a834d044e048c516893d261a355a616c227069a25dc81a816902f60ccc6168bed01ee2b043a1879d0e8e3bec29183d907821c9c9848cca9df701b46518cbf0f3a3d1466787230e1a2b324bbc34d044e1d7c3b189770ade17a42bf8a2d15ee049c5374977a06a048c3b08553250e25dc6abc761250e08243cf87630f3a1d1c5158a31144a1dac8a68a390d021e1448c89211cf623341ba8efb0bc2113c2d680f10466355c0f28a210b1e28bc3c98c39068e289a4bbc7430ec61e741998abf12ee45340938acd14ce1a0411280d7157617443ca87ad0dbe1c043818acb15924a2c5058a8d21da2462985c473088945363ce914c9f8f3f1c0ab53098ec24c1694e8b2b0cfe2cba37cc9970ebe2c4c3b08b0b044e048c3ce8ccb0d0219f45888b0d0e3e1be404490b303454aee1be8af49ec74aec3d64efb8ec228cc1be8a289d37162c2e94d9b81ce03946504227a60a40d46cd93090a5e1d7c7b18227138a2c4c9868b28844f1d7c7b1852f0a8224f45168a311d36089c77d5307845217ca6cdd305260e366c98448d191a2189a6cdd30b0ec6366c81a852f0ebe3d8c518930d9d3608c477dc79f1df6035a985c75f0a82049c53e5309a60a1d8c0be8a2aa60f1d8c51692cf0a822bda982d305024614bc044802503454c16044852f260a048c0d3822f0456480406b87430e8e4c1c2e885229f0b02240d3822b0346431c7c253078ec64c1a982c1230a5e02240d3822f24021d8c982930796124b3c29e8af6a60b048c2978089034e08ac0d183bd1f094bfe83e807a886f10dc1d140ef87e6) (ReplayFast.packedGroup 6 0x142606c80f919ae03f46b493351ada43bc6ba8509050943be07e8d6901f2335c0b581fd0122018c0808d7901b210fc27e90431afa1f0446782f72641142606c80f919ae04046bc80fd1ad24cd46b6824d049e00dc0b580d117ee0f142848d7b208617743e3881121dd4cde5fb845308aa115c6bb8d751afa145497e533583fa0bd47e4533382ca05ac998c15d1ac910ee17782c508754c6e27784fd26354cbe102820303fe35946b38d6906d60b1c66b46eb810e0364375532d90e23c547868d752657190c1d9505988ae4162994cfc91ad91fc635582c0802b005400b81550fe209ea993c87710f23d4c7dc8155002609ea960c893111e1fbc96053258136307c6bb8d7f07d235e4972c3d9060a35d28eec06b25c9312e2e58c4aa0fb0ebc83e9050a0ef0bc417a8d7120ee35ba8d8d1dd1ded3d761d786492361143603580f707ae0f9c6ba8d7907d635fc60f8f451b31064e0fe81fb1aca359c0c9850d1eb90c16075806908a6024c14c8d71262e0c14449900903fe07f40fd8d7d1aca359c08b9323210640ee6bd819320754c8e38693218f563602182d00718ee13bc18281fd263f07ec98f4305a62e01a4049845301d6233c44783eb01d6114c6bd932106094c5e1789316a6430f8c77e42c780d235c4076804100f21f0443882c71ada0bc492f8d8108f211cc6be8d771e3631dc102820309de4c7e6b28edd1acd0b1e6b880ed008201e43e588970f8221c416386432246360423c84731afa35dc63b84fd09e235946bd819122d90b1e22880ed200235dc2398d810e1a0b1c244531d808220ca98dc1631ac94c6622c8d80a09311848248d7ca62f0a446b65315853235c2989c4ef262613d4729c3eb1af522461a98c1f1b3201d46b880ed0e1e4c542398d7720522244729531581ee01ac06b530f81ce01e2493c927075d01d606f8d7b07c235cc1a98455052635ac60d804f00ea46c61468d6c9b33037c6bd83e11ae60d4c6c091550e1235c4149930e81bf307c07b806b1b320d6c6bb91b108aa360432280df076613bc27a93139aca063c0b040df8e12191406f4d999b3236043228ee10e12037e43c88e101bd366607b845526260eb427784f509e235946be818f08f23662989cc1f01ee01ac06b90071126115423c8d7d0bae4c441a68d70a62303b4387848886bb35ec1f08d72858f118c486900107660b1c6bb85b506ba35f2987c64518363b84493d1c50d0522061ad89271102401c770436f88e20dba87ac09121e94c3604880931ade35dc2338ff4a5770fa46bf870b0c9e118c1f38d7b0f061a1c46e88711fbe4aea985c3e91af139be96788451cdd4b3e3278463200e407c95dc3af24cb005c854525f81da480617c871ca3ff35cc8fec43323f9412622d84551aee35e404d8dba92b708d411d82c11add1f163858c1f05e2256c22c84651af235f482480071b761f1466b50498e16191c178904904f522561788067126a0c2411a823b05860aec6b746e98e16191c06382f11af245546ba807108de0da444a91ff1fea35bc7f78829112e218c73a86e908421aac20d489586d211bc385852b083e1084355848712b6230444a51ff85fa19e413991ff1ace07ec6b480f7054547fe2c58d7d040a07fc6b28d69022e478e11281be90eb218c37640bb9af2190c17880bb10ea477622c845723af360487ec7ab1af941860818f448177000c00780ba8fa3244c6b246eba0a2335a1aec4550dd623cc43e9007111e0ebc73a835308420d746b946eb85e61c3422a86ec8d6b08ac0ae435d88e2026c3e8858b1ace07ec1008d691aca01b48aa8d7f01ae03dc87e8cd6858f0044179870d01da115403487df20c2218c375835b06a60d7400880ed08aa01a45fa8bf9085e221444588e510ce1ad41638308a2ab39bc32282f30e1a11548a9c84110fa1bb2891cd7105e61c3407690fd1afe18bc838c8790f9241c477050fd85e603b438e8d6d0e1a0a2c6b580410f8b1f1403c50ed983e1c243858d79122a35c2867c45901ce1c343f69050a1373c345eb905e8a37035c645812f08d61c8a287c5410a862ec2284c50f0a121d5228ac5150a363e8a80cc0e32031425688b82a4a11b16a42224e05a11a38142138d78a11b10a42118d769fb7039c7ed9028a10711548914ddb88b2376a822c05f07453a0606d8e80886f01540a2405980b21d843b18436a06b01740a2443786c610da814c42322a93eee3b0876300424252665cccb05d5376e073848920ae40fa630c0e7208640f46304d3f8fb2112400a83ac8b07160c0e14ce79bb6433c6734d339a7e3c346994fb5896e477261fc3c70c71307e0e98c1f13821a0461f89aa9f330e4c4c94961872625827c2c7590ac13d1e23f85e489a712a429984d29b931b5c6e44efb8956049c2694ded80c649926cfc1b11b2907066cf81c09b9316941ce92d89b130e5c8fd4d078b3e157c7044c3f987e0002665c01d005e332a668c28907e5333e04a80991fad332e1898270892f125c369871e9993100492f8576997f1d6c6e44cb3863644aa651c7050fa9325e04d8099213532063a687510cd931f61108c1d069d06be0d681af1fb1315636b839325b131463248d50987f1b6404a9152984f1b648a94c1fa3ae272260ec30f0001306e6b586251ae52f5e3bc86151a0d2f3e25f859487431b5c1d049c5806e00d419349938dae)))) (q (q (ReplayFast.packedGroup 6 0xf2c2b88d7324de16e22dbccd70bae425c8288457212e1f043e588bd112e16dc2425343a26635ba937c0710bae425c102820303fe35946b38d69012e045c0c2903d0f96225c702836908de3c246b8926f09de175c22b9097207a1f043e588bd112e24ac2dbc4210a5615c42db526f878a057c32b8165219e3602447c0630bae14bc22b90972012233c80d888f207a24ac702816502e61084295857124de13bc0b048dd8c8e0be413d882910c623729a0c45908c6117c6bc8d751aee026c48a533f851e35fc60f933f063241d299fc477085e35d2989c2871ad5420e231864f075d36666ba8d990c8a0a646bf4d998bb607fc6ba835308aa0ebc803889312521c246bf83eb1b3235ea830c09b08e2477404d84710f5636048308d691aea35cc23d8cd707e2420c3279312a107115484b817f095941866ba8455212e004c07e8cd720ea35b432782f90f71376e461887b1ae6425c6ed8d7508aa420c171870d09e2475a6edc5dd212e376c6be845703fe24a498884850e1a35fc2108d810a56195c2b892fd09de16e26edcd730bba4cfc1ec906119ae360402181810e1a376a99fc46f00e214bc23d83f7267b021c06b50618bba082484b847b00e20bf41ec83cb19ae35cc0c0903d0f96225c702809b20c1381684b847b1aee381422984849e6b060479a41ab88ee477460f81aaa677307c6bf4177a12e35b46ba8237215220a444b80131ad205dc841870907c635fa99cc8291fbe21ec3e083af001201ea99bc299051a19c298fcd7f085e35aa97dd2fb26270a3c6b652fb8c9e4c82224c44907594aee0b78d7aa38b41443e087eb20d1425e07380eb212d43e61e88d74a1df0944160509b81d2039484bcd690026335a82ac2ef20a9403e6bf8f5d9b02252617989489e470a2c6b54e3182e2335a6ccc4f11c6216ec45f8876984305c46b24c1b89fa0eca317c46505220a346bf8d7105e61c2c074862f212d2526385830a925b01c460f80d691bb0be422886ec9123191497f83b2910b11dc1e24847819202fc0378c1f06b6211c3218f0d050a445c6b780331ad60bbc0208d7100f21f0443883ad09de058c6b284fd0a123d146be4847817e22144238d70910b0e9433c82ef213635ba423c287263a35aa373c0fd216510be22a8041261e1f2c44b87c911c21f0443e887101ce211c6c087090c8a3b84243868320020d4c217888511ca1b9c37682f714b1211e020930f0f8221c423984791aee35f48008c7709e213f46bd8d650c86010498787c7102245b40c88d690df3039c37c42c788f60a44147828b0cb2335c6b888471ad601043448d75261e1f043e3882b1022224416384791ad235f437cc17f0df122466b887050d560ac43e2cf0d1add1a26020865908f60f2c13e8d730d564c3c3e0882b10ca0ac46b791331aee3814342c45306aa1012286c7090e1a35fc144c28f1ae109f623b870483570f646bf4159851a0a446b891551afd037e6bb807586b60eba009c28901be35ec00983d71ae9004e06f8d7b0a1a35f41f08d7302b235b40d58d7f183e03dc035864906a611841d790071126004c6b290b323da11cc6bc8d7700ea35c4076870f2051004e6b681ab1afe192406f8d7b07c235cc1a9850d1afa11841d788791f7221dc7a9832d04fa004c610435d9fea35ba06fc1ab1afe056406f8d79183e01ac8f640df82b206ac6bf8c1f01ee01ac06f89491ae905660ac83e11af606ac6bf83dd079a35e406f8d7482b306ac6bf8d6d1b02191c17c86850d1235ec1ae82931ae21e0c34388dd1fbe21f413d815912b61aac3e24689835635fc1f383d71af236646ba46859ae606ac6bf8d6d0c8e1c243858d791ae20a4c6b58c1b215620a443d88e30d0a35ec2868d7d07a611946ba83531eb91a163c1868486bb35ac60d92fa83570f646ba828905320a5c6b68d6b046e06ac6b882f121f220a443d904926260b8c1f18d72851303dc0358289051a0a446b58d711afe307c34480d71aea24b42368d791122037c1ae492d983e01ac6c08d990c8a1c2c6bc882107ce119c6be8d7b1aee1e0c2788c77238a1a1a344c06b01ee307c06b84691af211dc6c0870908ea35f4228834d1ae203b41b587830bae122444988df0d120a241e68c1a88670f3c6bc436b87ae35ea184cc1f0c92191c6ba89491b0106ae6b58d6d00ce0cb46b2836b2142063c14e8d67020a05841f1900f07d2023c2778d731aea35e4027845506a606ac00c415981da35e405f80d900d63fbc13f8d6f01320cb46b28ff5099e11a46c092bb1ae90036006800f02b108e604886691aea01a432c8d7f01b20344066823919ae03ec07b91dd1af235a46b884550e1e0bbc1628309060e07fc4258d7d112e064c8418d7a847308e412b86691aea19646bf864301b20344020807910661f043e187c91aee20ac4968819109235c417782c50562097c18386ab18361c3c1b18d790866106a496c1011af224b422a84591aea19a46c0492d81fa35a40808d7901b20104321809117ee3c8c6ba882d09de24b417b8d810cc2199c8778d65256b13f487e50ef82c6046495a492d80c624b498f88ce9e4703f46b481011af20104987864304ae1f043e487cb1fbe238444b90ef1ada19a432e8d811afe1c243418f2318364cd61e48d7aa1df08e417a827a8a1303e466b80fd1ad204046bc80d9266a35b428493370509) (q (ReplayFast.packedGroup 6 0x11a423b8d7d1aee35e46c082050126425c3ef9017112e13cc6bd83c907aa35cc6bf87092051054e0dd81531ea61f1c19d8cd702ae35b40f88d71079a05cc1e487e71ae50f3684d905086730f2c6bf431d806611647778d8083e30ce49a081f082af0cec66b81531ea61f1c3f98fb904720c740ab8d7101820ce219dc1530fea225c016801307a60f341eb8d691af235cc6bd85dd1c0a376c6b8833903564c620abc23902ae01e218ec7b702af001c13c4153837635940a980c7040a07f41008d7d1ad2359c009811d023e335c18e8d6d02ae0cec6bc8ef707a224b46bf41578376359408284ef0a1605cc0ab433b867235c411c803517ee0f14321865f04fe3604414870d10e90c7605e831c82a706ec6b2810502a638c400983d7257635a219cc1bb1aca08e40828027005a035c8ee80d901fa335c6b4816b03fa054c5b78f53000625fa18ec02d004e035c0dd8d65020a00d45fb820503fa08046be8d691ace004c412811d19ae198c1e284ef0a1605cc7e3905083e34b446c041bb822e359c08d8119006a009c0168bf7063a35b40dd80d701b207c46c083391aee0cec6ba85731ad203fc3738d71080e080c6be851d078a1ba432d8d7e880f00b401381bb01ae15cc6b48ef703e236043738d710e1a116406c831d1ada045c6b3808f080e22522b9c33b1aea0ce46bb81f11b020c742b98459263a22046bc861507a2326a2b9c1171ace07ec20381f11b0200b401381bb01ae036418e8d6d00ce023c11c80330fba230487a86ef0fe235ba203c33b1aea0ce46bb81f11b020c746b681171ace023c08c82390c86191c97e8d7f0a223d941e583d107b235ec6be8d731af2223c66b433b83e2360401680270376035c06c831d1ada045c6b382390c9e118c19d433983e2360401680270376035c06c831d1ada045c6b3823908be0ce46ba864f06770cec6b481fb25f10cee06c80130e3a335a19cc1f11b02117c0dd831d1ada046c08c8239006a2fdc19c83c50c861de43aa86150caa35fc87686ed11e6407c4ad827a867307c46c0845f005a009c0dd80d701b20c746b68067022e359c0478119047213bc7b28d7d040615cc3ed88bf0b7907c601680270376035c06c831d1ada019c08b8d67011e046c08c8239006a00cc5fb87a70f561d546be820303e235dc22e8f1b0ae61f6c3ef8841117e220c2de84ef06720b046b790f50c861c143838f7b061635c219cc6ab0c2a101c442835b1ae907c635c934a83770c746b681f1107a35bc2288067022e359c0478239037635d423a846f08ee35f46bb8d81040615cc4a986ad0fbe1f0444188bc83770c746b681f1107a35bc11d845100ce045c6b3808f047204145fa8bf924ca360423c84731afa35dc10187db201224d47f490070c9619440dd8c7706720cec82652658476114408b8d67047242a4327882921ea21ec10193511afa0d6c2388d7683e30c7408b811b212e0dec6bc846b08ce16540f88cd701ca038c6b88bbd869a35a20f8cd67212e35e42338d7708d635f42b984691b02004c0f88bbd07d219c25dec0131ad235b484b8d7908d235d43278a89042212445de483d88a20c746b681171ace08e4932820303f635f46b4847908ea004c6c08d75107a335a932c451063a35b403381171ace023c11c87dd20121f7c7dc900711064d346c0934f08de35d4327926526a311441d7534f822e359c047823908a20c746b680670fbe220c9a68033058235dc6c08451011e08e403387df1106402480d90070d5622f42b98d7d08ea35d43278074917b1144203835b06aa35d46b983cd0792335c45e9050a69b1144019847708f211cc6ba8d7d1aee15cc1ad934ca697107c20d859b0b1d1e9635c87a50ea90dee013802d01b2425c06b846d1af10a061bd8280a63b046408b846508c6117c6be8d751aee3d9497e4881806a009c016845108b2106c8368d788f6b118c0ac8cd722460a3c3da86451afd0c7608d811900662fdc142831d1aea198e331866b0ea90c765fb811b023200cc14286611b02190c08b8d6704720e9418e934919ae22049a582031afa11c42358d771af24c74891488188c600cc84b80e51af235c4233846b051e35dc6be8d7f06b615cc1d7888110e635bc43f934d8fe2101a9a5cbf70cc24d2466b8d8108c6190c04787b4a69336042318069074a023c0099337052235a46b88d7f03f603a43ee93459092252218ecbf70236046401982850cc23604013802d01ae0c7466b815901f635e218ec02d004e035c06c8bf70236046401982850cc236042318643022e359c04782390f6a00b401380d703f635a477b8f09224508e611c831d1b0200cc9a286fd05094d1e6bc8ef701f635a466b816b20a14c766ba8285050e190c99b8d6b263a335a18ec2f31ae20c7411c934500660a141478bd6863b4d14968831d1b014b460198eee863b00b4013831d1aee11bc06b82f3063235c218ec3f904724d1401982851dde18543a086c70d9e0aea11cd3450472360417b905f1add08e69a28033050a1c0c9a28027005a00cc06b82c11ade0bbc6b8831d04724c4a18ec31d0e09198633092d0a68b35b41788d71005a4d1401380d705ea35bc019831505754d166b682f91b020bd46b780330e020b0283bc2f91b0211b483b48c38f5a1d2435f48bd830a35ea2dcc5d708ae425c44b88c3090a4c442108d7f0a56) (ReplayFast.packedGroup 6 0x21c47ef81bb01fe07c46b682391ade02644a790b302b235940638e00847303fc23680031c6635940b190b309de00341d641f180de19647fa828b0e0a35bc6b586ab056106ee6bf81530e3211b40f881bb1ad907c66bf83e507d2069c6b481531ae2335c0019331065a243a0ddcd712136196414587050d563c34981415980d601b40aac7d119ad054e6bf83e502a601ac036806f19ae35940d18173227635b20a9cc1d023902fe03680e31ad2426c6b890971af2030405f80d9183e408c48a908702a636046ba8d7d10f219147dc80151122001c020827b1ad60a1c6b64015800613bc278815f032235ea002cc1f213635c484b8d79122a35d406080bf1aca308400284fd1afa421c0378d6d0c920cb499c827e800b30846b28c1f213635c484b8d79122a35d406080bd017e00146be908700de35b43248015264e0eba002cc211aca307c84d8d71212e35e448a8d75018200140a98c1b00de19246b6400590ee21ec7a987cb2206001403d415381b2425c6bc8c1f213635c48118d81122a035c6ba84671dc20d6c6bb4075905601d40a98d6e80eb117c78688710c86197403a8d7482a71ab414482b11e4505360ff8f1a823f0f446bf8c1f122a0a8a08ec1012045003604d8c1f1aee35fc22d90f880072fdc01a81531aea05546b3811d023e000c228846308c2116c6c08d7d1aee162c3d2841e800700346be81f102a635d40dd8d65000635b40068d7d047205340fe8d6900261eac66b871d1b0105360dd8d65000635b4196800d1afa4c840018d6d02a635d40dd8d6500ca08e4327814d2012401c80f8280829b054c6ba80031ada193c36f800d1afa05546b380350122024c4d78d6f1aee11c42c5841f0d7a45ba001c1551ace047c08e803317ee179c001837b001a35f40f881531aea06ec6b2815919ae10fc0a68d68876b05c4828414d82b2335c0a98d75004e00b48918287051e4c7c784400386f600346be81f102aa359c0a98d750376359411c84ef09ea35ec001814d076a36040ac8cd702d635a42f485bd1aee024c3da43b582aa359c08f811d00662fdc1da400386f605546b3811f023a00cc5fb800319ae05642f3cd81076b1984142415982a605646ba400382a635d40dd8d6509de0dec0068d7d03e208e40198003076a07f46b487ab1b020d3489145bd88e23a6a001c00d1afa05546b380350126000c6bb903f08e2162c20c87cb0ba6108444b9072876b01943ef908110f60024142864312190dee0068d7d03e205546b381531aea06ec6b280650472009c0168d79104211ac6b480d703fa03ec66b816b06f613bc27a8d7b0bce174c2c58d770126233c3e0934686f7054c6ba823900ed07c6013802d01b2425c06b846b1af100360aa8d670b5a00cc0068d6d050a2fdc08f811d0cc228320abc28f1afd00360ab81531aea0dec6c0864f0376359410284fd047204140f8800d202d0dee1da8d710c962ef41bd81bb1aca08140a98d7509fa08e40828650876b06ec6b2820502a635d427e8239020a426c1da8cd7002635a42de8d810c9619460b687d88c9700cc04880931ade13cc6bb45bda13606ec6b2820502a635d427e82390ae7193c18e43b5a1360ed2279c6bb05810ed60dd8d65047208147e4431d92ae4bdc1da415589e60c746c081551ada06ec6b28201047200b41bd857323ba3f2466b4573863a36040dd8d650402023c0a98d7500ca08e4228847308f21f7c6bb8d7d10f60d6c27e83ac89e706ec6b281551ada0cb46b881551ada054c6ba81bb1aca009c01684f308a2115482480d71dee335c4878d6889e735c484d831d1b0206ec6b28201011e054c6ba8239020a4ad480b431d82a635d40aa8d6d0c9e06ec6b2831d065a07c218ec1bb1aca05546b6832d02a635d423181bb1aca080411c808f00ca1f7c43d87dd1f7205546b6864f050107c60a98d75037635940828027005a036484b80d71af211ac2338d7d103a35da0aad0d5035207c40dd8d650402023c0a98d7500ca08e418e8d8102aa4d24231828b19ae233c6b587c102e2410a18ec31d1af206a40f881bb1aca080404781531aea019411c8027005a11b406b93470f82233c23090fc863b0c746b881a903e206ec6b28201011e054c6ba8065047211543da87dd1b02212432c8d7f0e1e0c2a18ec1a903e206ec6b28201011e054c6ba8239063a35e414387b5051a35ac6c0933f19ad0c760d481f1011e054c6ba81bb1aca08e4013802d0202421c81180d71afa05542288f5907d20d3467341f182a606ec84d837b1ae20a3c0aad2d5190219b43a7812082a706ec6b2806502aa2fdc0f881531ada067c6b382010472023c32e8d7f0cd236043358643004e00b4876831c880f11a46bc431d8f5a1bb423a886301ae03643ef419f823a047c331415783760cb46b2415383763594196815282ab055466b8451004e00b499e4155837635940b88155018241420aac153037635940aa8d79063a055a0aac451020a031c0dd8d650f821fac0aa84ef00e60f3c1e88d7b1afe13cc6be84071ae215cc25091b10ba6067c73e8f3d146214c429b8a4e8ae71f2442487c11fbe030422881f10ae635b43348f5c8ae707c432180271fde0d72203c027005a421a19dc043212e3f6c2438d77084241920f8c15303763594019828502af0cb46b64153837635940328239020a054c228847508de))) (q (ReplayFast.packedGroup 6 0x2fc6bc800f19ae35fc14a8d6b00824bec9878d7d0f8e204437c8bbc81f3175c3f6930e81bf11d42378d7d1aee024c061c3cb1ae60f546bd800f19ae49bc44740bf9afe054c6c0864f21f1004e0ab8005801e335c60f80050c86004c6b6806f06f60a1c6b580bf1aea19146c0811d01f102fe0078cd7078a101a009c005183e191c3248d8124ba35d2002c00500de003c66b8d6d00da35940b8832d131a250a002c0131b02307c00280c31ad9001605f80131b02307c0078cd7000641d41df8d7501be35e42338d7706b63b8443d87cb050e35ac02080fb00f610fc00240dfa12e03ec98940bf983e003c66b80df1ada0dec1438d6b017e03ec6ba8915078a35e205fc00f19ae001405f816522d903ee0078cd7008220cc6bb846701f310bc6bc40df8026360460f80c381ae0be460f800f19ae114406187b91aea24546bc870911ba08ec6b782db046e35aa061c00f19ae000c002843f017d004e60f800f19ae04746bc80d708e635dc23b8d75200221ec3e59097001e335c001905126662ef2008c2c5060d003e00990971af20f4c0078d71002235fc60f91dd1aea003c6b882931ad60a346b680111afe307c0358013212e35e408e8d810c8e42ac414887b0182119c06f4013801e35c41468d6d01f200446bf8c1f002635a4035800323ba114406180c520ee0be46bc8d81035616e423c83091aea35dc6be835b0bb60ebc43b88bf263616ea061c0111afe307c0078d7123ba11441468d6d002635a40618d81035611e46ba8d7d0c9207fc97c40c3802235fc60f800f1ae24774228828d1ada019c1498d6b002635a432390ab203e030c80481ff1afa11ac0c984751af205dc6bd40c39afe35b432386df012626bc6bb846f0ce1003e0078d7907a635d40618d65001e35e407d80111afe307c2678d810c8a1c2c179846322a605ba061c0131ad207f40078d7901f6426c0088d7f00d64c340618d6d20ee192419690491265030e03580fb261a00446bf8c1f002635a46dd80d71afa11b43178d80801f004c6b4800f1ada030c6b281fd02da086c1488d74843700446bf870f2136004c6b483050436204c4249301129235bc78a8d80860b004c6b485dd06d50a460098d69018635940b681fd213600446bf8c1f00d645546c082910bb635f40438f448523115410d92832621030e001808902b9003e0088d7f0e1e004c6b4800305e2003c6b28509018635d40b7884b112e24a46be851d02c505be84d830a81870bc422a86492622224c803901f1e05003e178909b002235fc0098d6903fa003c6ba84550f61003e148800f002635a40fe82f100ce00446bf870f2136307c03590591afa021c06184591e8a3602061c2f100ce3ce2007c0131ad207f41788067213600446bf80930186003c6bb836908de0f5c6bd816f2622224c960901f09de305c13d4291802635a40fe80111afe17542ed85dd1afa35ec1488093011e030c6bb8d6708e2162c2e984ef0a1642dc6ba4291802635a42ee8d7b03fa0bc403380111afe1c3c84d83d7061635d48178840802314341828d71262e0a446b283e91af2004c6b490971ca611540fe816f09ea0f640088d3e87b305bc2244305802635a4992830507b23602182c3e91af2004c6b481ab0b7235d41828d7687b30f8c6b983e91af2004c6b483d91aea36641828d7d20c235da148c2912615145684d821a852314540098d6900060a440ff81fb1afa359c28e8d75060a35dc2c58fa4852314541488d7107c6179c2de8d7d0a3a41822f3c0131ad24b946bb45bd852235c40098d69264a16e46c083d9052235c41f18d73002636646b445b988e6477228ac0131ad20f641f48d751af20c146bb851505224c5228acd6903fe07ec6be8d6708e2312c74d4291852214361ec8d748a13004c6b480030bb6177481d8d7c85230fac0098d69060a35dc22a8069262e425c6bd85dd03060a4410d8d6d101e204c40592cf1092233c97c830b1b0202443218707268511260fe84f5089113c622a87d2875b35d46b682f100d2425c22880031cde360423984791aee35f4049835b075a000c0ff82051ad23594009801519ae31dc43d87cb08bf414421fc16502b910ee17e8d8108e635dc23c8d7d06b6024c034909708a2000c121824b1ad635bc177932f075b4024803931b0759002e6b8870f213611dc2378d811aee0a14121824b1ad6002c6b743c580c235f422b9097050e35ac02083c508ee11bc6c08d77051e35fc38480791fb61f2c6b988970912175c99a406188ea01841e2c37b051e4cea030c47517ee35c403083c50a2a0a12030c3611ae6010c1b48d7708ea425c03c8fdb0e1e01846bf437b86aa41d21aed0f310890d5607e8d6902fe0a1c6b5804101fa35a40808d7900e603640018f0d267e35bc81f8d810a121f2c2868d65112e24a419dc1b31af90ce621d8d6e8513426c001901b20a205940ae817285034c4419c40bb88f6426c05d427f9ae6010c23d852f00e64c8c7ed8d7707ee08e63e5889725fa0f2c2778d730b7235f428e8d652646244c06382010676359a030c7cb112e1f044328453079635cc77e80431fb60d5473a84050e0e01846c041f18c1e18fa0ddc04105e6426c38e80791ada1f04037882b05620d720acc1bf1acd054e0a98d71213635fc38c846d07d20f441f283db19ae35d46bd8d73030a41441a987c11056) (q (ReplayFast.packedGroup 6 0x31dc1d98d811aee190c3248d7f0e3635bc17a807703fe0cea038c00302ba00340078cd7050e35ac0208005001e335c00683550c8604046bc80fd023a13bc4168013834e14446ba40118f820042006c11d002635d428e8d7d0a2235ec0078cd71ae200346b6800501b20a24407889300e235e422b85d7090a122414093111dfa1c346b98d7f1aee36040378657047101c608e80131aea14746be85111af635c40078cd7000a03fc6b4818103fe176428a40139ae200346b682f1023a13bc00887c110e23f7c009807504f6005c1d84013801e001400186b5020500460078cd7000a0364001845e801b000c0ae8d71023a001406c80cf019a003c66b800317ee00446ba85110a32148428e8d7b1f4635f41428eef078619746c080391afe119401d870b01f20032008c165000a03640078cd7101221c408e816509de00446be800f19ae35c400280d90026190c84a828b1e1a0ce46b5401388c221c41d94011823a13bc002800f00062fdc28b851f03663e8c77b828508aa4caa006cef7034d002e6449050800b003c66b8003000a00446ba80131af202ec005847508ee35f46c081ff040a35a46b28071001a02fc6bd85d7219d003605d80111aea002c23a8d7d040a00346b24071817600446ba800b08ea35f41028d65001e335c0018165030a057c2888d7a801702ec0098d79002235d4038800b1ada00140078cd701be359410082051ace35f47fa80971e8a35bc6c0870d01f6030c49740fb802235d40058d6d01be35940388ff51ade03ec3e08fdf1c65037e06f811d8006058a07dc00f19ae0f3400240df802235d41e080bb002635e40088d75001e335c002800b1ada426c0068d65040a35f42858d7b02e624b48288d7f079609fa006c4ef002635e400680111aea001484d800f19ae144428e8d7b1afa06142eb85b7051235dc449848505023bf205dc0df1ade026400680111aea01c4002800b1ada0bc40078cd72136018c05d9009012635dc23780d681bf0034002800b1ada0bc40078cd72136018c04890090177003c66b8005002635e480d806f1ae600446ba83c9051101be021930e802700446ba8071002500560fe8d68801b00446ba8071000a002c6b6800f19ae426c228806f017605cc7fa8d6f002a35e40068d81078e35cc021903f07a21f046bf8fdf0c8e3fba00ac0151afa00446ba807108b2114c6c08d7701363d12006c0151afa00446ba8071001a3d1200ac0111aea01c400a40bb802235d405d8d7d08ae10ca05dc0111aea142c219800f19ae031c0088d75000a002c6b684531aee02ec97e406f802235d4038800302c614746be801588ae11746bc8ff71aed00460018011018e005403784ef02c500460058d6d002235e403a800505e2003c66b909b0f71030e001816502964cc205fc19102bd01d6327807480df005403680bf08b601bc6bb40bf802235e4002800b1ada0bc484d831d0ae601d632481531b0101be0088ff71af10056002800b1ada003c0aa4011874a00140058d6d05e2003c66b909b24be0eb422a8d810f72190c3248d7f002235bc04c80d700da359400a806f012635dc353913280df018c46790091cce41bc3e0901f000e41440a782788023002c6b6800f19ae001492f8d81074a0eb400880151aca42cc04b8d67040643f200ac20521f900460058d6d0476024422a800f19ae0014178909b00c6000c467900920de1f0480f84ef20a209e40b2814f02be3592005c06f001635e47fb8d77002a00446ba4015801635e4037801388d2035c60f80148023002c6bc806f000a003c66b80111afa11ac7fa80d71ade307c6bf81531b021ab40dd8f228023116c049800b1af201bc002909b001e335c0088d7f02a6360417980131cce01047914013801e335c00182051aca01d40ae87c120a50046002909b001e335c60f80d708da36049a29070801701bc00282fd002235fc60f80d70026002c6ba915508760a12009cd7f00260efc6ba40138c86003c66b80050e1e426c8aa8d8108e61bfc6bb900110f221245fd830d1ade0b0c88e4011800a0bf40078cd7002635d4008865922463602008c0131aea001417e828b1ad6003c66b8041261e1f2442491231b02426c16387070f8a0bbc0084013800a426c0078cd70cba0a2c0308d6b1afa010422b80131b021c3407c83d51af5004e002800f19ae0a2c6b586a70d1100160028d791ae2030c009402980824c3a002cd710026001400ac3d11afd004e0028d7f1aea00540a98d81002635b41ed8d7306a6181414a8d6a802b00546ba80bf1af200a46bb80df1ade3fd40078cd7200221ec3e59097069a433482840df9aea02fc0078cd71af200a46bb900110f23ee40098fef1ad900a66bc8015013641d46b68d75017e037c6c080d7005203ec2798d6e81f711540078cd7212e0bd43dc40df85f2003c66b90970e39035614382ea802b001405f8d7501aa034c6bf800f19ae0a541478d6b1ada010406f8d81215620a47ef887b0f82446c6b4930f1af2421c2338d7d1aee24947d780151ac9037e0078cd70082000c0a984791af235f498d882c817f037c05f8d7481bf004c00780c3023e35e2061c0051afe004c6b680c308ee360417c80de818701c40078cd7000a35fc14a8d6b0082004c6b680031fea35bc04882f5261e1f047ef8e331aca058c28e80c31af902fe00280131ada) (ReplayFast.packedGroup 6 0x2bc48e7883b1601199e21389b513721a6c330d05b032611b425180d68b7316e459d465f9e7e109a095c59b0dae458c1c9870509164862083c04301ce01cc599847b06ea115c5928a37207a197c33087c10f862c3c59d88710fc61d643b4853709e2199c2b38b0109521a643358b3908fe2bc42f384cb1232245c3df88a51bee041c095902b15bd19ae1ba89b51372477c596837d15e21b4c831466786ea11ec59980730d320fda330c56d0d2a0fda32fc55b07820fba32dc9b9136a195e8df8655844a035a328cc390f0a1cdc6c7462f967618bc325d185146d18be2e7835d936a26e4044835d226d132e2658b388bcf459c3c284cb16651766463845f084e23c22ebc457164a14dc29c8b3b0d4a28da2dec13b073213a22ddd2270ac116e62ae8a368b6f280c596445788ae068459d45858eba37322bbc5a31d9906ae35181aa8ad30e1c27245498ad6069a22bc54908ae170c58d85c7161e12bc90787590b5a15a453c8adf0ae706c4922456988ae17244da89b904520d3c18c80d68a93115c2e489b513723df4114834f15be276c1a38a9e8a431b6c1d5445f967203e4340845e8a330f048bd45158d46455a288c26b0a1b1a8c4b045098eba2aaa27ac3c10efa12dc29144f38b464c1a265c68122c62cb2244ccef23fa3502230c76121b5115e22b84610ad22cea230cacb08ae0ccc2b58a3688af26d44dc84570a9217cc2f8822f146e2b2c81191bb06662cea22bc59f0b46165c580920f16361d7422b445f801a2cb222bca791596110656f8f7d088111261be919922e2189a21fc6a7196510ee213883e88670d2c41f442f8b3e46ca213ca9f068e2b7a203c6d9061e468a1f4c0470f42230a023c0470b210f8e06b83d98b9e207a16cc34b013e3c7c16c43d38dfa1d0436386cf1e490f3608c83268793169427241ed938a07b21e3c529021e4a821e2c28505350f0e2008dc30d5d0ed60d8909e876701440ce43b18d9a3cba1d6c6a915460dee29e8a9283e31b2c0f8437189963c9a1b5c7950646242a1b4c5cd097e37a21aec22b01ad0d5606b822b069d0cee29b8f20807712e420788ab09d50056307803b0dae07c44fb824500ae0b7400a43398ef2172418ec7030f590c363ae8e84861735142128d42861325a4723430581e202da181c52b07de119c20c42f5855a484216bc83f0e6e189a163c6b1200a0cf2148c6d515050a2675284271b550a0608881c484ff03c402a80b284f722a446492de84f31e8418d91c08497156c84942398bc223142bb423781124212116c6cd21d5086e29e8c38837711fc38841b38ab6464a0d5d2e723c236f44f3921c83271b5418b872683031834346924082e705cc0abc1570ed21dac3ea8b5e82ef1ccc3978dcc82d70f0485f415782ae05ac0b9c76b16d505ae38187690ed605ac5af416f8b3e17e20b5c76b0b8e274c4e885531a4e3fe20acc22d04c1055e3b3876b16d9055601a8023027d054e55c8ab108fe2aba0a5c09b08e2035a002c0051b8e36dc1628dc0823f12547a0411d9a121c2468540fb8cf617f438888ff0c4d03e6599867f1671037e1ba88ae819f12dc67240c9a0ba12fc38285cd1bd1031e1a591aa81870d2c16b40bf87221aca05dc7490e96374a03bd13906e101d6299919880e30d1c56c4061a53e067201dc40f0fad005605880f51eda0afa009c0f5016100463c9875d1e51003e36d89cc801b1b641359124800b001477182cd1d81001616882c91d79000e0028319000635b40068d65001e335c00a8d6902d60044064800501b235c408182f305de004c6c08d6f1aea054c78688470cf2190c3338d77095a42ec8ff4003802a000c01d8d67037e42c47d2403b801a3594002800f19ae00546b4816b01b2471200ac011000a03f46b882ef1ade0bcc6c082f11ada03240068d65002635d400a87c1256a4cb200ac005001e335c0068d6501b20ed2009c01105de35bc1798d8105e23c546b64011801a359400280d9001e335c00880c7002600ec77b40138022003c0308005020635a40098d75023e00346b2800f19ae05ac0308d710022004c6ba800501b201c46b5824305163bbc6bf8d8106ba0052038c00d1aca003c66b816b00c235c400280d920860ce43e4884900c235c400880131aea001406c8f0d1e2a197480740618022031c0068d65000a03640078cd7020235e401dd329002635d40078cd708ae11646be8d810cd2018200ac00501b22522009c46308c2475a008c00d1aca003c66b8171001a35940088015000a00440068d650402359c00191e2802301c46b68075002635c400280d9001e335c0318feb0076010c0208d73002235aa03ac00317ee0244049808f1ade35dc6b3824b0576417c7d286cf0b0a1e8a038c00f19ae00346b28171001a359400280d9001e335c0318bf517f201c46b880750f821f1c3e48077102221246b4830303fa4064467834b011e41aa03bc7eb001a35940028003044a41a40ac40758dd60012038c00d1aca001406c800f19ae03f46b481fd1f91004e0068d65000a03f46b481fd01b2003c66b80631f5900461218005019e03340078cd700060a1432180391b7e0d846bb89311ae90036002800f19ae003407e8d6902fe00440388d6c8023000c0ae8005001a03f408e800f002600444388005001a03f46b481011af2047427780d9001e335c00184551852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc3b4810701f21d1c7cd80e915e2166c09540e9820e03e47cd8457164a1d2c1a28b0f0a6e1d640978b3908fe03a422f842711e21572095c5450cbe30e2083c345161e1da422b8b250a6e04bc59c920f1636041c57885450bce287c48c892108f622cc4668f0b20664b7c1fc8c39084e073c36d89cd14f1041e22b8b25025e2ce423f843a81f3115c5928345161e14dc3ac812f1672041c09580f90996117c3408779084e2cb43b0860d0eaa07642d685df0706231a0eccacb141a1c0c7cd8adf138a242420d88570c0e1652095c107068a2c3c3b48457164a14dc0978b390f0a246448f892110b21ef446685df0b5a03a45788d110b361eb41ae87430cbd03a622b8b25025e2ce41a28b0f0a6e1da43c28921119a177c56585b30b6a179448f87bd12321d644d989b703761c5c17980e90b75041e0958345161e1da422b8b250a6e1d640978b3908fe2bc42f3859b1232248444d88cd230a28dc2b38b010952434c0ec85e10b5a163456584091f362b7c1b581070bfa3714596410788ae2c940978b39068a2c3c29b876908fe2bc451b8545136a26e408380d7187208ac0428bd90cbd076622b8b25068a2c3c29b812f16721da423f8af10bce246444d8a370ace2c04869854509521efc0268917114a120c2ed8503096607f47e181d9025e115c5928345161e14dc3b48af10a8a11067cd8c3887073e6c478412b82562b2c1a28b0f0ed2115c59285370eb204bc59c89b3136e0e0c578847f087611043c28919123e24843de88cd03761c5c2ef85e525ea0bcc07485b50b77233c405833315be40ac10a4441868a1dfc09780f90c5e283221dc457164a0d1458785370eb204bc9078b1b0b5e287c2ec85de87070d14587876908ae2c9429b812f167215142f38919124222cc466878b160212a43df812307062c6c96f9033041206a40e590c114f10e0e22b8b25068a2c3c29b812f16721da42f38919113604ac3c58b0121a60dd44da89b90b360e0c213865f0db61d0c3d685cf01ae41b47ca8f7c8707166c22b8b25068a2c3c29b812f16721da42f3891910b21dfc317835d9596163c3038ade82571b7c1a28b0f0ed2115c59285370eb204bc59c835d08a21c0c59980f914162b2c48c891f113622cc3de81bb15e21e2c58084a90f7e434c026812b0bfa1982095caf1068a2c3c0978457164a2cb41c1812b1e162c6a1aec64b06ba0d1609783450a5e10ec58084b708821eac2dcc77b237a496c2914441959610ec580834508ae2c942dc8b3b0a8628dc7c68a790eb23e6c0cd8441163516e68a1834488770d1422b8b250a7a14fc2dc4345825e10ec7c58b3b068a151626580f8868b3e2c59d843b0a8a29e47cd8345163616ec2138695187116ee22b8b25025e2ce436d80af07562c042558d9d0d490d167c58b3b0a8a29e421d85a9025e2ce44da89b9097e41742e6858f15be035c0d48acb0cb60c8c48c8859213e0d1432b84268b6f0c64965443b95e210ec7c58b3a8877115c592812f167211fc2db891f1242246c3de88cd0bbe16b43ac812f1672115c592877b1f361eb421d86df08be06ea2dbc759025e16dc7cd88f1084e117c34a87848b6f04bc59c916716661df42aec457164a04bc59c847f118e179410485df0b5a23f43d686df0afa1c522a2c457164a04bc59c8f9b0caa16dc580875d0cce2bc423f854512123bb448c8857041e28dc2ae85bb16762c6c8b38b330ab64522333c5b716021dec22b8b25025e2ce433389190d5e16b43d68acb15be196c59d855d146e083c4008b1b20ba1e1c38246af8cce24644638457164a04bc59c8f97146e157459d86a58bce1a563b58aca8ccf16dc58086551f3615122ddc5bb159516de3f485b68cb71dac2f345b7896e19547cd877b08ae2c940978b3915e211fc2db88c711fa177c2f285ad041e1eb451b86df0aba15440dd8b3b0a460f0407c45b791e216dc3ac9251167519560e48f7c825f04bc596907f0df626e44da80d7025e2cb42ebc31f0da21a6c746412f8caa115c59289b5137204bc29785d7161e3e0459d853d0a862c0451b87e9096e16f43bd919701ae0c7c11584a3010a040c63380b88b770ed456f412fa3722cec09785bb1b062ccc8d3865b123119861b58ade8cb73e6c50145bb8b5a3e6c22b8b250eb616ea32bc2a71dc919560978457164a19542d68657161e175c2d78b1b1b0616745998acb139e1dbc5968f9b0cb646e459d4657936a26e43bd91970cad195632a8b3b0cc23e0458746558cc22c3c3338f9b025e1a5432a922b146d1a56348869b16662cb4344c7670cb519563308b0f0cce19543448b011f3604bc34a8df915e11a5622b8b250eb22a7c43388f10ac220e446385df08f61a541ba837d08522cb43688e8f0c820bf491f46958eb205e474246899f1a192a333c457164a3e0459d853d0a864a0232ac9b9136a1984587877b232e19546334661a3722cec7cd8457164a1d642eb85bb825e16ea32dc67d187104be7be86611636109c36a859d0f461d0c32d85cf025d19863308b0f0bae115c2138b250cce4b7c335c20918cd199e3308b0f095e115c59285af084e23244548acb1eea28dc1108c668cc3115c5928f811676198429e8543160228dc7c68f7c8cc3109c18b89b51372199c5968f7d0cc23e0459d86d50cf21a445998a0b0bfa24644698ecb0c4e095c1ba82ed015e) (ReplayFast.packedGroup 6 0x35a11fc30902e20c2c11f842308523372617c00101ad0c763bd85d1063930a66b081711cc530864ed900a825f04bc4914aab881e2aaa60dc5e701ad207693084468037006c40e44dd8036137243dc01b10f5067e00d819e90c7006c431412180360482423c01b108d21d600d88748497006c125435580360d5240bc01b102d115e00d84568f63006c3d846b580361ad209ec01b0279305e00d91ec8aef006c2bb43e380360f8a0a5c01b0295185e00d86168ce7006c3394c0780363fda602c01b1dbd146e00d851a97fb006c6de4bfb80363a0a345c01b0d15276e00d89da97f3006c6934bf780364baa5fac01b191506ae00d81aa843f006c10f4bbd80364b325b7c01b1b7d126e00d849a96db006c83643a180360e824f3c01b13cd2dae00d8ff496bf006c78445b3803616ca49cc01b127123e600d88f89043006c4104b3b80363d1259cc01b210d035e00d80d69667006c7894039803600e2596c01b1e212c9630d924a9637095c06147238bfa1db494646238ed212a419186232529123e340837d0e46123a587c01b0672035a580c6db193d2bc61be83830e471cc439989eb0c4d123e8e790dc862f006c80683170da61bcc391849d091e035a56fc61525b52b2e2a08508955f1b346f14aab8d9a1ee254fc5c90afd29e63de8dd90e25297605781f689b3094c2c384d8936b301c4da8656946f0d1c9634a1f86461dac47a48c380361b24379871f134e297484388c29433006c06b89db259527865eb86610a560f4a2c3c74b256e161c40f47f58036035c18c87f493a7027c60849d18b36103c02340fb86fa03ea4e6c01b10c641e401c49b98e6e469c33e8d8e936f1d543fec01b0ff926d630d90e49367166c87b49a78d92269a482c905037526be2cd840f0d9a37a42c88f31098f131c0df45f38b8617ca4c6c6cf0f45149e2e685268d631de43d686df067a1cf435849858dfa28324bfc7931e55256e1c583c892af09fc0f4813f028204543c54101820241d2185c30b19b501e61d780c100f1250e684817f1c41006e00d89848e3b05c40b68d2285f30be438e49258b861eb23dfc353070101ae39787390f7d00ae2548584803701ac0158943003501b640181bb0b5a30ba00dc06d0ab62494110801a8af314dc50f421d869215e210cc6cf0d8102f610e80bd043101ae2b5806a929f12a42da406b80da01ac11781a49293166473c49438a9a434249bc571083124ce37080e892631e4c41f492f815e1b6c17649298726197a44fc89f0cf624a2496c4a90c47188c7e849298bfa3fb2492c06d00d6156c0d249178b3e321a489c59f0be1243e370871091ff14cc86948f38bfa19ec31348dd844a4aa2462c75b22b1230654d834b14e922fe2e788ee917b11c4455c4730f590ece76e83b2912b0c8c562478d8dae0e742d290fe8acb1a7c2b2878c91231d243a585651ba513763b192af09ba115a1bdc37b1531223e3cf85f09113027c00145878b0e11c495b414d8bb60532441c55f1103167c276487b9e2213aa43bc37d086121d635a84e886771da419d4863898e218a125c24b098245a2431c4c50071067e1dd819f007104863a78120861325a41848d8d0852395a42ac6030dc23322423c5f323da17c2420c34914f920f6367907a90673c3414d482b97fa34340fe8cf8905320a471181fb1c3120a610081fd1ce108161028ff0904b023c86c414d88a603ac0a690468e3b036c38e481d902e47ec3d084b70ec61b1412892470d69205e30d861d0d69204e7b692371bd120268b38c05242120063a587490b1e1e8436047fb8f424a623facd27069d16261be91a113c1160e2c481470b06139a3f9c44b222a1112244c4890502159c20d815511111fc625781b107851fb623990988fcf020c14d47e581120fba3f1c4bd027d1f7e672874f1be51f761c8803a8fb31b7c11647d38f261e5456b47d18eb63d323e2c47f0e2d151634985448f731bf43a047b588e61062013c09505c9006e00d802700d64b0a1e8c3d1187d15e60d884ab0af2427a3d8c26304d200e23d2ca27024e2b4a3c3c4b71d8d1c6e51d8a7d024e2c12090c1210c2d18fe31f83cb0c751c6625f85cd225a1dec19785268deb0a3c82f82e48ddf0a6c78682e48ddb383c2c646eb8de6066a374c5d11df11af635e8a728dcf06fc2c946bd86922b62280c4af0a02286235ac133027600e21e9c61507a512262cc848884971df412546b38ec63ed2357c1fd20311a962cb91a488b3116473a46958d921bd2342c45b21d1199e21186848b7b159c2de4159894205620abc5d502ad09f6334827c8317165c3fd40538316014a330c6151935197e30787e48cb70c5c97946578d9224da32ac54d1c7d192e36a92bc8c5f16847bf42818b32350213fc1e904fd078e0f182808c0f1b2c6dc45e78ef6465a2ecc0951ed510f607a843c8b771d9c97045b58eba205a165c791059516ce2b18ece8abb1e449454545a196418a281c5a12115132e078885489671d6458f445f81e2443222bc05b1f2110ee09f814100ba33ba0ccc201033104f609e81350c2d109e2d086d7092a48f21c1c37d0a7a353a1aed21f04350d162d381390ace38220ecc6992261073e2e68599225e46546a0412f85fa11ec38b412b8f7a06ea083c5fd24da19ec8b889e081f31b541d540e981d23e8459d40e9868a2c3c0978457164a)) (q (ReplayFast.packedGroup 6 0x45242008af89dc72b1429e8abe941303a406a87591412298c5338b1ba14e29a2504c0e90f22375433f80d508f61d6433c8b1b1b1e2c8c5778a9d10ce3bb404f8839041e28d40448e9b18d2282258dc0d51cfa03a43c88dd501aa2ed423d87590cf23b8c784860d039a3c4457589f515b20dd41568b1b0c793c4607487910eb23bb4104896f214e2b424b7c60d01d21e443ac867913ea0dd431e82570afa0b620e6c7911222223448488e510ae23c447e88c70ef22a4454c896f12e23d1c844820b0b5a2a3c3d686b10dbe0abc38a909f1f7a07341fe842c9e131d646ea80e90f22035448488e510ae1a0423d8a9b164242247008ada9dc71de423d8ac5211216b43d6846d1af53b5e3ca8791168d394e11785c30b2e3b5a267c491099e328a6eacbb501aa36063ac8aa101d22b348538ae0990f394c5464baf8a7a12262998b0888d34a7459740d59dc6035221ec681250d035606a8515087a309a06ac783183e0354234867f0d023c22234cbb5175e03542a6847b0eb203a45938b2f0f224a7427a85ad2202422206ac4690d0219fc5d78b2b01aa4a1a234cbaf0ec6321c5da8baf08f6307c5938b11061e11a42448821069d11a658e8d811ba9035660f856701123e7c06b846908da03520adc77d02b52ebe5d78f0b8932122c60f80d69e132cac6e992869dfb0f043be8efc975f2ebc340867f176a2cac781c7791af63bde23592dc975f2ed460f86791dee2ebc5268089061e0a941518dd3222d3bde5da8b2f183e3bdc94e8acd1ba649f277ecbcf237a14b42ad92c49def2ed45978b9b15e62c4458184a92202474a771cc1f1665092e59385371621056e1e08c1f0cf206cc30c8385072a00e40ad824a899f12841e085c70faa154c26785249a8b2c9c29e8b0296c71da43b58b628ce3069c08781a48ad3307c33c874b0c322cb206acc1f0cf203bc3388d450506417c59685690f42035443644898b320a042338488975f2ebc3408bac9dbf153471c4ecf872e48a2227c391089d01fe1cc856700fe0fda766cb2d0ad204fc01c838710f515a62b384e70ace15a435a4ec1964214f457e4b798ed61d9c5bc4e6f9e1a0b9a5b0c53316c11bee01082631ffd124e24986fb0e49399e2ad83f7034a069c1cd815b02892ed67378c1f0cf23a9c0438bf51ccd2d3e399876b0ece486c7608b4e975b2ed45d64ec78ed6470a760d1d316f12d963b38b64948329042a08b529b3b373c044855b1b393af625590389ba34bf48f74a499ba22bfa287c50f14913ae60448ea786363a6e152911705453a3e2d38f8d1d093a3655d834715193a163be83c10a9a12dc1e39278813b0df40448eed061a21dc1048123013a3a0e70392029cff2b6c1a38a9a9cfb0d2c1a48a8e976f022460f86790efa12dc1e089770b7a06cc30c8bb69cf30efc2e94e758ace33ba737c6f71ccf307c33c831b09461c920b5c77d02d533e689a8cf89ca70d2c5334b978f2a1e445cb4b658ed21dac5b24e3f8b7e31e2376c5970dd935e66bc82e68ddb1d243764e33866628d2718c0f105d138660d883429acb359473e4e098db6144a702c60d1b7d380615685ad0d610ece2d38f8d027208840fc83b303e52e6e3ca8791173537de0a080029be7171c31780d69bc7442c58e4ddb95420d2c53d4dd98e7213426e9cf9f063a035a376c74f0b861bb44924dc79d0e2d9a442c8850a8e1eb26e1cb0909a62bea1c6c38d132510664d680a10e021062668ccd1217d30fe02b805b03f1211e61f85c9108d36fe1ce89929b7b0e5c2cf855f1b73307c33c86731b7213926ddc55f127e19cc6dcc4bb097a35fa6dbc55f09e525561cb80890ace255430884bb1ecd145636c85149b3b0fc497e9257211a111c06880b09b330c3c8054d8f953a2ece1a38adc949b45fc5d985431499360657980e908022c726bfc26d04ca00e26bec22f034d19ce31e86410e9e19ca6bdcfb31f0e12925d2c53d0a662e926bbc3970ace35da6bcd1a905d135de33c838f183e18e43a7861310e935d61ce8eb919c9064e82d8c17032535ce2a880ce9ae325dc01c4cf993c601441fb4a558ace39f467c8cee9493295429e8a489adf165c3d14d6d803e02d25c9c795172535ae2b391cc9ad312dc2964d678a9a12dc8fd8ea724f105be2b1822f02dd359625c85990dce04442c94d61a5620cbc5e74d4f8362447a6a2c56700fe0e641f94d43874a37da251c4930946035a5d8c37521a52eb65d68bb0873f169425d8b2d0d6a0e7c2764d419a7e28ac29d8af69a7f14cc2a08a2c999312e46644bb7870e00e2565c4a91595295e3ca90c494a329445db853b14ad29462a1853714a1349e2a98c1f0cf22ccc06b83bd239934462e388469a1b12a42844c3f8ad62ccc61f4cf9870e1ad266ec56b09e517062e0858d031615fc20884152335336e04481390ace3cca66bc70301ad33263b191db0bd92e4e3c88b928fbb16943ee46738f421392260c4c10ce532ce1188f9c993f1bc472c4c79896e167c63c47878a961e1a2bbc30f074d13ce1148fd30aee13ca37fc6ff01ad326e3ad8ffc89b31bcc36484d8936b1bcc38f44d989b226d2645c31901ad322649c82e4990f169479f4c819f3e035a625c6cd0a2530fe73f80d692b30dd47a74847908e1eb20c4c59f097239f497785c3031110ee2cf8e7d0b86256421d430b82e205a467b43098ba2) (q (ReplayFast.packedGroup 6 0x36f40c082aa84bb307c12e42ab81aa33740adc09d0cfe38ca04ecbb5159a3e6c06a82ab19b62ed415584bd01aa152498286790eb22cbc3c18b271606172c588815b22622bcc23d809c8b971d643118ae08a932ed42a48759001a2e6c484885701d22a8457082ad06460cf22a4cbb517360aac06a822101120d145da8c1f0eb21e0c0748b351606180c484883f10ae1524588855b1c0e19c409181ab0b0a1b6439f8ae1258e2a822a4cbb50eb212a450f8ae08a03171c2fb44bd897a0aac7cf8d26899f02241118548897b0aac170c56b045e022489b425d899e09720c0c5a322c608a480584bd0cea060417085cb03ea13d60888142897b3bc461f82df85be3b6a0afc15f25da12f489344d38abe33bc75b84b90d4a35941c3841a8737153427a437782ba00d420d432586721fd206ac32501aa0aac33f920885572ed490340d5976a0c9400c93051b7a035433c928f07360aaa192c019064a00341258dbd06ee321c26982ab06662852269c00d1cf90dde06a8019064a134c0748dbd0f221d6433c883f113a0ddc5368a6714de14cc19990d3142a0dd49474377a2c6092c00682ab06ed134e3068761183e19e42a9877d078249dc30c89e709861346955875486ef1e441bb927f0f220ddc3ac883f113a0ccc5158a21145223fc1ba922f04ae030c1568a2686ef2afc5128acb15810aae2b5808905550c9600c8bb5064a0ddc34088c10aee4a1a1bbcddb159a15dc93e432581d21e4400c80d50cf20c943408ac706ee2bf42cf877523a90dde3ac883f113a4a1c947913106ea23fc5854325976a006406a8acd165e0c942cf877524f90c965da8acd01aa2c0c93e8bb50cf244c4588853314110aae1178d7d0ce20512125c26d030108f61178502839b39f41bb401981aa073411e8397003219fc33c824b15920ccc6ea8a3484970734125823d839a0064340867f01aa19e45908ac714ea2cac11e80e90f221d641998a33226237546b58b0b0722465429b8aed128e16b42d78281162d092e4ce87a10cf20e5c306863d0ec6307c13682651d9a21ec3bc92ae839b0064340867f01aa2ed433c81cd16564c241558d8f0a22092a155cac9066628d415583930dae25844c9851104da1d443a48d9c855703a45248333146a02243ac87911212215c41f889d14ee2bfc5918aef24d608247338b0d09a6434c0e583750a2a2b746348323068507360e682ab064a00341bbca63068e29a2192c1cd06920d2c155800d151d0aae0e680190d023ea211ec34915b5073600c80e90f221a043ac883f113a0734210916315fa2c845638a75134a26a4199853d1466056c58584a909a6434c094812515b608f450f41cd8eb2006407480d505561e0c0e68a67001a2c6c53141cd81d21e443ac883f113a19e41bb8333039a2bec51891311612434c1ba84ca839b0ddc199800d0cf207348988a29064a28820e6c0e906ee1d643c88333001a20fc44e81cd064a2b9c51484cb17622b92265c089183e19e41f8837f877e3202192c0e90f221d6419241cd8eb22a4423f81cc86ef003407487910eb22b145468abd064b11fc935820912dd0aae3ac801901d21e444848857107e227434080d50cf22bf45908ac714ea2bb429e833324d628cc8988b0b09a6072c120d09f15b508f630586090f5d045e520853d0a8628f203fc07f16c22d4a03fc53d0a6e2d4200cc0d500fe00641cb8bb5159a19e408b401980fe1d8406a8bb50cf22b3400c839322c61b5c4b0899304da1d443a485111b3a49f200ccbb5164e01fc33c80191bb60034125401981d22ed45798acd160614f43c88a7b01aa1d6433c9239107e2424488879b114e227440283331472022400c8b35047a2c442ad8e67239a0fdc10484cb232a0dd47c28c2709a2442c2d68aa1094e2c742ca809f0352077211ec7590f2220fc44e84a911fe26441ba832b1a860fc200ccbb5159a1dac0748791137626fc31087590cf2190c00691310d062a8458888e3095223fc3cc837506fe0ddc092922f0032095c11e83250556182c120424b84d6309c203830f03830db477f419f96ea14f45ad407f81aa2ed433c8d77159a01fc1c8811786663c3c6e78a3880ff2ed433c80d508d2067c6bb807f022e376a0cfcb270496150c8988a38822f2ed45798a7b164e035433c819f1622153425b877d078248c489892a10a520f1c1b681171e8607020cfcbb5159a1dac074927d183e19e46b58db9074a2c742d7850080ff2ed45668b2f01d217fc3c88a7b08d235dc3b180d50eb2307c33c883f11aa0ccc7878a39226235ac03f80891b9e092c1dd83750c56095c15082370506067c187834d0d6a278c0e04dd58ace373a6dcc30f14aa098c11b4d77976a11a45da8b2f01aa2c0c593853d220228265da8acd0ed603a43c887590cf223c441f88a7113a0ccc51c913101122c4449684a911fe0cac1ba8505074a0fc21bdc5cd22323b1206aca0906f636f41bd8bb50b3e12543b180d5252528261bd8bb514124a746bb867f15922cac1cb83331b7228d26bbcbb506f611a4566839706663c3c6bb8a389aeb1b5c6ba4db98ace35de6bb87a11b7128267858bb51e050dee7858c1f1666375433f80d508f619e40748a0914920dec7848a6d0a7a29ca784c7910eb20d2c488888d1e122bac57d89f5175e15041ba83c1036628c2784c52f0a7a14dc5728af723e2) (ReplayFast.packedGroup 6 0x4ba337c6151dd23c943374d11a58a07ca672c9db053d0f6e1ed85f896df3ecc152417596de05d40c18e208bdf17bc6e34a79850a0a721b9c74b0e920dca266c67b14f10c36433830d1fa2235c2664b9f87ea2e7c1524227844e0b9a419c36d10651f5e14282a082ef0aec3eb406b824e01ac0bb4ccb8eb6464254fc0d716662a7a628cd7b052d2df6353831b0926035a554cb7d1f7e2aa2614c77b0e023a4a40fc77b06f6207c6404b8f8f261e545c74b8d8f261e545c64c279cde0a6a60bce8b02ea385a14bc3ed052e0fba5fbc40d0fad2ed62a6838707720fca5d8c3bf07d92ebe2088bbc974311fc7444b9f88da3eca3a6c74d0ea6409a5cdc76b04352e666ed8c38831b14b40c68522972f1f542368ca2972b1854260cebb098200e2359c6150d652dd660b834e96df3acc0b68e62830b30a40c281751a11064e0c98c668823104406b4b618b4a1132323c6471a5a191469a46c38d821b0c04d87fc928708c45fa42b39e6e0aca0c9d00d0325191e3238c508e3b1c744a14b5596ca30e25a9c28505450be60018de71bbe0be46ee412d9a4604b46704b51855a1ca25a7d24d0e2d2c6e19c8b3317f217e2584c1270cf617f42c4493d8f2205da489c59d08c1107e35183971b75074649e8dc9073a169436b914f2306015c43d81d10162034407a841f1ee106561c8878b122602fc78e819482ef05dc61c4af18ed214dc61c4acb86ea031a1b8c75906e230e2552cb4f187129968e58b5494ab2afc562891515790b5e48c891b11a60b5a2f9c5970be5149e25f877b0a4d290636a8544947b11fc0dd8f4710061c5c97a82f303fe3f52137c93d073a0744137887a85d7026404a82ea9447166c38c43c98aa212dc1e44a138daa026404a8ccb05d1140e8bc8524832b12542d085030be240940ca85c31426111a50dcba10a6e2e7a08fc6d70ad6458c1c98427092a047c97e902107dd285e5d78af70a6e2bea2e5c7790b961d521cfcdc903a20e7c6724a139ec20fba3ddc7910bfe189c8fa87ba94130e744a441098f2204224ddc01f02c5244e2cf80bf1d6e1e2c1c884950a2612ec48985f91ce63d2c22342bf855a0afc6e049a5945614f451841af835e0d0a4cec92316de003a4c9c00d04d61b641738f0d0d460a72097c12f125d26467bc918e92df1b840dd40a7814e035a4b0c4a30e4d25763bd8d10922b14f457843a1871a0e82471c69b1d9d05ae346816a9123405452a47fb8d3e2242374c77b0dd10e36308838c835f023c0d745738f2a15ca394c79112b90d7629e835c85af1d6c16b41778e5205da3fac7911da100ee2cd803a8f5f155c5fb46758d1e3812305c67506960d1c30546758cea2a941a48a648ceb19d41a48333144519d61998a128c471a3c917460b94fe0ccc50b46098dae18ea125c59b0495172e3a9820725dd0d961b2805d80ba0e8a285c50b0f5914663be83c1096e153495044cb863612f66e586f71b0620843924061811201821bdc5d11901097624d85f484971de41e084bf06f5088e1e087790d320fcc1f68087094a1c0c235851883670f043be84b7078e38e20adc34715c100660ad86790446022400c80d584d60c3c15240198446056c06a8221011200645da8c1f0cf2027433f8d8f22c6092c0d984bd026206ac7cf89fb185e3e942e784ce84470974111815b00322ed433c809d04d6101c187904e84bb19fc111815b003219e46c78ea90582101a111c15b001a006474680e9066609720c0c2231731056e5da8181159a06040ad42ab80c216a425e42238cfa2e520c0c181044603541108019176a3f8404e42238302006434080d51cfe087e1108fe083032ed421e927c813b2b841a38aa080330604111809d0cfe006456480191dae0aac00c8679183e087c06a8181036601fc0069163013a172c074875909962b122e5c07f0eb22d4c5a58947044215262d684ce8303027433f8019159203542a4821f0cf236f40c041db8f22076a2a4c09d0cfe006456480191dae02743ac80190556087c8b18ac5022e2af44a385ad24d6082400684cf8ef21eb41a78703063230ba155c019013a19fc564821f183e0e5c33c922f05560352111c56b09e6035210fc019013a056e3408ac680c30884030401982b6006406a809d01d21a043ac822115b60d3c1918fbf061e2a6a0adc019087a027200cc6790446056c10f8019183e0e5c91782ab933a1e84306876104960994596887b026a0c9c3bc8754843f3e6c3c18759013a19e448888cd1212239442b822302b6003400c9163183e0ccc074825d03660aac57d8ae515262b4c7008802836702242ad913102d60f0491a846d050606cc10f867113cd0aae111815b001a00643ac833301d2097448888a10556132e04489111142092c0069163097a048c6e687990e7e2b547df8a94897b08849018f9f01690aae044800d22c619e45848dc321a6048c1108375240648bc50d84ca84bb1d6451090a7144d056e04e867f044600645cb815b068a38ca0adc7830eb2027433c867f122222840ad80890446006460f8b2315fe088415590fb04b90aae044855b1c0e048c8a38375069e0fcc48a83f684bb1d6448888cd16462bbc40185ad0442228458687990b5e048c58c819d037a058a111cbb501aa168c155825d001a458c60f84bd0ad6088c04484cf026206ac3fd84a1242e27ea25ec67901aa)))) (q (q (ReplayFast.packedGroup 6 0x6c45bd4aa99fa6168c2e080d6954f319c7ab80f116d5278e3b189e294032c9c48a8b0293f3488407449e38d9e3b224b7c9c520cd21d604b809b0b21154625b855110e9238e3ac88e312321e14397921e91c7226c6ec467384420d3a2efc55f177515260a281a687b70c6c739435d9ada09f21a2c2290b4627e213ec2291d2d067e1ef83da80ef01dc03fc30f132501de75d8ba9140201dc03f88e30ce63a3476b8a79159901fe5d48a0100ee3a3476b80011d761d644f188670f7a09f4297819f00fe045c3518089054a0a8417e831920ea1c5c1de847b239909f63ac8ba9140201dc7468ed713c6244446688670f7a3aec61c87650e6a1d9c13e8b4b06ba0dd43118b7f15522cfa13ecb73154e3efc5a1407780ee28045d48ebb04fa238c1a2876b0eb21e1448c80711f360274478427d94022ea403b83330ed6000475d89e3042201c429786a3134a0884044827d226e0dec85640719f3630e43c2807111fe247c490847f0f7a23342f285df12de08242a44ba980ee2e7e7e98cb3153d2d063c98795168125be074807111fe25bc6c74b8386460d1c1a14b4992622c721a2c5a71b120d149024aad9bc62c0a47fca91068e2b42108c09d11fd01c60388a98841708441058fb0951719c481a4a87952e0d2c5384a8594da40ac5694a8195121f4a216c56710e9055e58381b114dd01de03b86d920f6101c006830f106501de4f1807714023aec0ab842d1bb623fe0748b03164e2b343c88b9a84fb0a8413e8b9e885b01dc0ab842d11fe2a0429e817314e523fe216852f140203a47cd807702ae1a8c75d8759107e22742998089054a0a8417e8319183a240474486e108f6373c8e6837520ea1ba41df8b0d11fe2bfa299c11706662692216ca011f36055c75d81cd14f1080e117856b01122a1489b4157839a28040ab86a300ee3aec2978cf90eb23e6c07488671212222c4588a89085a2af45338a8d157e027c2a08202885b2a243ac89091162219c445852f19f20ccc543842d0a652a26297909d0b2e17cc4ae822f1a8114ce5728a290a662a145734a8794da28542998a8514dd10b654385330406027c5108a851529080e1018a85038628bc73e8a26840714cc3ac8d3f160e08bc0448401095648846d78ce1085a3cb41018f34950f2a4c5158af9013e08bc0448a85080210b46d78ce115ee47940ff8f3482af280475d8f9b039a30e43b3876b241a2af456485532292055a542c0010f5d2a06549834b14d929e63ac8c3911e21d943b58abd16b62b120abc7591872219c07487310e661d940ab88eb1e5a10042d691b680ef01dc4f1c69d0da2467418d91e114f101de03b86738a5e370a31eca21069628520b9c34b153101de0b98af302e6280475d80770f0a282c3b58b83150a2dfc5568b49057a1a3c311809f055a278c6e0407782e6376c500807712321d645e188f082e73aec0b9863d0f0a1dac55e463d94d624645008759151601dc5d488f082e705cc03bc4b90b321a8c1cb8077028e25220b9c67314023aec3ac863d0f0a1cbc39987650ed6321c4788b5b02e62dcc5408d4f168518f63398a011d76247c49087bd119a18f43bc806d14e62efc48d875908662a6231ec67314023aec3ac863d039a247c3de891b12622a24543463d9242233448f87bd123219cc75d875920561a8c1cb863d0e9201b456c46738d460e5c2af86729da303a46f58a7695170d2c5484a8995121b845454e678456399a543c1bb12622a1a767c119231d1346261877b09a137666ec88f09d9b0fe436f88e89d7719e489c80189d53165c2c74e7d8362368273cc2bb135939ce368869b225539be37e89ac9ccf1ddc70a4e19860a44d42fc4e178aa238e2281c5030a45187e124861e9c2b1c0406b4b7b86460d1c70a4b71829e397a065c77101952d6e46388fd00d90b7e02b82de96b3261461b85d296972d6c0368b4a969b2dec5b8806d16992d5e3bc8a0d245a39e43364b478d923f3a1bbc31d07821dec25f85cd130a3bf41bb852c968b1b84200847f1dd52aa63ac88f1123223f400c8b450a7a086c505873515512d165a58b5912de2d5a59fcb4716862cfc4b78b449aab1dec25f85cd03361c1437484731aa938060d883430d5a292a376c2a707f202822c0c7790b01172e25c86ed0b95160636786fd0f7216043d141218ea204826f3c231161d24063ac8900986f1bf430a8c36832b157c0ca4c37877e11c41e9916e97772ccc2fc45318a622eaa5d3cb6d088d2e061be92e296d312bc4b940cb8196490a504c4a3186d1db65048b690eda2e02504c76f0ee22eea0e8ca0903a114c62988ba68b0316043d64ddf8cf2181c00c4ddd8ede0c8c4b94905920a3d1a523c7930f2a291a6e6c4bf231d35ae3798d6a979316bc5e44dc79daa20fa6e1c3970d4619ca6dec75b220936ee184818c908f15ac4234db99e0e1b126cecf0d00092e761848f629323130c4c84ab78f2a1e445ce4ab5956e1f4455a4d8388261c0435f4d77a306015400980b1088a03448bb4b8b864638623f3c7e701ad2e262fd8176970f243c7d391888707004c22241818f261e543978b8d171206045c3838317152e467d182a083032e440c046eb8b32153438c466f8ef21bf434c866e89b31bcc3bd86eb09b21eb26b5c6a7092d35963c9868893a3170c4e846f18de2350e30a922c9a4f1d6c971412f86ea) (ReplayFast.packedGroup 6 0x23944468157149229dc5868b350ef61bac23f91f1163227d41fc901d06ea006c07441578eb21e5441f88d512222234402890911ca215c52b88fd0a6e14f429792e31d960dd427c81af19de0de404f84a30f8a0bd48f882c501d20fe400d81570681128e5888b1d0946385a1bcca7b14de207c76841af8eb21e5441f88d51d9609649718379009e242442b8a5711fa14f45008a511dc6262c0dd87c506461b8c37282c5060206ba27cc74b0e921dec5888a6f15ee06ec17a91f109ca1b7c27c80e88d132b8456e8a6915a62b542ae86eb12ee12dc07487d30b7a1ff4553464b853e01ac080858195322c8c5758a73013e1d9c539852f0eb22b643ca889517022444971897315f620141ba84a71cea13a458a84a3824606c40ef429f828a01ac080816fa426150c29e8759240a28e45128a291456288423f8a350bfa285451386eb0f2a0c8c51789091d12332c0d88857058a0d0a0a2c31b02de01ac0809205028a150c4a08c1b0d4e021c75341458202481418d852f1532268c60d80870d4e33e414f406b828a24c40a284a3061e08dc0a284a30d12192c0808a7900d61e4c3ca87910ec603a42c08ad68947192c0a281010eb23b1c3c289190946196c478806b0f2203a43678a830fa51a268068a408c97192c0a281011346290437b465b861e02241e280210ddd128e25181448c97051408086f709470c3c32d88330c95051603b81450cf20064340831f08d226145eb8475155e08dc90344698d0211a20a2c4a30df612f434481010eb20514397895a8df71a2425181010df61d640a2872f0eca1d9c4788aef16b62cd20a2c7851872051432847259c2a1a4e2e7841507d105161ba81451cea1f4a25ec31b0d26074c25e46fb893e128a344c10109462bac4d1868916461bdc18d869309791a2637d868915f61e4c4dc895d1629128e08084a30e4a1bdc53c87950e5e1e1449088cd16122b4253cc1010dee1d6461c895b91e21dac55e877916b62b32035ca0114a2256c572806b14511bde59386f714f11c9639287591d8e1e1461c891912421e544668b43161329a4513820f1e8e2b824adc91512b6083c5154725964e2c8c2dd86f78f2a2b62251c31b16121bdc34987250002128a584cec718721e4407486a7063d2946536891514d524c600c867912611ace2978a51096e423c28c81190d651bbe18786ef1f3e02ca553c47f25c624448088375111a1b7c8fd91f109f31e8427c4a8b95e62bbc4eac6c913a9291e325865b02022a9a4eac693193d25761ba8e7492b71d649358f470e5e3da2498c30f0d9e467a2e5c55b0b9520de18782368df70df4471449f863605be35389d4828b1d6448c8b73150902de0018cb3016d04b618d88370f56127a080c12d183e19e44a18077028a10f40b7842f08d60224150810105490516096894300ee051421ec43d240d172e0448e071516277a268c0e91f36075c1ba8787241a134461c41c58b3e1d8c48385cb241a1f4c61c852f038a38645148a15144228bc51381c3013e1a6473e451f8aee080a096c12d05ae0c3c659834f0672145e5b58c8885af000419241c18a5e25746a0412d928601dc096857703824a1c9038cb305ae145c7cd80e909a2241c10b8b7a89a317fc2cf852f0eb2075c41f83750f0e139410b84a709a2289228bc42914561d647cd8a3514522dec5c042d7861e1b3c41e86fb06da0f120e0c12d0aee250c03b9287240e07044f182d70eb23b1c0748785115e246448f88e70f7a2dec5a183331bd62b2216bcec7088107069439207161228ac2478a28833f0c3c83d81c105cd04b603b82d70ec6167c096852f0a7608bc2178089034a44dc28f85170f0e067c5c887d68a7714bc94389070876085c3058759146a28b45178a250bfa24c425784d192b6289a10bc3330a762b020e2c7590666060c0be8a67151a46b455e412d85ae167c03b855f1c3213440b2822f011244dc33887871c7e07140cf812d1d16375c10b8eb289a34a1c305890708762d942688a471871134630583331592359456142d785ae14bc0a28d4100022ccc65984d088530ccc2a08abe85af250c03b8145250e2c2416b855316ca1e1448c889b145a28ac03a8a2885af4a1c584863d17762ebc182823109a22d943c28c3905ae33046068429145113462e387d5111e30bc23b84d0975f290c2fb85c7175d2eee24884a1185d2c261998a67159a2af45648b09157d2ebe5238b54828b08bc044856b02891476041831905491346931916502b313440ae41459afa19c40d28145206a00740ac91370a3a2ccc1f74159845e02240d2826102b21244859429f9b3a0a7a557c319183a035a21fc6c9087d250e55781d31286372a557c31b106d27360188bae92b71d644e646f18c2a2aba30dc61b1b051a4634886f08ff7186c5fb475d8976256a2b2c7fb0ac908163ae892c8037006c70b406580ca0812468c75b11a11a363468cd0943f14d468647238eb61c8a43bc75d10ed15ce1a4857292ab1a8c4aa49cd8f2a287a4abc05512ad21d643a89cc8deb0a2c37a4ba98d4e3ae25bfc77b1d25230e3a592ac8e3f46bc3d6431f9186269c37986c9063e301c38f4b7b942a0d24513412b9232247c0958b4296e71d6448c8b43122a1af4575837d05ad28065008af2969714f40364b4394d640ac5684a8995322a4448a8a92831314bc0c48a88967f)) (q (ReplayFast.packedGroup 6 0x1ee45aa8795157507060ca801b158a07042a1843f022d07060ca812b003607040ed8b4118721fa490641db8036070409587dd1dae30e4375920c838304ac0e08b4109450706095801b03823b5c61c87330ece483424f824b146907060a0812b00361dfc1b4856f241a30e43ca8c190f4a29fa0cac01b0912076c11e85a1032a10a44a281c083b7076c5a0812b09a2241c19d44d183b62d04095801b047a128e61c8733144a127e5338509157d122600d8489189616842ba8497847a0702244c1db168204ac105c01b0aea082c19dd20d1871076e00d833b0912076c095801b0b8642743178b0f16aa306c6aa448993a2006a126c24d158910fe29b87e9147d040635e853d020110b656c853d15a50de60e6815686df1b6c036433b8a5e0dbc75b833a86df166c2df9172867708f46a043018dfa18545ab42698de6125a11bc4950b420e4448b855f127e220c2fc836f204a111a111c6db136627dc4b3874301560f8a105cc291be508162d284b9081e00ec373837500662e2431341c594e62b1456c8b8b162906be40980130e9e00840bb416f839a29a45338a6d14e61e545cd41578eb61f4c478406d81120c3c11b401b8c42006c03680190d0219f4545406d803601b45758abd0ed626240358257066628a40ab816f01d20cec7908ae70a7a022434c837915c905be00d806d02ae2af41998a2915d6262403580890d3205bc29e853715ca0de4573416f8c862a2c535806b04ae05bc8904157957a0ccc5148a6b00d6095c0ab80e924aa05be1a48ad082af2bbc575898900d6095c76588d7123e282c29b881f15cd01b600d8abd0666147c514401b80361e043c1867d0d02006433c806b00da01d494e843d159a18540ab8b1122021bf43308b5704862b844488795064608145814157811219e46a189dd176e11b4244407593aa2b245d48e3280db006421f929d087a08bc1708bb70b95006e036801b069201d4035816f039a09a413186bd22022aec4be8981130624543b583330202055c5bd8b2d0a5e14dc7cf8ad501ae0c2440f849e82df128c0e6415786961e1448f89210f7a23340dd87c51e8e4bd4179820a803701d40358257003609a4131830f24aa3f340748ccf0d9e055c7cf881f01ae0c0430d8b2d150610b43e9895882af1d649029213122a150c51281571455006e03a806b04ae071492a8fcd01d2088c0b7806b00361de437e86150d3233245ab416f835e05ba111c52f00d64afc18084290446269400dc01b0b01071603a806b04ae07143b1837724aa3f3407484d92409071603a806b04ae07141bbc4bd175107162998fcc80eb01d41a481cd0aee2dec1998aba80eb250c03a84d106ee01ac12b8fcd09f2071400085b289f326c42d9853a89a315dc4f184d1240d0dde321806b04ae3f34101853a80eb01ac27c807506ee15dc905832480eb095c95f8fcd15023d3c1be807489f301ac12b85fd1f9a2a0466544a38d4e064a244c5cb045612921bbcac9066615dc51a407595fe10a451589df05c101b603a868100da29ea03aca670ed6259403582570666285403a837701d21224539833b1e4229bc29784b719020dec2f3849f8b722dfa244c9650b650dde5338333142a01d43b5896512be258c03582570b6629cc40f8a6f0a6e1e1448c891f1242234c3de88cd1d9628f41bb407592ca01ac12b8a6d14a20df4539862d0f5e236453788a100e90de63b184b7176a25dc3be82490b7a00e21bbca7713aa29ea1a0c3f9054e1b12180c301122a14dc57b430189122bea14fc5570a0108de11b8c26849b14dc56041458dbe2402080ca6d06922b4a035c07700d63ea4080852f049a0a7c0a24101849a051403b806b02020c041878f9f069e082428b80d30e060c741bb8a0d16c616b48c08b20860309343bc814500ee01ac08084bd0eb200041bb834121ce0c021bbc7790cf2006428e83e313c10c0647e88c706821dac5a6424d80ee01ac12688c10cb64a1a126c24d0f0601dc0358101028a196c126849f0eb22c847608aed14ea2a6c5958ac7165e14dc04f847f1616022425b89770b7a06fc56d86eb01721e541918b171212404474481b110ae1b841808d971fca0d0a126c07700d62de41269305068330e43ca8ada849b127c0a2c06b00ee4a1a036c679063e0062035c06b00da051441b81cc828b0514035419f8b5a26120a2cb7b066604ae55d834914cd01b6035806d0cb60732036c06b020201b435e854316f501b60a2819f028a0b0c0358101049a1d6435e910100da1d943c28921119a247c3de8919110e2dec0958b4325ea30ac3e28f4705e6083c106821312be3ec2036d1010eb23b1c3c28919123e24845a187bd119a01b2126ca47028b182c035c14500d614bc126829f811208dc1a69137063a2aba126c10100d6051425e824d00321a043598a4c849b01ac0a28101097a06be34c852f240a088c1bb837513c21f44074419f8cf20064367819e828b0514035865b02021d6490292130a8628944d28157942a289c375879506463f9c5174145828a19e400c86810cfa0c7c59a414582020a7c035864b011214dc29e814500362a44577898915e62b94573855d0ec61dec4bb84b701d216f461489b7155e0c9c126829a803714dc3ac800100362a345448a63151e2a543ca86eb12122a5c42b83b48037022429b853d0eb21a243ca89091222) (q (ReplayFast.packedGroup 6 0x13ac43d874b04aa1eb413986df042249a2105ca5923120b1454e41d7841216b48c09212826b006c05492670b6e312c00083ab0b520d3c06b824b05fa04d4221837103ce22fc0eb81e50312037a0f2c77b096e2e720ebc5b701ae0d3c09e8157899e04863d487ab08ea19dc33640df81d2481c5b287851232247c3de915b0dc2363c0ab40a983ae37e400d85a90152088494882250242037a0a1c22502431b347b9819501ad037e00d80a9044203a429985a92522089409080d720ba3c141ae81e516ca037c1054121803602a411080e90a6616a4948822501ae04841ba88af1d8e0c749064121803602a411285a904424a4406b82bd01d214cc310812102861dec184831d16fe1ba477b814b03b61b7c7e0908d015a1e741b7852d098600e476385ff0f0a3c8448c891f04ae239c46d825524d209cc108c65318d1050e054801b044208942d4929101ae1dfc2b781430ef23bdc216414381d21e4429981428243084400d86210e92076c05681e502421d243a2874f06120dbc7b1412181d21e4429981610242050e5b28f21028630e474682cf25090846074801b0a661dfc09181e903b61d943bc877b0f0a3c842b783c91232095c6da889b15262a643cc9037160d076e77b814b088d02a600d80a9019300040ed40a99b96006c00080c906ea16a41a780a901d214cc1258aaf0b6e22bc1268443241a0d9c3d140a980360d3c2d480a904223cc455782238b9e3e22108c01b069e03241ba84351da6285c557835d16ca22bc07440a980360d3c06485a9044602a422187a31ee634ec7988211045b000406b822d142e0ef46dd422d8002035c17e822d19ae1eac23b818d079108b617e87ad16fe11d41e491c7051e45ba111c5a9222607d40988fa48193006c06485a90d9a4b640edc6cd0b5243dc1a78f731e62076c111822d006604c40bb840b17f5088e3668f731eee065447c40c99b960322108ce0700c1032600d80010b522db40648d3b088a3e5445e80d68193006c1a7879d042203240568137049a2aba108c79d003600045b6834f05fa16a43bf8621222607cc054843901ae0cec134856f085a3e6c0a1cd410421032600d800116da0d3c17e85a90efe188406481430a662abc85a811104463c142b783c9085b1a645d840c9803600045b68131085a156c220819b22920322220c55b1f4a23e437487e4885b006c1a782fd0c4200047cf8089226e14bc216843f87921a6430b8cd716ad10b61a78aaf0b523c14204833b04150f26907821181d22d943c2891f0f7a084438986e11b1e2bfc10d8b2286e316a41b881f2876b111c0f4911086f31dec18486e906de35a20a5c14b115508160438204826b16a488981f5026a4b247d285cf08124ab21b8d2c9222108b67d2822d0f5637a21b7c15d0232088a1b3c3090dd2443a1aec5cf0e0628321a2c111254d0cee0f3806104d33b4c18e8fa51dce2642126c5a9222607d408892a704163e92125d0c31a21088e18e89908417173c2048447255a1d2c77b41db83b602a40ca8c2e83b716a40ed9112801f089406b840b0916003a102c0a9063245020edc1f502224a9c4fb8fa483af006c0e2c1c50b86172461780a904f907167e9857f0c5e123406b41c1951a295c55d41af9242233448f87bd1232221c6158a3c833f2a2452b8a03085a2a2450088ff14ae123c569405d8112156c70381a5026e02d40fa80d7038e0ef41b389cd08ce01741f7416f868a0d747d2412b8f52059a080c0d70a361d2434a401b820200643408c1f0cf2006c3108269240e04ac3378468825708f404486cd00da0c3c0e98f9f01ae098c5a98b59186e26ba080c19f0a5e04ac00d81010ec616943ae8f3f000205bc0e0818907221fa40448b6d1baa0fbc34c888483131fa4902416f8ec6006c2d28f3f000207340c48907047a0c943e983330ed628bc5138a2d146a0c8c5b44101833e14bc0958333003637e40d7842d134a351450b81c5144603a40b786db00da095c080925482df17fc19187950ed61d6c0e6816f03ae1e6c1b8886115f22cfc54941c5833e04ac199801b035e269450b842d06461e543b5875b06d2074c0e6816f0f3621840e2853d076a2be20e2c75b085a1e543cd88610036285c1b48afb038a2c5415384ab0de225cc52441af835e034c4a08aaf074d06be2d08496833f04ac3b5801b033e1d8c2d28f3f039a1e1448c88d306f20814220419f82560ccc3b5801b033e03a47cd8c391e4207345bd825706dd067e09583330ed6006c3ad86cd033e1e1448c88d3035e2a1473d837504461f4c4788b7b061e01b47cf8ccf04ae035c31485fb0329074e1878ccf103d06be3c28921119a246400d875b039a05bc0ab86512056103c1ba8ad91eda06bc4fb419f82560ccc00d89d10fa6082c11e8b7a832b1b3470a8d568257065400d812b033e1fa412641c18a5e4a6a0cfc1951dc604ae0e0819f03b62d04095801b0eb630e4433873111ae189c1ba83c92419067e095819503b62d040cf81d318721cc4399873516821d6c095891111721e6c43080e914ce25e44ba8abb157e2b0c5668ac51c0215cc39482cb202224042d882af1fe1074e0ed812b00361b4c0e98b4118721514763419f83b62d04095875b18721ccc5338abb1d8e2b0c0cf857283b7006c0e081db1dae04ac61c920d0036166c2ad871883b704ac3668369081e) (ReplayFast.packedGroup 6 0x42c01e8ef501463a8c144835b1d3e3b841ef8eae8217369c1ad92011dc2368c1478dae818b00a40b290510f861f343e084970442072418780c516ce1eac08581990256128a0ccce6d1dea3652095c49f00c608044a982f704a63a6477a8da4821708840fa85a90f3e2d9c039819d027204dc098816503923a946d4882318fa06ac74e812b07450316014816520a21f2c44b87c10ff21fac1108073034a14bc0ce8137092e16b40e4830f0632025405a8c8b167610842288475018a3a947358e1d1d421214100810b033206e427d8238818b0c3c0398221033a04dc18c80b5084207bc0b290510f96225c3e088650ff21fac438901b03920bf4062844306b640b463b84cd080a13fc27d88291ce2315c30182791fc641a40db82af06d60bea221c073189239a43d1906908863a4414783f0899b10841ad902d080a1aac37086ad090e0a1e15e8e98818b387c70d8e23090e0d6c81686e1080900a60b290510f8e20443e187cd0f822194438822100e60694297819d026e125c2d681c9061e0c6410a86af03f600a47098c7d19162cec23a8829099a384405a902d18ee108432691e90d0900a60b290510f8e20440e48215018a1abc3e187cd0f8221c41108073034a067424b8319012e079c6458b3b08ea133472b8e5d1b1a393c41192011c8e38bc1ef82871cb6389c3228028899b13346c98d8b06b648047708d87051e3642266c03d014625a42128e611ca20d6c77083df1cbd128e70f8ef51b09127e7568db1007a3bcc7584497813611c4645448f99161f9a1facb33077a154c1fa448b9b5a29f221ac8e90a5645821b7c30f04d60dba207c60d0d1e182403b4117886a045c5ae853f16ed0f362988ba2848f091c1e642d385b61c8213cc0690126116c804427384f2273a122c24504e109be29b918c84cf103c16982728287099c36b85a502861ad413743c38bfe3c5c1e188b5116e235444586270e124962244c6e1099911a61a38b50889f1d8420640bf8abe02fa226c495089d11066ff8fcb1c8510fe1e0877d078d10f651d8b290a7e2c1221ac11714890ad62298423125500a638480290f821f2443e88e1056a1a1c3558018885b02444a644138bd206fc754440d8dae3c62205c28b107a1bd21e4c47921210ede019801f04e10ed62d38d888717174c3d64383869a38c46bc41bd849206f21bcc59b16010dc6135836686df24bc03b43678a1a01da1b2c2a7242102b60568922868b303461c433b8b4604e41ce8a1c80af02c400f805707410c362cf85de819f152c06742cfa2c6125421386d7072637447a042738dae183c0f8840f1b7109a63c2891f0f7a2e1a126c24d0c2636fa12ac6030e51094602b91c8849b0e3435a878c849709c48a591d8845b078c11641c58eb60712116ca3b14fa287c58942118d4e2582105c413070e0eda0ebc1d711e5079659e867b166d075e0eb88d883c7210457141db95460d1c57141d7914213520e2c30d0e6e1ce44f5862a83832ca47c78b04837b094411341af8b4a0e0c5b04177974a286a009c40f1eda27dc0bb80210025068e02d8270833f457c0d281e30345062e36186c508e6035a0c0c099012a0ba20abc47707dd050e2d287fb0716103416e844c81bf168496b818b01ad009e04c802681931e2c3f180be815b02bc2d48ed9068a07d2054c6150dfe48b203ac59d037a21d202ec05d0cfa006403a805d0036188421e821f0c42006c02e843d0032307c23482211f3e02b406b400f815e1b3483d85a9001e3bc2038c6cd0756050c064405d803601746cc801b0152060403885a70ec6017418792130c4243c43d1834f0b6e481c367820901d2055c2a192051282037c06b41578036169c0ab8f47118e2324469891b140a1e141ba91fb2419060602e801b061e24bc4f6824501320d3c00782c0826b06bc3c240a98036087c02ec05d173e006a02ec01b00ba00042db8b7c80bb017490380a900e2484c00d8621075616dc36e8135041206042a192051282063670a81898ef60c243d6418180ba484c05481571e8e231c464891b0f0a1dac0e0415794520ccc55e4135803601742db80a900e20eac2d3921312a20d3c12589fb01ae0bf40d481e5015a2d9409a92050f0904d648c891f10b21ef43e28ad111fe427c55e4071a42629541998a2b122a28a202ec01b19ba0172030c74b0b81017600d82211b96006c05483b3003608841a78001015218847cf8aaf00c214bc50b80891c0e0ef402e877b061206343cf8ef70ea60d941f74061803608841a780a9155e3e7c0008061185202b4038841507c6173c46140ad869e18540ab40718c422d940c08785033e2462030c01b04420d3c00080a90c423e7c557806116fe0c742398bbd241e2a94746809d0ed601c2030c01b0442022403082ab13760672030c01b00c216747cf8221069e0bf40008131026e10fa030c01b04420d3c5578f9f0c4202a436e87a31a761d1c3a28061045a173c45592ac8153006c0548827038a006c05492670b6e000462585a90c42035c06f8135031202b209ac4b90445037e3b18378815b006c05492670b6e000406b8135189603a406f8cd7015a0dd490688ae815b283423a87791dee052c0ed83b5015a1d3c596828322dd037e00d82bd01d217fc90385a901be2d943c288af1e42246448f837504ae239c46d81d704160fe45d380ad03d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2de039878f159d01ce3c783330eda2e7c09d8b13029e03ac582871b028212a44e585351342226445185ad114a1fdc28283a500e63a9c59b8b9f167a0354551812d15ea027c05b40d581aa05840518de4825b2c4c2548495059e0fc4598837503ad01ce199813b00e6061c1048fe115464084001809f15ea168489f40eb86661e3c589814f13922cdc5cf813b0ec6157c2cf841f025a057c59880a3186217f4731818502fa02046f2813f01d6042c0888d9106ea305c0ea8c9a8277299c1998a7c823f049c55f40cf8f5a05bc3a58aa8816b4a1c598409d827602d4365809d163a1d840678b0302b622740d792a514f6047c51c85411df5047e0d7811f040506be0ad889d123604ec05a811f031e2cd404e80cf1a8a2ab40dc8a0a82b7047c550815b013a1d645a4418f8dfa1de40c7411f827614440db40b5813a04ec0679207016a360423085770a2216aa05acae1159a0c8c074813b0eb20dbc7df8aa0813b04ec04e859708c22a840d780e915c20ab405a8a7b035e03a43c8811f027601dc12b8af30eb2030c55040b5816a027604e81af01d21e4400c80cf16062c9c10d876b159902d60e0859d023e04ec03b80cf0ec24a941148c3f045216742f98a431ca602d42f741c1823e06da04ec11f027601dc135809c835f04ec36587611ade04ec307811f00ee1d840d7859d03822c4425f85cd1b9a26141038b350b2a1d9c1fc826b14f62b843ca80cf1a8a2bcc09d875915422e640dc80c6838344045708795019e3514581813b09521da40db8b991fa206e61ba8dde836f04ec1358076835f04ec3658c65027500561338014823f166c6e2813a819f04ec067811f00d609ac08f8a7b019e2bcc550809f00d646d40d782570eb20e5c351865f182203a406182ad15c106be08f801b165e050e1cb8dde819f033c09dc05d165d033e1ce80cf164e047c09d8015163a06e40e0411f99b6481a067c0cf0676481a067c0cf073a270409d81f1240e050c08f413b827606dc1ce8cef0ac6481a09dc1b7240e07441ce86d70b4a158c09d875d073e460c058918b035d06de0748a7b036e07065888d73240d06de59381b7073a377c2d287630eb21da43c2891902123cfc55041b98ed20e746ef857904de11ec1fc8f70836f14dc3f48b10834b057408c8990833337e451c418f8c1a1b2c7378adf1e0e18fa017c23d175900760178099003a026c13886cf0d89008e01b802304e1028e98280a281cb0394158804121bd046e0c790a102c2046c8ba41378fda39e2095d2d320ae0ad208eca17038104563f0866508ad042e0a0813f022a139207ec7a103d60aca075c36d1e7e4082070d02504fe247441840bd821e02f206fc571213103763ad890881b724bc7ee89ec818b162c2234045871a35fc1d0403d807a011467b40c193a2170c36d85a10e8e163c06f849b0156412c52180fd05d102f627092a6816b3a1c27a81f88147079459840699bea37ec1628dfe802f38ac71d82c51c85001e231864f267242a400b800725fe0eba014c02918fa2ce2014c497044200a40348c7d011203046908d1f1a3a114c1ad87ab1a4a028c6918295051e34643028d1a81471c247708645124e21e402e809791c21a1a034c31918fa2cec1108089018a028c05e880f200e31dc2779137205a204405a80eb08b60d6c0348c7d0182024c0148165061e025c06d80dd0fb607f46858ee11a1103763218851200e022406e92cf1dc20bdc69940dd8c86125c0b28d630c8e3c34142824f0d8e006419b40db8a5e203c803902d102a225c406887f10a2202c075845b00d2024c14783df01b607f446780dd1a8e34d48148667065a10b4404833481bb203c803902d102a225c96786e5205234aa06dcd0b259e33f205ec0b501d6028c062845b06b60224014822102ca072418780bd1f6e17740fe81fb01b6156c04b819d1056342c0f38cd9084a037480392cf1dc233f41478d0881bb1f3c44980e119fe121c1ef811c81b731f4044849704420c6489b81a51a2a2ef40e340b5814603141ad806918fa0224060802901b611e46af810b101e02d42ad91cd052a0a3c69486051a6102d60b281c9011208841878097033a34140fe821501ba02d40f38cde8217401c9678ee11a620a3c6ae40b583fa04dc0448d5f18fa030424b822102ca07241878d13016a337c5b380dd042a202c4a9825305ee34f205acbeb061e0c640f780b524f643dc1f882bd051e34f486b8d3081b731f464540c598fa022406080291a96022463e80a3005208840b281c9061e0c64075837b167630bc04b84750b9e06746198d011aa204c40fe8fa5042a343c407880b0fde254c83482f71a5a3c9469c40a38052125c0518c7d01123524060c4751915028e051831918fa0c22051c30f0112025c014849702ca072418c8c7d0112354c68180eb03fa085440780a31676356a051c8df259e34bc147810b1ab100a60148073061e0c6463e8309012f058c1af801f055500a6039849704420c3c18c819d026e00a406080e301b6039c7528dab012a02d4645842108ea11e47518eb106b6025c439887f080a1aac3568286812f420c7708e95051e3aba014c22100e606940ce849702ca072418c90510f821f0c3e488710f9a238401480c5012e079c6458b3b093e11d40518ea51b523a844118e9d07be3aac085c6450e121a1c02e86828147) (ReplayFast.packedGroup 6 0x1d8c2d280a9015a2c4c0b0814f0a72398c1c88e4b00f2397c02180f707ae3954278835310e621ac1c08049009a36446f280e108721e8a021c14f1cbe392c7318c310ee21d8c2648d0907e205ec0378043074a37943e184db10d60e0425883590a0a229c48583210652198c71a407987ce0f3c6848e5500860d4c3df886910de21c43e58078815b169474240a981aa0ccc0888af5007a16945988017166e3a1406a83331626053c57a80eb072202b438e81751c420f9c1078e5f015204ea056d2ed249e4442054c0d506662cf4075847d090611ec57a83911626053c2648017138e270c4918aa302c21c740ba8e211c960f5c1068e5509e20d4c439900710d640241c082ff04b6390c1498e2a807b0354199811115ea2cc400d843d024e11ec01e8117015a02a42b7817525da22b2054c0d506662a8c1028b3d139204b4165807101d100f606a8333167a2cc40888af5024e11ec00d843d160a005c59b89c902b613bc3be83c10c32057c01e80bd010208cc1e0877d041203ac06a8333139202a407482cb154626740578923098603141f083c6818b16a44e481f703524b1407885ad0bc2231c4598e7b24460dd40628b1e81e30f043be852d221e1d343a784c0817b1df41e08619041203ac00d923107e20dd41ca83851cf600e446388fd0986178438985ad05fa14b448e82a5258a02f48a58a5d046500f611280f701e21c6c0a080731c0633dc01e882c82bf006c06a833302b62cf4386812d0632089407b871b02820c2c220412780360354199843d160a2cf400b8b3701d6049c10485e5118e232c73d87bd06ea1c440ad83c1025a03fc8a8415b887a2c4c0b0856f24e104b636f89c90311049e00d80d5066610f459e8017166e03ac08f834f05fa2d3a08bc0d5066603ac09d871b028237c2088c0d506662cf4598801701d6271c00d847f02222c1421e80dd239e0834109816d02f2213446388fd0b12200c38b81bb0e621cf4300846505e624d4198411181aa0ccc00b8b37022203ac59e847f08422cc400d81171d5e047c75a846b1af5045e06a8333167a045c46980eb08fe005c59b816d0306083c09d85a7023e3a144018b131192232c3b890bd109e22a43de85070e761cfc25881bb0c521814198411f8b5a3f84267411781d603541998b3d08fe23f42be8716822303ac06a8333167a11fc598801b041203740888f47118e082406a8333167a03ac23f801b166203740888f47119222a42108117044a169c08f84a508ce11ac6b382811626490c58f411f81d611fc06a83331662082400d80dd0222241436f89c9031205845b88b12822f0354199917d027640ac571411181aa0ccc4e480eb0a5e14e40be8b131d0a0e6c0d984e31042382a00bc0eb01aa0ccc59e89c90036190c3b78111166245f40518ae30646005c1878fe104123a6c676800f15ea11fc06e87630b4e263407486e1121e241447e88fb0a5e043646987ba81bb2c1421e91cf2211003e1878521125e27b400782630581005e06a833315c61e548be8b3101d62a8c0ed8017009e01a61a782fd1392157474480e908fe01c457a404f86461e543b78333138e270c09d820f205625cc06e92e30f36371c47e885706ae201c0278259067a427c16682c5021a07843e281271edd005e06a83330c86076c5518ae30f2a45f4598801b069a3a6c6768017053a095c6e340179e1a445c8b68005002e07a40b48068822303541998b3d00fe044407580d5066601fc5518ae303b61e54191811701d24acc30182c6823744f4394411783b6183c89c86cb0c0e3e646dc8375072e2bd41fc913d13e1044636f86e101d244e44d68265057503ae06a801b21c228c41998b2881ab006c5628045808a438456780b780ba4a1a022d0e1008a289455e8acf00ee09ac05b8acd159e150c3ac8e8d15761e5406a926a816f25ec2eb8c1b144a2b3c05b831b0da2011403b826b0a8625ec4d385451d1a3e6c5aa40d5928e16ec10485ad099e2b22022c0450b4a47cc36b8a2500360e4c30386390e921e2409d8117023e14445678019157e2a34074834b127901168f98df90dae289400d8c550726458c30386390e921e2409d80450a22035408b8acf0032481c76380e904d22b2206ac20f0dae0e4c31c860722c60e343c68d750fd204446bb852f11de16b45678b650032460205bc6d106361c9c00c8ddf13aa0f7474d40b38b3e1d8c3d180d70b92124441a401b8f1e000c51d8b9f00364a1c3b0840d00062e7c50a801b250e01ac13591b5144e28a41358a21013e09943ca80b300320afc07440b3944228a43ac860f0d96181c06a8db880e71c6c6fb400380e615545cf813b0aa6000c00d8333250e25ec20f83db016e050408f8429240e03ac706867f02d62b22001c0730b8e01cc2aa89c91966000c24880d680072e7c039855518f2050438d89c9016e02042a98cb3027617c42d08af50166000c04f8aa3061e264c4368b6b077a0fb429289e502b903ae2a98cb3051a0d3c06b83bd0b8a149408d916c816f32cc1fa80d680e702dc039878f13920c9206ac3f9159502de0398b9f0f1e04ec00d8333016e2b1c0a0811f001a103c8b18a8d157a46d444440b786662e7c00d8ac712f6107a039cb9f00e602dc00d8ac712f6035420f8abe81ab01cc05b8ac115922e7c00d8ac7042e1e3c09d89cb114224848b383db240d)) (q (ReplayFast.packedGroup 6 0x164438f8747098a3c74239898d083502a64998b3c81034924921407f8ace012203cc4751df101a677b84a4809301a451980490086159451d4043808a01a45198043033101260228199084201e4297804924a628ea03cc04522c6281c8f58a35008a47cc50a8761033228ec8b3891b00fe288421987931f3626cc5174045808a28cc034c0ad1f4228ea022c04514721a740228a3921c228ec03b875912821a2c51a86d104d6288418f8e5901d21b7c513860308d101160228a3b21c2011434f8a3a808b1a8c00d807f008a006433f818f146901163bf807f144201dc1368045145a1da4034856f0a6628a403c81c90696027c05c8344808b01a42998a29146224ec04081c90d4602a4022876b026902a600c867f0c1e02a2034c069076a0202056c621016d020603b826b0102377c5148a3108fe285403b82570eb246d4510863d013e02b480880c310ce1b7c153888b135a47c4057c6ad01d102b65148a3108fe1e4c7cd8c11181628bc365860f07ca0f44897408180ee18c404080190cfe02a668b8a3481030dd403b8397145614cc471826b0c7901a64a0806903920e5c6ef841f00f328b43b48a29127628c4902813480d328b43b480770eb228541cb8ddf009e48143c289192056289a027c3970b3e341c2af805b0215012651480438086458c51a876700921e1448f87bd12320e4c36b87590a22197c51080e9170e04242d48a148093250402787e9009214ca027d205083e3502024c6a30035010e33f8681146a458c519403d8c8218e43088d7e802f15ac89b400f8d920b4c4d6400380061a640b280171fc200f48be8b31000619e44e48b370bfa010c3678049009e16dc00783ab1c2a2bd4582843d03121124589404f95c61e541878f5703c608cc49c80ff107a2d1c12b8dc7167901260218b37002e3f846cc81e300f1010e01e8b31166e17f4567876f02ca005c1878ae306461e547f0917d0006272407486a7167a1b840218d99196604ec0f180b3058e2c1415380491ff62c4c25489d9139501263d0891d1af1010e3708acf0ede059400b830f15c61e547f0803d22fa2cc400180431eae078c67689391b8e102c3d94043965200f45988acf02ca005c57183231fc208248be80030cf227240078af508fe24140dd80dd0a5e23f447d85a70219005e001804301d22a8c56786990d4e2cdc00b8b3c8087000c0218699166d010e00189c90086013c03487d50102402c18680488103059414c8319153e0584186814119cd01a63808c8b069d013e594804315c61e540ed8aa3007a45f459880030cf21a9c59e80691652076c5718aa3007a45f459880030cf2013c567404395462724021848b01022cf418d8b470d9203fc080408195c62b3c01e8b3122fa000c33c8079009e2ca203cc03d159e05944e48ae306461e543b78b31046238543ea8b130092157c21d8b69163d0126571879502ca08b45824043841200f45988aa300062724114822500e22ca470a8af503122c4c29c86a7167a3d1c4638a5715c5005e5718347055a005a01ec6a30005005e19186030dc20b1a001c165159e03ac01e801700062cdc03f8aa315c6063c15e92b3064603a40218fbf227a3114702817f02da05e40c1820f17be308c6098c8f0276014496284df03e9010e01e800302ca005c59b807f031e03a45678ae306462a8c95982bd03b62cf41a68fbf0e563244641870b058d00f64e481930636132c7538dcb01ee124c617400382ca000c4e48017007a2cdc3bc804302c20f0418e861900920b041878fe11432035c49c8f4301fe3b940ae886d05ca0fc401a8e85208901263bc81610782186418e8b31008603a42ff89c903b64ae4024815d0612007c557808704e20a92024c39b215a1b7c08d404397ae0f040b0403d81aa0ccc598803d22fa005c59b80eb00863f845718aa30646012458983c117ae01be7df80e880930ccc57183231fc2076c03787710a7201244968b0480933f840ed806f1392012409d820f023e1582024cfe10b6e133c1a78cd701ae0efc0909337027a339a021c0d5066645f400b8b370086012458980eb0a720354199806f13921de457183231d7e04ec1128cd701ae0efc1ae866d163e17ec25780ca80df1e54571404981aa0ccc00b8b37078201245eb8f9a8093006c06a8333002e2cdc026843d008608248be80eb1392012477681e3001e076a026c3c10efa14642a686a0809303ac06a833315ea082459e8b311392006c582843d195e17944638887113623dc88584d707f22c7c38d82251779010e06a8333167a00f48be8017166e03ac23f870f15ea010c3be83c10c320d34024832b01aa0ccc4e4831d17ae2b8c16080e901ae3efc7728aa280930f044e4831d17ae0b0406b8e371dca4ae2021c0d506662cf401e870f01d6006c589814f0a72010c2b7834d1c81010e07580d506662c4c29c814f167a11fc57a803d0e121c3c23d8b31002e2cdc1c880490c4a010c71483f705263902024c9c91c7a393418c8cd68087035419980eb167a11fc57a803d07222c4c29c8771029e1c24387847b0412005c59b89c900860fc41d283bf0776013402491111292129c58f827b0a0901263b184db009101361508e2d05063bba024c11516be3912021c5a50ec602041eb85690ef20d3479f86190496389201ed17d01aa0ccc00b8b3701d6044457a803d0992) (q (ReplayFast.packedGroup 6 0xdc407c40fd80321a0433f80fd162e2c648b18779086903f600c867f0dfa2c6207cc05d162d03c649088cd123e1ef45a540ef81de0b341688c8481df31741648c5e81ab166c85740cd8032032e07b8c38816b0d7406b409380060122048c96f0835023e086888d14bd02363118b36811711fc0f8913906ea19e44f88ecd2021020606b83c908e20f4a026caf514fa027c551404392f201341998081016a01744d480910116023c049857b1336010c065826b0d4606ac044808d0f0a377c0a183751f06263a046c091009a023c046852f0f0619c41108251033e3682065c367009902d6026876b12f10246026805d0eb2023c04889a90af625e44c087610f2a0c8c1b890c9039a30ea040c081009a01744d44081923221640478091010226044b88b8312f1020604086d911660eac489808f012602d2040c859011e02444bc898112c60c8c04040b5931e292c4cd408186920d0a026c04d0342271a026c04d00de271c4b580b500923cec0498559132a02044bc40b592d6000c4a5404d80de271c3af857b2192258c026897106f225e44c38981011e024c046809106920c8c1a1885d10be222c4028a5f03ba19ac4df404d9e7615b43af857b2192258c1a5808f011a0244024820f03ba1ffc42b898106860c8c4bc402d96622c1465781c4800700b41998fa1000500b60b280d50d52059406a80030d4602da013c4b70ec61fa42a6802701960e6405a8e8f0efa1464742804d078200cc01687a102322e5418e89db21de0ba41b6869901dd02d607e80f9016a3e2c02e8b370bfa032c1cc838706ea009c2a687e9096e1d8c3bd812101e21e840de828500720334614818d171e078c043810100ba078c5c78b3706ea339433c8d26819b02d402e8f8b004e15340908bc50fd203c407c8b370bfa032c1cc83750066078c066810184ae36f2078c0f901960e641cb80270ec649e44c680f081fb03e40658399004e00b46d9813f24f103e605a8f8b00ba2cdc2fe87e90ec6169c6db80fd01f226340808c1f13fe28444f489fd168a283a080c54d096e009c944877b078e0ef450c40fd8a9a009c09040b581960e5c0138f8b016903c609f81131321032e8fd830f1dbe032c02d883b004e12dc3c3854d19de1fa43b18f3b0a2a0554852810f016e0d3c08d895701fa0c0c024823f15e9032e18791fb0f4220ec3f4802701960b9c41982ec804f009c8fd87a1061e06043f4854d1dbe39d40788101026612dc2de8f8d00da3f843d88f5f07720dcc2944101883a14ac3f240f1804e1fa473a803701e21a445d44037806e049a078c02723f636cc2a880271dbe47ec6d9881701e20ee43c3854d0fd2314401391fb1dbe04cc3d084b70b7a3e343f4876305d6089c40b82b90aa20c9c93a83b9248e3c34080808905360c4460341278d9e18740934027825a009c6d98fe104560632096c0270d9e12d2093c2b9024d03363d082c1044d009e1c38397096e1fa43b1877b120e009c124812d005a03340698a13094a0764193861e825b009c04483870259009e7c687e90a9a073c483839700d604ec1de83cb1e7a2f140f18c8122fa307c0138a1313d228444ff82fd174104ee3bd84b70a9a148c2e885290b7a3e343f4876321de009411387a124f23d7c09ac9db069d04b613184b70b7a35c2093c6c10f6a1b12090c4bf0b9a149c0cd912f258a0ee41de8d611d8a3d540ae841b0d721e7c767411f80ba143a08dcced069d045e1ba925881ef045c17080f6822f285c08b853700dd045e07b852f022e0e5c07a899704ca1a8c4aa826d165a18347b3411780ba2c2a07bd2051a8214bc05b80f50b3e13cc00d863501ee220208ac681166d04461a38ba0821b0d1c851410b80be17b2084c5c722ca14944478158820302242ad83ee81ef016c08584ec81eb1f7c03b40f18976082a075cdc90499038636489b481bb166c11140cf813a2cf203ac0751ea1032e2a681b2818f1a3431140c58bfa0df446840839d4e020c5fa400f801e44e205cc603208101be03780b9164203141b88b28818b01bc05c8b2101830c3c203826b0d2d02e602e80b8817b1224433406f80de02e67d08b2880df01bc5398173153202e402e8b211252017459086cb0c1e01bc539875915322bac03b825715b21e5405683750cbd01be54c89a300ba2b14590833323e628c42db807715b219cc03782db1c2a26b2037c8950eb201ba05cc75901d22b6415687910f3602ce4308895067902b60618341018d00ee25c894913ee00ec0f392f080cb4a8c3d088dc80c32714592401fa13a007c5fc8a430942007c0308c2e803f01842e1859701a2007c5218467091a11b40678046803f0d7406880610b86165c1178229008e119c0a585f10e961d0c20987a3069a175400f83eb01d5007e01983c5003e00cc13886331d3501862e1909d0b2e17541618461015a018426380b9065e1634059846706ba1054239846f0d4a48540df8147148624942978033003e08bc22f834d1a760b0414284d305ca095c07583eb016e1c6c039857b017a33d46718ceb19d234dc0328cf0817b0be40b88a4f1d02296c9398a608167165c2e180ad00c2131c2c6909d017202cc4c68743124a0f8c5fc86bb062a290c07a8fd680c3170c84e857f1842165c0308ef68173165c0608f3e8167165c2e180ad098e163420d8035037d02b62e1859725de) (ReplayFast.packedGroup 6 0x99401b822f0ef605841148749003a479c0278389028200040e192d50071011601b844f004900de0128037003a011403ac0eb00ed011601280370d961d247614037806e00f600180250da2000434e8083009100de3bd80f700321de43b28025003a483c3c2891f0f7a00bc8f9803d00de03a404e8c390dc206ec47f402fa41e03dc00c81cd16a9009602e8037008a39fc00e8bc1003200943b2877b01950096012802f003a009401b804500ba39fc5e08019016e372c1a78023165e0bf40a287ac80e307d472481f8808b00940228037000201c2023c18d1c2a06541c54045806e00940228001016e16dc0118e150f59011605b87790ef6011c02e8025003a08846e583b3175a39fc5c6930516a900de0128fe1005f088405b4025804a007407c879300ba3ea405b8047006e0004017806b02262de45d49305015a14bc0788b210a6e2c2c3bd8044805f00740128047012202dc5d48c4b00ea011c05b805d1f5200ba03ac025006e000405b855b031a1fa4042822b09320c640d38671086e040a01bc05d008e009401b83171c1202dc7d481d3005f00bc03a4037803a009402386cf0122017405b8fa901f21e4c3ac803703a63f84044830f07062d4c153867916162bc43cd80b315b102466a68b58808f147c05b4025816e011c3bd809100ba00747d4802516f2006407c87930ab6035407a8c3881ab01745bc8019003a03e43c9802701b5011e02e801d008d02460128091175202da048c025003a01740238b971946171c2a980d324c6223c3d781a4804b007402e84bd0122011c2e383c10aa6149401285530b8e2ccc6f385f6808f00645b180468123007402e8fa90ef2006407c8793012214bc07b80d501eb03c43f484b7021601aa078ca650ed6036e037821b15f9035607b805d004e047c4d58dd28123006402e801d1f5203e43c9807518720c7405b876b13ae320203ac01d00ba2d8c0564047971a3ea40654045896e042a00ec01d008a01744d5401d803a173c03a4023805219ca00ec023003a16dc023896d01ad011e20a88c307b100760228023003a0f64023800119160d5405b4047804600744d7804507b21b3c05b8fe11f3e03f200ec0230e9637a40358749008a1e9c00e8801043203d200ec77b004626143d383e925fa105c3a480450e9637a4035801d0d26035c3bf8047003e1adc54190451af63e7c2b78296808f0074379865714123c1a011c02300ba01144d580470b363cfc3a380dd0b1e035c18a8ee501b6412a023c05d008a2b6c56383230ed603a44d5801f00de008c5c98019008e3ea40488afd0a7a1e1406a8b0b03364ac42398a1881ab246457e8aed13561d64254890b0c062cac520877901e20272048c0e900460174022876305220a04013809d07f203dc8c48b2b0ef20d740484047803e01bc00c821b15e230e457e8b0b0a5e073a011c04500ba2e4c3ac8e7f0002008c02381a90f3621841208ac6808f16742c7871f0b221314239841b1eee035a011c05d008a39fc5c98019003e011c0358023076e06fc09080d50b290486022805d1726006420d835d08e642b407b8b54808f166c0008047081201d603a80d681eb0edc0df40d5897212fc5d680b596c630e203acf9f016e01160228371000202d406a807704da0dc4000826510c6011407a80890d4604843d086cb1f3e2d4c066802900ea10442c6412181aa01dc132804501ea022435183710ec24324066860f1b720a1420a8aaf054503d607a855b008903d63b080f50336149c2e68d61024201dc70782471b9904868f98a2281eb1a8c07a40cd9f36033207ac01f01ea285c0938ebb1bbe18c400c8c1f024204b4022412782420114093860f0eee44e4096c371025a1b040508e67082e04ce6bf80890ce104b68b582ba824f0dc43b081212192333406640838d16020c72c4121808a1b2c00c80f70dae01dc3198ccd0db20484066c1cd019904861108673052644da066d20d0199011606a8003008903563b080d481eb048407980f4824316643b080f319de18dc3d140f3800601fa056c0f90f2630e433c801906024c1201ec03d00de2a7409080f3176602b2079c79515b902b600180491d8e183c3658a9d166a1d6448888a1119a30e433c8ddf1d7647841ba8257028602241c9828515fe2bbc151914723a23d1c05680f302462c6410490b114ed04864cf8a48807b01bc4d880191f36363c5788b0d15923b1c1998c39009229246c48655072e1a8c3d081330079046e1c786b50c2618e426e863a81e70b7c0798fc50c81003e34d800e82171d8c124810b034613a208cc77d13be0f0434c86192295044e0c789850dfa18540118f071dd21b1c87280b59f3e02d2021c0431fb104460218dec821b010c5c241018086233a07ecb6b070503e604f80f901fa2f1c79d856d0006294a07ec09f01f246e458f40f9963a03e4368869b2466175c61786d10d3648cc2eb900d01ad003e379800e81d7099435186cb0c1e197c6dc8f99026d027e7d08b1f01f22c7c0808a9701fa12cc561876b00060124101808900de03ac574809f0ce60bf43e9811115ad027e0378ae908fe2b0c3b5836704ae1a8c54b8a71236a2a1c086809f123630443c282d915e227d429782fd160e0dd41f983c11d3503ae351810101fa0e4c8f980eb0cbe2a1c57c8f9b043504365748a9714e246d44e984328203)))) (q (q (ReplayFast.packedGroup 6 0x32f41a8800900b201dc607408185e61c341838845203601e60019050800b01ec03a8029000a19743348cc519aa01063af870d019d001600380290102366c141807b00ea190c3b08699198a32dc8e383f108aa1b7c1ba914b105e31bc02087b70f821f0c4388819205a32f402c80791926001407289f304bd020603d807500521d843af8bf117d619645f9870d165e01f602e8b3c80f701d40038699194d01d660f807506fe024a03cc6bb223901d60148679000e01d45f18ca107e2326422a80e70c86000c83e905106a200241ad87c3193a1f3402c8c0300ef001c3b0876305060a948a590450586108405240758cf2190c01480070ec21d8c03a8d9b00ee1c2c3878cc70cd232c41f88283054a452c00182c300fa1f043e188710f9a40b465c836300b241144818c0880ef01d4321876100062cbc03e805d012e1f2203ac02917d61c3c036c75f019d01ae33d81148093001c0778c0317fe0b14600403d800e0a6a01bc007054900a63a18ef7000e30b41a780ff01ad005e5ba8007983a00dc147834d0126059401b804900ae0a5400b913719160f7c1ea83e5005231ac5ed8c5b1882318c63080070f8e31c440887ab0df231b2014c16500da00a45ee8be517ce05245f9402982ca010403d87c11fbe00f40148c431892001c62c403d98f600f48558cc68053038c020816500f61f1c429881106320c3c3cf879d0df201d401484710fe601ac19b407599a631fc9008cb480db11443cf879d0f5611cc2228077008201d463a8c4300da31ea03bc79d0f3e11143af8bd917d62f945f78be90bb6108c00d8baa80eb010403d87c7102201d46248cb10df232d203ac04100f61f04432887100ea313c6238c53189a0b8c09585af080501d6020879d0f3e11143af80e300da32ac66184ad03fe0434038c01b159d01b6071807b0f8e20443b1875f0df232b465d83530846438c034c05d195d015e0448092806f00dc049405188d611d48e6404f8ec21d7c5e48bb8806f0c6418780890f3e1e74645804f006e00a459c847508e21fcc1f88fbb00a100de3af83191916013c187831b0e861d5c00d87ad166e1c0401b40518ec2452c3eb404f877e335c8e340498092024c60e8699009d012660e8049052a0a3c049855b0e861d1c24783bd06f6148a024c09306360124027c3190ab6022486380d680931d143ce80990136034c60f86c5192632f438280af19a901165f3847717e500f663d8cc70c9e32c201cc75b017900c6006840706ca2cda016c3f9084d003e007802d0aee024a016c00f0027000c1018048801f006c3b98779166e00b489e877b0e921d0c0378b13160a003c06780391662028c0838af5007a0dd40188aa30aba03a41d8848b14fa01140098b1e808b1e4c2d780110056072c2b040318ee61de459b877b16262cc45678765006100f644f90d280731d2401c86a319e500e63b9800f160a1dec58984a90ef22cdc016913d0e9200dc36581db15c61e547e8837523cd00de55180e90152076c30192b30e51003e3b98b050ef62c4c5678779166e00b43b28749006e2cc40078e7701d20dd43c88603129e0c8c57140378ee600dc582877b162601bc016874900721bcc36486bf07f21a9c6b580e115ea32bc23d926d244a10aa01ccdf916262c14074879103b612a48e98af4806f1dcc4e486d506260842018cae306461e5425485fd020e1c8c4b9836b0b6a2bd412b81e311fa04ba016c77b0ee6047200ec17707990006000801d0456024a00ec7790dfa325c4c2861501010006001801d009208ac0e980010319007600e86a9003a1a8c01880030092006c11081e3045e08ac01b86cf00da2a0c12b811d005900de0008725185d00c600d917d0006012411081e3045e2e3c07c802f922222e4012ca7d15c62ca427b8b12803b0d3404980891d35006e0128371004a006c01b8001007200bc018803d003a03441c991630d46021c38283f70a160fc200ec03d004a006c01b8001003a00bc8f9803103121b5c3b083931d861a8c3a88057103900f601b8001007a06242368c2e807b126400d403984e6127460d4037805e009400d91f3019900be00d89290049006e01880250ec2007403b801b0d96183c6dc858712de092415d841880370094017801d00ee00c43b0803901a201e40b78ef7006e006c11781090bd6013c3d1401b853e3eac00d40398002009401783db00ee00c43b0801d17f200e465180370b464a9413e8c3f0c6618dc0288e8707e207b4442403985ae00ba01bc1cd241a0242017c025007a00e403b826d04ca00dc0188761003a0004596802f0eaa011419383970f424abc275402f80ee18443068631005e15440494045807a00e44cc8024807b007403a802480730094351803d00ee09b413280370062033404980890ab600e41a6822b054601a44ee8284807319c42a440378002024c012807704da00c400e82210ce60b7c14980710f4200dc5fe81311d0500de339829505260884132826d0ec218e40b389e702664abc2ad82aa806300e40188203006d00e601c8025008a01dc01b801d0b4630fc0388e870f5215fa018c025010a00c401a80830355021601280450ef61d9400e81cd010a1064048c01901ee483c61c4085804a01147838076810700940228077009e00da01cc025008a01dc01b822f0072013e319801a80730094022807704da) (q (ReplayFast.packedGroup 6 0x26f403b400386721ee400189368123012491088bb10c2427c0384069809206c40258033019e0164014846101d201dc2ff8069004e01543f886e100ea157c58d40698096011c03484ab0785023602480450362001c025879500be24244588025004e0234023802913f1001e024805f008a008400381b1200601c2046c5710b5502262b881c2810f164c07c40858b3a03e2041c59901f1020625f80f880630304018403b80aa00ec023406d817223b444681170a2900ee08e915d21a50056040806d019e01241a3879500de021448880831142233407c83690076015408e804721a60dd400a8f6d1026028c23d874f0fb24042042c00b2279020e03a806d010624a403b40838016011c2558049068e1e546ee8070810301b4161866e80772aac01d807506ea0e74462807680db033c02483470f2a03a403686e100ea01c41918a3710ae24248be8675227901b6161806d01d201241a387f500ee002c89e825522c601d203dc47f009501e61fc89ef00e900d62e680f88037006c01a407780362cc2012c01b004900c600d8030809b006c0264073803601ca03ac01b166d01b600d92b880cf006c0f240638036076a030c01b0915017e00d81e280bb006c420405b80361c6a02cc01b1391015e00d89c280ab006c589404f80362e8a025c01b15e9012600d8ae2808f006c5824045803629f2020c0030835008e28f8092800b19cc01182fd000a1eb201fc4b901f100f604482211e6606742ad89bb055500e65e780f8806f163407c4035956e076c0748aa300de2b8c95c8a7d15ea01340678867018611fc21888eb04ae0dd417a808c80670ddc049401f803e03e2001c00312dd00be00180608053000c4c6402180063cfa00cc0032549005e00187a2801747e40108017001603e43f485130dae1b6c36681cd003207348be8793005d006607c879300ba03dc00c80b4804300cc014802080671b6c3668236805312542d28774804302fc2d2844d00aa157c0648017872247dc049400b81e63ada003c59b01f1001636f87148007015c0018005000e1e7461680172025001600180072299000e01480030126001c6cd816520a21f1c429801b02ca0cda001c06d00162f94001800517ba0bc4033802917d61c345f9802117d2108c0198bd9029a1eac5f7403380662f4c049802917d6002c5f2802117d2108c3ce879f088a000c3868bf3000e1d7c3b1804b185a3e7c1d384ef01ae1eac00e804517de2fb427e819117a900ce04980290016000c5f5870d17e6001c6168f9f069e035c0cb81568043000c0148beb0e1a2fcc0498f9f08e6026c06b400b80522fac001879f0f3a0084005870f17e20f7c0198bed006a112a005c0030016017c0108bd1006e00a45f587610ec600e4131803d084210944f28c0517d100f6003879d004200a45f5800301da002c5e8805f006e00145ee82f1060e210c3e6884b112e00e41748e65014a11642298f5b17e62fa4321913280731d7c3b08ab900ba2aca01bc76105860b241228be0806b024c34c8bd100522fac00180070ebe1d8c3ce870d17e644cc1748be105920eb41d38041156100ce005809300522fac3b183cb17ce11541ef8bed00422f44001800517ba0bc400387610ebe1e747dd89e5257e301416182e917d210947328f9f074e0d3c3868b6b003a2fcc23c8c3c804300845f8803301250086010802917d601645f484530016000c0028bdd05e203b43b087630e1e39941838421108a4114803836117ce19248164033804200a45f5805917d2114c005805f000600145ee82f1000e1e7402382dd006a39942108032806b00145ee800b0052017c010804705ba2f8411d879d04c60f7c1e586990bb2000c5f580ed1796001c3a1875f0e8e1c345f9801b166e00d44f680ab074e035c85c87ab0a06078c06e809f0072013c5f74035800e1e74019c67307060d3a010c00b00be0b0c024400b800a00f2001c003000e19cc0494003801600a40038be3000a31cc6cd800300f21f043f587630536016c8949031021e30d48348c248017001c60a875f0126006c59e8acf004200a40038ca10ec6002c23e83a715f50086974875f159e2cf40148007000a31cc5e6804b06520a6c15184a904ae1a643918b368017001c5f1803f0052366c03c87c100c60014639875f00960cb415184ef184a1a640b18edd166e00d40828c3504ee09d44128111194a0ea42a38c98800b00a40028037001600840038075054900860038ca11b360a2c635881b0f923c3442490551919002e03a80051e1a002c003879d05ce1d843af82a50cf200a43cf874501260f14616834f045619cc1d380210066062c8e480410916054c7c98ab480831d8402e8a9a8017001c03a8005006e00a46cd8f0d0ebe006c59b82850042010400540498126011e003834f0ce64722020c049012a001c3ce82e70f3e1d143a18093108e01041a7800104560f8c02340418126001c38280d10ce602c2005c0070082317c6388003001501063ce87450d82001c3af8041015232a2020c2c50082325203ac243051600140038b52806f00140038075006e090c5a94037806e01d60038be3000a1d7c3ce828b17b63c345f082e7058a002600d8aa2800b01d4002869917e1001634c80070052366c00282c300f601d4662808119aa19a465b83f10c86000c82887c10f8621c43e6902d121a) (ReplayFast.packedGroup 5 0x6a41fc8086805745f41cb9186804b011400985d50092017401185af095e00940d8857311761cb47f940138056004c037402b807201ba00bc085002d00a610f8092804f048c03f802a804700cc011854d00521df41e08027072e031a013c02d0a9a12dc014843f1d1e423c029839b004e002c34c81d9023201445b74029805a15342a780291b121a8c3d080bb00b2046c04940298a9a12dc01484e501061e4c3bd854f004e018c8be80770016219c03787bd019e01ac025805903761b7c3d6837b012500a61ba854f004e002c03b805b019e01bc0048067005100b62a780270a9a12dc32a8e39251237f403b837501061e4c030802d00ea231403e402d8a9a37f40418e3906ea153c32a8077096e4a24013800b07821a6404981d908f600da014c0770eb601240318795002a012c2188ba105a23d3a00fccd70f59006600c806f0096033c00f899f2279007e03187951e0e022a00ac0090046005200cc009002a1b5c00f85ad001644f400c8028803f002400a800b003e010c89e8063005a25fc00f406986fa01da02fc8670116222c12b91f10dda030a02dc05b00dd00f6091803c80b701ec06740438956011a020c095014d00e66cc8003008a44f400f84810b3e008403440378eb62f5c074879300c2219c025888b24b100ae01f808309cd00a60148495005200dc0018045009a44d400f8093045e01240448d9e8053000c01485a10bea08bc0494029805210bc0494029809a00a4117830500e500a6023802900c217dc130852f0aa6016c0158054806f000c04980710066033c00f820900520024030804500b2015c2178047001e12ac3d6804903620c8c10e909f03fe217442f8839100a22e4525845d0072012c0268f1707fe00dc0ef80e9054e0aec09481251c2a0b5411a80d905fe010a01cc5a104b900de52583f9095600cc78b80e9130a028403a807701461dbc06240298f26007a001c007009600cc06780490f2a017c0228003003e01bc41f886720561e6c46a889d11d61ef44638861007200fc041802901d2010401b803b00f10106041803f0b5a200c297858309ca48ec043403b8ef21eb401b8703008100e60258033019e007c037847f00921e5402f804500ae011c00780910f5a1b7c03881bb0e2a0c8c84f833d0cf20bbc0d481ad011a03a40188703007201dc43b8f01197e0ff47a44039803e1b646f78039007500c601980cf0062028a046c9850119024600f806f0066033c2d68035023a200a046c033019e1eb436f81bb137a028a001c0070096012402f80450362023403487a10b3e011c00784ab012203a4001807500e21dbc02483230f2a427c42d88f50bfa))) (q (ReplayFast.packedGroup 4 0x8c89e8003008e00cc00985d500b60164025801700ea006407d8076803311840368084802f1aac85686df063a276c0208019002e01dc67d84611fba21b200bc37d002d006604080850075005e20092591bc24a5a006c0170046011c01980130baa016c02585ad006a12ac00c80e91d7a215445b8075111600340349258803301640118047006a12ac89e8003009200cc367818d228a1eac12b802f00e2441c47483230e8201dc03a80a30ede1e5a00bc023227a000c02c80170ba2286200bc013004644f402487951212215c43387bd11d6000c02c804b001e42b404686df00e203a40dd8323067e00c419e81a9003e0a9c0324011804644f400985d500921e54019806300aa033c02580470012219c48488eb0f7a215c01280e91852004485689850dbe06ec33c80a30032181c02f86cb0142011406f80168023016401980cf0096008c02380490f2a004c89e886711d6242442b802501d2063406c89111172015c2d680350022251c2f182b7036a06c429f821507f6202c038810106460aa419e4025804644f40248795122222e417a82ad00ea1ac42d68ebd0069008e012802300a9009601285a7012604e411081f325920542012c04900ba024c0b280130f2a00cc067804b008a0094041803f0056000c48880270012013440281df011e) (q (ReplayFast.packedGroup 2 0x227400080330096011c001804524da002403b805f00350016009800109de008c2ea80490f2a00a40318093000a013c00e8010800b024c02487950026008c006913d0052018c43387bd001e11fc0024011895200f42c2400d8066033a000c033019e004402a8059001a03a40008c290269003600690ad0dbe) (ReplayFast.packedGroup 1 0x7d0800300160002001c003001a1c1c00a800080070004010913d0b52001a000c0490f2a004c2ea8023001a44f4002805d107e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36836 : (runProg 6 (evenMask 217) (s36836,get4 s36836 0) p36836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 20] [57] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h84 h90 h94 h95 h96 h100 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z716 7),Z4676,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,Z6054,Z1879,Z1879⟩,⟨(R u57 Z2516 57),Z7152,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3665,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z943,(R Z4959 u91 91),Z943,Z943⟩,⟨Z2046,Z6442,Z2046,Z2046⟩,⟨Z2677,Z7383,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z370 71),Z3829,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,(R (R Z5378 u26 26) u90 90),Z1198,Z1198⟩,⟨Z2210,Z6757,Z2210,Z2210⟩,⟨(R u127 Z2865 127),Z7818,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z564,(R (R (R Z4259 u26 26) u90 90) u93 93),Z564,Z564⟩,⟨(R Z1734 u36 36),(R Z5501 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2323,Z6900,Z2323,Z2323⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z796 96),(R (R Z4768 u26 26) u90 90),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1924,Z6183,Z1924,Z1924⟩,⟨Z2560,Z7200,Z2560,Z2560⟩⟩,⟨⟨Z268,Z3713,Z268,Z268⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5205 u26 26) u90 90),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u100 Z2074 100),Z6514,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u84 Z2707 84),Z7468,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z436,Z3863,Z436,Z436⟩,⟨Z1235,(R (R Z5397 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2235,Z6788,Z2235,Z2235⟩,(R Z2926 u128 128)⟩,⟨⟨(R Z595 u92 92),(R (R Z4287 u26 26) u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1757,Z5710,Z1757,Z1757⟩,⟨(R u126 Z2388 126),Z6930,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z833,(R Z4806 u91 91),Z833,Z833⟩,⟨Z1966,Z6294,Z1966,Z1966⟩,⟨Z2612,Z7244,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R (R Z5318 u26 26) u90 90) u91 91),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u121 Z2123 121),Z6675,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2767 u125 125),Z7520,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z3988 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1471 u31 31),(R (R Z5423 u91 91) u93 93),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2258,Z6833,Z2258,Z2258⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z647 u79 79),(R (R Z4304 u26 26) u90 90),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u100 Z1799 100),Z5824,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2429,Z6980,Z2429,Z2429⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R (R Z888 u20 20) u26 26),Z4899,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2652,Z7286,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z3799,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R (R (R Z5337 u26 26) u90 90) u93 93),Z1118,Z1118⟩,⟨Z2177,Z6729,Z2177,Z2177⟩,⟨Z2826,Z7637,Z2826,Z2826⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4058 u26 26) u90 90),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R Z5474 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2280,Z6879,Z2280,Z2280⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z678 u46 46),Z4516,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1859 100),Z5982,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7047,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z4696,Z758,Z758⟩,⟨Z1899,Z6082,Z1899,Z1899⟩,⟨(R u57 Z2524 57),Z7161,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3674,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z999 84),Z5031,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2055 u36 36),Z6470,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7387,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z392 1),Z3833,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),(R (R Z5383 u26 26) u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2217,Z6762,Z2217,Z2217⟩,⟨Z2884,Z7838,Z2884,Z2884⟩⟩,⟨⟨Z573,(R (R Z4272 u26 26) u90 90),Z573,Z573⟩,⟨(R u100 Z1741 100),(R Z5543 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2334,Z6909,Z2334,Z2334⟩,(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z800 96),(R (R Z4788 u26 26) u90 90),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1937,Z6209,Z1937,Z1937⟩,⟨(R Z2582 u54 54),Z7211,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z288,Z3719,Z288,Z288⟩,⟨Z1025,(R Z5217 u91 91),Z1025,Z1025⟩,⟨(R u57 Z2086 57),Z6530,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7476,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z458,Z3874,Z458,Z458⟩,⟨(R u28 Z1343 28),(R (R Z5401 u26 26) u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2239,Z6801,Z2239,Z2239⟩,(R u57 Z2933 57)⟩,⟨⟨Z599,(R (R Z4291 u26 26) u90 90),Z599,Z599⟩,⟨Z1779,Z5728,Z1779,Z1779⟩,⟨(R u126 Z2394 126),Z6940,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4862,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1973,Z6322,Z1973,Z1973⟩,⟨Z2623,Z7267,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3760,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R (R Z5322 u26 26) u90 90) u91 91),Z1079,Z1079⟩,⟨Z2136,Z6690,Z2136,Z2136⟩,⟨(R u126 Z2800 126),Z7572,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,⟨(R u62 Z1510 62),(R (R Z5428 u91 91) u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2268 u36 36),Z6863,(R Z2268 u36 36),(R Z2268 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨Z652,(R (R Z4308 u26 26) u90 90),Z652,Z652⟩,⟨(R u100 Z1846 100),Z5841,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2435 127),Z7010,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2010 71),Z6379,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2658,Z7300,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z3805,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z5365 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,Z6735,Z2186,Z2186⟩,⟨Z2848,Z7673,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z549 28),Z4084,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1698 65),(R Z5479 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2285 100),Z6886,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u57 Z3021 57)⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨(R u100 Z1863 100),Z6006,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2487,Z7062,Z2487,Z2487⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z773,Z4724,Z773,Z773⟩,⟨Z1908,Z6095,Z1908,Z1908⟩,⟨(R u121 Z2541 121),Z7181,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3690,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1006 84),(R (R Z5197 u26 26) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z2061 100),Z6485,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u100 Z2698 100),Z7416,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z418 65),Z3840,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R (R Z5387 u26 26) u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2224,Z6773,Z2224,Z2224⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z579,(R (R Z4276 u26 26) u90 90),Z579,Z579⟩,⟨(R u100 Z1749 100),(R Z5572 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2345 u125 125),Z6915,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z804 96),(R (R Z4792 u26 26) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6227,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2596,Z7222,Z2596,Z2596⟩⟩,⟨⟨Z294,Z3733,Z294,Z294⟩,⟨Z1046,Z5296,Z1046,Z1046⟩,⟨(R u57 Z2097 57),Z6634,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2741 u54 54),Z7482,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z467,Z3878,Z467,Z467⟩,⟨(R Z1367 u31 31),(R (R Z5406 u26 26) u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2243,Z6813,Z2243,Z2243⟩,(R u57 Z2939 57)⟩,⟨⟨Z609,(R (R Z4296 u26 26) u90 90),Z609,Z609⟩,⟨(R Z1789 u36 36),Z5768,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2405,Z6945,Z2405,Z2405⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3583,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4873,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨Z2633,Z7273,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1088,Z1088⟩,⟨(R Z2157 u46 46),Z6702,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z2809 126),Z7614,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z509,Z4029,Z509,Z509⟩,⟨Z1659,(R Z5464 u91 91),Z1659,Z1659⟩,⟨Z2272,Z6868,Z2272,Z2272⟩,(R u121 Z2962 121)⟩,⟨⟨Z657,(R Z4338 u91 91),Z657,Z657⟩,⟨(R u100 Z1850 100),Z5954,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2444 127),Z7024,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),(R (R Z4944 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),Z6398,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2662,Z7306,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z362 71),Z3818,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5369 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6743,Z2194,Z2194⟩,⟨Z2852,Z7677,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4191 u26 26) u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1704 65),(R Z5488 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2295,Z6890,Z2295,Z2295⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z699 u94 94),Z4592,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1867 100),Z6022,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2501 u128 128),Z7080,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z781 u32 32),Z4742,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1919,Z6155,Z1919,Z1919⟩,⟨(R u121 Z2548 121),Z7187,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3707,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z5201 u26 26) u90 90),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2069 100),Z6506,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7429,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u65 Z427 65),Z3859,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5392 u26 26) u90 90),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2230,Z6779,Z2230,Z2230⟩,Z2910⟩,⟨⟨Z587,(R (R Z4282 u26 26) u90 90),Z587,Z587⟩,⟨(R u100 Z1753 100),(R Z5578 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2380 126),Z6919,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R Z4796 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1960,Z6270,Z1960,Z1960⟩,⟨Z2607,Z7232,Z2607,Z2607⟩⟩,⟨⟨Z298,Z3739,Z298,Z298⟩,⟨Z1056,Z5310,Z1056,Z1056⟩,⟨(R u121 Z2115 121),Z6654,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2757,Z7506,Z2757,Z2757⟩⟩,⟨⟨Z479,Z3984,Z479,Z479⟩,⟨Z1455,(R (R Z5412 u26 26) u90 90),Z1455,Z1455⟩,⟨Z2249,Z6822,Z2249,Z2249⟩,(R u57 Z2943 57)⟩,⟨⟨Z621,(R (R Z4300 u26 26) u90 90),Z621,Z621⟩,⟨(R u100 Z1793 100),Z5805,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2423,Z6965,Z2423,Z2423⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z871,Z4890,Z871,Z871⟩,⟨(R u7 Z1987 7),Z6346,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2646,Z7279,Z2646,Z2646⟩⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,⟨(R Z1102 u54 54),(R (R (R Z5333 u26 26) u90 90) u93 93),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2164,Z6714,Z2164,Z2164⟩,⟨(R u126 Z2816 126),Z7620,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,⟨(R u1 Z1669 1),(R Z5469 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u100 Z2276 100),Z6872,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z664,(R Z4352 u91 91),Z664,Z664⟩,⟨(R u100 Z1854 100),Z5970,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2461,Z7037,Z2461,Z2461⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3649,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z938 u20 20),(R (R Z4948 u26 26) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2023 71),Z6426,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2666,Z7347,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z366 71),Z3825,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R (R Z5374 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,Z6748,Z2202,Z2202⟩,⟨Z2857,Z7719,Z2857,Z2857⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4255 u26 26) u90 90) u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1718,(R Z5494 u91 91),Z1718,Z1718⟩,⟨(R Z2318 u46 46),Z6896,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z704 u94 94),Z4636,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1871,Z6031,Z1871,Z1871⟩,⟨(R Z2506 u128 128),Z7112,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z720 7),Z4680,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z6058,Z1893,Z1893⟩,⟨(R u57 Z2518 57),Z7156,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u84 Z184 84),Z3670,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),(R Z4962 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2050,Z6449,Z2050,Z2050⟩,⟨(R (R Z2689 u20 20) u36 36),Z7384,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z386,Z3830,Z386,Z386⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5379 u26 26) u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2212,Z6758,Z2212,Z2212⟩,⟨(R u127 Z2868 127),Z7819,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u28 Z565 28),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1735 u36 36),(R Z5503 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2325,Z6901,Z2325,Z2325⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,(R Z4770 u93 93),Z797,Z797⟩,⟨Z1925,Z6185,Z1925,Z1925⟩,⟨Z2563,Z7201,Z2563,Z2563⟩⟩,⟨⟨Z269,Z3715,Z269,Z269⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5206 u26 26) u90 90),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u100 Z2075 100),Z6518,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7469,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z5398 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z6791,Z2236,Z2236⟩,(R Z2928 u128 128)⟩,⟨⟨(R Z596 u92 92),(R (R Z4288 u26 26) u90 90),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u126 Z2390 126),Z6933,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z4809 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1969,Z6298,Z1969,Z1969⟩,⟨Z2613,Z7246,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z310 7),Z3757,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R (R (R Z5319 u26 26) u90 90) u91 91),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2769 u125 125),Z7540,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z490 u90 90),(R Z3990 u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1472,(R (R Z5424 u91 91) u93 93),Z1472,Z1472⟩,⟨Z2261,Z6857,Z2261,Z2261⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4305 u26 26) u90 90),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1805,Z5832,Z1805,Z1805⟩,⟨(R u127 Z2430 127),Z6986,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z4921 u26 26) u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1996 7),Z6374,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2655,Z7288,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z3800,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1121,Z1121⟩,⟨Z2180,Z6731,Z2180,Z2180⟩,⟨Z2831,Z7641,Z2831,Z2831⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4059 u26 26) u90 90),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),(R Z5475 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2281,Z6883,Z2281,Z2281⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z679,Z4524,Z679,Z679⟩,⟨(R u100 Z1860 100),Z5986,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7049,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z762,Z4700,Z762,Z762⟩,⟨Z1900,Z6083,Z1900,Z1900⟩,⟨(R u57 Z2525 57),Z7165,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z194,Z3675,Z194,Z194⟩,⟨(R u84 Z1000 84),Z5032,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z2057 100),Z6471,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2693,Z7393,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5384 u26 26) u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2220,Z6763,Z2220,Z2220⟩,Z2885⟩,⟨⟨Z574,(R (R Z4273 u26 26) u90 90),Z574,Z574⟩,⟨Z1743,(R Z5559 u93 93),Z1743,Z1743⟩,⟨Z2336,Z6910,Z2336,Z2336⟩,(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z801 96),(R (R Z4789 u26 26) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6210,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2585 u54 54),Z7213,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨Z1030,(R Z5218 u91 91),Z1030,Z1030⟩,⟨(R u57 Z2089 57),Z6610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2719,Z7477,Z2719,Z2719⟩⟩,⟨⟨(R Z461 u26 26),Z3875,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u28 Z1344 28),(R (R Z5403 u26 26) u90 90),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2240,Z6810,Z2240,Z2240⟩,(R u57 Z2935 57)⟩,⟨⟨Z600,(R (R Z4292 u26 26) u90 90),Z600,Z600⟩,⟨Z1782,Z5736,Z1782,Z1782⟩,⟨Z2396,Z6941,Z2396,Z2396⟩,(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4864,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,Z6325,Z1974,Z1974⟩,⟨Z2629,Z7270,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z317 7),Z3761,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1081,(R (R (R Z5323 u26 26) u90 90) u91 91),Z1081,Z1081⟩,⟨Z2138,Z6694,Z2138,Z2138⟩,⟨(R u126 Z2803 126),Z7582,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z499,Z4019,Z499,Z499⟩,⟨(R u62 Z1520 62),(R Z5454 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2269,Z6864,Z2269,Z2269⟩,(R u121 Z2956 121)⟩,⟨⟨Z653,(R Z4328 u91 91),Z653,Z653⟩,⟨(R u100 Z1847 100),Z5875,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2438,Z7016,Z2438,Z2438⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z4941 u26 26) u90 90),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2012 71),Z6382,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2659,Z7301,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z3806,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R (R Z5366 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,Z6737,Z2187,Z2187⟩,⟨(R Z2849 u63 63),Z7674,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,⟨(R u65 Z1700 65),(R Z5481 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u100 Z2286 100),Z6887,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z691,Z4556,Z691,Z691⟩,⟨(R u100 Z1864 100),Z6010,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2493,Z7064,Z2493,Z2493⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3473,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z776,Z4734,Z776,Z776⟩,⟨Z1909,Z6121,Z1909,Z1909⟩,⟨(R u121 Z2542 121),Z7182,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5198 u26 26) u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z2062 100),Z6486,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u84 Z2699 84),Z7417,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u65 Z421 65),Z3841,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R (R Z5388 u26 26) u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2225,Z6774,Z2225,Z2225⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z581,(R (R Z4278 u26 26) u90 90),Z581,Z581⟩,⟨(R u100 Z1750 100),(R Z5573 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2346 u125 125),Z6916,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u79 79),(R (R Z4793 u26 26) u90 90),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1951,Z6234,Z1951,Z1951⟩,⟨Z2599,Z7223,Z2599,Z2599⟩⟩,⟨⟨Z295,Z3735,Z295,Z295⟩,⟨Z1047,Z5300,Z1047,Z1047⟩,⟨(R u57 Z2099 57),Z6638,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2743 u54 54),Z7484,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z470,Z3879,Z470,Z470⟩,⟨(R u28 Z1404 28),(R (R Z5408 u26 26) u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2245,Z6816,Z2245,Z2245⟩,(R u57 Z2940 57)⟩,⟨⟨Z611,(R (R Z4297 u26 26) u90 90),Z611,Z611⟩,⟨(R Z1790 u36 36),Z5771,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2406,Z6953,Z2406,Z2406⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4880,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z6338,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2635,Z7275,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z326 71),Z3776,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1090,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1090,Z1090⟩,⟨(R Z2159 u46 46),Z6706,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z2812 126),Z7615,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z514,Z4033,Z514,Z514⟩,⟨(R u1 Z1663 1),(R Z5466 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u100 Z2273 100),Z6869,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u121 Z2963 121)⟩,⟨⟨Z658,(R Z4340 u91 91),Z658,Z658⟩,⟨(R u100 Z1851 100),Z5958,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2449 u79 79),Z7025,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z917,(R (R Z4945 u26 26) u90 90),Z917,Z917⟩,⟨(R u71 Z2019 71),Z6406,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2663,Z7314,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z363 71),Z3821,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5370 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6744,Z2196,Z2196⟩,⟨(R u127 Z2853 127),Z7706,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z555,(R (R Z4192 u26 26) u90 90),Z555,Z555⟩,⟨Z1706,(R Z5490 u91 91),Z1706,Z1706⟩,⟨Z2310,Z6893,Z2310,Z2310⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z701 u94 94),Z4624,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1868 100),Z6026,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2503 u128 128),Z7089,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u32 32),Z4745,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1920,Z6174,Z1920,Z1920⟩,⟨(R u121 Z2550 121),Z7195,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3708,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5202 u26 26) u90 90),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2071,Z6509,Z2071,Z2071⟩,⟨(R u100 Z2704 100),Z7438,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u65 Z428 65),Z3860,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R Z5393 u26 26) u90 90),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2232,Z6780,Z2232,Z2232⟩,Z2911⟩,⟨⟨Z590,(R (R Z4283 u26 26) u90 90),Z590,Z590⟩,⟨(R u100 Z1754 100),(R Z5581 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2382 126),Z6924,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨⟨Z35,Z3533,Z35,Z35⟩,⟨(R u1 Z823 1),(R (R Z4797 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,Z6271,Z1962,Z1962⟩,⟨Z2608,Z7236,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z302 7),Z3741,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R (R Z5313 u26 26) u90 90) u91 91) u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u121 Z2117 121),Z6662,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2761,Z7508,Z2761,Z2761⟩⟩,⟨⟨Z481,(R (R Z3985 u26 26) u90 90),Z481,Z481⟩,⟨Z1464,(R (R Z5413 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2252,Z6823,Z2252,Z2252⟩,(R u57 Z2945 57)⟩,⟨⟨Z625,(R (R Z4301 u26 26) u90 90),Z625,Z625⟩,⟨(R u100 Z1794 100),Z5809,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2426 u63 63),Z6974,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4892,Z883,Z883⟩,⟨(R u7 Z1990 7),Z6350,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2647,Z7281,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z335 7),Z3789,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1103,Z1103⟩,⟨Z2166,Z6723,Z2166,Z2166⟩,⟨(R u126 Z2818 126),Z7621,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z523,Z4044,Z523,Z523⟩,⟨(R u1 Z1672 1),(R Z5470 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u100 Z2277 100),Z6873,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z675 u46 46),(R Z4354 u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u100 Z1856 100),Z5974,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2463,Z7038,Z2463,Z2463⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3651,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R (R Z4949 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,⟨Z2667,Z7371,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z367 71),Z3826,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1151 u31 31),(R (R Z5375 u26 26) u90 90),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2204,Z6749,Z2204,Z2204⟩,⟨(R u127 Z2859 127),Z7720,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4256 u26 26) u90 90) u91 91),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1720,(R Z5496 u91 91),Z1720,Z1720⟩,⟨(R Z2319 u46 46),Z6897,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u7 Z707 7),Z4640,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1873,Z6038,Z1873,Z1873⟩,⟨Z2507,Z7116,Z2507,Z2507⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4684,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,Z6077,Z1894,Z1894⟩,⟨(R u57 Z2521 57),Z7158,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u100 Z185 100),Z3671,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4963 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2052 u36 36),Z6450,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7385,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z387,Z3831,Z387,Z387⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5380 u26 26) u90 90),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2213,Z6759,Z2213,Z2213⟩,⟨(R Z2874 u87 87),Z7835,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4270 u26 26) u90 90),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1739 100),(R Z5504 u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2330,Z6902,Z2330,Z2330⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3503,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z798 96),(R (R (R Z4784 u26 26) u90 90) u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1928,Z6190,Z1928,Z1928⟩,⟨Z2576,Z7204,Z2576,Z2576⟩⟩,⟨⟨Z270,Z3716,Z270,Z270⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5208 u91 91) u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2080,Z6522,Z2080,Z2080⟩,⟨(R u100 Z2709 100),Z7474,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z447,Z3868,Z447,Z447⟩,⟨(R u57 Z1250 57),(R (R Z5399 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2237,Z6792,Z2237,Z2237⟩,(R Z2929 u128 128)⟩,⟨⟨(R Z597 u92 92),(R (R Z4289 u26 26) u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1765,Z5718,Z1765,Z1765⟩,⟨(R u126 Z2391 126),Z6934,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4811 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,Z6301,Z1971,Z1971⟩,⟨Z2619,Z7247,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z3758,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R (R (R Z5320 u26 26) u90 90) u91 91),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2770 u125 125),Z7552,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R Z3992 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1473 u31 31),(R (R Z5426 u91 91) u93 93),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2264 u36 36),Z6858,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z650 u93 93),(R (R Z4306 u26 26) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,⟨Z2432,Z6987,Z2432,Z2432⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R Z4922 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1997 7),Z6377,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2656,Z7291,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z3801,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R (R Z5363 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,Z6732,Z2183,Z2183⟩,⟨Z2832,Z7661,Z2832,Z2832⟩⟩,⟨⟨Z546,(R (R Z4060 u26 26) u90 90),Z546,Z546⟩,⟨(R u65 Z1694 65),(R Z5476 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u100 Z2282 100),Z6884,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3018⟩,⟨⟨Z680,Z4532,Z680,Z680⟩,⟨(R u100 Z1861 100),Z5998,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7051,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z765,Z4712,Z765,Z765⟩,⟨Z1903,Z6087,Z1903,Z1903⟩,⟨(R u121 Z2535 121),Z7168,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3677,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2058,Z6474,Z2058,Z2058⟩,⟨(R u100 Z2695 100),Z7394,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u1 Z405 1),Z3837,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5385 u26 26) u90 90),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2222,Z6764,Z2222,Z2222⟩,Z2888⟩,⟨⟨Z576,(R (R Z4274 u26 26) u90 90),Z576,Z576⟩,⟨Z1744,(R Z5560 u93 93),Z1744,Z1744⟩,⟨(R Z2342 u125 125),Z6911,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3121 u92 92)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z802,(R (R Z4790 u26 26) u90 90),Z802,Z802⟩,⟨(R (R Z1948 u46 46) u54 54),Z6218,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2586 u54 54),Z7214,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z291,Z3727,Z291,Z291⟩,⟨Z1032,(R Z5219 u91 91),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z6618,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2735,Z7478,Z2735,Z2735⟩⟩,⟨⟨Z462,Z3876,Z462,Z462⟩,⟨(R u28 Z1349 28),(R (R Z5404 u26 26) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,(R u57 Z2937 57)⟩,⟨⟨Z602,(R (R Z4294 u26 26) u90 90),Z602,Z602⟩,⟨(R Z1787 u36 36),Z5755,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2401,Z6942,Z2401,Z2401⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z4865,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,Z6326,Z1975,Z1975⟩,⟨Z2630,Z7271,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z318 71),Z3762,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R (R Z5324 u26 26) u90 90) u91 91),Z1082,Z1082⟩,⟨Z2145,Z6695,Z2145,Z2145⟩,⟨(R u126 Z2806 126),Z7606,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z500,Z4024,Z500,Z500⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5458 u91 91),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u100 Z2270 100),Z6865,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z654,(R Z4332 u91 91),Z654,Z654⟩,⟨(R u100 Z1848 100),Z5911,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2439 127),Z7022,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z4942 u26 26) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2013 71),Z6390,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2660,Z7302,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z3808,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R (R Z5367 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2188,Z6741,Z2188,Z2188⟩,⟨(R Z2850 u63 63),Z7675,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u28 Z552 28),Z4108,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1701 65),(R Z5483 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2288 100),Z6888,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z693,Z4560,Z693,Z693⟩,⟨(R u100 Z1865 100),Z6014,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2495,Z7076,Z2495,Z2495⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u32 32),(R (R Z4735 u26 26) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨(R u121 Z2544 121),Z7184,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3694,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1009 84),(R (R Z5199 u26 26) u90 90),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z2067 100),Z6490,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u100 Z2700 100),Z7418,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),(R (R Z5390 u26 26) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2226,Z6775,Z2226,Z2226⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z583,(R (R Z4279 u26 26) u90 90),Z583,Z583⟩,⟨(R u100 Z1751 100),(R Z5574 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2347 u125 125),Z6917,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R Z4794 u26 26) u90 90),Z811,Z811⟩,⟨Z1956,Z6250,Z1956,Z1956⟩,⟨Z2602,Z7225,Z2602,Z2602⟩⟩,⟨⟨Z296,Z3737,Z296,Z296⟩,⟨Z1048,Z5301,Z1048,Z1048⟩,⟨(R u57 Z2100 57),Z6642,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2744 u54 54),Z7486,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5409 u26 26) u90 90),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2246,Z6817,Z2246,Z2246⟩,(R u57 Z2941 57)⟩,⟨⟨Z615,(R (R Z4298 u26 26) u90 90),Z615,Z615⟩,⟨Z1791,Z5796,Z1791,Z1791⟩,⟨Z2408,Z6955,Z2408,Z2408⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3586,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z4883,Z859,Z859⟩,⟨(R u7 Z1984 7),Z6342,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2642,Z7276,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),Z3778,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1100 u54 54),(R (R (R Z5331 u26 26) u90 90) u93 93),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2160,Z6710,Z2160,Z2160⟩,⟨(R u126 Z2813 126),Z7618,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,⟨(R u1 Z1666 1),(R Z5467 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2274,Z6870,Z2274,Z2274⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z660,(R Z4344 u91 91),Z660,Z660⟩,⟨(R u100 Z1852 100),Z5962,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2454,Z7026,Z2454,Z2454⟩,Z3382⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3645,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z932,(R (R Z4946 u26 26) u90 90),Z932,Z932⟩,⟨(R u71 Z2021 71),Z6422,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2664,Z7326,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z364 71),Z3823,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R Z5371 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6745,Z2198,Z2198⟩,⟨Z2854,Z7712,Z2854,Z2854⟩⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4253 u26 26) u90 90) u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1712,(R Z5491 u91 91),Z1712,Z1712⟩,⟨Z2313,Z6894,Z2313,Z2313⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z702 u94 94),Z4628,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1869 100),Z6029,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2504 u128 128),Z7093,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z784 u32 32),Z4748,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1921,Z6178,Z1921,Z1921⟩,⟨(R u121 Z2551 121),Z7196,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5203 u26 26) u90 90),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2072,Z6510,Z2072,Z2072⟩,⟨(R u84 Z2705 84),Z7462,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R (R Z5394 u26 26) u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2233,Z6786,Z2233,Z2233⟩,Z2920⟩,⟨⟨(R Z593 u92 92),(R (R Z4284 u26 26) u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1755,(R Z5582 u93 93),Z1755,Z1755⟩,⟨(R u126 Z2384 126),Z6926,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),(R Z4803 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1963,Z6278,Z1963,Z1963⟩,⟨Z2610,Z7240,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z304 7),Z3750,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1073 u87 87) u93 93),(R (R (R Z5316 u26 26) u90 90) u91 91),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u121 Z2119 121),Z6666,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2764,Z7510,Z2764,Z2764⟩⟩,⟨⟨Z484,(R (R Z3986 u26 26) u90 90),Z484,Z484⟩,⟨(R Z1469 u31 31),(R (R Z5415 u26 26) u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2254,Z6824,Z2254,Z2254⟩,(R u57 Z2946 57)⟩,⟨⟨Z632,(R (R Z4302 u26 26) u90 90),Z632,Z632⟩,⟨(R u100 Z1796 100),Z5818,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2427 u63 63),Z6976,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4896,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1992 7),Z6354,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2649,Z7282,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),Z3793,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1108,Z1108⟩,⟨Z2171,Z6725,Z2171,Z2171⟩,⟨Z2821,Z7622,Z2821,Z2821⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4056,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1675 1),(R Z5471 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2278,Z6876,Z2278,Z2278⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z676 u46 46),(R Z4356 u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1857 100),Z5978,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2472,Z7040,Z2472,Z2472⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3661,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R (R Z4950 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2038,Z6434,Z2038,Z2038⟩,⟨Z2668,Z7377,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z3827,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R Z5376 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2207,Z6751,Z2207,Z2207⟩,⟨(R u127 Z2862 127),Z7721,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4257 u26 26) u90 90) u93 93),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1729,(R Z5499 u91 91),Z1729,Z1729⟩,⟨(R Z2320 u46 46),Z6898,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1874,Z6042,Z1874,Z1874⟩,⟨(R u57 Z2509 57),Z7122,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z728 u31 31),Z4688,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1897,Z6079,Z1897,Z1897⟩,⟨(R u57 Z2522 57),Z7159,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3672,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z997 84),Z5029,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2053 u36 36),Z6469,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7386,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3832,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R (R Z5382 u26 26) u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2214,Z6760,Z2214,Z2214⟩,⟨Z2878,Z7836,Z2878,Z2878⟩⟩,⟨⟨Z568,(R (R Z4271 u26 26) u90 90),Z568,Z568⟩,⟨(R u100 Z1740 100),(R Z5534 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2332,Z6904,Z2332,Z2332⟩,(R Z3118 u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R (R (R Z4785 u26 26) u90 90) u93 93),Z799,Z799⟩,⟨Z1931,Z6206,Z1931,Z1931⟩,⟨(R Z2581 u54 54),Z7209,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z287,Z3718,Z287,Z287⟩,⟨Z1023,(R Z5215 u91 91),Z1023,Z1023⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7475,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z453,Z3873,Z453,Z453⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5400 u26 26) u90 90),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2238,Z6800,Z2238,Z2238⟩,(R Z2930 u128 128)⟩,⟨⟨(R Z598 u92 92),(R (R Z4290 u26 26) u90 90),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1777,Z5723,Z1777,Z1777⟩,⟨(R u126 Z2393 126),Z6939,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z4818 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,Z6318,Z1972,Z1972⟩,⟨Z2620,Z7266,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3759,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1078,(R (R (R Z5321 u26 26) u90 90) u91 91),Z1078,Z1078⟩,⟨(R u121 Z2128 121),Z6686,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2771 u125 125),Z7553,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z492 u90 90),Z4008,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u62 Z1509 62),(R (R Z5427 u91 91) u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2267 u36 36),Z6862,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4307 u26 26) u90 90),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u100 Z1845 100),Z5835,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2433 127),Z6990,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R (R (R Z4937 u26 26) u90 90) u91 91),Z897,Z897⟩,⟨(R u71 Z2007 71),Z6378,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2657,Z7292,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z3803,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R (R Z5364 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2185,Z6733,Z2185,Z2185⟩,⟨(R Z2846 u63 63),Z7667,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z547,(R Z4064 u91 91),Z547,Z547⟩,⟨(R u65 Z1695 65),(R Z5477 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u100 Z2283 100),Z6885,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z683,Z4544,Z683,Z683⟩,⟨(R u100 Z1862 100),Z6002,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2485,Z7052,Z2485,Z2485⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z4716,Z771,Z771⟩,⟨Z1905,Z6094,Z1905,Z1905⟩,⟨(R u121 Z2538 121),Z7173,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1003 84),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2059,Z6477,Z2059,Z2059⟩,⟨(R u84 Z2696 84),Z7405,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z415 65),Z3839,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5386 u26 26) u90 90),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2223,Z6772,Z2223,Z2223⟩,Z2897⟩,⟨⟨Z577,(R (R Z4275 u26 26) u90 90),Z577,Z577⟩,⟨Z1746,(R Z5564 u93 93),Z1746,Z1746⟩,⟨(R Z2344 u125 125),Z6912,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z803 96),(R (R Z4791 u26 26) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6226,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2590,Z7221,Z2590,Z2590⟩⟩,⟨⟨Z293,Z3729,Z293,Z293⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨(R u57 Z2095 57),Z6622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2740 u54 54),Z7481,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R Z464 u26 26),Z3877,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u28 Z1350 28),(R (R Z5405 u26 26) u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,(R u57 Z2938 57)⟩,⟨⟨Z605,(R (R Z4295 u26 26) u90 90),Z605,Z605⟩,⟨(R Z1788 u36 36),Z5758,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2402,Z6944,Z2402,Z2402⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4866,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨Z2632,Z7272,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3763,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1087,(R (R (R Z5325 u26 26) u90 90) u91 91),Z1087,Z1087⟩,⟨Z2151,Z6698,Z2151,Z2151⟩,⟨(R u126 Z2807 126),Z7612,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5459 u91 91),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2271,Z6867,Z2271,Z2271⟩,(R u121 Z2961 121)⟩,⟨⟨Z655,(R Z4336 u91 91),Z655,Z655⟩,⟨(R u100 Z1849 100),Z5939,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u127 Z2441 127),Z7023,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R (R Z4943 u26 26) u90 90),Z909,Z909⟩,⟨(R u71 Z2016 71),Z6394,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2661,Z7303,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z361 71),Z3809,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5368 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,⟨(R Z2851 u63 63),Z7676,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z553,(R (R Z4189 u26 26) u90 90),Z553,Z553⟩,⟨(R u65 Z1703 65),(R Z5484 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2291,Z6889,Z2291,Z2291⟩,(R u57 Z3033 57)⟩,⟨⟨Z696,Z4576,Z696,Z696⟩,⟨(R u100 Z1866 100),Z6018,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2498,Z7078,Z2498,Z2498⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3486,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,(R Z4737 u93 93),Z780,Z780⟩,⟨Z1914,Z6146,Z1914,Z1914⟩,⟨(R u121 Z2547 121),Z7186,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1012 84),(R (R Z5200 u26 26) u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z2068 100),Z6502,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u84 Z2701 84),Z7428,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),(R (R Z5391 u26 26) u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2228,Z6777,Z2228,Z2228⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z585,(R (R Z4280 u26 26) u90 90),Z585,Z585⟩,⟨(R u100 Z1752 100),(R Z5577 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2377 126),Z6918,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3530,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R Z4795 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6269,Z1957,Z1957⟩,⟨Z2605,Z7227,Z2605,Z2605⟩⟩,⟨⟨Z297,Z3738,Z297,Z297⟩,⟨Z1049,Z5308,Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z6646,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2755,Z7495,Z2755,Z2755⟩⟩,⟨⟨Z477,(R (R Z3911 u26 26) u90 90),Z477,Z477⟩,⟨(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R Z5410 u26 26) u90 90),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32)⟩,⟨Z2248,Z6818,Z2248,Z2248⟩,(R u57 Z2942 57)⟩,⟨⟨Z620,(R (R Z4299 u26 26) u90 90),Z620,Z620⟩,⟨(R u100 Z1792 100),Z5799,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2422 u63 63),Z6957,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z4886,Z864,Z864⟩,⟨(R u7 Z1986 7),Z6345,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2645,Z7278,Z2645,Z2645⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z3780,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R Z1101 u54 54),(R (R (R Z5332 u26 26) u90 90) u93 93),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2162 u46 46),Z6713,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z2815 126),Z7619,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z517,Z4037,Z517,Z517⟩,⟨(R u1 Z1668 1),(R Z5468 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2275,Z6871,Z2275,Z2275⟩,Z2965⟩,⟨⟨Z663,(R Z4348 u91 91),Z663,Z663⟩,⟨(R u100 Z1853 100),Z5966,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2459,Z7032,Z2459,Z2459⟩,Z3384⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3647,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z935,(R (R Z4947 u26 26) u90 90),Z935,Z935⟩,⟨(R u71 Z2022 71),Z6423,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2665,Z7337,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z3824,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z5373 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6746,Z2200,Z2200⟩,⟨(R u127 Z2856 127),Z7718,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z557,(R (R (R Z4254 u26 26) u90 90) u91 91),Z557,Z557⟩,⟨Z1717,(R Z5492 u91 91),Z1717,Z1717⟩,⟨(R Z2316 u46 46),Z6895,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z703 u94 94),Z4632,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1870 100),Z6030,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2505 u128 128),Z7101,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4749,Z795,Z795⟩,⟨Z1923,Z6182,Z1923,Z1923⟩,⟨Z2556,Z7197,Z2556,Z2556⟩⟩,⟨⟨Z267,Z3712,Z267,Z267⟩,⟨(R u84 Z1019 84),(R (R Z5204 u26 26) u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z2073 100),Z6511,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u100 Z2706 100),Z7463,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z431 65),Z3862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),(R (R Z5395 u26 26) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2234,Z6787,Z2234,Z2234⟩,(R Z2925 u128 128)⟩,⟨⟨Z594,(R (R Z4286 u26 26) u90 90),Z594,Z594⟩,⟨Z1756,Z5708,Z1756,Z1756⟩,⟨(R u126 Z2386 126),Z6928,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R Z4804 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1965,Z6286,Z1965,Z1965⟩,⟨Z2611,Z7242,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1074 u93 93),(R (R (R Z5317 u26 26) u90 90) u91 91),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2121 121),Z6674,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2766 u125 125),Z7516,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z3987 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1470 u31 31),(R (R Z5420 u91 91) u93 93),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2255,Z6827,Z2255,Z2255⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4303 u26 26) u90 90),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u100 Z1797 100),Z5819,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2428,Z6978,Z2428,Z2428⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),Z4898,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1993 7),Z6358,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2651,Z7285,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z3795,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1114,Z1114⟩,⟨Z2175,Z6726,Z2175,Z2175⟩,⟨Z2825,Z7627,Z2825,Z2825⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4057 u26 26) u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1680,(R Z5473 u91 91),Z1680,Z1680⟩,⟨(R u100 Z2279 100),Z6877,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z677 u46 46),(R Z4360 u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1858 100),Z5981,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7046,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3663,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z942 u20 20),(R (R Z4952 u91 91) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2044,Z6438,Z2044,Z2044⟩,⟨Z2671,Z7379,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z369 71),Z3828,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1186,(R (R Z5377 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2209,Z6756,Z2209,Z2209⟩,⟨Z2863,Z7722,Z2863,Z2863⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4258 u26 26) u90 90) u93 93),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1730,(R Z5500 u91 91),Z1730,Z1730⟩,⟨Z2321,Z6899,Z2321,Z2321⟩,Z3071⟩,⟨⟨(R u7 Z714 7),Z4668,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1876,Z6046,Z1876,Z1876⟩,⟨(R u57 Z2512 57),Z7126,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36836 ok36836)
