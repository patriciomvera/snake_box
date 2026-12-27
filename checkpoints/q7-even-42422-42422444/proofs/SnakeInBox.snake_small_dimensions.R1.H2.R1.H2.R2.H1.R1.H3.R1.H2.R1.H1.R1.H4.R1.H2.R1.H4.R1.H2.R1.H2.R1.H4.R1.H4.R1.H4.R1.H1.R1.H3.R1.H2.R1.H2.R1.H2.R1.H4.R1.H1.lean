import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s21876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742494416699432) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 1103473179177041956) (lf 15503515811) (lf 15503515811)) (node (lf 1008921229322191048) (lf 6494001601647080685604) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3522875)) (node (node (lf 109960357789828) (lf 900814488306450476) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959857203) (lf 7305631303900850290696) (lf 3959857203) (lf 3959857203)) (lf 14832853197) (lf 3252619)) (node (node (lf 14161191059) (lf 1117015860944044090) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 7305604284502109274124) (lf 55531042086981) (lf 55531042086981)) (lf 136354878750920) (lf 1116991671687872523)) (node (node (lf 121506840682645) (lf 1117002666804641864) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206509478091) (lf 7674755343157132083220) (lf 129206509478091) (lf 129206509478091)) (lf 3162371) (lf 117656804786262))) (node (node (node (lf 1204359) (lf 1026919677798285352) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1103496270263746616) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 7305793448880598712356) (lf 14698569923) (lf 14698569923)) (lf 3244363)) (node (node (lf 81000834017453136398098442) (lf 1026915280557473836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101716973625493) (lf 6789167505832317108232) (lf 101716973625493) (lf 101716973625493)) (lf 15101305041) (lf 954848888546885643)) (node (node (lf 117108525670533) (lf 112157702848576) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412634141899923931268) (lf 7305739392490930634764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15772246187) (lf 125353386082368)) (node (node (lf 6509830173) (lf 9150611997831264501844) (lf 6509830173) (lf 6509830173)) (node (lf 114912724082885) (lf 6789194535126662774806) (lf 114912724082885) (lf 114912724082885)) (lf 3326221) (lf 126451354222603))) (node (node (node (lf 2483134469) (lf 7516717096) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 630578720930889736) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232641372183) (lf 7231952432688632627242) (lf 52232641372183) (lf 52232641372183)) (lf 3359067)) (node (node (lf 1695889) (lf 8486403092794760036404) (lf 1695889) (lf 1695889)) (node (lf 4362543157) (lf 7674728314962298044424) (lf 4362543157) (lf 4362543157)) (lf 15504007331) (lf 117656804573224)) (node (node (lf 3825393685) (lf 1117010363385823296) (lf 3825393685) (lf 3825393685)) (node (lf 8486430125394151096454) (lf 7674539170375017906196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974931) (lf 1008916276754251848)) (node (node (lf 15235063971) (lf 1053965465624068192) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132620) (lf 6789122479731647971354) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3490077) (lf 7527046286976412385308))) (node (node (node (lf 188423) (lf 119854284357672) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 6789077433839769534472) (lf 3154468903) (lf 3154468903)) (node (lf 136354475983060) (lf 7453376419664914595896) (lf 136354475983060) (lf 136354475983060)) (lf 3506533)) (node (node (lf 10805715085) (lf 116553870213178) (lf 10805715085) (lf 10805715085)) (node (lf 5033730115) (lf 7231790286609372577804) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 94565516541963)) (node (node (lf 981870491076804746) (lf 1117021358502264896) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 114912455598217) (lf 7674593213570546450452) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495) (lf 1053954470104891403)) (node (node (lf 99517413499013) (lf 1103496267042521096) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 828747000140202010) (lf 1712209) (lf 1712209)) (lf 3309867) (lf 85769423683612)))) (node (node (node (node (lf 548871) (lf 954857684640038952) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 1103478676869480486) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229187940496) (lf 7231889378995314442276) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178821)) (node (node (lf 221195) (lf 1026915279751872556) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 6272631650169745866760) (lf 1466531) (lf 1466531)) (lf 15101304989) (lf 3473785)) (node (node (lf 12013756563) (lf 918844280247222336) (lf 12013756563) (lf 12013756563)) (node (lf 117111478853827) (lf 6789122472035066576908) (lf 117111478853827) (lf 117111478853827)) (lf 16644882632) (lf 119852807700491)) (node (node (lf 990879889489084556) (lf 9150621000632472748108) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8043708269824413548682) (lf 6051252714582900473878) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3350935) (lf 1117012563684425818))) (node (node (node (lf 1335435) (lf 4295442472) (lf 1335435) (lf 1335435)) (node (lf 128654404575370) (lf 5460866824533992112136) (lf 128654404575370) (lf 128654404575370)) (node (lf 186922681647172) (lf 7305703377987562766374) (lf 186922681647172) (lf 186922681647172)) (lf 3490125)) (node (node (lf 112710479126669) (lf 900818886352961588) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098977826827436180) (lf 6789194527430081380360) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1859683) (lf 1008892084880637963)) (node (node (lf 954848892909928580) (lf 1008922871206674496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630279) (lf 7453376395475658784780) (lf 1630279) (lf 1630279)) (lf 15906726061) (lf 128649974513675)) (node (node (lf 123705863938193) (lf 9150566962934502342742) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713566560397) (lf 7453313350578433622038) (lf 112713566560397) (lf 112713566560397)) (lf 3260687) (lf 1117021359777448042))) (node (node (node (lf 10000343173) (lf 1026930672914726952) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 6124985639985762959368) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211594469526) (lf 7674737340853250474026) (lf 118211594469526) (lf 118211594469526)) (lf 3539291)) (node (node (lf 1187857) (lf 954862084565925940) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 891787499318853640) (lf 4362543145) (lf 4362543145)) (lf 195719848542244) (lf 125353654517800)) (node (node (lf 2214764553) (lf 119854284357696) (lf 2214764553) (lf 2214764553)) (node (lf 1646665) (lf 6789122476433113088020) (lf 1646665) (lf 1646665)) (lf 679987) (lf 1035937872303685643)) (node (node (lf 12013887651) (lf 1117021358502314090) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 7674566195271317061658) (lf 5436465227) (lf 5436465227)) (lf 3162407) (lf 9150359765465805717532))) (node (node (node (lf 1237127) (lf 1117018059967332392) (lf 1237127) (lf 1237127)) (node (lf 62125695688745) (lf 675614717204676616) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794139) (lf 936849883871707192) (lf 1794139) (lf 1794139)) (lf 3359083)) (node (node (lf 11879456905) (lf 126450682822714) (lf 11879456905) (lf 11879456905)) (node (lf 14161584323) (lf 666609716973174796) (lf 14161584323) (lf 14161584323)) (lf 1892579) (lf 98965106720820)) (node (node (lf 18143888236557) (lf 918844282663174216) (lf 18143888236557) (lf 18143888236557)) (node (lf 1712329) (lf 7674638249566820237332) (lf 1712329) (lf 1712329)) (lf 206716307161144) (lf 1117004867103031372)) (node (node (lf 810742502000967812) (lf 1103478675124649996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 62128917192777) (lf 6789140497428692369440) (lf 62128917192777) (lf 62128917192777)) (lf 3522861) (lf 9150485866255372320796)))) (node (node (node (node (lf 286739) (lf 1116987273641295912) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 1103492970520854566) (lf 31339370061861) (lf 31339370061861)) (node (lf 6107619411) (lf 7231916400593078714404) (lf 6107619411) (lf 6107619411)) (lf 3211591)) (node (node (lf 1269899) (lf 9150503889449974857772) (lf 1269899) (lf 1269899)) (node (lf 1387139475112869924) (lf 7674584199774221926408) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 53332690034775) (lf 3416479)) (node (node (lf 3557007381) (lf 1008916274136809536) (lf 3557007381) (lf 3557007381)) (node (lf 117111747322053) (lf 6789140486433576091660) (lf 117111747322053) (lf 117111747322053)) (lf 199018786078762) (lf 136348770959418)) (node (node (lf 6375612447) (lf 8412697198885266473044) (lf 6375612447) (lf 6375612447)) (node (lf 1679437) (lf 7674566193072293806102) (lf 1679437) (lf 1679437)) (lf 3211529) (lf 123154362925152))) (node (node (node (lf 1597603) (lf 112155286831144) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 6051162634893771505672) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916741) (lf 7674674288259443916838) (lf 14295916741) (lf 14295916741)) (lf 3260753)) (node (node (lf 6346382602072256233604) (lf 981883680853590068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515687) (lf 792708307516522504) (lf 1515687) (lf 1515687)) (lf 6913024067) (lf 98965106622504)) (node (node (lf 954862087519248516) (lf 116555749425216) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 98531217785703672605851654) (lf 7231799298206673846292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1067481769849749676) (lf 136348502523968)) (node (node (lf 15033704592) (lf 9150639020528540401750) (lf 15033704592) (lf 15033704592)) (node (lf 130306155323589) (lf 7453367393773962166294) (lf 130306155323589) (lf 130306155323589)) (lf 3277079) (lf 810733698323644444))) (node (node (node (lf 11074117765) (lf 954875276826345512) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 7305577260705321746440) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101255881) (lf 7305793455477668479024) (lf 15101255881) (lf 15101255881)) (lf 3277151)) (node (node (lf 5435957261) (lf 8412724202890844700724) (lf 5435957261) (lf 5435957261)) (node (lf 16644513972) (lf 5534689831825006821388) (lf 16644513972) (lf 16644513972)) (lf 15369789637) (lf 136348502523944)) (node (node (lf 1261038683465875464) (lf 123152819290176) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 44535120437257) (lf 720657310548230164) (lf 44535120437257) (lf 44535120437257)) (lf 1859795) (lf 1117002666804314123)) (node (node (lf 29140078370853) (lf 1103469878763061256) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989323) (lf 6494019610548032061466) (lf 6375989323) (lf 6375989323)) (lf 3309863) (lf 9150395794262824747036))) (node (node (node (lf 2751537157) (lf 136347495825448) (lf 2751537157) (lf 2751537157)) (node (lf 62126769446953) (lf 7231817306008113594376) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410684874907) (lf 7674755370644922777670) (lf 120410684874907) (lf 120410684874907)) (lf 3506539)) (node (node (lf 14027202705) (lf 109958679560250) (lf 14027202705) (lf 14027202705)) (node (lf 15235342531) (lf 7231799293808627335180) (lf 15235342531) (lf 15235342531)) (lf 1892519) (lf 954862082686615563)) (node (node (lf 1279039888305635340) (lf 963880278936961096) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1663051) (lf 7674674278363839266836) (lf 1663051) (lf 1663051)) (lf 1941725) (lf 1026937272333533268)) (node (node (lf 8412526040113556504708) (lf 1103478675661520916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553901350691461298487312) (lf 7231952427191074488352) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3391797) (lf 954848890426392604)))) (node (node (node (node (lf 1138821) (lf 954862082686615592) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218145828) (lf 1103490772168654896) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14295916691) (lf 792723700679311396) (lf 14295916691) (lf 14295916691)) (lf 3408201)) (node (node (lf 42334217805837) (lf 981879284283686956) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112755220) (lf 7305658325498614562824) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 12913153249393488019486) (lf 126452897726475)) (node (node (lf 99516339626131) (lf 109958679560256) (lf 99516339626131) (lf 99516339626131)) (node (lf 125907840311429) (lf 7453250294686092181516) (lf 125907840311429) (lf 125907840311429)) (lf 15906726059) (lf 117653516058635)) (node (node (lf 1318945) (lf 9150566961834990714964) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 7305649325995941199894) (lf 44535388872717) (lf 44535388872717)) (lf 3195149) (lf 1053967664244621323))) (node (node (node (lf 1409359877) (lf 123151745286184) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458404) (lf 7231754255613330292744) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14832803989) (lf 7674737338654227218470) (lf 14832803989) (lf 14832803989)) (lf 3424597)) (node (node (lf 385055) (lf 1053941275965259828) (lf 385055) (lf 385055)) (node (lf 1368215) (lf 7674674271766769500168) (lf 1368215) (lf 1368215)) (lf 15369789635) (lf 9328656424)) (node (node (lf 14429642899) (lf 1026938369496236096) (lf 14429642899) (lf 14429642899)) (node (lf 127008023060679) (lf 6051225691885624573972) (lf 127008023060679) (lf 127008023060679)) (lf 15705358542) (lf 918844280247222283)) (node (node (lf 2886000675) (lf 9150612001129799385178) (lf 2886000675) (lf 2886000675)) (node (lf 130305886822541) (lf 891795195900248086) (lf 130305886822541) (lf 130305886822541)) (lf 3244315) (lf 85769423487004))) (node (node (node (lf 13221798021) (lf 1117009263874179112) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 5903633718300100444168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711950549) (lf 7305793459875714990136) (lf 16711950549) (lf 16711950549)) (lf 3375461)) (node (node (lf 3288604689) (lf 1053941276368257076) (lf 3288604689) (lf 3288604689)) (node (lf 35737953509409) (lf 6124985642184786214924) (lf 35737953509409) (lf 35737953509409)) (lf 15906676933) (lf 918828887084204043)) (node (node (lf 85232590831888008332066826) (lf 1117018059967332416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13490512069) (lf 7305649324896429572116) (lf 13490512069) (lf 13490512069)) (lf 2040053) (lf 1008918473160097803)) (node (node (lf 88255274378863047984037892) (lf 1103483072902791176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712335) (lf 7231952423892539605018) (lf 1712335) (lf 1712335)) (lf 3522857) (lf 954848888547180572))) (node (node (node (lf 79791760605864921497911300) (lf 810742498443296812) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450156) (lf 6125039683181291503624) (lf 1450156) (lf 1450156)) (lf 990912328639266970) (lf 3457393)) (node (node (lf 1812127763) (lf 116555749425210) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 6051225687487578062860) (lf 1613893) (lf 1613893)) (lf 16711999717) (lf 1026919677798285323)) (node (node (lf 121506840682651) (lf 1008916275210747976) (lf 121506840682651) (lf 121506840682651)) (node (lf 99740291179273090748661770) (lf 7674728321559367811092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 991297) (lf 1117009263874179083)) (node (node (lf 88859811084653856798556166) (lf 1103483073842315286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085573321) (lf 7674728328156437577760) (lf 123709085573321) (lf 123709085573321)) (lf 3522869) (lf 1008892085954936860))))) (node (node (node (node (node (lf 90117) (lf 94562295316520) (lf 90117) (lf 90117)) (node (lf 126455045701766) (lf 1103478676735262756) (lf 126455045701766) (lf 126455045701766)) (node (lf 8265082710607389065360) (lf 6789149506826970382372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3350935)) (node (node (lf 109960827576454) (lf 954857684640202796) (lf 109960827576454) (lf 109960827576454)) (node (lf 1482931) (lf 7674566185375712411656) (lf 1482931) (lf 1482931)) (lf 14832853149) (lf 3375481)) (node (node (lf 10403111059) (lf 1117018059967332410) (lf 10403111059) (lf 10403111059)) (node (lf 55531042021381) (lf 7453178237092054122508) (lf 55531042021381) (lf 55531042021381)) (lf 16644882660) (lf 9060220986)) (node (node (lf 121506840682637) (lf 8043735291414593568844) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410282221763) (lf 936830092662407188) (lf 120410282221763) (lf 120410282221763)) (lf 3187075) (lf 1117010364392734806))) (node (node (node (lf 1335431) (lf 1035926877187244072) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1103490773510832196) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 7674737337554715590692) (lf 14698569875) (lf 14698569875)) (lf 3342667)) (node (node (lf 86321394720901) (lf 9150611975841031946284) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098979476296319140) (lf 7231889363602151653384) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101304993) (lf 963856091493089308)) (node (node (lf 117110136348821) (lf 1117004865827602496) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670170696942895236) (lf 7453313345080875483148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1062978719843958954) (lf 125351036977163)) (node (node (lf 53330676293661) (lf 9150639019429028773972) (lf 53330676293661) (lf 53330676293661)) (node (lf 121510062301387) (lf 7305703369191469744150) (lf 121510062301387) (lf 121510062301387)) (lf 3162383) (lf 1117019159478976523))) (node (node (node (lf 4630618117) (lf 136347495432232) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 5534689829625983565832) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134471) (lf 7305739408983605051434) (lf 14430134471) (lf 14430134471)) (lf 3440987)) (node (node (lf 1695883) (lf 900818889037381684) (lf 1695883) (lf 1695883)) (node (lf 3825639465) (lf 882780300064096264) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 117653515862027)) (node (node (lf 2214780937) (lf 1008926169741606976) (lf 2214780937) (lf 2214780937)) (node (lf 8486466154191170060422) (lf 6051252713483388846100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974899) (lf 1008916274136809483)) (node (node (lf 11476983971) (lf 1117015860944175200) (lf 11476983971) (lf 11476983971)) (node (lf 8707854107422429315212) (lf 7231844337501482516506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3522845) (lf 7822194192156302082076))) (node (node (node (lf 319495) (lf 1117012562409111592) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 7231799291609604079624) (lf 1450033) (lf 1450033)) (node (lf 136353804878024) (lf 7674737348549831868472) (lf 136353804878024) (lf 136353804878024)) (lf 3539301)) (node (node (lf 11879456909) (lf 117653516058682) (lf 11879456909) (lf 11879456909)) (node (lf 5033746499) (lf 7305577262904345001996) (lf 5033746499) (lf 5033746499)) (lf 56631493189671) (lf 1116987273641295879)) (node (node (lf 119857170497674) (lf 136347495825472) (lf 119857170497674) (lf 119857170497674)) (node (lf 1646789) (lf 6494019607249497178132) (lf 1646789) (lf 1646789)) (lf 8121147479) (lf 112159246647372)) (node (node (lf 125906229502117) (lf 134699301978120) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750395977) (lf 7674728324857902694426) (lf 53331750395977) (lf 53331750395977)) (lf 3375405) (lf 1116978477548437532)))) (node (node (node (node (lf 155659) (lf 963864884028997672) (lf 155659) (lf 155659)) (node (lf 31339370061863) (lf 1103483074916057126) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 7453250307880231714852) (lf 1728595) (lf 1728595)) (lf 3227973)) (node (node (lf 352267) (lf 94565516705836) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 6493992579054663139336) (lf 1466515) (lf 1466515)) (lf 14832804045) (lf 3539321)) (node (node (lf 14161240211) (lf 954873077803057216) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 7231844329804901122060) (lf 117111747289283) (lf 117111747289283)) (lf 16644866248) (lf 128652189450298)) (node (node (lf 990878240020267148) (lf 9150639015030982262860) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634004080183119200394) (lf 6789122477532624715798) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3482023) (lf 1026943867054456843))) (node (node (node (lf 1597579) (lf 7516667944) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 5534653800828964536328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 186922681647124) (lf 7231952430489609371686) (lf 186922681647124) (lf 186922681647124)) (lf 3178833)) (node (node (lf 112711552868493) (lf 918833285130879028) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098979476296204436) (lf 7231916385199915925512) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6913040483) (lf 1035913683047514123)) (node (node (lf 954862087519248530) (lf 1026937269984591936) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 56630151028807) (lf 909804096851623948) (lf 56630151028807) (lf 56630151028807)) (lf 15906676941) (lf 9060614208)) (node (node (lf 10805805200) (lf 1008923971792142422) (lf 10805805200) (lf 10805805200)) (node (lf 121509793849485) (lf 7674674279463350894614) (lf 121509793849485) (lf 121509793849485)) (lf 3293455) (lf 136348502524016))) (node (node (node (lf 11074084997) (lf 1053952271081603112) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 6493920521460625080328) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101255893) (lf 7231952435987167510576) (lf 15101255893) (lf 15101255893)) (lf 3162463)) (node (node (lf 1140957193) (lf 9150539922645040398388) (lf 1140957193) (lf 1140957193)) (node (lf 8120705081) (lf 7674755336560062316552) (lf 8120705081) (lf 8120705081)) (lf 1603336999258325028) (lf 9060614184)) (node (node (lf 3825475605) (lf 1117012562409111616) (lf 3825475605) (lf 3825475605)) (node (lf 44535120453701) (lf 7231844334202947633172) (lf 44535120453701) (lf 44535120453701)) (lf 1666396739890462770) (lf 1053952271081603083)) (node (node (lf 15235113123) (lf 1103458883646619656) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 6272631660065350516762) (lf 5436465223) (lf 5436465223)) (lf 3211559) (lf 810733699129049116))) (node (node (node (lf 1368199) (lf 126451354222632) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 5903651732698609958920) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 7674737355146901635140) (lf 52232909840411) (lf 52232909840411)) (lf 3391851)) (node (node (lf 14026940553) (lf 7516717114) (lf 14026940553) (lf 14026940553)) (node (lf 15235326147) (lf 6051207673089068548108) (lf 15235326147) (lf 15235326147)) (lf 15504007367) (lf 98960341893131)) (node (node (lf 15944730714125) (lf 8043735289215570313288) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399305) (lf 7231952420594004721684) (lf 14027399305) (lf 14027399305)) (lf 2039993) (lf 963886874261880843)) (node (node (lf 1026919682631049378) (lf 1103483073171226636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62127843385361) (lf 6494001599448057430048) (lf 62127843385361) (lf 62127843385361)) (lf 3244337) (lf 8265060165114212745244)))) (node (node (node (node (lf 548899) (lf 98960341893160) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 1103496269055787046) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 7305703376888051138596) (lf 14430150867) (lf 14430150867)) (lf 3227975)) (node (node (lf 1400971) (lf 954857686519414828) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869908) (lf 6494001586253917896712) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 53332690001951) (lf 3383707)) (node (node (lf 5704491029) (lf 1026930672914726976) (lf 5704491029) (lf 5704491029)) (node (lf 125907840344261) (lf 7453223273088327909388) (lf 125907840344261) (lf 125907840344261)) (lf 199018785882154) (lf 109960223064128)) (node (node (lf 2080595991) (lf 8486484175180238897236) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 6272631657866327261206) (lf 44535388921925) (lf 44535388921925)) (lf 3227913) (lf 123152819290123))) (node (node (node (lf 7158066364012550996100) (lf 116553870213160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 6272523563778688778248) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916693) (lf 828753597209968678) (lf 14295916693) (lf 14295916693)) (lf 3342673)) (node (node (lf 7526974222789667537028) (lf 1008905279020466228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515671) (lf 7231952413996934955016) (lf 1515671) (lf 1515671)) (lf 6913024035) (lf 98959536488459)) (node (node (lf 1237015) (lf 1117009263874179136) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768226848774) (lf 7305586274501646270484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1925351) (lf 136347495432203)) (node (node (lf 1335331) (lf 1117010363386036310) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 7674728322658879438870) (lf 114912724033677) (lf 114912724033677)) (lf 3408153) (lf 85766202261532))) (node (node (node (lf 13221601413) (lf 1026932871938015272) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 7453151213295266594824) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950551) (lf 7453367408067613327408) (lf 16711950551) (lf 16711950551)) (lf 3318163)) (node (node (lf 2214731785) (lf 1008905280094470196) (lf 2214731785) (lf 2214731785)) (node (lf 172627285393450) (lf 5682263784414951669772) (lf 172627285393450) (lf 172627285393450)) (lf 15369789605) (lf 810742494416699403)) (node (node (lf 1261038684136964104) (lf 1117015860944044096) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 1477224663142154308) (lf 6272631656766815633428) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1859763) (lf 954875280248963148)) (node (node (lf 55528357437477) (lf 1103472077786349576) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 6789167515727921758234) (lf 6375989319) (lf 6375989319)) (lf 3326247) (lf 85769423634460))) (node (node (node (lf 4899020805) (lf 810742495222071340) (lf 4899020805) (lf 4899020805)) (node (lf 91880723694654925561987088) (lf 7305604282303086018568) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960977617098) (lf 909835982688829510) (lf 120960977617098) (lf 120960977617098)) (lf 3539307)) (node (node (lf 7674638256168252833928) (lf 112157702848570) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 14161633475) (lf 7305586270103599759372) (lf 14161633475) (lf 14161633475)) (lf 15503777959) (lf 954862086377865268)) (node (node (lf 1279038238836817932) (lf 8486484168583169130568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 58829979623499) (lf 828743701605318676) (lf 58829979623499) (lf 58829979623499)) (lf 16376496348) (lf 1035944469373550603)) (node (node (lf 1026919682631049348) (lf 1103483073708097556) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 101553901350691461298454544) (lf 7305739403486046912544) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3424565) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204357) (lf 963869282075574312) (lf 1204357) (lf 1204357)) (node (lf 10920688686960707141640) (lf 1103496269726875696) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14698602707) (lf 7231952429390097743908) (lf 14698602707) (lf 14698602707)) (lf 3457353)) (node (node (lf 80999653353768227677749252) (lf 9150566939844758159404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 7674593206973476683784) (lf 101716973740197) (lf 101716973740197)) (lf 1843297) (lf 774704907143184412)) (node (node (lf 117108525670547) (lf 1117002666804314176) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182341) (lf 6789194529629104635916) (lf 125908377182341) (lf 125908377182341)) (lf 130307900137643) (lf 119852807749643)) (node (node (lf 2214846493) (lf 1008922872280514644) (lf 2214846493) (lf 2214846493)) (node (lf 1495239061920104516) (lf 6789149499130388987926) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3244301) (lf 125351842578443))) (node (node (node (lf 2483101701) (lf 125351036977192) (lf 2483101701) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 7305541231908302716936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295802005) (lf 6789194546121779052586) (lf 14295802005) (lf 14295802005)) (lf 3473749)) (node (node (lf 81605370723245044590002182) (lf 98963563216948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101167016493206) (lf 828737104535552008) (lf 101167016493206) (lf 101167016493206)) (lf 15369789603) (lf 109960223064104)) (node (node (lf 117657878806662) (lf 1035945568885194816) (lf 117657878806662) (lf 117657878806662)) (node (lf 127007486173379) (lf 6789095454835348815892) (lf 127007486173379) (lf 127007486173379)) (lf 7583965233) (lf 918844284475113544)) (node (node (lf 11208532131) (lf 9150639022727563657306) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 7674755344256643710998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3277083) (lf 1116978477548240924))) (node (node (node (lf 7231862348606289805445) (lf 981902372551442472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693858444) (lf 6051207670890045292552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711852233) (lf 7453367412465659838520) (lf 16711852233) (lf 16711852233)) (lf 3391845)) (node (node (lf 5436088337) (lf 1116991671688364084) (lf 5436088337) (lf 5436088337)) (node (lf 1441187618644951072) (lf 6272559594774731063308) (lf 1441187618644951072) (lf 1441187618644951072)) (lf 15906676901) (lf 918828891312324652)) (node (node (lf 120407060603027) (lf 126451354222656) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027399367) (lf 7674584206371291693076) (lf 14027399367) (lf 14027399367)) (lf 2007269) (lf 1026932874287022156)) (node (node (lf 99517413499043) (lf 1103489669972656136) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893198023) (lf 7305739400187512029210) (lf 13893198023) (lf 13893198023)) (lf 3162411) (lf 963856087936139292))) (node (node (node (lf 79174032212100) (lf 9150395803058917769260) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879678096) (lf 6493974564656153624584) (lf 11879678096) (lf 11879678096)) (lf 120410617757850) (lf 3482023)) (node (node (lf 10134659219) (lf 117655261069370) (lf 10134659219) (lf 10134659219)) (node (lf 46734412161093) (lf 6272586616372495335436) (lf 46734412161093) (lf 46734412161093)) (lf 15504023753) (lf 1026919680415924276)) (node (node (lf 86322065875085) (lf 1026930673720262728) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 7453376399873705295892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 925793) (lf 981902375571374166)) (node (node (lf 10847144904496058220550) (lf 1103489670912180246) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 123709085556937) (lf 882793494203629600) (lf 123709085556937) (lf 123709085556937)) (lf 3359035) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 286725) (lf 900814488306286632) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1103490771363348516) (lf 26940786663461) (lf 26940786663461)) (node (lf 941365585509941392) (lf 7305658340891777351716) (lf 941365585509941392) (lf 941365585509941392)) (lf 3408193)) (node (node (lf 1138699) (lf 963864884029161516) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 720650713478463496) (lf 12148170915) (lf 12148170915)) (lf 15101305045) (lf 3408249)) (node (node (lf 12013723795) (lf 1117021358502264890) (lf 12013723795) (lf 12013723795)) (node (lf 97926090784102505085681668) (lf 7674539165976971395084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15436906696) (lf 4295442443)) (node (node (lf 720662262378037388) (lf 954875278705459276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314784459) (lf 6272586621870053474326) (lf 129207314784459) (lf 129207314784459)) (lf 3195139) (lf 1008926169741606923))) (node (node (node (lf 1597575) (lf 98963563118632) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1103496271069052996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 6789167522324991524902) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3375437)) (node (node (lf 95117487743109) (lf 1116987273641852972) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098979476296319124) (lf 7305676339897124077576) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15101206689) (lf 981870486713761803)) (node (node (lf 117110136283269) (lf 963886874261880896) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412670172895966150788) (lf 7674674273965792755724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726117) (lf 125353654517824)) (node (node (lf 6510092321) (lf 1117009263874408532) (lf 6510092321) (lf 6510092321)) (node (lf 130306155323595) (lf 7231952421693516349462) (lf 130306155323595) (lf 130306155323595)) (lf 3211535) (lf 128650377510923))) (node (node (node (lf 2483200005) (lf 918844280247222312) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 5682263782215928414216) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134423) (lf 7674674290458467172394) (lf 14430134423) (lf 14430134423)) (lf 3473755)) (node (node (lf 1695879) (lf 918833287546896436) (lf 1695879) (lf 1695879)) (node (lf 66524279119913) (lf 7453376393276635529224) (lf 66524279119913) (lf 66524279119913)) (lf 1876069) (lf 123154362794024)) (node (node (lf 3825475607) (lf 1026940568519524416) (lf 3825475607) (lf 3825475607)) (node (lf 8486466157489772093574) (lf 6125039689778361270292) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811091) (lf 1026930675263766600)) (node (node (lf 12013854883) (lf 1117018059967430756) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898083468) (lf 7305631313796454940698) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3277089) (lf 8264916049926136627228))) (node (node (node (lf 581639) (lf 1026943867054456872) (lf 581639) (lf 581639)) (node (lf 26941189365801) (lf 7305586267904576503816) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354475983048) (lf 891813887597920312) (lf 136354475983048) (lf 136354475983048)) (lf 3359079)) (node (node (lf 14026940557) (lf 123151745286202) (lf 14026940557) (lf 14026940557)) (node (lf 13356277955) (lf 7453151215494289850380) (lf 13356277955) (lf 13356277955)) (lf 1612353544697692230) (lf 1116987273641295883)) (node (node (lf 1286173) (lf 7822338331533634011208) (lf 1286173) (lf 1286173)) (node (lf 13490495625) (lf 6789194534027151147028) (lf 13490495625) (lf 13490495625)) (lf 7986798679) (lf 112157702848523)) (node (node (lf 125905692565637) (lf 1103463281961631756) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843418185) (lf 6125057710773940551712) (lf 62127843418185) (lf 62127843418185)) (lf 3440941) (lf 8265042150715703230492)))) (node (node (node (node (lf 286731) (lf 1008900880973791272) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 1103489671985922086) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 7674611236765148987428) (lf 5839167571) (lf 5839167571)) (lf 3342661)) (node (node (lf 614411) (lf 1116987273641459756) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 6789140484234552836104) (lf 1482805) (lf 1482805)) (lf 14832803997) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 963880277192015936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311491) (lf 7305631306099873546252) (lf 125907840311491) (lf 125907840311491)) (lf 1925227) (lf 7516667915)) (node (node (lf 990879889489035404) (lf 1117004865827897420) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8634058124478226456714) (lf 7231844335302459260950) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3514795) (lf 1035951066443415563))) (node (node (node (lf 1335443) (lf 136347495383080) (lf 1335443) (lf 1335443)) (node (lf 128654337392778) (lf 5682227753418909384712) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531270608053633044) (lf 7305739406784581795878) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211601)) (node (node (lf 112710479093893) (lf 954862082686713908) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515699) (lf 7305703361494888349704) (lf 1515699) (lf 1515699)) (lf 7181475939) (lf 1116978478823964700)) (node (node (lf 954862087049461892) (lf 1035944469373550656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 56630687899719) (lf 5903633724897170210836) (lf 56630687899719) (lf 56630687899719)) (lf 15906676909) (lf 7516717067)) (node (node (lf 123156108116112) (lf 9150593984532266614870) (lf 123156108116112) (lf 123156108116112)) (node (lf 130305886871693) (lf 828744801116946454) (lf 130305886871693) (lf 130305886871693)) (lf 3326223) (lf 136347495825419))) (node (node (node (lf 13221568645) (lf 109958679560232) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 6789068426640514777096) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150857) (lf 7305739412282139934768) (lf 14430150857) (lf 14430150857)) (lf 3211615)) (node (node (lf 2214731789) (lf 8043744285419708792884) (lf 2214731789) (lf 2214731789)) (node (lf 8120639529) (lf 909801897828368392) (lf 8120639529) (lf 8120639529)) (lf 195719848296484) (lf 7516520459)) (node (node (lf 3825377289) (lf 1026943867054456896) (lf 3825377289) (lf 3825377289)) (node (lf 40136939708425) (lf 7305631310497920057364) (lf 40136939708425) (lf 40136939708425)) (lf 2007267) (lf 109960223391816)) (node (node (lf 8338730055520019054755) (lf 1103463281693196296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 6493992588950267789338) (lf 6376005711) (lf 6376005711)) (lf 3227943) (lf 8043591149838238384156))) (node (node (node (lf 1630343) (lf 128650377510952) (lf 1630343) (lf 1630343)) (node (lf 62125695672361) (lf 6272586614173472079880) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275482) (lf 891820484667686980) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3441003)) (node (node (lf 11879587985) (lf 136347495432250) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 6272568601973985820684) (lf 13624729795) (lf 13624729795)) (lf 15504007335) (lf 900818886352863243)) (node (node (lf 18143888187405) (lf 8486457146985404858440) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399305) (lf 7305739396888977145876) (lf 14027399305) (lf 14027399305)) (lf 2007277) (lf 981901273039798283)) (node (node (lf 1026915284114751620) (lf 1103490769752735756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 101553310987325458780586000) (lf 6789149504627947126816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3309873) (lf 8412634117704157593628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900818886352863272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1103478677137915946) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698586323) (lf 7453277329477995986980) (lf 14698586323) (lf 14698586323)) (lf 3293511)) (node (node (lf 1663115) (lf 9150539918246993887276) (lf 1663115) (lf 1663115)) (node (lf 11363446580124630417428) (lf 6789149491433807593480) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 105784551419033653416149022) (lf 9060024331)) (node (node (lf 5704687637) (lf 1035937872303685696) (lf 5704687637) (lf 5704687637)) (node (lf 125908377247941) (lf 6789149493632830849036) (lf 125908377247941) (lf 125908377247941)) (lf 1630361895557480490) (lf 109960491499584)) (node (node (lf 6375596059) (lf 8634058127770183745620) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 6493992586751244533782) (lf 44535388921869) (lf 44535388921869)) (lf 3326217) (lf 1117015861950873696))) (node (node (node (lf 1089541) (lf 117653516058664) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 6493884492663606050824) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 7305793449980110340134) (lf 117112149942421) (lf 117112149942421)) (lf 3375445)) (node (node (lf 7527046280383705464964) (lf 1026919677798383668) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466535) (lf 7305739390291907379208) (lf 1466535) (lf 1466535)) (lf 15504023779) (lf 98965375057960)) (node (node (lf 5838725143) (lf 981902372551442496) (lf 5838725143) (lf 5838725143)) (node (lf 98531217821735768159698950) (lf 7674521155976508391444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1925327) (lf 136348770959424)) (node (node (lf 2617548835) (lf 1008926170815397978) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323533) (lf 882787996645490710) (lf 130306155323533) (lf 130306155323533)) (lf 3490073) (lf 954848888546983964))) (node (node (node (lf 11074183301) (lf 1026937269984591912) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 7674512142180183867400) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711868617) (lf 7674728336952530599984) (lf 16711868617) (lf 16711868617)) (lf 3342687)) (node (node (lf 3288473609) (lf 1026919678603984948) (lf 3288473609) (lf 3288473609)) (node (lf 172627285393434) (lf 5903624713299868942348) (lf 172627285393434) (lf 172627285393434)) (lf 130307497681061) (lf 94562295316491)) (node (node (lf 1269787) (lf 1053967664244621376) (lf 1269787) (lf 1269787)) (node (lf 1477224663142137864) (lf 6493992585651732906004) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1728691) (lf 954875276826345483)) (node (node (lf 55528894308389) (lf 1103473177297993736) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448523) (lf 7453250302382673575962) (lf 14027448523) (lf 14027448523)) (lf 3408169) (lf 1116978477548388380))) (node (node (node (lf 4899086345) (lf 7822230229749414133804) (lf 4899086345) (lf 4899086345)) (node (lf 91882494582086001678942224) (lf 7674539163777948139528) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120960977617050) (lf 936857580453101638) (lf 120960977617050) (lf 120960977617050)) (lf 3285391)) (node (node (lf 1204243) (lf 1117004865827602490) (lf 1204243) (lf 1204243)) (node (lf 15235375299) (lf 7453160222693544607756) (lf 15235375299) (lf 15235375299)) (lf 15504007367) (lf 981883680853491723)) (node (node (lf 88521223397525) (lf 981894677446475848) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979639883) (lf 7305793440084505690132) (lf 58829979639883) (lf 58829979639883)) (lf 991345) (lf 1053958868151468043)) (node (node (lf 1368103) (lf 1103489670777962516) (lf 1368103) (lf 1368103)) (node (lf 114912858317001) (lf 7674674284960909033504) (lf 114912858317001) (lf 114912858317001)) (lf 3473717) (lf 981870488190664732)))) (node (node (node (node (lf 1335429) (lf 981883680853491752) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218129416) (lf 1103489673193881656) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14430134467) (lf 7305739405685070168100) (lf 14430134467) (lf 14430134467)) (lf 3162443)) (node (node (lf 81000833945388945089052676) (lf 8412724198492798189612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 747672311242735624) (lf 101716973740181) (lf 101716973740181)) (lf 6510338129) (lf 810733698323546123)) (node (node (lf 117110136283283) (lf 954875276826345536) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412670172896167502018) (lf 7453277316283856453644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15772442827) (lf 123154362794048)) (node (node (lf 2214830097) (lf 9150593983432754987092) (lf 2214830097) (lf 2214830097)) (node (lf 1495239061920104460) (lf 7305658333195195957270) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260685) (lf 1117018059967332363))) (node (node (node (lf 4630585349) (lf 126450682822696) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458380) (lf 7453115184498247565320) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 9003002017000365523092) (lf 7231916403891613597738) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490133)) (node (node (lf 1187979) (lf 1116991671687970868) (lf 1187979) (lf 1187979)) (node (lf 1515577) (lf 7305793433487435923464) (lf 1515577) (lf 1515577)) (lf 15772475619) (lf 109955994943499)) (node (node (lf 2214780949) (lf 1053959967663112256) (lf 2214780949) (lf 2214780949)) (node (lf 127008023044291) (lf 7231817312605183361044) (lf 127008023044291) (lf 127008023044291)) (lf 202317723467824) (lf 954873077803057163)) (node (node (lf 11476967587) (lf 1117012562409291866) (lf 11476967587) (lf 11476967587)) (node (lf 8117504253868195217548) (lf 6051252716781923729434) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3375389) (lf 6641602571436743295004))) (node (node (node (lf 1105927) (lf 117655261069352) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 6124994647185017716744) (lf 3288719403) (lf 3288719403)) (node (lf 16711950537) (lf 7674728341350577111096) (lf 16711950537) (lf 16711950537)) (lf 3424613)) (node (node (lf 5436219409) (lf 109955995140154) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 6493920523659648335884) (lf 1597507) (lf 1597507)) (lf 15369543845) (lf 1026915279751708683)) (node (node (lf 85772310036618) (lf 1117019159478976576) (lf 85772310036618) (lf 85772310036618)) (node (lf 1646791) (lf 6789149498030877360148) (lf 1646791) (lf 1646791)) (lf 2007253) (lf 1026932871938015243)) (node (node (lf 125905692565667) (lf 1103490769484300296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695947) (lf 7453313352777456877594) (lf 1695947) (lf 1695947)) (lf 3195179) (lf 1026906483658850332))) (node (node (node (lf 900799099506311300) (lf 94565516656684) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450128) (lf 6789122469836043321352) (lf 1450128) (lf 1450128)) (lf 15101305051) (lf 3359091)) (node (node (lf 10403094675) (lf 119854284357690) (lf 10403094675) (lf 10403094675)) (node (lf 55530505183301) (lf 6789095450437302304780) (lf 55530505183301) (lf 55530505183301)) (lf 16711999689) (lf 1053941275965161483)) (node (node (lf 121506572230797) (lf 1035937872975020104) (lf 121506572230797) (lf 121506572230797)) (node (lf 113813212455107) (lf 7674737328758622568468) (lf 113813212455107) (lf 113813212455107)) (lf 925761) (lf 1008923970718318603)) (node (node (lf 10847144907794660253702) (lf 1103483074513403936) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 123709085556881) (lf 7674737335355692335136) (lf 123709085556881) (lf 123709085556881)) (lf 3473723) (lf 9150638988642703196188))))) (node (node (node (node (node (lf 548869) (lf 918828887084204072) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 1103496268921569316) (lf 31338833174565) (lf 31338833174565)) (node (lf 1008921229322158224) (lf 6789167521225479897124) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3547567)) (node (node (lf 106507) (lf 1008900880973955116) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 6125057697579801018376) (lf 12148170899) (lf 12148170899)) (lf 15101305037) (lf 3449251)) (node (node (lf 14161207443) (lf 136347495825466) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 6051252709085342334988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136354878750920) (lf 116553870163979)) (node (node (lf 990879889489084564) (lf 981896876469731404) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314768067) (lf 6789095455934860443670) (lf 129207314768067) (lf 129207314768067)) (lf 3318163) (lf 1035947767908483083))) (node (node (node (lf 1204363) (lf 1116991671687872552) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 1103496271203270726) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 6789194543922755797030) (lf 1744981) (lf 1744981)) (lf 3457357)) (node (node (lf 95118293082253) (lf 98963563167796) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002839869819446395028) (lf 765686709752250376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123709823778976) (lf 1008892087498440732)) (node (node (lf 810733704834072708) (lf 981901273039798336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412670172896167501956) (lf 7305793435686459179020) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15906726093) (lf 126452897726528)) (node (node (lf 87046201075363972919820304) (lf 981902374027870294) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 130305886871749) (lf 7305739397988488773654) (lf 130305886871749) (lf 130305886871749)) (lf 3244303) (lf 1117021358502264843))) (node (node (node (lf 9463472261) (lf 954873077803057192) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 5903624711100845686792) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430036119) (lf 7305793452179133595690) (lf 14430036119) (lf 14430036119)) (lf 3490139)) (node (node (lf 113259362467974) (lf 9150503893848021368884) (lf 113259362467974) (lf 113259362467974)) (node (lf 8120639541) (lf 7674737322161552801800) (lf 8120639541) (lf 8120639541)) (lf 195719848542276) (lf 125351036780555)) (node (node (lf 3825393673) (lf 1035947767908483136) (lf 3825393673) (lf 3825393673)) (node (lf 8486466157489704943750) (lf 6493974571253223391252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 811059) (lf 1026930672914726923)) (node (node (lf 15235080355) (lf 1117019159479058534) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 7453205266386399789082) (lf 1695823) (lf 1695823)) (lf 3178789) (lf 8412490002516081475612))) (node (node (node (lf 1122439) (lf 123152819290152) (lf 1122439) (lf 1122439)) (node (lf 35737416622125) (lf 7674521149379438624776) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354475966664) (lf 7674755362948341383224) (lf 136354475966664) (lf 136354475966664)) (lf 3408231)) (node (node (lf 10805715081) (lf 125351036977210) (lf 10805715081) (lf 10805715081)) (node (lf 13624713411) (lf 7674512144379207122956) (lf 13624713411) (lf 13624713411)) (lf 1612353544697692198) (lf 1116987274916986924)) (node (node (lf 18143888236565) (lf 8043699260418551283784) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495625) (lf 7305703368091958116372) (lf 13490495625) (lf 13490495625)) (lf 2039929) (lf 1117004865827602443)) (node (node (lf 125906229436549) (lf 1103473177566429196) (lf 125906229436549) (lf 125906229436549)) (node (lf 62128917192781) (lf 6493992592248802672672) (lf 62128917192781) (lf 62128917192781)) (lf 3457325) (lf 900805694897848348)))) (node (node (node (node (lf 548875) (lf 94565516541992) (lf 548875) (lf 548875)) (node (lf 31338833174537) (lf 1103490771497566246) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107603027) (lf 6789194542823244169252) (lf 6107603027) (lf 6107603027)) (lf 3162439)) (node (node (lf 1155211) (lf 900814490990870572) (lf 1155211) (lf 1155211)) (node (lf 31339638579237) (lf 7231862342004387381256) (lf 31339638579237) (lf 31339638579237)) (lf 14832738461) (lf 3219847)) (node (node (lf 1220629) (lf 981894675969933376) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 7674566187574735667212) (lf 125908377182403) (lf 125908377182403)) (lf 199018786078794) (lf 9329049658)) (node (node (lf 2214846487) (lf 9150548947436481200212) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 7305631311597431685142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3178761) (lf 1053965465221333003))) (node (node (node (lf 1597587) (lf 109955995140136) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 5903588682303826657288) (lf 1417261) (lf 1417261)) (node (lf 186922681532436) (lf 7453313359374526644262) (lf 186922681532436) (lf 186922681532436)) (lf 3244369)) (node (node (lf 112711552966797) (lf 963869282075672628) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606359) (lf 7674638242969750470664) (lf 12416606359) (lf 12416606359)) (lf 7181492323) (lf 94560953106443)) (node (node (lf 7822230220957683957892) (lf 1053958868151468096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 98530627489893313900199942) (lf 6789077440436839301140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906480301) (lf 9329049664)) (node (node (lf 15033704604) (lf 1035945569556414550) (lf 15033704604) (lf 15033704604)) (node (lf 121510062301381) (lf 7305793441184017317910) (lf 121510062301381) (lf 121510062301381)) (lf 3227927) (lf 136348770959472))) (node (node (node (lf 10000375941) (lf 1117002666804314152) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 7231790284410349322248) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711868629) (lf 7674674293757002055728) (lf 16711868629) (lf 16711868629)) (lf 3244383)) (node (node (lf 3288473613) (lf 981883682330198068) (lf 3288473613) (lf 3288473613)) (node (lf 16711622837) (lf 936823495592640520) (lf 16711622837) (lf 16711622837)) (lf 15906676963) (lf 9329049640)) (node (node (lf 3825475593) (lf 1053965465221333056) (lf 3825475593) (lf 3825475593)) (node (lf 44535120453641) (lf 7674566191972782178324) (lf 44535120453641) (lf 44535120453641)) (lf 2007251) (lf 109958679560203)) (node (node (lf 1351717) (lf 1103464381204840456) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 6789149501329412243482) (lf 5302214727) (lf 5302214727)) (lf 3260711) (lf 810733702350274588))) (node (node (node (lf 1122313) (lf 1117021358502264872) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 6789095448238279049224) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558295504352788506) (lf 936856480941473860) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457387)) (node (node (lf 14027071633) (lf 1035937872303685690) (lf 14027071633) (lf 14027071633)) (node (lf 14161600707) (lf 6493929530858903093260) (lf 14161600707) (lf 14161600707)) (lf 1892551) (lf 918833285130780683)) (node (node (lf 1279039888305635348) (lf 954873079682203720) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1646729) (lf 7453313349478921994260) (lf 1646729) (lf 1646729)) (lf 2007261) (lf 1008922871206674443)) (node (node (lf 1026919682161262724) (lf 1103496267310956556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 101553901283135817486237712) (lf 7305658338692754096160) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3375413) (lf 918820093407363100)))) (node (node (node (node (lf 1106053) (lf 918833285130780712) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 1103489672657010736) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295916739) (lf 7674638258362913259556) (lf 14295916739) (lf 14295916739)) (lf 3342663)) (node (node (lf 1155085) (lf 963864885774172204) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 7231871349203642138632) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 12913153249393756454942) (lf 117656804573195)) (node (node (lf 46732801187861) (lf 1053952271081603136) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289221) (lf 6789167508031340363788) (lf 117111747289221) (lf 117111747289221)) (lf 15906726091) (lf 116553870213131)) (node (node (lf 6375596055) (lf 981901274516242516) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 6789140491931134230550) (lf 42336231399437) (lf 42336231399437)) (lf 3178765) (lf 1117015860944044043))) (node (node (node (lf 872488965) (lf 119852807749672) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 6789032397843495747592) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 7674728331454972461094) (lf 14832804037) (lf 14832804037)) (lf 3391829)) (node (node (lf 7527046286980775231620) (lf 1035926877187342388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466519) (lf 7453313342881852227592) (lf 1466519) (lf 1466519)) (lf 15772459235) (lf 9060220968)) (node (node (lf 10256777031044682629126) (lf 1008923970718318656) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 127007486189767) (lf 675621314274443284) (lf 127007486189767) (lf 127007486189767)) (lf 1892559) (lf 918844284206678088)) (node (node (lf 2885984291) (lf 1026940569324912730) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 7674737329858134196246) (lf 121509793800333) (lf 121509793800333)) (lf 3522841) (lf 1008892084880736284))) (node (node (node (lf 13221666949) (lf 116555749425192) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 666607517949919240) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101239497) (lf 7674737344151785357360) (lf 15101239497) (lf 15101239497)) (lf 3514795)) (node (node (lf 5435957257) (lf 9150611980239078457396) (lf 5435957257) (lf 5435957257)) (node (lf 1414162721943142426) (lf 6051198665889813790732) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 125909316706469) (lf 900814488306286603)) (node (node (lf 50031738724379) (lf 125351842578496) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490512069) (lf 6789140490831622602772) (lf 13490512069) (lf 13490512069)) (lf 134155586912434) (lf 963882479503720524)) (node (node (lf 55528894341157) (lf 1103478674856214536) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 7453277323980437848090) (lf 14027448519) (lf 14027448519)) (lf 3457321) (lf 900805692213428252))) (node (node (node (lf 4899282953) (lf 8264952087519248678956) (lf 4899282953) (lf 4899282953)) (node (lf 11879678096) (lf 6051252706886319079432) (lf 11879678096) (lf 11879678096)) (node (lf 120960977551514) (lf 936859779476357194) (lf 120960977551514) (lf 120960977551514)) (lf 3408241)) (node (node (lf 1543675923) (lf 981901273039798330) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 7674521151578461880332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127008828350631) (lf 1008905279020367883)) (node (node (lf 88521223397517) (lf 8486511190180933402696) (lf 88521223397517) (lf 88521223397517)) (node (lf 99739700883462732043010058) (lf 7453367392674450538516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 991329) (lf 116555749425163)) (node (node (lf 10846892702916925472774) (lf 1103496267847827476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 123709085573325) (lf 7305793446681575456800) (lf 123709085573325) (lf 123709085573325)) (lf 3506485) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597573) (lf 1008905279020367912) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1103490772705525816) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 7674674287159932289060) (lf 14430134419) (lf 14430134419)) (lf 3195211)) (node (node (lf 81000834017446539126980612) (lf 1008900882047959084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 6494019600652427411464) (lf 99517816152213) (lf 99517816152213)) (lf 53332689952801) (lf 85766202163211)) (node (node (lf 99516339626117) (lf 963882476215304256) (lf 99516339626117) (lf 99516339626117)) (node (lf 7822338331541218279556) (lf 7231952416195958210572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772442795) (lf 123151745286155)) (node (node (lf 4362346525) (lf 1026937270790029396) (lf 4362346525) (lf 4362346525)) (node (lf 1495237412451287052) (lf 6494019608349008805910) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3293453) (lf 1053968763756265483))) (node (node (node (lf 1409392645) (lf 128649974513704) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 7674476113383164837896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 7674638261661448142890) (lf 1761367) (lf 1761367)) (lf 3539285)) (node (node (lf 1187975) (lf 7527172400960118521908) (lf 1187975) (lf 1187975)) (node (lf 35737953542185) (lf 7453367386077380771848) (lf 35737953542185) (lf 35737953542185)) (lf 15504007363) (lf 112155286634507)) (node (node (lf 1543675913) (lf 117655261069376) (lf 1543675913) (lf 1543675913)) (node (lf 7896134315035445444742) (lf 7305604288900155785236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974947) (lf 963880277192015879)) (node (node (lf 12013838499) (lf 1026943867859796064) (lf 12013838499) (lf 12013838499)) (node (lf 8707800064226900869260) (lf 6272613645666841002010) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3440925) (lf 774704902110019612))) (node (node (node (lf 73735) (lf 1008926169741606952) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 6493929528659879837704) (lf 3288719399) (lf 3288719399)) (node (lf 123159665344712) (lf 882806688343162936) (lf 123159665344712) (lf 123159665344712)) (lf 3457381)) (node (node (lf 9731940489) (lf 112155286831162) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 6789068428839538032652) (lf 4765294659) (lf 4765294659)) (lf 9003074083391570215076) (lf 1053936877918584843)) (node (node (lf 119857237680266) (lf 128650377510976) (lf 119857237680266) (lf 119857237680266)) (node (lf 13490512009) (lf 7305658332095684329492) (lf 13490512009) (lf 13490512009)) (lf 2007221) (lf 1035940071326973963)) (node (node (lf 125906229436579) (lf 1103492968507588616) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695943) (lf 7674674281662374150170) (lf 1695943) (lf 1695943)) (lf 3244331) (lf 1053928081825726492))) (node (node (node (lf 900799099506311300) (lf 1116987273641410604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 7231844327605877866504) (lf 1466419) (lf 1466419)) (lf 14832853205) (lf 3391859)) (node (node (lf 12013707411) (lf 123152819290170) (lf 12013707411) (lf 12013707411)) (node (lf 55531042054213) (lf 7231817308207136849932) (lf 55531042054213) (lf 55531042054213)) (lf 16711983305) (lf 98963563118603)) (node (node (lf 88521223348365) (lf 1053952271484534856) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416455883) (lf 891794096388620308) (lf 120410416455883) (lf 120410416455883)) (lf 794689) (lf 1035945568885194763)) (node (node (lf 10847144907794593103878) (lf 1103490771094913056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085524113) (lf 891800693458386976) (lf 123709085524113) (lf 123709085524113)) (lf 3506491) (lf 1116978477548830748))))))
set_option maxRecDepth 524288 in
private def p21876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155a6aac617065d354e1b680829aa30a0c1514d4f81e209f26a6c3590681352e1e685a29a93038c13e4d47805a049a6a2c5270a45350e03480c69a830b7c1974d3f887e04ea69ec06919c134ee09d802f067d34e666f83229a6f0adc2ab4d35896e148a699c399013934c601881ee9a5f0f5c19f4d2d81c206aa695c4dd1a5315ac2854d2789c21422691c5a30b5a163c30b8d229a4b07040f64d2380f2001c1974d218ab215ca68fc59300f134762c78d1b999e07da68cc2df0661345e31583ec99ff13741914cf98202155a67bc52904ad09d613a857d04e533d60c1857299bf0bac17485569947014412883b90169327e0ca85a2993b0ee42b9469384a215ca347c40f05f610a2346c56b0a1102c602780b08b93021c2e441f380c607ca343c06d193919f61e78cfe8b0701942c1467b81ae33e233ac48f194519be02a8c9e8cd30f2c67a465d810e33da32bc05519bd01e602f807883ef018c0fb409f810e027a112c08b04490566044815886630194198409b810e026a1bcc08d06f10cbe032832e866b019419a433380ca0cca0fdc06303f507fe03181fe83f3018c0fc41fd80c607f209bc061026d0dde0468376813b021c04e40a1810e02821bdc08d06f51876343865c8b471a342d145818d1a1602303c68d0c39180630386008bf3181c2fc45e98c0e17a22ecc6070bb1170e30385c28b6f181c2db463d8cae18f2314c6570c51170632b85c08ccb19ec33746278cf6189a30dc67b0c35197e33d865e8a971a4c2a546558d2619a2328c6930cc9180e30186548c67180c319460d8c0618322e2c6750ca1161633a85c4802b1a3c00a454b8cfa152a00ac585002916062c080149993018c6644389812a0e2205bc08f016d02d604780b4854f157c15342a98abe0aa21c5c0950715080e0358202845b024c11642278126089a63ec09318f908ae049822a98ff024c63f434180da0d02041c067010502ce04780b2827701a409d44df8ab6137a21ec55d087901fe033807e854b157c15242ab8abe0aaa151c55f05450576048815c82c302440b0434380da0d0a1a2c06d06890cfe036833e99330bb464c4c8b81d6322a647c04d191d02c60bf80b09a2b149c2b94d138bea179e33d85e69a2314ac2b940b181c2023c05980b118f606b2687c52f04a9343629783ba9a17128c2b9434780da0d1a684c56b08c9188e30186229a0f021c06782370082026a0ddc1bb1a0701ac6814d05837607b22d4c067009601fa05dc5a9017501ee023806700f5329e0258ca68b93172404f4d0389e2080a680c60f0b1d33fe02f808d0b121a42329c4e50ca6199a664c261199133f61a484068c3f1a3c30f4cfb8126031a1c6c0950719127624e8496871f02541c74cf986a20fb267bc037013d1a461e4805f05c61a4267ac05f0d230d3c19845a78b4e02ea2e7c5cf0175169e2d3859300f11a0625284068b5b16b405d467f8876119a2d1c5a3017507ce0f981f88ca71a4433f854a8bc3194c2f0460b8d02182a30bc6030c2d33ce65d8ce28b93172405d4cf180a209140de81e88b4b169405d4cef81c609da676c5930b3533ae31986030b41161e2c3863299d317d42ebc67b0bad16ae2d580ba8c6f1a4431b4ce785020a4a672c28105a9338e1408290998f03846634ce187b2031a66fc2a103d133661408cd88bb71a342ed4ca58096329266ec06701d60db404145cd8d0217322c9c6810b2516be03080bb0b5e04da66cc2910c8e0b522fdc6930bf5335607784a503611666347859899a3152c66886588bbb1a3c2ee45d180c633622e4c5a30d1a165a2c4c6170b0f02ec2c485ac8b0717242e885830b0e163c30a8cd499b7169c05d4cd599aa01e2309c6810c2533660dc81f89917012c6454cd7812a0f5406345af8b5e1a042d345ed8b0e17b266ac0070661331e047817f198d16ee33a85ba99a7334c2e44ccf8d1a1722307c68d0c1d173e66785aa82bf02440af407b81be01ea2d8c5b10cea173a669c68d0b1d3346349867c8453024c1144ccf83ee33362c385d08cd71a4433541f38ba202ec2c385aa83d707ac00e81f299970d9404041638122058a664c1b903ed058e0818162998f013c058408180ce020233cc06b0376080a2c5c58b0cf1331600f803103d101f6026807c998702440b146478c8e17ea660c1c5038e155a65fc0a9078932f60ab816e99771a142f8c6910be132e62af8283054932de0e08032996b01440f646478d2617ba320c40f085516fe2df86398d0e18e22dac6410d2616f22c6c5f702a616342da45ff8c8e195c2ff4cb38d2619022f9c5bf0d0e17ca658c02d005e130a657c48f015206a40c44cad891614ac18a83ba8813149c24083850775100620080c1081132ae20684289953006c017831e994f019c074807a994b019c1b780809947121c0d7436185da0d82650c09507b60bb41c74c9f824e00b40f74c9d868213ae27585569937030c0628032838306fc0e08556993301b41ed833e992f15ac2334c9582021092649c48707813246033807a991f039c643464b8d1a192a646c0fb0251322e033836d00fd32262978572990f019c1b3807e990b03b413e4361812a0f6c1c4407d80ce03ac1b0807c9907079c0ef80329903123c2b94c7f8a3208a263ec1c3044d196e348865a98f714bc1ffc4870ae50fe61fc83ff018d31e620b84190065) (q (ReplayFast.packedGroup 6 0x19c54c8c05042630a26c6cd8d1b492cb62d88b2d1c8e2934724c1451485391e034806702962e2e09e8a60965b01a42d8806714b2291c0a08a7c8b6316c40a7814302922cba2d8c5b11692051c59645b1827e05345c5413783fe16c409b4e45829a04fc5d54b51827e050c5a84e338ad638ca1d7c3af0ae5390e24185729c83045467385f70c7a368a71dcbcd19cd38ce71d83691c6538fe29781ec9c7b01b40348067174e2ad40a18bf29c77031405f84071c6538e65468205155138de1068209181d38ce05f81b11c6538d6035806905060aea358ce350d6e0b043584e3585920b0c3744e3380d2019c7198bab1572050c5fa4e3380d2019c7198a67028a2a0a719c14f028e2e42718c06d00ce2ad41068c4c8e831d042bf87129c5f031405f84069c5b04546d14e2b86de020a714c25f03e5160e2c181f89c2b111c09d4d1f87da347c3174047808e3852665c04d1995389e1ef83409c4b03040d84e238752388617383889c3f040420a81289c3b01840cb85aa9c370bd42ab4e1984c207fa70bc17b0261385606f807e9c270b2416088269c2306246bb8e0f81fa330a706c3dd0a3a0bd41c545618f0e38022a1c5610ac6150c29f85770aea15e470686730c02254449f8e0f129211f46cf815505aa23aa707c72b12b61cbc29b8533018e257c47582d305aa08840aa815711161f8405384890f0e0622706c951127e3834395895b0e5e14dc29980c712be23ac287851106e60dc411089211116121c1fe80ab0a5e0f02706c95b129214cc6b5895f06e2143a345c5f90d1615a2705c06b040600a4063446d88da38262da81709c0f104c2ab4e0580920202265c2ff085e18ec31f865f0bf2132c2a382949c070bfc6ebc4ad098d15062a085431bad380624484a69bff15c40c48187009e02d26fec385078537ee31486608c4b12b4312850e9bf30a1c08e82a89bef12b432c86550a1d37d6257850e9be714bc05782569be310145d94def952a30ac1a68c2c9bdb12b42648d8d9b1a198a6f5c10f05292bde22a850495e337ac57b839315e137ae1ca83971765379604a80931a6a023c01580190a4e37926f4c63d0851379e5a48b3b02d22b7a6ecc47d1bb137961e183c107f60c8a6f1c4c91bc3197c2fa4ddf968605a456b4ddd817a06b237dc6fb03a2075c36446fb8d6a074c37d4ddb83a637326ecc095012211da6e9c095012211fc6e94dd7885637561498bcd8bf218fa5e5c08f0126024457c8bcb04662f326e9c41508f1374627485569b9f088416b85110cca17f26e6c4ad0991372e2af85729b93101c1e04b05812a024420d847890ab05b40b38b048e1f15d438745898b120cba428c1c30405211e42a885105fa211a6e3c1c90396155a6e2c08b04ba16aa6a6c2e51a99370e1c5838f0902367a6e0c08d07a2168a6dfc0ed018d36f624383a70ae50d161ef83448eb706f4113474580b234e239bc7450e6e0bfc3ad474586020bec3a24dbb872a0e4c5704db98af215f44e44db78afa26f26dac0ef01c22b9a27ac2f109ea0d026d9c037072a02726d8c46b06ed36be02a812c9b5b33b404d4dab8212330a6d4c0590065089625f8556836f09740db82310449369e0608203003a01fa6ccc3db1b31093e12780e30169369625584c89b47103421546518ca219626d0c4850ae5367e20d8474826303f40ae412b8262006c0954d9d85f210a26ccc2ed06811896263861d0cd90c9e312839e863b0c7400f83269b27039405a4d8d8bf20a422a2c6370cb6131c2a284288f47105421e47a183c60aa23cfc31508791e3632a85e28ebf0c5426f46478c8e339a3a4c481070a11ca312c6550c491a6625d84b90065191620a84728c4f1e8434c86450cca189c6c9878d011a021c6c6879f0f461d243af47a38f42364c3c684870a4e1e8a6c6c08d0116144a3c3c1a9018d1dfe09182a88d57179c2fe46998f42364c3c68d99011a021c045877f0f0e1aac3af8d9d08e6153c34c879f0a2619c43148749873a0f943a4845d1b191a666c9878d0d3202140468087011614d406385730a322c640728d85094d36763d08d8b0a2e1e8e2ba8d210f45366e08b81728ee717a411f46ab8d561dcc23946ab8d561dce1c2837f0a711aae6c9878d0816366c3b98089011a021c04584771b3a1e7c29c851307b219b433984a70c72170c0cc842905f20ef40bb81710d5536762a78d149b371054239855d07ba14e428b85728eff364c3c68089011a362423787730822112c3bf4d998112023423e84850f0e36243b94d978bf616f26cac28105ad364e2bd87a09b2306f41154d8f811a021c6c74515811a022c28a4d8f87ce0e726c6c5750f45145625685149b170f7429c4d89881e11ba6c3c0630c2a184c6668cdb001a07e26c2c08f01c2031a6c1c01b03d136061728357067d35fe02980b29afb16643084d018662340403c4d7b82da026a6bcc55f0ab607ba6bbc489031935d602380b29ae70f6429c4d71883611ca6b7c10302b9321e0268c869adb13741b183209ad7106c23e84729ad303f40ba815c9acf07ac0f682850549359606880430732027a69ac5251a69358e0ae815f021611ca6b0c04b1921354e0748d5298ef0da43464c73807601e2638cc73079a0f4c6384c7398ee0f2c6394d5f8176171424c4d5d8916356e2ae85729ab3023c0c54d57891a15ca177c2f105de) (ReplayFast.packedGroup 6 0x4612f820d01aa2c3400885ae8ec70d244f18e2f0ad60e442c38b69178a15cc21b8c968b0f032c01b806b16c2017400b8023041a097c19585c916b608bc26e81ec87e3019c7178a5487d719fc1d783d3165e0d240348067069e290c2208b59062a0fac24d8c9687d7019c5298a4900d2290c0cb839100ba0fac1f880d114520edc3b143f18b0e0fc21f5c3eb16cd294e043808d14520ea45294b6780ce29240348a43032e01746af4b5f8c0612625accb2f149715ac3a0c3490a150ebe597867f00da0ebc5bf8b7d0ad6292c1f48740949701b40338a5116ce15ac0348b33032e0f3406b806b16be0d2402e8a4b1c46336c2e6850b09ba2d641048c74949701b40338a5100d22ccc525846900da019c5288b670ad601a45998197079a035c1a489e300ba2dec66d85ad0b9a180c24a843f08c61194242843108e636f4036806714a201ac5af8025002e35b403b8b5918eb06d40fb4b7b817e01b400b8087011a02245718b7b167e05dc1d480b296cf01ac0368b5f04be31d45b34e23818a01b4043808d15c6388c5bd4b7f86922dfa1d7c349075e39bc5bfc43b16fd39be0368067094a01a45288a4b16650ebe1a480c5017e100c4f186bb075d39ae31f85f905312cbe7358349165e2dfa735ce6b0692031405f8407094a2cb259dc46b16752cbe735834908762cbc5a48e6d894a38ba597c069165e019c0a18a4c9cd701b40338e6b087629345b6834f16e139ae1a48e6b16fe2dc2735ce6b0692019c1a78b7f149939ae1a4806d16fe2db267fc5430ad133f605f818103592ffe0da820503ed2b3622086c0944f289c1a88a22956306e40f94aa79bc213322e8c2610ba11aee06280bf0d752a76644827a950b01b40348143175d29a6131820d18092906243831e8657097c0da82370b92027c195859b0b9a07e24fac2051c51278e01280170aba156c1914791818a02fc2b986bb8762101233fc67f13ea0d2403387910d7612942508abb150a019c4f1856b148239945584a4180d2019c534818f01b2031405f840500ce278c5dc8ac30ae60e44033806b153a097c0368ac900ba008c5fd852f0a4e0ed4566822b14820f3c5538043046617225dcc43b17fd1aee3c889f50692019c012801717722b3c1a586bb158531d605f827c97ff2ffc7354c6f8796019c02e8c751546022c13085a30b2e31bc28580c5017e019c01280170a5614b426d80b507162a3c51c8abf046a0e5404f4c75804631b41158c6f8a4a142a636c52d0a152ffe21d8e4c8ee3372c01080170ae61574096475395960e5c51f47378e6e1d4c17e877097731e44033806d15911e4633f8bb90f212fee06280bf074a10125dcc34d06a201b40348bfb094a2ee40a18bfe97f701b463a479193ea1e4433f4bf997ee0d3c5fc46bb88761aea5dac405170714ac2854b7f804a005c35d47918692009401080170f2210ec191831f02522d462ad852b19011e4603680690f220d3c63647918f2231ba3cac14317f11e462528bb502862fea35dc323063e14ac735467f8cfe1aec3c8879494af02fc67e47918aea1e424fac9f500da2dfa525c143169927d6525867f0692295c7178349069a27d41a78b79004a005c0118b5116b633fc26e81ed086e32241904b5180d62d8410486c494af292c1a78a56966f031405f840494af01a45c18b37094a2d42525c06714ad2926033806b149202fc12f827d1495399e1a48e2e8cff126c1a480c5017e19fc2038e669cd7008400b812d025239a62af8c809ccf019c7198ace9ccb2f142b94e5d8a16142425a84de978b02fc285852d04f52c3612f805d0b9d19fe71983490d7601a4586867f178a0d3472e8e639c5e050c5d94e5d8d7619fc71fc0c5017e101c7308bf8978b031405f806d178a101c7308bfc978b031405f806d00d2101c0a18bb6961b38cc1a480c5017e01b4586840716f92c367198349004a005c011834d13ea38bc5bc8e5d086e2c341908bc51c7e2d6a5e2c06b16c208245e24e61817e06c2586c06b16c21aec26e8b0c9cbb0d241a68e2f16f201ac5b086bb19fe2c365ad8209161927d601280170aba156c19189f49ca3318c71ec34d18b933fe012801719fd2f1635d8b0d8aee1b42580cb01178a05ac5864b0182da059c5804e3982862fda3b1c55b0ae614ac3b14b8f80da01a45c7813f16991e7e209848b0f3d38ce1f486bb0e8129ae1718376945b28b45238a2902d22912516ca2d145e05ac5354a2d82da059c5164e3183ae13323a0c5770f551c7605f81b116591aee05f80671c6615ac3a08e5d0e3a1aec0d88e31069e0d2c559843b165938c62b58e3c8d770d2405f806d00d6019c01280171c722ad46168e5706461aec13e8e309c730d2405f806b00ce009400b834f06962a5455983230d76137413e8e388e3b15ac03383490ab202fc01280170e3a06c45968e3d069e0d2c53e8ab3033e10ec18f8e510d4d397e72b8ab49cbb391c35847418ad602fc010801703622cb4723812d08b61d02680c013000a340272dc4ab098d39661a88bae9caf0d3c1a88c589c7f38fc2b94e5580d2019c559814114c5394e0368e53069e0d445ba4e5380da019c528834b149d2cb60348067165939467268c809c9f35f404e4e4d804a005c26c83229c970d3c63246cb8a5a15ca35dc4ff0d760fa43654e47859e38d2614c6e903aa1c82602c06d00d6))) (q (ReplayFast.packedGroup 6 0x2c400887710f2a04fc03680691cb22eda3cac3491cd91e466858e608ee300443b8810f171e02c23b8c011029202c2353c49b1c651a5e21b831e8a3738cc35343af8b32026a07bca6900da30141048c12816301b4033801100d2299405880f7075d07fe0b680cd013903de730806700da126c2528ac7159203dc34b877100ce01b40348a65032e0f340358a9900ba097c06e8d5e81ef01b403384a500d229945648197158e0f3407b81ff0912112c28d8a7301121e446428aad01ba16ba3c8c06700da01ac54c825f0ee33214556451b80ce01b4563816500d62a644ee834900ba05dc51d8573010e00fc0688e4d157a34cc6428597155a097c2d141ff817e06aa09ac025002e121452040b180ce01b43b88ac7016200440348a65156a27741a4813d026a2a042518ac90ad615cc63683cd00d601b40338a99017e1e540ff825f0f2107fe28d806b00da019c54c805d0046336c2e681ff044e2a9228dc06d00ce008c045808d154a2b1428d822a8f2b02fc036806701ba1e4613b8aac83ff06e413083491a4e07fa3b8c01100ce01b40348a65016212941d7c13d150102c6033806d01622ad2195c551087902c621f83491a11004606280b1017e0d242038011065601b403383af156a2acc1a58ab8875f0cac00887710ad60d24036806901620ebc232478380da019c53f8a8306962a023b1c34b153519fe51f834b14710ece555834b155d02c6008832b0cfe01b4034806700ba008c1d987830f2a1d8c3c889ff157a2a045328a51094a15cc0cb8ac701620f3451d804301a20e646428aad04be17241178233154a146411549ff8f221d8c1a4806900ce27fc5278a6314fe065c2528573158202c42b58a3901a231bc0208a8f09b6142a4ffc9ff094a15ac3c887630692195e32b857293ff0d2c1e987630936019c02e87710f022a0c0cb8441016228fc6428aaf139b2d7c043825f019e16b23cac78300220cac0368067156a2acc53e834b094a2ae23c1c49b00220cac33f834900da019c0c8878313b22ad4559834b157212844e689ff0f2a28da4ffc5a1018a02fc0338021019a010c2028391013a05940b4815d14dd2736033806d156a01a4530844107a62d7a3cac573018a02fc1da84048f07066419580110f221e0c1a4856b0cad1e4601080170942121424481290ee11e0e00887630ae51e06034806714c60d2c533473786921cda3b8c0671ca629523b1c0670042005c2af855d025a273232bc5710ec6129a1f8c34900d2019c4e78a630696299c250856b0cad0ece008832b069201b4035806715322a5454b834b153612842b5806700d6275432b4011869201b4035806900220ecc1a883f1173a30e471784a502862fba32bc7630ae50fc600883f10cae1e0425084a50f06128403680690ee2050c599478380da27fc2b94781818a295c32bc3f107660d44008832b00da2df4513806900da2edc0a18bfd0ae6128c67e43f187660d44008834900da008c3c0879107e206e40da87831892195c611479180da2df43c1c56b0ec51e061d9803d06a20044195867f0692031405f806d00d201740118e51174e2fec7368197080a31845f983910a5e149c1da83d101a608ac5908c4304c21724119827b18990fc61d98351002219fc1a480c500da01a4012856b178a1d8c5db8c57032e035410683f10d2a142c2708e290a5614941e8838b18e11d8e06280bf17691b0611b809e87e3031428083eb8a4a14e21d9c011065619fc1a4806d00d231645ba8a23175e065c1d98c6b01ae0f342b583eb150a2fdc25185730d8201b40358c35178a3144106825f07e2349c0fc46c180da01ac61a8023037206d46238c210caf091c32b43f180da01ac61a825f00ba17346668cdb1b8a021c6238b270492331a1f5c06d00d22ebc730814317f10ece1a48e2f065600440368069175e129471c4011865601b4034834d069e0fc40088e5107d62e92008c3f100ee0d3c1a6867f065601a41d98bb316f2110400886c087670fc41a6832b00d212941d98b3102862d2a1d9c3f10766121c1a4856b17061dc21f8c34f069a0cac1a480691cc638fa1d9c34906560d341a780c5017e01a46f8807707662b3433f43eb828612945f843b3869e0d3419583490766031405f840516f10ece1a7834d06560d240368069166e31742b58011075f119c219844880230d3c1a6832b00d22ecc21f8021002e112c09487950cfe0d3c1a6832b00d22ecc0cb806b186e0f4c0ba8c8517c63154044801086572cbc2b58349004a005c195831f087619fc1d780c5017e01a41d983eb069e101459a84410f0615d43c043eb86920ecc00b80250656019c18f843b075e19fc0348a4308821d5c1a480c5017e019c202878107ca29521d9c01706920094195831f086201b4034844886570d245dc867f075e0fac1f887630882126c1e980670656295452983b3094a28a452380cd16cd0cae597856b0cfe0ebc1f583f10ec611040cb848707a60d244f1806b1cca0cac3c883b307522d845b48b81011a00423c8cae7094a161e0a18ad486570d244f183d30722121c3b181970ad639942c384a5019600dc0cb834900d6017428584dd0f2201dc0a18b4506562d0a3c8c143168d161e2c38b688ec7121c1a489e300d21e4459a43f187d619fc1d783d3165e0d244f1806907e238bc59a81970ec62b9c524c3b71939) (q (ReplayFast.packedGroup 6 0x75c11f85e30bf6144c38642d7847608f4044808b064e1b84386839f050217f416b43278f4a0e7419345138112022c6ca439f810e022c2f3823f03a21b321cec08d010e14b43cd85150ce218a41cf830105fa1ddc3a7845708b61e4c2bb87ac847b08ec11e8089011615f439487050a521494140839d0d560b5a1cec08701161b5439181d7047d08f6046808b0a260c9c04680870ce218a41ce83e5073e15d46c7823d0a7617943a8879d0f2e0c0422b87788bcb023404386710c520e741f2839f1b1e17943c587430602116c3b745e588ba11643a383010e7914ee29686d709fe1b9211ec08d010e022c28986730ce217a4314853b04790c9e046808b064e1494296852b0ec21d9436c8513010e022c33985e9047a09b435f4327864e021c045875d0a5e149c36e879b0f32179411e826d0d8d1796046808b0bc619542894327810e022c19385e50eca149c3d286e10a2a075c3b986728bcb14bc3b24327864e1a5c294861c864f0c9c043808b03ae08fc2f186550a2a179425586270aea1a9c27e87390a4e1d2a2f2c08b010e075c11f86890bc91a9e3d385270ecd1a5e36c85270d2d19b60ea84c8864f0c9c33685290a4e1b62336c3270d2e187629787610a2a12b4336861d0992075435f46978dbe1454256866d0c3a13240ea86ae864f021c04581d7047e17942f1861d0caa133428a82ff0aea15ec19385270f4e1dd422c878e864f1d543ac84590ecd08ee11d86ff0d4e1a5c376808d010e14b4294852f0df21bf437782fd064e1452353c6d304da1aca34bc6970cee1bda34bc6ff08ba1a5a344c61d099114ee29d839c8cef15ec37f423b8dfe1acc2ba87010cee1bf429485250a4e08ec36986f90dde17940e9861d1b4a133435386268cef1a2433985e90d1219ac33b85750e02021c045853d0af608f437b86d30a5e1bbc1f2845d0dd91a9e17e84fd0dd91a262ba86890e0108ee043808b0a52149436986f903a608ea34bc5750e011a260468df50a2a189c27c86f88cff00b400d81ee8b0703542c146578aaa0aea30dc3dd0a4214e22c1cd010b05171e0dc8e188a370154097443786020bfc422441381be35d2201c7c10f8e0c043e1424384860fc626e81bd03d90ece20a8474835b1304019413585c20e4c1bb40f789de389a062c10b08e2330a058c0e71c5501160748e2a804b020c04080c1003e0cfa008c06900ce01140588135002200947308a58804b0d2406280bf080e0d3c0348e61172100460088149033204d402280b10022043c1a480c5017e01a40338025002e03dc515816d0766100c0d68a67063e146c21b818c87670044022806900ce03dc515816d033204d408783490766146c7178a668767123c0c640f780ce011403489cf026a1a5c05883491cce06b453380f70d4e15ac7328a5f193a019c034806b14ba0d2401280170642137452d82050d8909460b689fe826b01140588011069204d4128834d0766128425280690ae61aec0a48b8c876701a44f189fa84a304d40348067008a1a5c05889cf0ee20d2435d83f0826b011434b80b1069206b42b58a3f016201140d68349026a1e520d6c0690f020d341a78bb280bb122c21e4045802204fc02280110d2e0d24033813d0ad606b402e84a50942274432b405d8022043c0588697008a04f40d6841300da01a402e854f0891017603380b1008a0174561834b159d01760088697008a171c09e81ad0f06128c2b980b107a6065c008813d008a1e0c3b18697035a043c209844b087e126c2b5806700ba32141d98251139a19fa128c349017e019c00b80b50a5a092412887370a022b045518a8f09c2037404581d88b8f04f40d68783094615ac2e344138ad60d2403384630aba121421e841508261e0c30d834b158611042e3877b0696031405f8067004a005c3ab8389157e0e54235867f14e205dc059461b818a019c0128021159e2b04220877b0b8e1d5c1c48acb08d60e5c53a867f02ee05822e3c349170615ca209c56b0692129432b41ad8ad60d24232810f0692031405f856b08ce104c21e848d091606b42018782808b011409e8010808b011400885c7002204fc1a486971a5639b42b5804505f201ac033835515362a4430d8689190a33fc55782050da11e4620784288b8f0d244f180c5017e019c09f8a830d761dc42034045802204f402241d9836a27d2022c0b1069e0d244f180110d2e043c0338791144e3984517856b01ee3994232846714f601143cf8a4b0d2d0116033806b14f2097c05f8025002e0c8405a84c509ba08bc53b8045036a08140ec8d1b0b8d289e1a48697026a289a51fc4d90a1528ee2e581f68f231a5c3c884370692289e4f1857309b234a23cac9e30ae51e4604b834913c6009400b831f0f2236f41a48c968f230d247268025002e0c7c1f08c93192d1d8e03580670ec62a5a3b8c4a10ae51a5e008810f165a019c058834900d21a5c530834f1cda391234bc011027e1a5c0338011021e2cb405883491caa0d2c7368ab88d2f019c008813f13b2043c1a4871d026a15cc72684d908b2142a07bc025002e0edc34b40b181620044034806d01ee04fc5d340f786921e5400880b10ee2321401c806d00d234ac07b813f00ea2e8c034806d00d62e746958b99036a097c4f180bf004a005c0d5816503ee172c2cc89ff15e61e4426c83b9064127fe11b809a8f2b) (ReplayFast.packedGroup 6 0x70c6814c5788d20582139c23304ba09ca62acdc7044d31462768556989312146ad4c4785c60f3c198414b829606642d88e491715310e045808915f5310609e814515bd183630685a0987714a45864c39820604ea61bc049025930d61ed82ed068d07ce007801303e5308e23e84749843048c65c42258abe0892609c05916fd160e12f8582981714bc13c45a780be169a603c3cf05c60cba1d9c47f0765301631b861897fb035403c4bfb8042005c22d812c97f314841c549ff8aa60aea2a5c2810a95094601f82508ebf12044ff46c58a421b122f2c52b0ebd145606785e4864f149c28a40cd819a0c9a241c47d1b3d056e241815a877f03ec09d43bd877e15c41de468b8d16339a5fbc47d094d2fbe0cf85be97c7012403f4bc58cb613325dcc11719cd2ede02b831e976b32f42f98ce68b7f103c089842b0b7e32f23cec091011e1e721e1c08f012a0f0a23cc091012a11e25d9c13905752ebe5a286aa96670c6c5994b7b831a062407e8dae94bf015c096453b94be14ec5bd4b2d83ce2cb2112c28304492e961108238971716c453e8b8b14992e8e1688c0e973b0c541e24b13962630541198c0a973330ec6038237162d1b5e36b82268f3b02f43ce4b7f812a2dfa563cb451721056e0ad8ac69723106c2ab4b8f84420b4a5c6c04d01010e76021839c970700b46c14b7f85ce00ca5bec2f307112dd609d82ba95433104550834d188526a62ad8b750ab61aac4d44b7b858e0b344094b758506155a5b4c3830775263e2118483159a11d41c5815b19351d8e4c7876313312cb6641828716592d9e5a28556965b046415245e3965a2a342f18c0296c307446714b5f85762d6e083855696b304640194287850a0a1c0194b33861e2cca5a2c28916892d1e22285569663106c5664b2d96622cb25a2c28b00652cce0918b32966f0a0c1544b339bf20aa414280329663084c1028a94965f107c1458556965b309c2f18aa8964f015c18f812d0506337a52fca5f0a760b0c4214b0d89123482579c0ff19f12b3e2948572959b120c2394acb83620612564c56b18b918a63c380c7014e18a2563c42308e92b1643882bf12c5231646283e31185259e1f4879512cd2b0e2b386e0957b14a4557c4890ae52ab6210838a9507009c54143a5874a15ca553caa705211b562ba86d49557075c0ea8810954b0b941a1450f895a143a551c4570a15216e206885a95331a142b44a978af215d44454a91881e103449a4a858aea15e44984a83803204b43d24a818e6215f43d54a7f8c3e18b253ac8bd0afa236a539cdb71295263e2078411131d1c4e008871287ef0ff41fb80c694e306f465a4a698aae06b625f81ac94c70c2c21e4a61806207b252fc53b1179297620e822494af33ac1f64a538c0e165a528cbcd0859293e18082ff12d1292e05d85c50929132e08a84ca9487103c3b34a418c6e368a394c7290c7528fe2568510945f075c6f64a2b81ce0632513c5f10b6527fe1bf847693f70074016812c93eb0f7439c838e93c700c421246c7885a1b1c6eb439b86e60e6a4e8c6c70999273e087842a933724a42be899a939b061c0c489c1809e04b24d4c41d19052676138888092cb10742ab495f823e079c154494f930a0fa44b248bf87ce0f8c4b74747822a1d1a321c26f04da20e231cc2fb195518263218639022a19022c0c5810c120c1a422c1870316038405a480d803a00c418f48038ab612d42ab40ad891e14ac00f80ad06321bda3e3c08f012a02f40618dc88f830f9c1f488be871b0f741c647a7895e14423d2c0911ab11e7e25d81cc8f3b06c40c4479b830e062c3ccc0e103611bde37b83c28f2f0b9c1c5479587ce0f8c4ba479383a20a423c7c3df067d1e2e0e081e88f0706840b7473783ae1cda3c0c02f003e049a3bdc4c10aad1de603b81528eef083455c47759bc60a623b9c47f082a1dbe02c805508791d9e17f8e030ecb37a43304763881a26a23b0c1d703aa200a3aec48f197d1d662bb857912991d5e08a842a8eab0bfc214475180b20c8a2a2c3010a891d0e18087430c7610a23a7c10f05311c0638086608e970c0426347479baa38b2394c4ad0e511d0e32f8dd68e7b014405b473985e6386a39bc1d510191ca632f84c88e47102c215470d80a202ca380c63d085d0f561ea838a8dff0c0465546fd85da0f6c1c546f99b2e144a2dac5b51b111bde1c783d507891bbe0d087dc8ddb00bc1c746e58dca15ec2ba899c8dcb266c2bb89a48dc31b842be85790afe270a370c6e10aee15d44a846e192c615ec4a946df81d601fa36ec02f003e04b236cc01f03dd1b5e0168cc28dab15e44af46d3883a00ca368c2f5071d1b3607781888d8f18f433046c587ba08b4018838e8d831a1435fc5f10c6e0a4c2a4842a8d7703bc20346b38ad629f2357cc950aad1aae20f85568b6b16d46cd46a78afa232234bc2ff19551a26344857f0afa2702344c94f0af6257a0f2c1e509bd19f60e1822c8ce708b4016815c8ce306f40f7465d81ae347a314c4891c21189e02c8d6c84a30364128461d81ce020a2fec0d70cf917a607681b08bcb010436045e3841e38da29dc2cb1c2514562408dfc873f1574703439d81a234ca193c03f1af5090e02c8242826b0f2409a41ff807e07fa16bc4871bc908fe0818e14847b032c32e423b8476021c045823d05ae14a429286e10f36)))) (q (q (ReplayFast.packedGroup 6 0x7cc21f8441038d13de1ec84f715b208346458a2888cb13dc56c41d986d20f6c1f081d91b6a03ac56f8465145107660ec8ade85af0b9469441d987b2101c2028add094a2ba456a8261032213dc56c81d909c216bc29c82d7018d16be03380691be228a227bc4f11c15076606a81d9029e2b6c514809300ce031a1edc3d913ca03c41b4840507ae0f6a232c14f15a90f6e0788a9c87af1014243840685af342416b84590a010d6e0108d3e866f06446e0426187a62b8c1ad8dde83fb03c4670402183fa2b8c6af8ae900422b440cb81fd15c6110413080f51b6e16bc016808b011a2b6c57282438a4208b20f9cd8703e60cd20fec02115a2098407a802f09ee0f1c1ed83d715d22b945738197011a37942d7843f068e13dc574802115a20f1c0cb83d715ce379407a826107b62b9404685af087e01842d58ccd0182006c270833700fe28a40a3814315be2b54279856b15b2119423185c703fa07ec251841915b6083456b843d04862b7227bc01b06ba13dc57386230dbe28a2311c4f715ce0d740108ad102862b546da868089ef2ba46f2802f06ba0d04270833f083e10fc0108ad104c203d44f28197079a16bc044800b15a62b6408484f686f7018c03c40d9841a2ff4031c00503ed008606c8107020a00bc4f2802115c60d743434021805e040c082810701b2009c01080c713ca0ae456c8dd11b7e03240318ad3011209842ab8ae9032a16b4311837b15ca14746e1437b85c611ac1bd850d0a7112761ef8ae281b3354c57382b915b203641e3806302062b4c044826107ba2ba4572819508d602ec2e2849c9aa703040138d3c81b3379457380d91452034c66a8ad481b3379457380b115aa03646a98adc9b8b06545744dc3871e0e2c24084749b7f279457483d307a22b8c57283471b86155a6dbc021004e03246f280c707b22b9a27bc4f70aad36a615c82b115a22b7c6d481471ba934ce1a78d3314510986130802d1a05098656c825f15ba009c6fc8db7145200846df8ad504c22b6c01689e5045a0a2c6fa81071b8937e656c826115b600b429a822c9beb147c2ab4dc387ba14746e141c782762b420e2cdf513ca07140e38aea9beb00c41a34bfd841a2ff26f8c14715a11a36270836f0d19322e1028c8b15ad37a607580829bcf33342e34de581ae036c6ea4499893e12626f1c34b1a81377e1e98ae307a22b9417680f69b8f371c11640d581b203546eacad5016228a26e4c4f3040537160a18ad08b53035c2d3434787be0d1a09bc3c905c20de2005c00b001a04da0ecc08b037207647148ad7041a16a45144b5b820a2d6a669ccd300f136ee07685869b4f0d7c2798da7068136de03380e9018d36a615882b918822b426cbccdf1b51363e12e825f15b631ae6358ad89a670d2c570804d1a65360e12f83cb00ca037406083dd15d22b9404680b115aa064424f85a30c56360c1a58c8715c1360e1e583ed190e36ea6bdcd5715ba0374109803b00f2163c6678d7b15b2097c63a4d7b9aae2b7406e8213007601e42c7860f07ba2ba45728c071aeb11046b6c2b915a1357e1e98ae89ab7011456e4d5981ae01e26abc34f069628a46478ae09563022c5584d3386920202698c64719c934ae27d852d1cb934a61ac80f69a4f029c0c64b95854632e4577c055025117ae2f58de695d7110c2ab487590ea08d41188aee90eb2bac1198b948f8724cc3f1811711791ef643a87c3022a1ef243ac111022621d268fc48f07752de66dd8b789703347c5c0839715cd347e1cc839315c9277e4ed8c8113bd27ae2ac855f05a214ec4f54d13809e04ba640c0530ab615746404cbb80ae04ba640c2e7197527ce2ac855f05a214ec4f94be399d60fba4ecc5590abe0b4429d89d88f6f1edc0d281a10f651ede41c819f0f6d2966084815c948f03ac5f145b190261d8441d414b8b622e2c0a58a47028229625dec0e901052d5600e803106452d0e091848d0f492bee2958b428e17088404a808f0126024404c8b1915f60dcc0ab870a9687122c18a83c29673006401481ee8e5f15e42ba872e961308d41198b54960f14bc6404b019bbe2ce254fcb07177a05ac5a14a35833e04445a147c796c2344c5d243138a561f1c18983c294672c045844a3194662a7c518823114692a7e119823515152a2621d83228e6b1cd42be87ae946728cc5448237153d0cae24583150656179268dc42108e5342e1bf84729a13024c04a8d3483cb14b418d81e49a03096407180b28d97156c3654cfd8aea22ea468c55b0ab2142a44ec0d701aa286a0fdc1b5041207ea43bc81f11a2074c43b486580b234c419147378e6e22740e888648523151c1484cd199a2131a67cc9330aea24c265fc1b503f3097c0fc4cbb87520c9265ac0d1180e0e547274c13837a304a3f9c7f3022a1f4264ec55d1aad2f0e2ae82bb16be0e7c09d40b7809e02da5d7cbaf0065299602f806100ca29920d3c49f034d2f0602f80d504ba02ea57ec57104ad17ae5e18afd02d62f0213ac237019e17342f58274993703f40808474992f123421e4bc382da2bf2585c0cb00f12bfe57f816b02ce2c2a57fcaff02da2f0a584cb0915c52cfe59e816916952c265a68169167d2bf6584816715f9324e434882703ae204246bc1d103a6235a638ccc1040531be015832082b303e40ac4c6d88d2125a2b1c563058a15a465d879298d7) (q (ReplayFast.packedGroup 6 0x29b2410c821116a0b0c41d4ad995b2210416188ba95b30b241608824914f23e43e98117114d0d661ac84de95af38342394297979a0a5a410c2c90582208256ac0ef19c10e0e1c18d1a84e7033c1394a6b81162f024c7c02d131d0f3e1e78a6a95a70e4c09b4ad181e2259a560c3cb1bc529c61228a7084ef03c413b4a638916298a55fc47d1a15291e01b8b0a8c8b11fc32241f382fe07ca1b5c36b148d2ac60ba8246954f021c6214a9d99522c9a54dc28b16bd263e00d898e951312045b44a7b85121dea53cc055196d1b5e66186d701fa349a533c5211b21160672f8c62896712ac259858094ab0d7407b48d98402073245cc8b911b1293e2b5814a945314bc64e48b98afa22e24f2c117085d26a608b816e930b13246f088c892cf0f642034275840a09d246ac1d103a62352193c38508e6108c0948057009e0c9a34ac43b0d2921d602b8a888d1b1a3443a8aec91930a0414b485398e20aea424cbed1736050c54a4847859e35423f8c2831351076629281d88f9f085c54d474988361d22182c043060a183404e47cd83ae196c2f8829109911e9e246818c8f2b293c4b782fd13091dd61b484008dbf044408a87d88da70a0455346bd95820e5455f458795e22ec221bc4370b0e214a34ac0570dba0c8a346c09710ea2e4c11b8b9e8d03034401b8e4f0d21188e04b82331731173e177833e8b8f007401681288b0f211c21b82fb109113de02b8d38886f10dc423449d878a12041c783bc87a30f446d841878312013c0c3418b80aa01440c5437b84421e9a194c3010d8d0ae608086d2848f03f40b041f381c202ce02780b2838f07543ba41c592ce1e544c341c38386071453d820917d50716109820514f1070e5f38a77041a2f920c7c02d003607b20bcc1d51bd90536297825a8283050408981150f9d05063f881111191036608981150f99035606a8233046a30441cc8c1681ab035411b8c3d073230fa06acc0907323032036c7ff0222236a034c069166a2eac0a68a6680d301a452a814716e101a60a0813f1571018e2978404804338ec21740138a5a137a006c3851a89002e0f081250551001e0958b8a800b036c6a5400380062b440c78a290b0e001403180ed1b1e2b72002c069000a36a456c4005800a2b5c0da80071a3a001456b81b5031e28a401d800700062b4403180c90182050c56a8db501da09842328add15c22b8c0098d811a9a10fc270800b1c510016003800315a2018c05f818f145200840a18ad51b6a00342c7826115c20014666806d0116023456d8c1315c901b6031800315a2032470e8ae8800b001c031800315a2063c514814315aa36d4006858f04c22b8402c81f7031e28a41308ae100c602fc05e802103660014019846505ca2b8a006c18f1452000c568814315aa001c03180c900be00844f28ccf001a168c0c981f719922b4c0d98adb02ba089c0bc82470ae5003600681f68027000c0e1400780062b44031818f145208346dd8adc8007018c00180ed15aa063c514814f05662b7a001c37b01aa071c1bd843f0006163c307800715ba0ae456c825f031e28a41068ccf15ce0f2c197801303ed001e0c78a29069e0712001cadd05722b641bd843f15d2097c0c78a29041a018c1e9800303222b546da8d5708ca03640038d550ba5000e03180c9031e28a402f81c715ce0d3c691800308c9018e03681c306f601b403181c38b8e2b42031c06301ab111c571406d81aa2b6c0318ae300da33ec031849c81ab071c573806900c62b8c27b81c315b2097c0c78a29041a035402f808b1562336c270859304c22b841728e27031e28a427b81c315b20d240f94261807a0d446ac41b989de0d12034cae9079a0712031c1c5065213dc0e18ad904be063c514820d01aa09841a783cb03722b6c04980c700d22b442e3869500be336c2d385cd00c506e60e18ad9031e28a427b820d065209840dc85c715a2350c0488dc515a5171e0cb8ae88373070c56c81b901160f2c0c78a2909ee097c10680d500be173a2d7c283059e0a920e1c1c3038b071c57341c389e2071457184f70406070c70541c589e6071227bc27d15b90f5e20283d7191111961a78d5883f707ec1edc03b19a5063e0c78ae306be03dc1adc01f0101063e0228add1b1e33745738de501622b541ad8ad1031e01841e5836f18822e346528ae115ae0d2c1ed8cdb0c261a3415743db81161af456d820518d50d6e1ad8cdd15cd0d6e0588ad506b60644574435b86b6356a1bdc02102750d6e1ad8ae3004238521adc35b19962b821adc3cb00ca363c6f2802106960b7c1b78ca502762b5c21f832f0566184c56f8cdb04221af2025c04b01010abe1e5834b1a3109865718ad9055e098456b42af84be01946f283c701820f745728ae9011a34cc15785ab0b4633342c7837b1ac228a2157c191032e2b5456880b106b628a460386150c2e33342ca837a84c3097c13183dd15ca2ba4699808d1bca0f1c6c18a29007635ec2d3819115a9070e1ee8ae515d234cc171808d00ca37941e381c315b609741308cdb0c2635d41974261832e35b20e2c1c51b9107ce12f85930b9a03620ecc4b709bd071e0e380eb1452076466a8ad5004227940f984e902862b441578b47027507ce63b81d8838f0f6423283db15ba097c27b81d919aa2b5406a802106d215ac28484e109de2ba457182610322) (ReplayFast.packedGroup 6 0x1f82517c11d0065255e2ba857912ad278e29b80c6939f2a6c5ba4297881a045c14b49a98572155a4c2c41d0f0d25fe2078a5119cd0c0e243830292fb01440f7468785de1a1a32cce0908dd195632c8655147d25ee2938d5c92f315c412d43bb891615742ab89f508620eea4bac4f109d22f0a4b4c9690ea71d4c1ca8393163d1d4e62d839916451ade35b875307260e6451e4969964a319c1cb8c5c92cb14dc28249158c8a330a487c27d04a505be48d816f08b2088e1118374911f323c0238d76900b08dc40247f18ac2170c06380e51aed108e2e382a8802300442114421802210823f3c01112c91f5e0088a788f47004456a42b980220ae22b0c0110ac106b600881ac8f0f0044534475f8022335a398c0111b2d07f600881fc8e5700445b3469980221a62394c01116fd1c9e0088ac68e430044596471d80221fc2143c011050d1c560088b3287ef00441fb46ff80222d12314c0110c511b1e0088d848b8700443c345458022320a063c011018d0fe600883f8806700440194409802231e21c2ce2d058239aa1bfc56b17510c0e2978dca8337308c556847682df1cc40b78375044605be181891b0336120422987270812151448c897106fe1f9c0cf81131b4618ec31f86650b8605bc0aa847706e20e14287897e86ff246c0cd83030902246422985590e3a2c1c1bf888f11860a0416081d7145e33644bf8155070a11da2a2c91b03360c0c39384530d8e151400884811bb215f43eb81131b4618ec31f86650b860fdc5fb819902de055423b8371070a143c48b46c783361c7448d83030e4e10242298559160e1ca41bfc15b0022376465c828307ee13dc5ba8bf709e20dfa204c91b08a61c7415e840912e2390416788c28813246c38e8453081215162be890c88130af42be8e41059e22a2181c91b0e4e10244b7879512320c0c4b4845312e2103437f863b0cbe1d0c72d871488131c9c48d822308a61cac2be8909121a0c0420686ff0c76197c72d89150a661d0c48b437f8902102429c837f0ebe0ef40bb8d6285a7151454c4297852e1d5a0cdc7310a16066c38e86c705a61c844bd8919111e230c0eb8281022a0b044c28a2f09561c52390c7210e5315f444088a903ae04544c284ad0956245c299891485a71e8c2ac8b070d8e0b4c48c88c30fce0b040cf89a88d8f1e8c39386c71232103c3948bef0fcd1ca616782831cd20a8c293819d039e1ca44bf471592fe14cc4be46c78022103c2be82230e2a121c36387d70b7e06641fb84a68d8f0b3c1418e690546149c0ce81cf0e52245a1bac919060715fc4bc42d38a5e15641ff82238af625d20cec9cf0b5d066e48787aa82e7103c08986c70606055c25686410b7e18ec31a863f033a066c32f8665196617ec2e184c908de05cc0e983750b92088c169490f8f461c9c48789e30e61243e487897f0afa245a4f1c373060218924bac57d1221244e01689e2921f14cc28247ab92d215f448447a392ea1d362be890e8e6325bc395c57d12151c9e4bd87218afa244a38ec8f10afa2372389c481070a1c0e6b184768a8f11f42a8851d08e51446180890a85a70b4c2a385108dd3004408f8b588d7b2d6c09d46b78d7a28e2358c4871b951a36091877f0aaa325a336c20513a902fe23f87a2802f1a340a18a308023005c2be80110ad602fa2fcc3cb065d12ce2968c9c8523196c2f882910cd902fe00b85790f5501ae2968b0c8023005c2bc80111501019e0918c970aaa0a92008c0171c8e00440338e4717f6117438e40678afa1d32008c6b10021005e03380170d621c4a033c4b31c69008e1058a8a802f005c2fc8730802f391c2fc8731096602fc0358067002e008c35b827d09fe07bc35885e28bf315d439544b38e560af438985750e621adc25984ff0e4112ce25987270956131415e85750e620b3c3748c290cda198c2fc8ce30e0512ce15e87130aea13f439844b1896212ca5a7c57b120d2c3e2b58c0e9603042c4224877872a08f239bc73710ed2a7e54f8b0095f32be40b58169169d2be60018167161d2a7e54f816d02ce2be25ddc47d090a10924c0c981164a037458d4981819e0344627407f817a01fa118c2311621246e4c089190aea246a4c0c5790afa2602581c087011a2c0a19bc49f066d1cd63978734938b25642be89c4976309ac13888a4975f0f241ca83ed19d6027a4b2c965175d2e7e2ba884095e3104449348f38aea23ca211c5570843108c2108032844b0bcc112458795e2161c57a839917752b1656288da972721c4408826f10850ebe1d78610971710d464a451b8a3632ec26f43b7876e35fa5c2c079148e00e40014b6987ba2fe2279cda709e600c41014b5f958235f46b245838112327a19bc3c901b60cdc68b43d7869e160a13dc0f104f60f641eb4b3599e615a2407c57b101d2c265848002964f2eac09e8bf49617022c12e8cda8e9733a410e470186021c043a54353995630141a94aed818206aa3bcc1571a6117de0d082c30ef1170667385f70b82068465e4ae98af62b62513c57d11fd1de60888ce7144e1de2573c2e51c4d2b9600c8c6e95c71f8408888ba95c3023c129412f805e007c097410d8aa6154409c810c9353055c2f9cbb90be626a256fc1d50da52b762be8906919738ec32048bd99fa22f23f9c7f3022604444654adb8aa6214a0bcc28102f129b65df8b850286))) (q (ReplayFast.packedGroup 6 0x211444d846108c621bc2af82830aae0c0c1fd8503097a1dec29b82a9031e07b40ae805118461b441de440391361184437855f0506155c2548ad7166e073c65c82bd05a60df4481870b099105ce0af82d306fa240c3b187110f761c2c2638ddb080605cc44a4845908a226e370845710de142a1dbc3b70f7521be2af82830aae134c59b486385060aa40de822d0506218c3d085330a05218e3ad8b36908b0d8c231482d9762258c215cbb10855195632a8dcc8e1b09f4386432992460ca44994715924625841b9894a89af0c34604429b83162112091c535018d019e38a806702460a6c26b47438a4a140a371cbc1045910ae136888c876f15d45564255843e0dc469a40a58a5a078c27d8c0d1a562034116825904aa02941db41738e86044c215863b0cbe37340e986e3113605cc43f4811905a20445a9482d914a241c3ff89c912c626f4110815704d62f42408c26d0afa1f8c47689611376252a3ddc279102221bc41687bb1726218c4ddc22102ae2f4242dc40f10b525764ae89c692032d3c48048ff8aea15dc47f45a980160a8c0ed85a8920b21c42be8842813302642be837c8fd72f9442b47a9896e140a3c4c57b127d130e60b85c709851da656e88ec86fb258c3ff819f06f91c2e330863d0afa1c2c5c0471192c21ff448289bb17de268a385c7e3022624ca373c3e907ca1faa356c7a90d5a1c4437387690e161e2259fcad71bb2004257fcaff167e000a5c0c9411b4624ca04cc88d0fc6248c04c893292bb15f44ae4b59914a2d4e2be888c969b15e43474465807611924dccb0916a51abe23e8c9a8987130c35747ed85f60bfc3f646b7834a1ada497cdd916b1139e25584e686f70dec49742d38aea15e42a182d312ad23ae23e8d8b0e051f162ba88ea87ff149c1ff46b7833e1f122c3cb4d0d6e04fc2c34903934226e448187fb17de256253ecc17187d148e3ad85228b7f29f42df8bf08ca3194426442559a0209522dfc34d17e50df64d287ff137a16fc48342f786fa0bda5bcc25304b614a46e34b77888a0aea5a5cb4705751ba65df81db03c21ba2580c08f012a02f40618b00967b157c59e429d8abe046408f829d0d32155a59ec1df096a1aaa4c2ca33145a0d3457f8003169605a459e46ab8d5626140194b4d97022de45bb4b4b96960d345a64c43805e0c8a1d8c3b11cd12cb625a8b2c92ab310c54a45a9850e25522d3c5a90b4e032c5924c43985a0d3c61842f385e63742620c057168930fe02b8322987b30741a78c1e94c313745304c29989a312c1a68aa894c329841914c17805e007c09448979956225a346c55f021e0a743464c018ee20fdc298420f842e08541078c0098270adc0a547df9bee37322c0c5810fbe38f455c4bc39c0a012c1554a2f8a5635724aaca2f05491f7e72b834b15651c06047809507791a5e7258c688d130a8c1528055191908061008bc28c7f0bfc4e886968b6f080c15d435387ca0bec1a9413392c21a2422e813282a312ac38041338d1211643ef868912aa114c3ef892f0226245c41f8077127a368c31f85b702a204cc1678283057613e4101801d0b8e02045264955922e255422c892f05fe044c217863b0cbe13340e78846958f2bec18a8ac6833711f438183dd0716066c017815c95e312bc2a54919811e02f413e82568d1f24c448c89210d1e2522288c2fd0a212a465488af0981b14b46e54c098a563972602c5670aea2ea449f4a898a560c345444bfb8342221a1cfc4b5073d2fe62758448972b067c3f04b8b84d6225a5a1c55b0a5a2aba390c26d1109019e0338b43061e1c82515c22d04b10b4e49882d31241253604180471c0a28aa08dc12102361a623b0c7610b62074c439437b910624b41bd88e08fef2abc370475988961d6225dc5e515f612ec19547e18fc206943fc46ef8fee067c377894c89eb0f7c27a44999bb22faa0d3c3cd0931036e06d81a68e2b1c54091cb4302452c0e1748b8a870712041c1498f805e263a531c089160510e620b8a628303060421c812a84eb097c13a432789020c9a311c2831729098e13186228d030e5434040058322001224cc191093107ee10481fa834f06440d347218e422efa3fbc7dd034a1fda51cc57514711c565a18714976f155452c8c22886b155c66f8435176d2ea622586e0960b2c1420d87869603101c1de4af195e22492391c5710aae2bcc580468d8e46155a091c1230d1a325c0f38ba897d714dc2b04be781fa04b2404c80904de20ca5f2c57d10652f362578dce978306f42114ac78aa22b1c34c4bbf85460aac08f82868dd31ba414382a496cf01540194aef85460a940c78aee88470a14211409981322d9a56bc47d15ad1c3638682549753077c2044b7f8a5e35725b3c11300052d6e2ad852b07fd2ab62bc884089af156c26b8aac96b311f42108d8b08e52b5e2a88ad691d715e44754a318aea28c2059c25904aa038c0594b4595e604a2599c7b31052055c41b41cd85620732534c30f14d112ee25c84bb145d2cb62a985510ab60efc4294a69896a0c6c5344ad58ace14ea563c11b192d2ab621885568e1b1c3412b4a998a8a12e438e42cd88fa15ca165c2cd059620ea540c031003e07b253cc55d082a155a534c55d08121caa517c125145d294618b8728947b2eac0a18ab892fb09544be8256947315e445d42c785960b1c45d4a318af2) (q (ReplayFast.packedGroup 6 0x118c03380990a6612d416984df0ae2156c59785371586079c54187f10b861b744e6838b1ae2330a169c2f9013233fc34286370a660b4c67f86850c6e2b0c2ba8b4d1ad60b9c1ee838a85a715d42bc8a85195624fa04cc29d01322b0a144c30f0636374c37f898f0d3229e20f1c13910a5026604c845703c60264228806719fe1a0c169828909121b2c0f1809908a233fc342866b0c6e263c6ec82a902761e8c0d480c70af20f741bd8acd08ee102c0bb81751b3a0dbc26342d38aea1b542bc85430f8a2a4445d8af112b50ac66b98e00855335cc5fb42a181a22eba144c289053b019c56a428980ce15d42bc85430f8a22ec571868a81b310bc3c880d883cf15d451885791262058445d41e383b20d8c04c411b8aa2046c64b41cd8aa22b6a0e1caf30a35062e140856282e70a2446c4161822e15043608568826714b412d40a58f22279440e40998ace1422033c5670019005e049879d0ae22462008c0a70d99003637082830abe0044181806703c2076c59f800d0022005c29b87350c51019e2af800d0022005c29b848905061dfc15484330232047c2e1862917ee2c141fc84628023019c00b8537001a0294008818f0132024466183f709310266244818b195e07b401480c6802300342af8aaf002e019c14182a30552046408f80110132114428540119bb206b40084099801a0a0c15481190efe157c00b8067014a14dc6618caf018e02646e840a58abe2abc299853080cf00342af8aaf09b6005c27d800d05060aa42af8aaf0a4a14b41148017096a23644af806708c61cd44d440178a06005c5a8800c80a3023c05e8aca802f140c37080a503be078c006828312be157c2448aaf09aa155c3918017054201442544017821a1e9400b410d99860a6a052c503001a0294296855f0fed03564168b92814b1b8405285028023004463f81cc814b0144006855f155e1494114827916a20a0c154811f0232043c15182bd0efe0ac43cf892f198604cc14e80330d3204345818739018237fc05a850906d20664052890502c2258c491888d0e2a10ac06a8b1c82c32ec42be82db1366269452086048267157c04c84cf0aad0436006855f07d62aba052c2bd19fe1a1433586370d1a15e41bd40498afa213200bc6990021003600684f102650036024828302e600341508689057500360068133014a01240ed81e10a6605cc370855f0506297429b83030dc6066c00b808f017a09f40d5870d15fa129c2288062814b1b84086800d026614cc0248d91031e02940ae84830c460af4193410d801a04cc05284fb08ce0a0c0248133001a079c59e8d090abe029425a8b451006106c5ad872f02190296141839f014901260b9800d0266012459b85330dc210cc6a884230506157c37182b317f20ae4027825904a615c46428d4f094d01260068049083604cc00682830abe2fe41598d5080930a0c02482bd0545012659b81730266012429982470b8e08ac19340a5889a142a024c133001a0a0c2af839f0092070c3d04049801a0a0c09988030836107c0b084fb073e157c59b85c7009202941158d51057a09e41698cff0d0a18dc2bc85750d1d02ce11680b282e72ea400640178066005c3f34133801a0144370410d8d5a2a6400b871c80a31144284401782be0432006c00d0506157c0b9801700a201541508b450d1213b415d405180a213c400b40a58a560292028c051002e00340b985c70a6608b4099852f1a1e0964055827c82671b84141800d02e6005c02885330d6214ac1df82bb057a171c1168131064e121c38183710e7a308c080890516b227140e98132864f09e439e82d390221eea028c05105623542028c0510dc1070e29680a5896a310426f4051801a05cc0e180511aa20af400b810f033602941698763138a0df4388857d0651070e299801680a3005c0068173050614cc37085c7044e305c0cd83bf192a0aec4018050802f05cc00682830abe005c02a82a102521a240808852802f005c006817303861184141855f11d61ac429584c28387005c0068173182e0a0c2af8327192a1ea42ab4017802e00340b985c7038608b4281852d0165070e006855f0a06012625b8c4103b1005e00681730b8e080c00681730506157c00b810101f6214c15e8c55009203f413c810f08c21abc1db881119fe15d42bc86851262290449f40498abe003400b87a915e5005e281800d02e6171c60b812900ae100c1158283009202dc13c855f08c2066c09d815d192a0edc2ab84cf0ae6128c0e18811002e2a5a219c093011e02f448744039a1215140ec41738dc20a0c006843308ae100c401850a8133009c015842480a30af40b9400d8dc2026459b81cf0506003465c87a10a660c0c15e819b0b0e0b4c1be89030e221c2c6e6400d81322cdc0e780510aa2218c25e8a81031e2eec3688aa3084a0034381837102670a0c2788b75057a1cf44e287df139215f4099473d8af233fc342865b152e15d436a89571bb62102368cb37097a063c540809900a2161c21285330335161e55184bd81322cdc2af84db09f6368423140998dc2140c14187a10a06014459b840308c60da41b18ca50abe154435e828309b609e45ad82cd0ae61cf425180f3097a27d404c84c78aea15e42c38920897b342409144a98aa20a0c2af8203139d100e22b850882e7066c0b982d3120612b438840518806) (ReplayFast.packedGroup 6 0x78e15e810105960ae41a98cb900aa077c0f1871c85970ae40058af705950ae615c831b020213e400642b980160404165831b05060af415c435382020af46a8431b8636040415e82168677040414182bd0549085e1418cb9042e077c6a8431b82020af418742cb859621a41648958861f0a0c06c8cb9023a07d46a842c7858e2b12186caff14660d2c57c8bc915f221545a041e38ab6154425c81e285ef1f9437387f883c71bfc0f1803285870cec17b41e58aa20794204414f8ab613440a741478ab22c1a080c4d5061a14ec22984590586117427c814715b20404187832d06e20d4c18d437189aa2d6c186431b8b520b2418d42c38ac60b0c2b4431b8b520b0c455430f8a7e1502186c00b10410b561fb8bf68583231c47a89891122262c1408bcc833b10542ae87730f15051e0ce81468237134408d421b9696273a080c1010a850856101891318e1074e18683190dfd053e18d8431061e1caa052c7290781005e26285028017005c005800c80a305546724029822e216200bc53b0017002c01384c5057a014414180a5002e114c5ba84f101b1005e0528027003200a46a881ed1972005c09440a5889e00a414180271a062dd2028c00b003200ac26280a500a2117422c83230436040417f8b39017a0064648843304fa146c37d814e80a30294262800b167202f400c8c91011e009c04881d3025a06c402884cf153e0854516421b85861bca0e9c00b1ba6161c05284c5167202f404a808f012610cc56c827d0a361bec5e5826d162611ac60c40a580161ad416086b88017131415e800b08a61164052828305720362052c21b0016029423e82bd08b211742298559098a14140ce810105fe074c16a8537093213c44f185c301ca07f4254839f16f10b5600582bd014a1174262850508a62edc15c41d3898a2b640f5851b04f2074c1368c11199601dc545421b857a002c22e8453098a141410d82830573156427484f1139d086e00582bd08ba131428280a508fa11642298ad9028e150c17f853309e212a4239857d06e2189441f41018592132206cc283043632e410b81db1aa1029615e800b08ba131428280a50572036465c840d020103660058453014a0ae416a845d098a141406c840d8a6e18a206cc40d098a05bc17f876701b218ec32f84cd03aa14cc45c440d881e103416188cc85ab002c22c819c85730af4262845908a60b5414182b885ab116422e8453098a146c2c381d3033a103c0b7863f05fe15a43b28e30833b0b0c20b40a580160af422e84c50a0a116422980a505aa32e46a881cf020230ec3f5885b033a18ec32f84cd1b9a0bfc4254101850611642ac86230d12040462882ba85ab0a0c262845908a60ae608c8aee851f2fbc41540a58016116422e84c7014a30ec2c381470a86103c3b388b9058220fa052c00b08ba116456c82b9028e150c17f80a50c7618d432f85fb0afa1334409828f10522ccc16a44c788b2117422984c515b2051c2be816f0856131a2c3c58705860b2445845a990620b0440b4587906e0b0440e42b9899e1ec416087b2828f161c40c400b857a002c26a8147197235440ed82830b51002e15e814709aa002c26281e19aa2076c0f08cb90506156422f82b90fce14142ac878709da2eca2d4c45509fa085a2a0c5411079161e1608832882f0b24456400b88b6135415e81470ab20a0c00585a9082e32e408e84c50f0e141229fc2c90a7d158e2b1881a8ad30b244574563858220d22a1c82f058220522a0c2c1104514fe16188b6898f18fc41a4147828e116c27e82bd09aa131422a821b8506046426382a7031e07d633c8b7482330a0c6a88cb9023e04646828b74828f13540a382bd0a7e14b42a082c9098a0a0c4438951122224a4321807705fe133433185d9043607d415d855908be2d1c27485048a8315fc1418559098a05bc282857b12620bfc26686610c7a1d542058dd08a7f135414184c5057a25d4282452d8a5a219c2be88388a5b15fc2bd88408a370b24161887289ab2ba426a82c9058622ca26ac81f058220e2267c2c905861f2a264c2c31151051e15e81cf1aa213140a344c78b8e085e101842c828f10ac2bf8736828b051453b81471711084627689fe841f000c584823716c5081e2bd8140829f304410b8a8e8047081c0114145828a053c52d4023841e008c54342078422081c10a8a928987111469b44c185162eca25ec6bd196204ea21cc78108710e061c08d1e89531564241c5510aaa273a23cc57d1165119e32d8da4885f01540f8442d857603ec5ba442b898a1d821e1c01900560c8c1e14423890e11e455f80c687d7024c57043d7809a0c8a1ddc6ed1985064e0c98b87032e2f820c9c193032a2eb21dbc7d7006300c436c439f8d262dea1c2c01306f70dec4ab42c58af20b14009837b0eb10b162b3800d00260dec3ee88b5070a0b1441d438582c224aa1bdc29d06f50df6180842c86f7159c0068579173e1f142ba88bb03aa338c2fa865f099214fc59a4329822a0e1216dc20d05b505ce2608172864f29e41dd430386ca223a16dc3cb07ad0b4e36b815e84030624707818c83cf1f343428cfe81332a341a68c1c80cf15d40a04013813212d40c580130866079c0f2830f00ce1bfc2b384b505a20804534418b83ce019c2ba8579152e30143e28841031622ea0f3c0670ace14ec04c84fb0ace))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac612825d0bfa138429c8d3506c605ba055c053185e038c06f8a95019e30c40558135048a0fc209aca950046119460140ab85c6033c61883cd034e0304505858f0c1e1a4419784e1087e110429c8b9b0a3e1af2007c0e117da06440718c2700ca033c61883cd034e0324007858f0b2a164c3078633161604d41f68c2505ba0e445b4400f81c22fb40c880e3184e01940678c31079a069c0648a0b01560fb41c881ff184a0974585800f0c2604d20ffcb6905e6186a007c0e3184e019406480c1001e0b7c2d28c2b0bba014c1b183b0826b069c0678c3101c6309c1e680c907da0e4470680e117da064406f8a950182282c33484e10c36309453585c5092e11a45be8556815703845f680df00ca033c61883cd034e0324317862b0c2602ac0028583001e21245e7832f087e30e2055c0e3184e0304505825d184a14840558739071502ae0718c2704ba309406f8a95019e02ac6184061819e30c461983cd047e04d461782ed03fe2c5406f80e3152a309c12e8061184a18bc5b48593015702ac1d48a671856008c13041ff986608fc09a8c2f019e30c41e681ff0b4218cc03041ff986608fc09a8c2f05da02f41708a9501d2039c6138bed04ba30945b485210722328428a81ff0902300c5ae8c9b037a2d9a170c135185e033c61883cd06be309c0768bed05c205245ae435f85da069c12e8061184a18bc5b485930722291c132823c85c301bc1704135819e30c41e6835f0c5e18b42c9860b0c3e166409a8c2701c603b40748b1517da0e540ff8b5d05c32124150c447077d04d60678c3104ba0b8458a82a1026a0e74234846b02ca057c5e742e181be2a540d380cf18620b5c615803d072609841708ad3060e084c32a435f834e033c61880c907da0e4c150423f819e30c461983cd00122c5406f80e1152a08fc0308c2f05ae0f24615423f952a017c0678c31079a03243158583047e2122030c1a7019e30c406483ed07220d8450584ef1c1a2e4461a4009819e30c461983cd034e0324060808700122e6c03081970b4616b4315860307da0e441cc8395185630bc1b08469092a10fc6c04009819e30c461983cd019200245f680e7152a017c1af8583047f08fc5e7435f834e033c61880c90c560fb41cc82a185ae30aa0e5ca95006e309c0678c31079a069c1ca82a10cba08bc11980230eb63092004c087019e30c461983cd034e072c21f85890c0e001402f800100122a540748c2706be30bc1ca82a106f208bc11b82330a1a300c6c88c2486bf017c54a835f193116260d380cf18620324060862b07da0e646c08c2a839730cc0c88087019e30c41e681a7019216242d18a4b0c5611a41f68391072a072a2c4c1a700be2a541af84470e7d072e1b08c2e834f16241a480cf1862030416b81b909de10fc3218d99186603a406f80e70ea6309c58a8bed0396165c32581a68b130d240678c3112aa30b41a58b8d18550ec61738b6907160c84612850d09ba06dc60141cb8a2a329460140ef94ce3092067c0eb152a017c0728b15006e021c0778bed01e2309c05e8a0b109205245ae83bf01f610fc2238445185a063c6198191076216242c785930c1e033c6a0832f184a30ac16e84c30396015c01943b181d62a540778bed109205245ae83bf088e03ec50583491bde015c21d8a9d02520ec452f458980be03ac07880c9017a01e401183690fae085c16e82690b11190e54a8c3112aa0d446a68c2a81b30b3c57b80d88c7f1ed408888188c7715f44d94635891e156c6444255977217bc65985fb1b1209546ca462589ba0c72211c7130a5e121c2a7847508460fdc055867317ee03b412b462385c20e5c1e88a530139181621d8a5e8bc7364c5f3818c8bb310c4191420f841e26e22e3c01d1a8d17062ad85028b63324c2d888d7155621ea2d8c86911ae228a26bc56709ae004a2d4c57d115115a62be8217842e246a056c31903b202b21bac1af1691085e4788375042e11644b7421782de15a446182cf09f2114c10b456980160a0422987470ac7158c486454182221702135c26b0a81158e2be89708a8709b42a0c1d10f8d14fe44c826b10c101fe00c807e8a371c9c09d427584be2ffa00bc34b0b36182c30982df055e0c1c270801683ef06d4102827504be07da26acd5114bd10ae39b81a5085616c445a81d11111133e3f081a1172a2542011c0230bc50aae16782aa8783023c04a83c089932adc55d846b14dd08861108ba50f1a28fa263c3c914fe04d2067c0cf16150f261e483930cf512e607580df07790e9648981c085371a4c14d43a387460e921a3c34704e209b44414347912609ac49842ef85de0d1a20bc57d10ad10360ae8c22851f2184420828f10ad1026165880b106a09bc42e42cb85961c8449f439f89f205ba1c4c0bd04f90dc639c83d486a7006c621433b8e720e2218dce250d750b2e1388b8a85932c8451b834d163d0ae65378bdf069e2f6a0f1cb21146e0d3c59241db96da29341a68b6a835b1a5c55d40998132306a0c7cc2d07a630ca080cb7116d60d2c5b6400b820200340c784f90015063e0c7800b1a12030c29c400b831e002c39282c90d91063e0f182b902020af40c784b50e3a35420c7c2b902020a0c2af81e314ba0af41a9833b00aa076c08081e305720a0c19d835300aa0af42af818f1a0a06b45a541db83b61aac01984ed0981) (q (ReplayFast.packedGroup 6 0x3c4e0844d089e141a007c08f185a282c15181c114e234941258731184a309c6158def001e2c2a004ca0b01f604ec5a38445179e063c6168c3301a6066401b81690012013404b8bcf0546047c610809f031200ac04a848f185e188c26983251855002601b80fb027610fc0008605001230ac6a086230c2200fc617409f941607043eb873105ea30ac3118c2e809b0134344844f001901366168c3301f618140048127025630ac02a8427089a113c16f83050fd20e44162404180de06640c78005186605245ae884901f6034c70b8b15008205940ae40419872111421f8c2d01f601bc01b8041185e013430280091856301c1cb8e4e809b10fc0488c2d14160a8c0e0805515321cc46928c2b1bde08bc1d78d40808330e4222809101f6282c39c87d7054630e421f80fb000218140048c2b1a82184401fc599073a1d7c618400f8c263502004c0fb0c0a30ac01b806f069237bc1a88447193230c46978c39185e1e045e781650c4500160378199056e2122000c00104862c52000cc33001e2fb40678c31093e0f340d380c9010e01341f6862d0c5618c42cc85850012036c04e8001008200dc0028c03152a329c61382670141002601f8b5d001e2fb4004816502d202aa026c0cf18620e640268c2a807f033c6188c33001e2fb424f83cd034e032401f816d048a30ac0268a570139013600480cf186203041c883951c4230ba007c00f01821b1c0768b15184e03bc026859b01821b1c58a80e7152a00dc00480cf186203246b28877013e30ac61783911c41013605b8b5d01821b1c58a80e7152a30cc00781a70c2604fc5cd81050276058c21f8c2d009a301c07140b781821b1c58a80e7152a00dc0048c33001e15540d380cf186202f450580ff15622f3c0ca80b7017206fc14f87d705ba07bc0f484c509ba08bc61583991aca183418340b981821b1c58a808701ce2a5401b80ed184e033c6188c33079a069c06480231806291c2d382370b2209742cc8c2510ee027c11f8c2e816f03b461380c10d8e2c540738a95034e033c618805500ae008c6018c2b148e08dc059cced1ac900260078555019e30c4234800901722f3c23a8571090202cc58a816902d62fb45ae80e701da309c05b805500ae008c601825b185608dc1cc8806816f003c234800901722f3c0598b1502d62d741d981650aa6282c5a240b3801e155423480b908ea12042b883b308f62f3c0048165017a03845f6816716ba03fc02780b71a260a7c1438285070e02ca05cc00902ca29640074009819e30c461983cd001e069c0648243162a04f45f680e701da2a546138009009a30b405c8163173602ec0ac81cb179d02ee01b805f010e16e42dd85930b3a02ec52382650135072e0738a95001e29640ba813f16b9058e0828e14817330cc007819702c5002609e8bed01da039c1218b15186607fc05c8009039630b4071c0e3185d07fe06480cf1862069c61983cd04862c5409e8bed01ce2a540768c2703fe0914615800f092a10fc1238b9b020a04ea0ffc0370c9e19342e285930b3218c4523809b04da0fca09ec243162a033c6188c33079a003c0d380c90332127c15b8b9b048a30ac09e8b5d03fe2122123cc33018210fc2208d81185909161cc8a570739090e00782b701c2037c42441ff86ca38120b1c2b7173503be2aa8a0b045e08cc62a8c248157091c5e7400f8182282c007804d185a0d740dc806186ba110c343404d8182033c6188c33093e2fb43638b15009a30bc055804d185e03040678c31093e2fb43638b1501da309c030822f046e08cc0778c0280c303040678c31093e2fb43638b1501ce2a5401b805f01da309c1e681a7019208f42cd85a10c26164c3198a47026a0fbc13485c909262b041998c2b09c213741b18504809b033c618849f17da03b461380c10d8e2c540738a95079a069c1718395009a21dc2cd85970c26181c603849106ed01360678c31072a069c064822f046e08cc6018c251b2214341bc86210c0e164c3158a4704da0fba007cc3300c230b40078b15009a2fb407380ed01c6072c61740e381ce2a5401b80ed184e033c61883cd034e032405583ed0cba18b40118599047a08bc11980ee815703b461380e7010e01940678c31079a032406080bd14160e441cc823f1c1a30ac61282e71c4209741c5850d0156177c2ee85e10b26169470e8135032a2e6c02c8bcf0206146a055c2e7036e189c601404d810e01940678c31079a069c06480c10322038c0028cdb0b4a18ac05585dd07da2a541c88395073203a46178c2b184e01341b383b081c7033c61883cd034e038c54a80e9184e097461281ff0c5e18b4309861f0b32090c61782e3072a301c1e8837708822f3c23481631735090e0678c31047e145460181bd048508fe1c8839916d20b9c61541ff834e033c61880c914160fb41c8839503fe30ba071c191019e30c41e681a701920304055862f0c9e0fb41c88395073230bc6158c6d1c4102ae0378199034e033c61880bd1416184c424814916ba03ec1df843f088a2b042fc8c2b05ba10ec3eb84d4807b11a4710400f80c230b4619800f185e0b8c0708bed01c6309c06f8a9500ca033c6188c33034e00f40558c2a807b0f3401e83c907261974317862d066e084c305861f04ba0c1c32a8ad2815730bc0708bed0322038c61380df152a033c61881a70182) (ReplayFast.packedGroup 6 0x1ff43fd87c904de075c11040b980ae14cc0cd80ab80ae026c29b8dd90fe1026e02d800d00ae376404d8645025612641fb83f90155026e02b809b096a156c23e8c9b00b600342998dd90016181405c84990d960dac13b83f707aa0dc437e83f90dba0ab415a857309b601bc01180d51852213a05cc057013612d402d800d176e29e4095409f8aba10546e8409b9bb2026c1fb83f9013e02ae02d800d00ae14cc36e846307aa35aa04fc0570a66376404d89e301ca026423e8c9b00b600342ae8415180201345bc409b80b6003402b8bf7093235a41d9812a80b7015c29b8dd90ab21164229845d018e026c2e187a301ce2edc2e7800b09f205bc02d8a7d02560b3c2c0405b80ae14dc299855908b211746ec80c70132026c3d186c70b862edc0cd84f90706027c0b7800b08a6173c073805b059e0aac3a28580813f14bc24e874504b5016e02b8dd90a6e026c2e18533033613e423e8703176e031c07386c70ab208a40f581731b7a374402d84208137015c278856b0ab2376423e845317ee0fdc56b86bd0a6e14cc06380eb08b212a415d847305060f5436e814a813303b40788bf680af026404f8bf707b2015c6ec80c701d6026c2ac84530d7a293a04dc09f17ee0f642a385388133027c5fb83690a11015e23e8c9b0132026c0558c17025604a4006805708060362055c15d0765026e04f82a88133027c5fb847d1bb2026423983f90562145c5578d210ab6140204cc09f17ee0f640b2836b08fa326c6ec854f0aa2155420a841b05de02ac0bd8e4307f20fdc0fe80c7056210d4064800b0a1a149428c8cf702de118c06c85e31b5e00d42b58c2905920264131809b0b2e176c0db8aa08157153c04f847d08ee0ac428b8aae813f376423e809f015605d423b83dd0b8502ae23e809f193604c420683b31c3e04ac02a88470019027e6ec809f0b862edc055800d017635bc0ae802d017102ee611854f059a1d0c47540b985a216da04fc0ab001a1294005847d07ba027c29a8aed1ad611dc239815b08c605540bb855506c60ef4168850303ea25a4365818b058102de0658dad170902ae6ec847d015614d42e187030a2e3482055c47d094a23ac29c81a907ba11dc0bb827d015502d608a8800815711f4690853907ba11cc2aa845311d6056c09d83c708ba0d14005856b16ea260433e867904a602ac29884d9129a16044b487aa815711f4239855502ca117422c8559093611a41c88b5b077a05bc1818d39035a078c01a809d0b2e181c3258497032e0dfc1e78ba681430034029409f87ba191204bc45708b61b82037c5e5002501962aa841903e9018e0ab8254801f06240c380e5001d014e029895700a62a5c0298a390a76079c029c27901aa07ac2d8853b174501065cb8a8d02862fa2007c3b500c6364a004c469071d00161e583990696003a000c00517da002461884a50002259c004836918610026020800517da00040d88009000a2fb404b8a9501ae05dc5e7818300de30b41e580650002282c6198573032a027c615805319460ee412780b5026a309c12485931616309204fc009000a2fb40bb8bcf02fe2d7404b8a951866126c01c806f07c22554616809f014230bc23584c6814300145f680090306282c2b9809702fe05dc1d6829b190a008a04fc3cb0cba0e4c36383dd185d025e03d800880df002403d800907c200145f68a0b152a01bc04b8b5d03e6331c297809f075615ca04fccc703e619d46864097952a01bc615813f1736111c0b1813b005e0d74505848306a20d0c401816e80df00240028bed141601bc5ae813f1736111c0b18357090613ac552406f949207ca004c00517da3214004404d96720eda004c001001230ac64383e1141601345cd806f069225541728163088e0d0c24184ea80df01040b28b15000200246158c87152a00dc613806f1806008c6838ced1ab101be0378041001230ac04b8c2f012a0b9c02c836309ba359c19086e90ce237ca04bc04102ca2c5400080091856321c54a80d11b66166c309836309ba0b5c2828c2d09c21a42037c04d173601040b28b15000200246158c87152a00dc1f08a0b077e03ec02b803f087e111c2228d51038230b44aa8729196a30ba026c04102ca00040048c2b190e2a5409f8b5d05ae0d8c54a8b1507c230b44aa804d10ea141417384e10d0230ba026cc27162a137426c8c030046096c4024041800a2fb400081aa807f03ec302400f81a22f8c04e4009800200241a4835101062a52004c009000a32145f6400980122a5458a8c270082182c0048a95184e2c540208593148e084c309839900860be41f0800f012a0ef439d803f06ba30b2020c3990b36188411e8515045e08cc6018c25037a299c1158c2f0a1a04da007cc27152a0e6402180870c26164c52380230426003c5ae8041007e30b4505835d14aa06e416e841d05e22bac183829f098a0eda01fc2df07960cc456083070aca12ac01f404180be00bc07a8a55185a0b7c1e5833115820c1c2b284b1007f1944273400f9416043c09f8b9b001e30b41ae8163088e04ec017810709d60d0a007c2df15820c1c21f84c5027632e433f4005800a2a54004c36f0002020a002c19900de05244248b5d000a0024223842c801301040378199031e0014619819102922d7442480fb01a6017c505813b087e11145a38009162a023c02787870d32))) (q (ReplayFast.packedGroup 6 0x34093409b813602ec22c81168137116404d415d983e3374546409b827a02ec00580770136031205dc13d001a233c22c89b5001621840ea807702ba23f42fb80bb0fea28a429f8948823301dc08c415d80ee0d244c381c505fa04661aa81190c31056e2bf89b4827b04f40ac89bd042e11744da857f129105662bc8948813f027c195413d8aea04de09b857d129504de2be874d08ba031209ac57d1289037e2be893481a315f441b40c58af6250a057c57d128d02b600980ad158e01ba046c1150d7d022e5cc8263046a303a014c029104d02260d2899a810f264447b800b05020754369811f1bda26542ba89990ab202244b582fd010d022627e8d8d1325021e1ff8982810b02142bc80850aea1cb2042c0850116037c04580af027a022c06281310112021c046871f0e32124420881a108d9023604580c50262022404680870afe04d43be40c58116003405780850112023404380d10dea1bac34e80cb018a103c0d1865881a3022c05780d1026e1db44cd800b0a821c1a09bc137027b05d43c241378112023404385b481a3022c04280d081bf037c34f408b801a08ec09b808b0ab2368209bc08b0112023409b85bd196617ec09e8d8908de1044229876a827b003405786f50a261c2209bc00d015e02140448087027a04dc35286f51b361db209ec0850112021c34f86eb1b361c5a09bc0850112021c09b819f02e104de006869d02b61a8209ac411033e1962057c0af00ae019c057816a81a31aa4042857f0d3d02be04280af01a2015c06fc57f0d510346068800d00ae032c06f800b02b1037e02b800d0222032a068c57f015d031600686f0815f11a40428089026a1a7c00680d10dd50216042808b8e6615f43d6408582c602bc09b83dd018a04f404280c7001602240458aa717a61b1c06f82b314d9031609b80af018a04f62908228818b04dc0b4815d07ba1564043808b018a002c58b82ad0aae147472183ba826f00340578559027a04dc046808901162f54057813d0ab231fc67a8cef178e2f5c0b982d90ad62f720b9c72d0af61c7a09bc17d026d04f6043808d01162c641148a630ab2089c01681c9001604a4595853316460bbc1598b2904f22bd42208b1d05961b0a057c559011a021c04580af027a05cc58c8a63198636ac016810b1bea08b20b9c3dd027a02bc2ac8173154e051c6d5833a82e704f4362416d933604540654137847615ca057c559001a04dc0068169015e1564044808d011605b42468c9d159e09241c68bd482db0224046816d0f0a019c4cd80cb1b1217fc289416d82e605b40bac57f0e3505b6044808d02da36220b9c57f0e2d05b633b86490c02144c0b5c57f0e0905a60be855902ba15ca0b3c0570719058e006823b16190576006823a82b7023404486091b110566323851281a31be4068413d8ab2003409bc23b1c8504d638d80570e3d01ce5b28ba1027e2aa2038c07300e20122098c44f175104a66618b3102b9045e2bd885e8157121c365406180c215240554061860227441be400d801a0b3c6a88061001a0a0c229855f0262045c0dd84a91ba1033e024821704da267204cc09904161dda04cc7cf0001018600682cf026a003416782830016157c08b84fd02de2f0c09b809908be14dc03085810eea0c6c6a78b010b7e30a40f080cf02521eda09bc00d05060b3c4ba8116826b3544098c00d059e13e4141855f03be134c101821a822f2bdc08b4129899e09b435b8bfb0f7d049e2bd80ca823f15ec4cd411983aa2f12089c63f022604543d84117859e0c3a021c04310ce15fc4204105857e09aa07fc2e90bb103ee25f82c281df1f143b440e39472236a070c54d0399036e02c8a608087015c02180db10ad010e021882501a61ee4430800b1056035e08b87788087034c3dc800d08b20a3a002c0430009034e42080d701a61b3c2ac845308b2215c0708b0d01c6030402b8cb91aa2047c1d284db0c5207b2070c85d104a2b6407040e38d9e038c24484a707b2031a071c05710c2034c36781a901c6012406c845308b2217442b84a508222fac091886b10da159419684af0ca6139413f86670c6e1d5c3208825021e0a92071c84108ba035a069c0d3104a0b3c00640d381a6215c15e8aad10e2114c42e80e19c8220aa06dc45901b1034e42080d3059e035a06cc84101af15e443840d388b20b42068c1110f050126024882e819f157c14182cf0b5e211c08c811f1a0a2ddc69240cb88f2234a064cc3d151902ee3a58ce2817309b40e8874b0f2502ae0ea84cd1bc20a5204fc44d0bca0b44596409b83aa09c410e82910ba9026616782830abe13dc3a282a680cf289c472405b83aa119a02bc05701562edc04f80ab00b6003405d806700ae016c006847d0132308c6cf846309f6032c02940998176015c299805b001a02ac6ec80b905aa14dc36389e3013211f43818bb7013611c40ae8673100600b400d80cf03e2083c54b40bb817202ac04d805b001a015c29985371bb203246118155018e0fdc04c8bf703321b1c00587f301a21034114802d00362d6c0f880bb041e21fc43d85f31129034605c80c900ae37640558bb7019f108c6e840c98192032e23e80b90a9e3222064c41b0156016c00680b900ae14cc5ad80bb0fe629d45ac87690192075c4e240c9850223242f785fb171e268c14b89b081771f543f187ff0fa2) (q (ReplayFast.packedGroup 6 0x285c6b2839906a2005c012835d143100a601480cd037a35e402c80350ab6157c0f5822f19e20464067855900aa083450989e7141a35941cc850b002e0d745074055819e157c0668cf1037a35e402c80350ab607ac11780490ab202da014c55f019a33c406781bd1af2016402a80350ab607ac1178049023215640598029016f27844e589db1aca0e6400b84ef13b900a62b6856f078a156c2ac855d0abe03644f78a2513ee10dc1a480b702b200a206cc4e101b2283416d84ef1445036627082610b1e16443078599055e359427789ec816702e450d89d713d2285c0598260819b02e401d8a03023228244eb80cf113a156402484e10ab6142c1a481fa8077156408c80d90092138406780b90ab615b409b803b13c2275465f85d30a16033427786170692096c09cc9dd188e0abc4ef403b8092156408c80d9026e138406780b90ab615b444e803b1426142c06684ef0692096c5078c730b1e183c34882af14223204506403b8092046406c81370076138465f8ccf0b1e045c5fe413789c2046406789d3140204e450340d981b204dc4e9820d140104de109866c81b302e44eb8a0304122822066c04909c2156c2ac850b069204dc08c80b90abe03640668a030aea16c2066c4e1019a274c500813985b613bc50241378232033c05c89e11426286c503889d041a0f6c65f41198ab615642788502822f156c2ac8740819b156c2ac855d0abe0332067c36911a102e64688c850aba02e42ac84610ade0da425340cd82b216c205ccc850092156c2ac855f00a6353c6a48045045e142c00584e1087e15642ae855f06920ce416889d913d627f45108a1f07962d7c0a18333143a27e430881390b32297c06689f2809315642e04025801a088c00580cf0936012405c8025022a015c4b988cb11dd033e48d8049073e230205cc39f1235012648d82170afa088c00688a900160124229856311ba390462481188157333408b4049842e00342d4891b0ad205bc29289170a5624242b886cb1102085c2b3822302ce015c09b8373009209e406781d109b63052012c91b12ee11644b64005801a002c22e816f08a602e420b85050a6e05840ea8163015605a41388077000a00c433f8ca51b5e1d445598a4d0f2a051c0a04005951a05740238b8d004a381430e8b111836307451a800481571174282853702de114c2ac8389008a07f40558c1f01922a3416b8351183502ae0b7800d0062093419f8751015505a65878031194a0cfc3a88c2882c70d1c0f58279181d058600686a68173267c0ac89a10afa02e20accac3001a04d43428159150a18dc32081151471056602b81578aea056209ec48707860fec1e0408b9732022c1188b1a80cf032c6718066823724ec2be89ae80df046c037411f99f202e608c892d09fa24c441980b9023d046608c892b126215d42bd8933133620cc27f80b8823333e400688ad126212ac2bd899b00ae11744858453124a2a4419685650ca60a0447040b9801a22b44708281121601dc005813d0232220c05c89308233242c00688ad028e01ac48e893112560f9408c413d80ae249c470890b00ee003400588ad0fb204ac36f815f176a055c0cc8a45008e2e346f48453004a0c3208cc511023100864cd80cb00ce0454010410d801a1e2a055c7710b01004e009852b096a04f400581350d0a17c40b08ce3039e137c17c80ab0c6a043431b81630aea225c44941638ace07442ba80d882c302ac009852b0ab62abc47f4013827a04d434285f10016058400981cf19c623ca0b0c13d001604d434285f10026073c671810d09f618dc2ba88f911f618e410b40ab821a04f414681350d0a17c400580ab0026073c0b140ab827a04340b4816102d615d442b81d10156224a0b5c56702c2043437241618a5612d40b481cf09be0c6417c84fb09ae04f409a86850c6e002c0b084b50ab610a4655840b0d461caa0b4c10d027a0a3400581350d0a17c40b1cce3053215d4453410d827a12d4037810d026a1a142f881cf0016056e14c8ce30aea04443e9410d891a043425a806f03ba04f400581350d0a17c40e78ce30e1e079425a855b001629a40ad8556821b14cc27d813d051a123400581350d0a17c425a806f039e043418a815b091a0c54295819d198a1bdc054855b13ea32b41ec8aaf080d043609e81350d0a17c425a806f039e0434246800b14f20a240ad410d826a1a142f8813d096a01bc00581cf051a1d3c2468b830219056e2aa827f1bd610f20a9c04b171a137a09ec00d147104d60058cfe824f14ac5ce40858ab6070a00aca3b010a005208bc0850b55037e62e84dd183d03463e088c48177019c2bb890080c30c040ea800b00c102be2b585808137371c489822c810f026c04381350119026e27c856b011a00342c3855908b20854000813d06920d14006858701a202bc1a4807701360cb406f409b956a012c5de8c1d040a3132046c861001a233c4a4808d1132074404d89a70652265c2bf84591369026e229815a811b0034467813d010e26dc43080770016026c0988997022a02342bf85b3136a054c5a1819f0fe9026e09e8087136e218403b800d0016233c4d388fd050239044cb84b30fea067c088858d0525021e043800d119e002c09e809b132e132c0ea8042810f15f44a488370136003445884c5027a021c0ea800b0995026e05d809b08b2) (ReplayFast.packedGroup 6 0x3c2688058801f00142a9845308b2117415d8b75077e0d4c02c400588ba114c0dc800b001e11640028057001a005c01880350ad6002c0128ccb01b609e453281ad019201ac15d80011b56064c0348073079a037412f80ab04e901ae2788160806b003422e845908a6003c00580310372009402b80af006a0164156808d0102006c212405988ba002c007802508a606e40578047000a003422c8101194a011402c808b0f7a02c4700405998fa12a408b403588ba002c007802508a606e41ad80ae8063009436e80d90f1e297c61b80ae801f00c422c845d001a04ac1ec84a1094a00d407e800f019900d6006812b00ae270410040318062129422e805907fa00d404780471a7a293a02cc03109421294053818c806b061404883f68063114c22c845d000a00342b581b9006200940058cdd026e30a40ed8141022609b43de4031894a15ac22c845d00fa00c401a831f16b60c8a01ac00d001615ac252845308b2006c09d8006806301f460980b68023228443c8adf10f90016008845d009600c425086cb08b200340088031094a128405c8b7b0256015c22e84530372009401a856b00b200140af898500161fb42df81db02922aca02cc03108b214bc09e83f6806b1284093831c8063114c22e8035068a13e4008845d08a600d41a28537001a00c419f4035802200d405c848708ba009422c80110016189405740358022015c229845902de1174012803500b2002c0574059863a01641a984870a5e029201ac01108ba009400584dd015d005e2298138802300d4229845908ba004400b80ed01d20304006806b067e34ec36e80f10912349a078c00d001611640b9406b88ba00940068011002e002c229845901e203b407480af063a32a45a1813b001605ca00bc27d0023015c035825308a611640088535002d00461f580c700d6053408d845d004a002c035845304a6015c01d8011094a06a40af81470ad606e40d682b908d6319c55b834f18c1004608d8459018201ac4bc845304a6015c07982d3002215ac006812b0016059c29c84e90272001a0b3c2530a3e04e40a541478a42059a08dc05708ba020400f806b08a6006c22c8425028d001622c8005023d01ae03584850912121c25184a102360034005845d004a114c2098345015e32a40ba411b80d6128422e8489090e104c242853709f20c7408d406b824e0fac03580a71a5a129a0bac13b02e715ac003411b804a002c05784ef0a0a076429c40a788ba03941ec840480d72d0c053845d13c6141202dc00b127e05f40358939001a22bc02d891f023620d40ea8035081207ac13c8b0e80b705ec08d857b126e01ac0b984fd00b505ce2bd893700d624e401283e505fa015c01d8173127a375c6fd839a82e724e401282fd02e622140eb86d311c505ce08d8c3b0a5205d43ed406b927e05f40c3811f106a060c48f800d115e046c49f8177127a059c02b817309fe00ec3ed802506e601ac17d888504f210240e88c5309ba30520c3c11b0f12116449b4183801a22bc08d893f02ee20d40c187db02e6047c22c817c82e705cc0be4183927a24fc31a88850a86238a0bec57b126d05de0bb817b801a22ba0bbc52502361e2449b8177161a1f6a0bbc789126e14940bac1731892047a08dc93f0aea250202dc8351272046c0ba8941026a016c3424175927205d422c811e82eb046c255800b022a071a0b9c0570076035c471409b80ae00ea00bc017013505c600b83a282df005c1d2416b802e120a0b4c0170985058e00b84bc82c3005c10a404d802e01320aec0171579055e00b8dc6828f005c5bc4143802e345209cc0170d7904de00b827a824f005c6444125802e1cc208ec0170e55046600b8c70822f005c62a410d802e2cba075c0171535036600b8af2819f005c53d40cd802e1dc2062c017198102e600b8692816f005c66f408d802e155a029c017159d013e1b48b7f08b6013c04684fb00a5023600b848b1a22116c281404f802e0234188804f08b6105405f8dd3050612ec092811d0f0e140a046c017009e0c4422d8415017e374c3b9808d050604743c3850315121512046c04f0ee60c4405f81eb03d214ac04685c6813f005c086404f88b602dc4bd83110916013c09383bd0a06014c1ee8225071d013e00b844d009e00341688053013e13ec032810c816f25ec188848b087a15442aa83270a560282059c0170ae5023600b8e42810f120401d4079802e2c1a02ac3f50701012617f8024807700ec0ab8a72807700ec229808680772b0c01d808d137900ee2be80c4806b31ec00bc8d106de005a014c0eb12cd005e08c80cf0172156c2ac804909c2005c014803b13ae2854504889d0ba2333c2c787410172156c2ae855f18e601e45018035007219fc09689f0807700a400b80490232033c01d80b30172227408b85590abe15b405c855b03d625f40d9801d0cfe138429d80b70b1e333c0fc8054816f15742af8079007204b44f940b38abe005c2b680b90ab600ec0f5897d0366095c2ac80290092138408c80cf13c227540fc85d30a1613bc30b8349027100a608c802913b2157c0058559041a015616880008053005c05c855b02320124067855914362854504850b00520d8c50b402989c202e41ae8a19055e379c30a4017819e02e42ad85590abe03340f581bd19e208bc6bc803500b200a450d89d713d2)))) (q (q (ReplayFast.packedGroup 6 0xfc5b882f9157200dc5fa84531c4a1b1c59285e9189e04c400b80df09ba010c11b8133016a202201cc013001600dc5fa8c39077e04ec083803908b206bc246879a8073002c145808d006e2fd400a804b08be128c01d8187193202fc2688352806f0054006800b00962ae40a48a3d16e200fc15080ec802b004c005804b157200545fa8149147a2dc422a83be802b004c22a8013006e002c1df813b08ba17a4627801506ba318a00ac00b00962ae45b88039002603d4016800d0016012c55c805f09fa13fc03382030cfe0b7c0008099183e097c0da8014806f004c006800b00962ae402f8bab00d2117422d8455035e17a44fd8d6902fe313c5ef8b2501f200dc1ae8c6309fa13fc033820305be00040b5809904be005402681b5183d029e006800b00962ae40d7812b17ea05245b8404b86de002c03d8b2501622fd47028b8d0102012c5de8b7118ba006c60f8c4f164e094470a813b0b36318c634843f088a184c2e682df07a60cd413a84e102320002052c0130ad6049c359817b17e102865c68e050149027e27e80128137004c229837480a705040294089804a2db2042cc1d183605ec546407789a20212037c8bf129d01b60b9841f02061122033c01306c60da45644065949a05e45b640638ad6004a030c57b02d9016600580ec806b00d40074057802613fc22a89bf135607541944053801a06bc267812b1691014627c8012809f022408f4035899205ec09e4005800a004e0278013145e00d2027c035009e004a01ec06500ed004e0c78051007a00d4079805716b6004a028c6e5007a02ec08a800b006a339c2f785fb01b6014408a800b11950146043805102f900f6090811a806b064c077800d007a02e407180a70136014c0988035058e114408a805880a7014c01e80dd00c202bc00680e301de01b4087806f00ce03bc01e80a7001a038c0748123018206a403185ef0bf633940aa818501ca1582031c03d001a018405780e300c603ba037c0c9020a010a036c03d01ba018405780ef001a038c14082c719ce17bc2fd806d171e019a036c06d007a037403084b70a4a14cc0378c35068a148c1ac406f801a00f407180ef058e339c2f780a70136104407885650a9601842fa85d7015e034c0e8806e80b301644bf406f81e2003416380d304f203540a684e305a23132036c03d01ba0284030c03d014e026c077800d01c602e4163805302ba2d0c033801306e6018467385f50cca143a030c03d014e014c0ae80671686004c256818d01361044077800d01c60a0405c80e9021e027c08a803513c603c42b2813719a1014e01e800d058e029c04d80ef01c602dc0368778807b014c01e86e101de019c0308013001a15f445e815b00dd027e0d48d2680c32d0c04d800d01de14ec0c1857d013e04443bc4053807a062c03380ef00a605640304053801a04d201ec00b0dc200340c18053007901862be806e80a714a40298c4900c100f600681350dc203bc140800d01360284080857d015a09e406a806f028e07442fa85e70b16090411c853d043e0e6469a853505a200f4625419389361b8209fca8d172e04fc5ab40118e6e05d402188d50021064615a803081db03b405f4189830e057e2648179027b31945ed846b18c103b606b8ab302f2316206bc02502ee2ad2066c18916d502fe62e8ab902f6318a031c13d00850186030800d031a15f405b8035014e0b1c0af80d701dd018600680630026063405f8191019a1214076811f00c201ba0c8c57b0191018e370806301dd063e006818280c700340c1800d0a76057c242818d031e018c2be809e80c7057c24280630235063e05b80630069063624486e081e703cc02d418b8afa02b20c3c18718cd036e06d857b01b90626526817b16d9061e634846b17bd0586184830b080101de0b08076830704d4071417d828a00ea012c34b004905ee1a6802482f30d3c012417786a2009203ac075004905d61f4802482e711a4661403b88ea00ea0b7c4770075059e23d803a82c311fc01d415f88fa00ea0a2c41b007501060a2804080ab149c02a415b801605e20acc00b0a850536005821880530db4014414780161e4a09ec00b16c1013633f804c800f002c003413785fa115c01241358afa22f2073c0831c0a039c3d341278ad62fca090c00b1c8203ba02bc1270dc204840128ba900ae14cc08d803b01e20bfc72d86610c7a1e42093c6e1024200940338ba900ae046c521803a82431144370411b823e15f401a4101817215f405f40fd87c60092009c013138903ce009863a81e3004c4ae40d580260352036c01300d903b600987c281d3004c3d740dd802626ca06dc0131359033600989528193004c4b140bf8026248a05cc013131902de00987fe815f004c45240ad80262232053c0131385027e00987e280df004c4214067802636e44b04065882a00ea027c04f0a15004e1bd8159002601940e7800d14720a7409a86850be2056a032c567014e0e12009c57702b2004c0568dd300dd004e0e78159091a04d434285f1001a0a742b380670896004c5a182d100ca1dbc04f40ab8e9200ea053c52b009e0c5472e40a5817e00ea03ecb39086501de239803a80e70ecc01d406b8242325a02cc2fb004900d60ac89a4806313b4046401780ee0092007cc5f18b611ac5ec40058ad60014229845900ae13a4070806b077e) (q (ReplayFast.packedGroup 5 0xcc04081ef001e33542008ad1087203ec29980790046031c0ab804101ca022c407400f800204c4007401b800204c40028027003600bc20c811d0102000c1df805d0802003e0dc8058800708440704001800a117c000800f00b2000c00284010016051403681710069000e00182b5018a00c41014003800a117c2608001001e01641ec840701ca002c03881990006043c006801d02520614025401d800a05c4200400f8002000c087800508be002c27a8447088603dc08682ed0252059c00784c902ee005466a814a8003000c002845f00fe00041ef80f705da031c25c8060800332940228047001600940008081003a340a012c0050052005401c802500e500e60028029002a002c01c8c1b18960594102805280e7002c6268c1d03ee2c82001c00500e600a400a80031c0a002c0448b6a80073294022804700163814279800280e7001422f800b00e603345268b6b09ea0f7c07b8177021a2dcc19e82ed002a14e45b7812908022cec0554073800a003409586dd01ee01640398b51080101ce00689fb02560014005807300e201e42178085000a0034215402d805a080c075400380060002037c16b088a195a030c00d02da10040308015022a01ba010c0130262002c06b8175004101ce18e840100b1014e12f8013008e002c63a85cb0b32341c5908b1f004a00a400a400380162d9400181f716ad00e6009813100160034095805300722daa034c02d04063524034403b80e600ec043831c80eb06240b3407181da0c6c0524053801a04c456c805280c3003420080d10029010600681eb0e6e0102026c07b01cd007e00481af0182052c004800d001606bc04b81310f0210ec337833f01da02946a780230f6d002600581af012e011c70280831996020466e80a10182006c00f801518ae17ac026848b077a050c004404f801a04ac0d781130f6e2d22024c00d00a6018422f800d025606bc04d86ef009e01245b58ccb000d01a60068023002e19fa033c10b02120232010c00d0016008202fc0050a59013617b80fd02ea1fba025c20702d900e60ba816c806f04bc03b8c3e80271154009401789fe004a00ac00d0016012c00a801700d200e401b8c99017e00fe302869509a2036201bc00d001600dc5fa8017009601a40c08d69030e05ba01cc013001a002c01b8bf5002a005c0258069030204c422986dd1c4a02cc01c80ed09de0d0201cc4d90d29005e009800d001600dc5fa803908a638943638b250bd2313c09880a702ca012c55c801500e201d400b8445088e02fc01f8b7102da013418e839100f2027408b859f188a17b42bf8272809b004c006800b002a012c01c8447017e) (ReplayFast.packedGroup 4 0x5401f815300c20192008c0010012003c26881d300de0232007c01b0002003c18e8c0b0a0a352413c8b55002214cc515401b8002003c5aa8d030022007400d401180220004007835316aa002415b8124803b0044000800f000a0f5c22f82eb02d10066010889f0afe222a008c00f001a0004432896500320c7400482f9000a002c06386950092332c03c80a9030a04fc66a80110029006e011805e803300040078353000a0064094845e80330004007831d06a605cc04383a70165003e000813108621414067800f1872000c0338173003214cc01e8a510f2d00661ee8914801f141429b8005000204c4665843100163604007816105ce01d2007c001026236040048505000a332c218800b007614cc6e1818909d2100418b811c80130004002800b012200640158095017a030c203800901fe0c8c0988ccb067e01d2004c009011e024c0488001000a002c006831315f614ac26e8389091e2bf401b808b1bba17ac34d40098186000457280511a1214e2000c009000204c4005809100560254061807f007a0cfc01a400980020014004801b00b210040078a2f0a09003e000800f0aaa25d200dc001026206e2004c005009a0022007c051000204c400d813b000a064400789e300d6007a007c0010262006c09d8191019e0144002800b001a))) (q (ReplayFast.packedGroup 3 0x3c2bf80010022010c0078005012e00340658057133500462be800f8002025c08f801300b6002c006800f11be3904455400f80020da400a8005001a003c06583e71175003e0008097023e004c02d809f002e002c720811511ce054447440098002027c0098005012e0da41b1836f001a0ef41ee80c70a72149c28e875d027206bc00340018002332c0008009001e053c02880110406203442884d1003200541d083d91a8a14e200cc001001e0144573801104060314004814f000a117c0a2806d101a214426c84dd0016057c1d4825904f2022c00c40118002003c0288ae70012053c26c84d1000a002c00680110802) (q (ReplayFast.packedGroup 2 0x25c002800b0276058c0348043009e015400840078012000404f801306de025c002800b000e04ec0348043009e02a40084007801e0024000836f013e025c0068003000e052c01680a30259003e00480050f3100260008369002a0d8c00b800b001a002404980950e022ce41c4807d0ea6022c36d40098012) (ReplayFast.packedGroup 1 0x18c0078009011e000404f836f012e003400380c7000a000c0a5802d138100160048001013e004c1b1836f002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21876 : (runProg 6 (evenMask 217) (s21876,get4 s21876 0) p21876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h91 h94 h108 h111 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s21876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5057 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z958 91),Z6350,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2077 u120 120),Z7490,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3596⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z5235 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),Z6786,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2382 126),Z3854⟩,⟨⟨(R u65 Z422 65),(R Z5570 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,Z6925,Z1729,Z1729⟩,(R (R u116 Z2713 116) u120 120),Z4307⟩,⟨⟨Z691,(R Z5705 u120 120),Z691,Z691⟩,⟨Z1900,Z7158,Z1900,Z1900⟩,Z3317,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5082 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z6550,Z1032,Z1032⟩,⟨(R u121 Z2126 121),Z7539,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3665⟩,⟨⟨Z271,(R Z5300 u120 120),Z271,Z271⟩,⟨Z1328,Z6819,Z1328,Z1328⟩,(R u108 Z2491 108),Z4083⟩,⟨⟨Z484,(R (R Z5605 u96 96) u120 120),Z484,Z484⟩,⟨Z1761,Z6994,Z1761,Z1761⟩,(R u119 Z2761 119),(R Z4446 u96 96)⟩,⟨⟨(R u12 Z771 12),Z5777,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1951,Z7238,Z1951,Z1951⟩,Z3380,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5124 u84 84) u96 96) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6728 u111 111),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2207,Z7644,Z2207,Z2207⟩,Z3733⟩,⟨⟨(R u71 Z322 71),Z5358,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u12 Z1406 12),Z6858,(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R u121 Z2548 121),(R Z4154 u84 84)⟩,⟨⟨(R u12 Z549 12),(R Z5623 u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1814,Z7063,Z1814,Z1814⟩,(R u57 Z2940 57),Z4486⟩,⟨⟨(R u65 Z847 65),(R Z5847 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1974,Z7297,Z1974,Z1974⟩,Z3456,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5169 u84 84) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z6754,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7748,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3782⟩,⟨⟨(R u71 Z362 71),(R (R Z5511 u93 93) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1666 1),Z6893,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,(R Z4243 u120 120)⟩,⟨⟨(R Z650 u93 93),(R Z5648 u96 96),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1857,Z7102,Z1857,Z1857⟩,(R u57 Z3020 57),Z4539⟩,⟨⟨Z907,Z6010,Z907,Z907⟩,⟨Z2030,(R Z7359 u111 111),Z2030,Z2030⟩,Z3524,(R (R Z4988 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5063 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z973,Z6406,Z973,Z973⟩,⟨(R Z2082 u120 120),Z7504,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3632⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5241 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6794,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u126 Z2390 126),Z3862⟩,⟨⟨(R u65 Z430 65),(R Z5587 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1740,Z6936,Z1740,Z1740⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z4391 u93 93)⟩,⟨⟨(R Z702 u94 94),Z5745,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1919,Z7188,Z1919,Z1919⟩,Z3328,Z4644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z6713,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7581,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3677⟩,⟨⟨Z288,(R Z5340 u96 96),Z288,Z288⟩,⟨(R Z1339 u94 94),Z6829,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2507,Z4095⟩,⟨⟨(R Z488 u76 76),(R Z5610 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1765,Z7016,Z1765,Z1765⟩,(R u126 Z2807 126),(R Z4455 u96 96)⟩,⟨⟨Z799,Z5794,Z799,Z799⟩,⟨Z1957,Z7251,Z1957,Z1957⟩,Z3386,Z4716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5132 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,Z6735,Z1112,Z1112⟩,⟨(R (R Z2241 u111 111) u123 123),Z7668,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3741⟩,⟨⟨Z334,(R Z5379 u120 120),Z334,Z334⟩,⟨(R u12 Z1411 12),(R Z6866 u111 111),(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4168 u84 84)⟩,⟨⟨(R u12 Z557 12),(R (R Z5629 u96 96) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1818,Z7072,Z1818,Z1818⟩,(R u57 Z2947 57),Z4495⟩,⟨⟨(R u65 Z854 65),(R Z5869 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z7302,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3498,Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5181 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1189,(R Z6761 u111 111),Z1189,Z1189⟩,⟨Z2295,(R Z7760 u111 111),Z2295,Z2295⟩,Z3801⟩,⟨⟨(R u71 Z366 71),(R (R Z5516 u93 93) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1694 65),(R Z6898 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 (R u116 Z2640 116) 119),(R Z4262 u96 96)⟩,⟨⟨Z654,(R Z5660 u120 120),Z654,Z654⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7123,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R (R (R Z3095 u44 44) u52 52) u58 58),Z4548⟩,⟨⟨(R Z911 u84 84),Z6058,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2047,Z7401,Z2047,Z2047⟩,Z3534,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5071 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z6426,Z981,Z981⟩,⟨(R u57 Z2095 57),Z7514,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3644⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5266,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6801,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2402,Z3875⟩,⟨⟨(R u12 Z452 12),(R Z5591 u96 96),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1749,Z6949,Z1749,Z1749⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4416 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5762,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1924,Z7197,Z1924,Z1924⟩,Z3352,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5116 u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z6717,Z1077,Z1077⟩,⟨(R u108 Z2164 108),Z7592,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3692⟩,⟨⟨Z294,(R Z5344 u96 96),Z294,Z294⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z6836 u111 111),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,(R u57 Z2521 57),(R Z4126 u84 84)⟩,⟨⟨(R Z492 u76 76),(R (R Z5614 u96 96) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1788,Z7045,Z1788,Z1788⟩,(R Z2821 u120 120),(R Z4462 u96 96)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z5812,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1962,Z7266,Z1962,Z1962⟩,Z3427,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5138 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z6741,Z1121,Z1121⟩,⟨(R u108 Z2273 108),Z7705,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3754⟩,⟨⟨(R u7 Z338 7),Z5397,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6884,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u116 Z2589 116),(R Z4182 u84 84)⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R (R Z5635 u96 96) u120 120),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨Z1831,(R Z7079 u111 111),Z1831,Z1831⟩,(R u121 Z2961 121),Z4507⟩,⟨⟨Z875,Z5970,Z875,Z875⟩,⟨(R u7 Z1992 7),Z7332,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3505,Z4950⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5190 u84 84) u120 120),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1200,Z6771,Z1200,Z1200⟩,⟨Z2339,Z7818,Z2339,Z2339⟩,Z3808⟩,⟨⟨(R u71 Z370 71),(R (R Z5529 u93 93) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1701 65),Z6909,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u119 (R u116 Z2646 116) 119),Z4275⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5677 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1871,Z7132,Z1871,Z1871⟩,(R u126 Z3207 126),Z4566⟩,⟨⟨Z915,Z6126,Z915,Z915⟩,⟨Z2054,Z7445,Z2054,Z2054⟩,Z3564,(R Z5018 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5078 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z992 u52 52),Z6506,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u121 Z2119 121),(R Z7519 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3653⟩,⟨⟨Z267,(R Z5289 u120 120),Z267,Z267⟩,⟨(R (R Z1314 u30 30) u58 58),Z6811,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2426 u63 63),Z3955⟩,⟨⟨Z472,(R (R Z5595 u96 96) u120 120),Z472,Z472⟩,⟨Z1757,Z6976,Z1757,Z1757⟩,(R u119 Z2749 119),(R Z4435 u96 96)⟩,⟨⟨Z758,Z5766,Z758,Z758⟩,⟨Z1937,Z7208,Z1937,Z1937⟩,Z3373,Z4679⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5120 u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6723,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2175 108),Z7613,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3710⟩,⟨⟨(R u7 Z314 7),(R Z5348 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z6843,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,(R u121 Z2541 121),(R (R Z4140 u84 84) u96 96)⟩,⟨⟨(R u91 Z535 91),(R Z5619 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1799,Z7054,Z1799,Z1799⟩,(R (R u119 (R Z2874 u87 87) 119) u120 120),Z4471⟩,⟨⟨(R u1 Z823 1),Z5826,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1969,(R Z7275 u111 111),Z1969,Z1969⟩,Z3445,(R (R Z4918 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5155 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),Z6749,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2280 108),Z7741,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3775⟩,⟨⟨(R u7 Z342 7),(R Z5412 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1623,Z6888,Z1623,Z1623⟩,(R u116 Z2598 116),Z4211⟩,⟨⟨Z621,(R Z5641 u96 96),Z621,Z621⟩,⟨(R u116 Z1847 116),Z7088,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 (R u121 Z2992 121) 126),Z4527⟩,⟨⟨Z887,Z5990,Z887,Z887⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7354,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3515,(R Z4981 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z5205 u120 120),Z164,Z164⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),Z6780,(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,(R Z2346 u125 125),Z3829⟩,⟨⟨(R u1 Z398 1),(R (R Z5548 u93 93) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z6918,Z1712,Z1712⟩,(R u116 Z2694 116),Z4291⟩,⟨⟨Z682,(R Z5690 u120 120),Z682,Z682⟩,⟨Z1894,Z7147,Z1894,Z1894⟩,(R u64 (R u62 Z3277 62) 64),Z4583⟩,⟨⟨Z940,Z6194,Z940,Z940⟩,⟨Z2061,Z7463,Z2061,Z2061⟩,Z3570,(R Z5039 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5060 u84 84) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z6358,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2078,Z7491,Z2078,Z2078⟩,Z3613⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z5237 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6788,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u126 Z2384 126),Z3858⟩,⟨⟨(R u65 Z424 65),(R Z5575 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1732,Z6926,Z1732,Z1732⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R Z4370 u93 93) u96 96)⟩,⟨⟨Z693,Z5709,Z693,Z693⟩,⟨Z1902,(R Z7164 u111 111),Z1902,Z1902⟩,Z3318,Z4614⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5083 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z6602,Z1038,Z1038⟩,⟨(R u121 Z2128 121),Z7547,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3670⟩,⟨⟨Z284,Z5301,Z284,Z284⟩,⟨(R Z1336 u94 94),Z6821,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u108 Z2493 108),Z4088⟩,⟨⟨Z485,(R Z5606 u96 96),Z485,Z485⟩,⟨Z1762,Z6995,Z1762,Z1762⟩,(R Z2770 u125 125),(R Z4447 u96 96)⟩,⟨⟨Z774,Z5784,Z774,Z774⟩,⟨Z1952,Z7241,Z1952,Z1952⟩,Z3382,Z4703⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5125 u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z6731,Z1103,Z1103⟩,⟨(R u108 Z2217 108),Z7645,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3737⟩,⟨⟨(R u71 Z326 71),(R Z5360 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u12 Z1408 12),(R Z6860 u111 111),(R u12 Z1408 12),(R u12 Z1408 12)⟩,Z2556,(R Z4155 u84 84)⟩,⟨⟨(R u12 Z551 12),(R Z5625 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1815,Z7068,Z1815,Z1815⟩,(R u57 Z2941 57),Z4487⟩,⟨⟨(R u65 Z849 65),(R Z5850 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1975,Z7299,Z1975,Z1975⟩,Z3458,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z6756,Z1182,Z1182⟩,⟨(R u108 (R Z2292 u76 76) 108),Z7749,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3783⟩,⟨⟨(R u71 Z363 71),(R (R Z5512 u93 93) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1672 1),Z6894,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2629,Z4245⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5650 u96 96) u120 120),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7107,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z3021 57),(R Z4542 u120 120)⟩,⟨⟨Z908,(R Z6018 u111 111),Z908,Z908⟩,⟨Z2041,Z7372,Z2041,Z2041⟩,Z3527,(R Z4989 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5064 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z975,Z6410,Z975,Z975⟩,⟨Z2083,Z7506,Z2083,Z2083⟩,Z3635⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5244 u96 96) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6795,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u126 Z2391 126),Z3864⟩,⟨⟨(R u65 Z431 65),(R Z5588 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,Z6938,Z1743,Z1743⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z4408 u93 93)⟩,⟨⟨(R Z703 u94 94),Z5748,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1920,Z7192,Z1920,Z1920⟩,Z3335,Z4651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u93 93),Z6714,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7589,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3689⟩,⟨⟨Z289,(R Z5341 u96 96),Z289,Z289⟩,⟨(R Z1340 u94 94),Z6831,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u57 Z2509 57),Z4103⟩,⟨⟨(R Z489 u76 76),(R Z5611 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1771,(R Z7024 u111 111),Z1771,Z1771⟩,(R u126 Z2815 126),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5799 u120 120),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1959,Z7252,Z1959,Z1959⟩,Z3388,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5134 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6737,Z1114,Z1114⟩,⟨(R u108 Z2269 108),Z7689,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3750⟩,⟨⟨(R u7 Z335 7),Z5380,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1413 12),Z6869,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4178 u84 84) u120 120)⟩,⟨⟨(R u12 Z558 12),(R Z5630 u96 96),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1819,Z7074,Z1819,Z1819⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4499⟩,⟨⟨(R u65 Z856 65),Z5954,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z7308,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3500,(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5184 u84 84) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,Z6764,Z1193,Z1193⟩,⟨Z2310,Z7798,Z2310,Z2310⟩,Z3803⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5518 u93 93) u96 96) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1695 65),Z6903,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2642 116),(R Z4263 u96 96)⟩,⟨⟨Z657,Z5664,Z657,Z657⟩,⟨(R u108 Z1862 108),Z7129,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u116 (R u108 Z3117 108) 116),Z4555⟩,⟨⟨(R Z912 u84 84),Z6062,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2049,Z7412,Z2049,Z2049⟩,Z3547,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5075 u84 84) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z6430,Z982,Z982⟩,⟨(R u121 Z2112 121),Z7515,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3645⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5274 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6807,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2408,Z3881⟩,⟨⟨(R u12 Z453 12),(R Z5592 u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1750,Z6953,Z1750,Z1750⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4422 u96 96)⟩,⟨⟨(R u7 Z716 7),Z5763,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,Z7203,Z1925,Z1925⟩,Z3353,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5117 u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,Z6719,Z1079,Z1079⟩,⟨(R u108 Z2166 108),(R Z7594 u111 111),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3696⟩,⟨⟨Z295,(R Z5345 u96 96),Z295,Z295⟩,⟨(R u95 (R u91 Z1373 91) 95),Z6840,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,(R u57 Z2522 57),(R Z4127 u84 84)⟩,⟨⟨Z493,(R Z5615 u96 96),Z493,Z493⟩,⟨Z1790,Z7046,Z1790,Z1790⟩,(R u127 (R u119 Z2862 119) 127),(R Z4463 u96 96)⟩,⟨⟨Z811,(R Z5814 u120 120),Z811,Z811⟩,⟨Z1963,Z7267,Z1963,Z1963⟩,Z3433,(R (R Z4908 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5142 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),Z6742,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 Z2274 108),Z7706,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3756⟩,⟨⟨(R u7 Z339 7),(R Z5400 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6885,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u116 Z2590 116),Z4191⟩,⟨⟨(R (R u12 Z572 12) u44 44),(R Z5636 u96 96),(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7083,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z2962 121),Z4514⟩,⟨⟨Z877,Z5974,Z877,Z877⟩,⟨(R u7 Z1995 7),Z7333,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3506,(R (R Z4976 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5195 u96 96),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1203,Z6772,Z1203,Z1203⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7820 u111 111),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3809⟩,⟨⟨Z386,(R (R Z5539 u93 93) u120 120),Z386,Z386⟩,⟨(R u65 Z1703 65),Z6910,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2649 116),Z4276⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5682,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1879,(R Z7134 u111 111),Z1879,Z1879⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4571⟩,⟨⟨(R Z916 u84 84),Z6130,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2055,Z7446,Z2055,Z2055⟩,Z3566,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5079 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z993 u52 52),Z6514,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u121 Z2121 121),Z7523,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3656⟩,⟨⟨Z268,Z5290,Z268,Z268⟩,⟨Z1316,Z6813,Z1316,Z1316⟩,Z2454,Z4056⟩,⟨⟨Z473,(R Z5596 u96 96),Z473,Z473⟩,⟨Z1758,Z6982,Z1758,Z1758⟩,Z2755,(R Z4439 u96 96)⟩,⟨⟨(R u12 Z759 12),(R Z5771 u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7217,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3375,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5121 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1099 u54 54),Z6724,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u108 Z2177 108),Z7633,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3712⟩,⟨⟨(R u7 Z317 7),(R (R Z5349 u96 96) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6845 u111 111),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u121 Z2542 121),(R Z4142 u84 84)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5620 u96 96),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1803,Z7058,Z1803,Z1803⟩,(R u64 Z2898 64),Z4472⟩,⟨⟨(R u65 Z840 65),Z5833,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,Z7278,Z1971,Z1971⟩,Z3446,(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5157 u84 84),Z87,Z87⟩,⟨(R Z1128 u94 94),Z6750,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 Z2282 108),Z7742,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3776⟩,⟨⟨(R u7 Z343 7),(R Z5415 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1627 u30 30) u31 31),Z6889,(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,(R u116 Z2599 116),Z4212⟩,⟨⟨Z632,(R (R Z5644 u96 96) u120 120),Z632,Z632⟩,⟨(R u116 Z1850 116),Z7090,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u126 (R u121 Z2996 121) 126),Z4530⟩,⟨⟨Z895,Z5998,Z895,Z895⟩,⟨(R u71 Z2016 71),Z7355,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3517,(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5206,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6782,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,(R (R Z2347 u111 111) u125 125),Z3830⟩,⟨⟨(R u65 Z415 65),(R (R Z5556 u93 93) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1723,Z6920,Z1723,Z1723⟩,(R u116 Z2695 116),Z4292⟩,⟨⟨Z683,(R Z5695 u120 120),Z683,Z683⟩,⟨Z1897,Z7152,Z1897,Z1897⟩,(R u64 (R u62 Z3278 62) 64),Z4590⟩,⟨⟨(R Z941 u27 27),Z6202,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2067,(R Z7465 u111 111),Z2067,Z2067⟩,Z3589,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5061 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z6374,Z971,Z971⟩,⟨(R Z2079 u120 120),Z7494,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3615⟩,⟨⟨Z194,(R Z5238 u96 96),Z194,Z194⟩,⟨(R u121 Z1270 121),(R Z6790 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2386 126),Z3859⟩,⟨⟨(R u65 Z427 65),(R Z5582 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1734,Z6927,Z1734,Z1734⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R Z699 u94 94),(R Z5714 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1905,Z7176,Z1905,Z1905⟩,Z3319,Z4623⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5085 u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z6610,Z1046,Z1046⟩,⟨Z2131,Z7568,Z2131,Z2131⟩,Z3671⟩,⟨⟨Z285,(R Z5310 u120 120),Z285,Z285⟩,⟨(R Z1337 u94 94),Z6822,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u108 Z2498 108),Z4091⟩,⟨⟨Z486,(R Z5608 u96 96),Z486,Z486⟩,⟨Z1763,Z6996,Z1763,Z1763⟩,(R u126 Z2803 126),(R Z4448 u96 96)⟩,⟨⟨(R u12 Z777 12),(R Z5786 u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1953,Z7249,Z1953,Z1953⟩,Z3384,(R Z4711 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5127 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z6732,Z1108,Z1108⟩,⟨(R u108 Z2219 108),Z7647,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3738⟩,⟨⟨(R u71 Z329 71),(R Z5370 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1409,Z6863,Z1409,Z1409⟩,Z2560,(R Z4162 u84 84)⟩,⟨⟨(R u12 Z552 12),(R Z5626 u96 96),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1816,Z7069,Z1816,Z1816⟩,(R u57 Z2945 57),Z4490⟩,⟨⟨(R u65 Z851 65),(R Z5860 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1976,Z7300,Z1976,Z1976⟩,Z3472,Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5172 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1183,Z6757,Z1183,Z1183⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z7751 u111 111),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3784⟩,⟨⟨(R u71 Z364 71),(R (R Z5514 u93 93) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1689 65),Z6895,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2634 u52 52) u55 55),Z4247⟩,⟨⟨Z652,Z5653,Z652,Z652⟩,⟨(R u108 Z1859 108),Z7118,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3032 57),(R Z4543 u120 120)⟩,⟨⟨Z909,Z6030,Z909,Z909⟩,⟨Z2042,Z7398,Z2042,Z2042⟩,Z3530,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5066 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,Z6418,Z976,Z976⟩,⟨(R u57 Z2086 57),Z7507,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3641⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5245 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,Z6796,Z1288,Z1288⟩,(R u126 Z2393 126),Z3866⟩,⟨⟨Z436,(R Z5589 u96 96),Z436,Z436⟩,⟨Z1744,Z6939,Z1744,Z1744⟩,Z2719,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R Z704 u94 94),(R Z5750 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1921,Z7194,Z1921,Z1921⟩,Z3337,Z4655⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5113 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1075 u87 87) u93 93),Z6715,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7590,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3690⟩,⟨⟨Z291,(R Z5342 u96 96),Z291,Z291⟩,⟨(R u95 (R u91 Z1368 91) 95),Z6832,(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,(R u57 Z2512 57),Z4116⟩,⟨⟨(R Z490 u76 76),(R Z5612 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1773,Z7038,Z1773,Z1773⟩,(R u126 Z2816 126),(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5800,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1960,(R Z7254 u111 111),Z1960,Z1960⟩,Z3390,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5135 u84 84) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,Z6738,Z1115,Z1115⟩,⟨(R u108 Z2270 108),Z7690,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3752⟩,⟨⟨(R u7 Z336 7),Z5382,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u12 Z1414 12),(R Z6871 u111 111),(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4179 u84 84) u120 120)⟩,⟨⟨(R u12 Z560 12),(R Z5632 u96 96),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1822,Z7075,Z1822,Z1822⟩,(R u121 Z2951 121),(R Z4502 u120 120)⟩,⟨⟨Z859,Z5958,Z859,Z859⟩,⟨(R u7 Z1986 7),Z7309,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3501,Z4944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5187 u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1195,Z6767,Z1195,Z1195⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7800 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3805⟩,⟨⟨(R u71 Z368 71),(R (R Z5519 u93 93) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1698 65),Z6905,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2643 116),Z4267⟩,⟨⟨Z663,Z5667,Z663,Z663⟩,⟨(R u116 Z1863 116),Z7130,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z3204 126),Z4559⟩,⟨⟨(R Z913 u84 84),Z6074,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2052,Z7413,Z2052,Z2052⟩,Z3550,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5076 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,Z6450,Z984,Z984⟩,⟨(R u121 Z2115 121),Z7516,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3649⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5275,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u58 58),Z6808,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2423,(R Z3903 u84 84)⟩,⟨⟨(R u12 Z456 12),(R Z5593 u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1755,Z6961,Z1755,Z1755⟩,(R (R Z2744 u54 54) u61 61),(R Z4424 u96 96)⟩,⟨⟨(R u7 Z720 7),Z5764,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,Z7204,Z1928,Z1928⟩,Z3359,Z4666⟩⟩,⟨⟨⟨Z35,(R (R Z5118 u84 84) u96 96),Z35,Z35⟩,⟨Z1082,Z6720,Z1082,Z1082⟩,⟨Z2171,Z7605,Z2171,Z2171⟩,Z3707⟩,⟨⟨Z296,(R Z5346 u96 96),Z296,Z296⟩,⟨(R u95 (R u91 Z1378 91) 95),Z6841,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,(R u121 Z2535 121),(R Z4128 u84 84)⟩,⟨⟨(R u12 Z500 12),(R Z5617 u96 96),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1791,Z7048,Z1791,Z1791⟩,(R u127 (R u119 Z2865 119) 127),(R Z4464 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5820 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1966,(R Z7269 u111 111),Z1966,Z1966⟩,Z3437,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5151 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),Z6743,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 Z2276 108),Z7707,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3757⟩,⟨⟨(R u7 Z340 7),(R Z5405 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6886,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,Z2593,(R Z4203 u96 96)⟩,⟨⟨Z599,(R Z5639 u96 96),Z599,Z599⟩,⟨(R (R Z1844 u44 44) u52 52),Z7084,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z2963 121),Z4515⟩,⟨⟨Z879,Z5978,Z879,Z879⟩,⟨(R u71 Z2007 71),Z7337,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3509,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5198,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1205,Z6774,Z1205,Z1205⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7824 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3823⟩,⟨⟨Z387,(R Z5540 u93 93),Z387,Z387⟩,⟨(R u65 Z1704 65),Z6911,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u119 Z2651 119),Z4283⟩,⟨⟨Z679,(R Z5684 u120 120),Z679,Z679⟩,⟨Z1885,Z7145,Z1885,Z1885⟩,(R u64 (R u62 Z3275 62) 64),Z4575⟩,⟨⟨Z917,Z6138,Z917,Z917⟩,⟨Z2057,Z7448,Z2057,Z2057⟩,Z3568,(R Z5033 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5080 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z996 u52 52),Z6538,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u121 Z2123 121),Z7524,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3661⟩,⟨⟨Z269,Z5292,Z269,Z269⟩,⟨Z1317,(R Z6815 u111 111),Z1317,Z1317⟩,(R u64 Z2462 64),Z4059⟩,⟨⟨Z476,(R Z5598 u96 96),Z476,Z476⟩,⟨Z1759,Z6986,Z1759,Z1759⟩,(R u119 Z2757 119),(R Z4442 u96 96)⟩,⟨⟨(R u12 Z769 12),Z5772,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7220,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3376,Z4687⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5122 u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6725,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2187,Z7635,Z2187,Z2187⟩,Z3713⟩,⟨⟨(R u71 Z318 71),(R Z5350 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1394,Z6856,Z1394,Z1394⟩,(R u121 Z2544 121),(R Z4143 u84 84)⟩,⟨⟨(R u12 Z547 12),(R Z5621 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1805,Z7060,Z1805,Z1805⟩,(R (R (R Z2901 u52 52) u54 54) u55 55),Z4475⟩,⟨⟨(R u65 Z843 65),(R Z5835 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1972,Z7293,Z1972,Z1972⟩,Z3451,Z4921⟩⟩,⟨⟨⟨Z88,(R (R Z5162 u84 84) u120 120),Z88,Z88⟩,⟨(R u7 Z1132 7),Z6751,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2285 108),Z7743,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3778⟩,⟨⟨(R u7 Z344 7),(R (R Z5509 u93 93) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,Z6890,Z1659,Z1659⟩,(R u116 Z2602 116),Z4231⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5645 u96 96),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7097,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u126 (R u121 Z2997 121) 126),Z4531⟩,⟨⟨Z897,Z6002,Z897,Z897⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7356,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3519,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5232 u93 93) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),Z6783,(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,(R u126 Z2377 126),Z3833⟩,⟨⟨(R u65 Z418 65),(R (R Z5563 u93 93) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1724,Z6922,Z1724,Z1724⟩,(R u116 Z2700 116),Z4299⟩,⟨⟨Z687,(R Z5699 u120 120),Z687,Z687⟩,⟨Z1898,Z7153,Z1898,Z1898⟩,(R u64 (R u62 Z3279 62) 64),Z4595⟩,⟨⟨(R Z942 u27 27),Z6310,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2071,Z7469,Z2071,Z2071⟩,Z3594,Z5052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5062 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,Z6382,Z972,Z972⟩,⟨(R Z2081 u120 120),Z7502,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3620⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5240 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),Z6793,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2388 126),Z3861⟩,⟨⟨(R u65 Z428 65),(R (R Z5584 u93 93) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1735,Z6932,Z1735,Z1735⟩,(R u116 (R Z2716 u84 84) 116),(R Z4383 u93 93)⟩,⟨⟨(R Z701 u94 94),(R Z5729 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1914,Z7178,Z1914,Z1914⟩,Z3326,Z4631⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5086 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z6634,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2136,Z7578,Z2136,Z2136⟩,Z3675⟩,⟨⟨Z287,(R (R Z5337 u93 93) u120 120),Z287,Z287⟩,⟨Z1338,(R Z6826 u111 111),Z1338,Z1338⟩,(R (R Z2504 u111 111) u128 128),Z4094⟩,⟨⟨(R Z487 u76 76),(R Z5609 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1764,Z7009,Z1764,Z1764⟩,(R u126 Z2806 126),(R Z4450 u96 96)⟩,⟨⟨Z782,(R Z5793 u120 120),Z782,Z782⟩,⟨Z1956,Z7250,Z1956,Z1956⟩,Z3385,Z4715⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5128 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,Z6733,Z1109,Z1109⟩,⟨(R u108 Z2224 108),Z7660,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3739⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z5371,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u12 Z1410 12),Z6864,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4167 u84 84)⟩,⟨⟨(R u12 Z554 12),(R Z5627 u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1817,Z7071,Z1817,Z1817⟩,(R u57 Z2946 57),Z4491⟩,⟨⟨(R u65 Z853 65),(R Z5866 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z7301,Z1977,Z1977⟩,Z3488,Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5175 u84 84) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1184,Z6759,Z1184,Z1184⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7754,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3786⟩,⟨⟨(R u71 Z365 71),(R (R Z5515 u93 93) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1692 65),Z6896,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2635 u52 52) u55 55),Z4248⟩,⟨⟨Z653,Z5655,Z653,Z653⟩,⟨(R u116 Z1860 116),Z7121,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3071,Z4547⟩,⟨⟨Z910,Z6050,Z910,Z910⟩,⟨Z2044,Z7400,Z2044,Z2044⟩,Z3531,(R Z4999 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5070 u84 84) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z978,Z6422,Z978,Z978⟩,⟨(R u57 Z2089 57),Z7512,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3642⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5255 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1290,Z6798,Z1290,Z1290⟩,(R u126 Z2394 126),Z3868⟩,⟨⟨Z440,(R Z5590 u96 96),Z440,Z440⟩,⟨Z1746,Z6941,Z1746,Z1746⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R u7 Z710 7),Z5759,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,Z7195,Z1923,Z1923⟩,Z3351,Z4659⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5115 u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z6716,Z1076,Z1076⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7591,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3691⟩,⟨⟨Z293,(R Z5343 u96 96),Z293,Z293⟩,⟨(R u91 Z1370 91),Z6834,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u57 Z2518 57),(R Z4123 u84 84)⟩,⟨⟨Z491,(R Z5613 u96 96),Z491,Z491⟩,⟨Z1787,Z7043,Z1787,Z1787⟩,(R u126 Z2818 126),(R (R Z4460 u96 96) u120 120)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z5808 u120 120),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1961,Z7265,Z1961,Z1961⟩,Z3425,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5136 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,Z6740,Z1118,Z1118⟩,⟨(R u108 Z2271 108),Z7692,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3753⟩,⟨⟨(R u7 Z337 7),(R Z5394 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1424 91),(R Z6875 u111 111),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2587 116),(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R u12 Z563 12),(R Z5634 u96 96),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1825,Z7077,Z1825,Z1825⟩,(R u121 Z2952 121),(R Z4503 u120 120)⟩,⟨⟨Z864,Z5962,Z864,Z864⟩,⟨(R u7 Z1990 7),Z7322,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3503,(R Z4949 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5188 u84 84),Z141,Z141⟩,⟨Z1197,Z6769,Z1197,Z1197⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7809 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3806⟩,⟨⟨(R u71 Z369 71),(R Z5527 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1700 65),Z6906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u119 (R u116 Z2645 116) 119),Z4271⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5669 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7131,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u126 Z3205 126),Z4563⟩,⟨⟨(R Z914 u84 84),Z6082,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2053,Z7416,Z2053,Z2053⟩,Z3563,(R Z5009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5077 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z987,Z6502,Z987,Z987⟩,⟨(R u121 Z2117 121),Z7517,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3651⟩,⟨⟨Z247,(R Z5282 u120 120),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),Z6810,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2425 u63 63),Z3939⟩,⟨⟨Z459,(R Z5594 u96 96),Z459,Z459⟩,⟨Z1756,Z6972,Z1756,Z1756⟩,(R u119 Z2748 119),(R Z4431 u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z5765 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,Z7205,Z1931,Z1931⟩,Z3372,Z4667⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5119 u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z6721,Z1088,Z1088⟩,⟨(R u108 Z2173 108),Z7607,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3708⟩,⟨⟨Z298,(R Z5347 u96 96),Z298,Z298⟩,⟨(R u95 (R u91 Z1379 91) 95),Z6842,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,(R u121 Z2538 121),(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R Z519 u27 27),(R Z5618 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1797,(R Z7050 u111 111),Z1797,Z1797⟩,(R u127 (R u119 Z2868 119) 127),Z4470⟩,⟨⟨(R u1 Z817 1),(R Z5825 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,Z7273,Z1968,Z1968⟩,Z3439,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5154 u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R Z6745 u111 111),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2279 108),Z7713,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3763⟩,⟨⟨(R u7 Z341 7),Z5406,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6887,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2596,Z4207⟩,⟨⟨Z609,(R (R Z5640 u96 96) u120 120),Z609,Z609⟩,⟨(R u108 Z1846 108),Z7085,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4518⟩,⟨⟨Z882,Z5986,Z882,Z882⟩,⟨(R u71 Z2010 71),Z7347,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3512,(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5201,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z6779,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7834 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3827⟩,⟨⟨(R u1 Z389 1),(R Z5543 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,Z6912,Z1706,Z1706⟩,Z2655,Z4287⟩,⟨⟨Z680,Z5688,Z680,Z680⟩,⟨Z1893,Z7146,Z1893,Z1893⟩,(R u64 (R u62 Z3276 62) 64),(R Z4579 u120 120)⟩,⟨⟨(R Z938 u27 27),Z6150,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2058,Z7461,Z2058,Z2058⟩,Z3569,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5081 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6542,Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z7526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3663⟩,⟨⟨Z270,(R Z5295 u120 120),Z270,Z270⟩,⟨Z1322,Z6818,Z1322,Z1322⟩,Z2463,(R Z4071 u96 96)⟩,⟨⟨Z483,(R Z5599 u96 96),Z483,Z483⟩,⟨Z1760,Z6993,Z1760,Z1760⟩,(R u119 Z2758 119),(R Z4443 u96 96)⟩,⟨⟨(R u12 Z770 12),(R Z5776 u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7227,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3378,Z4695⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5123 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6726,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2189,Z7638,Z2189,Z2189⟩,Z3715⟩,⟨⟨(R u71 Z319 71),Z5352,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1405,Z6857,Z1405,Z1405⟩,(R u121 Z2547 121),(R Z4147 u84 84)⟩,⟨⟨(R u12 Z548 12),(R (R Z5622 u96 96) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1813,Z7061,Z1813,Z1813⟩,(R u57 Z2939 57),Z4477⟩,⟨⟨(R u65 Z845 65),(R Z5840 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1973,Z7295,Z1973,Z1973⟩,Z3454,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5165 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z6753,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z7745 u111 111),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3780⟩,⟨⟨(R u71 Z361 71),(R (R Z5510 u93 93) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),Z6891,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2611,Z4239⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5647 u96 96) u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u116 Z1854 116),Z7100,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u126 (R u121 Z2998 121) 126),Z4535⟩,⟨⟨Z899,Z6006,Z899,Z899⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7357,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3521,(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5233 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,Z6785,Z1235,Z1235⟩,(R u126 Z2380 126),Z3835⟩,⟨⟨(R u65 Z421 65),(R (R Z5569 u93 93) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1726,Z6924,Z1726,Z1726⟩,(R u116 Z2706 116),(R Z4303 u120 120)⟩,⟨⟨Z689,(R Z5702 u120 120),Z689,Z689⟩,⟨Z1899,(R Z7155 u111 111),Z1899,Z1899⟩,(R u64 (R u62 Z3280 62) 64),Z4603⟩,⟨⟨(R Z943 u27 27),Z6322,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2074,(R Z7471 u111 111),Z2074,Z2074⟩,Z3595,(R Z5054 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21876 ok21876)
