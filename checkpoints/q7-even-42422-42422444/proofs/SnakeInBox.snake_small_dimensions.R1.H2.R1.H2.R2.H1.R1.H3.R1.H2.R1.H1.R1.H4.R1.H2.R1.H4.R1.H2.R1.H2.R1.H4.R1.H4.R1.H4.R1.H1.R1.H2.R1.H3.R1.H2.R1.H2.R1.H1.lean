import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577781975) (lf 8191075019440519381000) (lf 57349)) (node (lf 88521223397517) (lf 12080701492) (lf 7969903260431649685546) (lf 88521223397517)) (node (lf 8120606745) (lf 98962086723624) (lf 8120606745) (lf 8120606745)) (node (lf 14564384981) (lf 14227816532) (lf 14564384981) (lf 14564384981))) (node (node (lf 106507) (lf 3211535) (lf 7453367388276404027404) (lf 106507)) (node (lf 11476983971) (lf 123154631229530) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 1117021358502264872) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738600452128) (lf 1117009263874228308) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10805715081) (lf 3162439) (lf 8781397859094644441110) (lf 10805715081)) (node (lf 129205167055019) (lf 128653061865496) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114947084) (lf 8855491092258906521644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892581) (lf 1103503963624030216) (lf 1892581) (lf 1892581))) (node (node (lf 118209782161559) (lf 3506545) (lf 7674737332057157451802) (lf 118209782161559)) (node (lf 132503030833297) (lf 100066027552796) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 8486421108292781178934) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 792724802137096230) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1138823) (lf 2105565) (lf 7969786148149640167432) (lf 1138823)) (node (lf 6375612447) (lf 102263910252602) (lf 8781532989073698357310) (lf 6375612447)) (node (lf 1548349) (lf 954865381221548072) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 15435874394) (lf 15101272217) (lf 15101272217))) (node (node (lf 112710479126669) (lf 3162395) (lf 7969669061156398088212) (lf 112710479126669)) (node (lf 99517413499043) (lf 7895909108658213191704) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 7822257251347178405932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024067) (lf 8634085150467459645526) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013723795) (lf 3260753) (lf 8781505945485701529622) (lf 12013723795)) (node (lf 33538124849165) (lf 9150539907251877609496) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 123157382692916) (lf 1695823) (lf 1695823)) (node (lf 130307900137643) (lf 1103490769752735756) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48929945329673) (lf 3391869) (lf 7674593220167616217120) (lf 48929945329673)) (node (lf 12550856883) (lf 117658213859356) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726246480931749908) (lf 9150593966940080570422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177937) (lf 1103512763743715396) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2483134469) (lf 16577716415) (lf 7674521151578461880332) (lf 2483134469)) (node (lf 14966841503) (lf 15435874315) (lf 8191264204709729747014) (lf 14966841503)) (node (lf 34638576148511) (lf 16107044904) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321693) (lf 136355548954736) (lf 6510321693) (lf 6510321693))) (node (node (lf 647215) (lf 3260709) (lf 8781541973183208931348) (lf 647215)) (node (lf 88859811120685952352403462) (lf 7895981166252251250712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712327) (lf 136350985551916) (lf 1712327) (lf 1712327)) (node (lf 13134604257418382426148) (lf 1117019159478976602) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 86321931657363) (lf 3473755) (lf 8781623039076013375510) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 9150611964845915668504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 8265105214304626065460) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 1103496267847827476) (lf 7584194637) (lf 7584194637))) (node (node (lf 7969714099905612644488) (lf 963853892201398296) (lf 8781541979780278698016) (lf 7969714099905612644488)) (node (lf 1098981675319574676) (lf 8265096193911231774748) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232775721031) (lf 136351925076026) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 6272523563778688778248) (lf 2007267) (lf 2007267)))) (node (node (node (lf 319495) (lf 3227907) (lf 7231844329804901122060) (lf 319495)) (node (lf 123705863905425) (lf 1117004867103031372) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161584323) (lf 1008923970718318632) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 8855446073854818779212) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 7600842271574581133446) (lf 3473717) (lf 7010483406417541988374) (lf 7600842271574581133446)) (node (lf 26940786647049) (lf 8264961083723387158552) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 8265105209906579554348) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911075) (lf 9150666053121420951658) (lf 16040911075) (lf 16040911075))) (node (node (lf 6641530511650192507012) (lf 3539301) (lf 6494019610548032061466) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 94568469331996) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 8855274924974350483510) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 1103496268653133856) (lf 1957999) (lf 1957999))) (node (node (lf 711654513434574986) (lf 116557561364520) (lf 7674611237864660615206) (lf 711654513434574986)) (node (lf 135802505322647) (lf 9150620974244193681436) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 9150593969139103825978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 6493929528659879837704) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 155659) (lf 1693419988264583256) (lf 7674584199774221926408) (lf 155659)) (node (lf 103914654638221) (lf 12214919222) (lf 7674701315354766327856) (lf 103914654638221)) (node (lf 34638576050203) (lf 1116991671687872552) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 128657088397396) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1155211) (lf 3326223) (lf 7969930265536739541004) (lf 1155211)) (node (lf 15235113123) (lf 1117015861950873696) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 8264952087519248678956) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 8855446078252865290324) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14027071633) (lf 3293511) (lf 7674611229068567592982) (lf 14027071633)) (node (lf 8633913991695816810634) (lf 918817892907712536) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 7896026217641687826484) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081637) (lf 1103466580496564236) (lf 16712081637) (lf 16712081637))) (node (node (lf 7895918115861830975622) (lf 3473779) (lf 7674755346455666966554) (lf 7895918115861830975622)) (node (lf 1080961229026328720) (lf 8412535038512355262492) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 8265096208204882935862) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 1103489672254357546) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204363) (lf 2007229) (lf 7674728314962298044424) (lf 1204363)) (node (lf 4228112407) (lf 13691347020) (lf 7969903271426765963326) (lf 4228112407)) (node (lf 4094074925) (lf 1026922976333217832) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 125359358771296) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552835717) (lf 3326235) (lf 7010456383720266088468) (lf 112711552835717)) (node (lf 125906229502117) (lf 8855139800492854706200) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 8633913990591875072044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789635) (lf 8634103164865969160278) (lf 15369789635) (lf 15369789635))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 7969876227838769135638) (lf 7748434236364146507923)) (node (lf 97318390292645) (lf 8855401009271242670104) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 131953475846196) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 1103503963892465676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5972893705) (lf 3506557) (lf 7231916398394055458848) (lf 5972893705)) (node (lf 12550824083) (lf 126454307012636) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 9150620988537844842550) (lf 119311307530389) (lf 119311307530389)) (node (lf 974965) (lf 1103503968053215306) (lf 974965) (lf 974965)))) (node (node (node (lf 9463472261) (lf 140753998954686) (lf 6125012663782550487052) (lf 9463472261)) (node (lf 53328528777241) (lf 16107233392) (lf 8781587036667273412678) (lf 53328528777241)) (node (lf 12819325111) (lf 1026932871938015272) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 9150539935839179931724) (lf 15101305045) (lf 15101305045))) (node (node (lf 1302673) (lf 3309863) (lf 5903651740395191353366) (lf 1302673)) (node (lf 819750800901554310) (lf 8855211858086892765208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1777861) (lf 8265060173910305767468) (lf 1777861) (lf 1777861)) (node (lf 15369789605) (lf 8634103170363527299168) (lf 15369789605) (lf 15369789605))) (node (node (lf 117108525670547) (lf 3318163) (lf 6493974574551758274586) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 9150638986443679940632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 8486511179185817124916) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 1103466581167652886) (lf 7315497005) (lf 7315497005))) (node (node (lf 972865490711117960) (lf 1053925885017407512) (lf 7969930276531855818784) (lf 972865490711117960)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 954865381624414266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 7674476113383164837896) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1368199) (lf 3178761) (lf 8781370831999322030092) (lf 1368199)) (node (lf 1008894837821472912) (lf 116557561413716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15235342531) (lf 123151745499176) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 9150611993433217990732) (lf 15101321423) (lf 15101321423))) (node (node (lf 3288473613) (lf 3440955) (lf 7969714098252183502870) (lf 3288473613)) (node (lf 58826892337187) (lf 102264782405656) (lf 58826892337187) (lf 58826892337187)) (node (lf 927853687049044106) (lf 1026915279752085548) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911047) (lf 1103466580228128776) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957683957892) (lf 3457383) (lf 7969759136447480545306) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 8412490002516081475612) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 117659958689846) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143666798638) (lf 1103475378200330276) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1286173) (lf 125353654517800) (lf 8781442903887011250214) (lf 1286173)) (node (lf 1107989974220161174) (lf 11543085096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 9150639005135377612858) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 7453160220494521352200) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 548883) (lf 1007675) (lf 7453232278088559411208) (lf 548883)) (node (lf 8117414157133615939732) (lf 100064886997046) (lf 7969885249331675054128) (lf 8117414157133615939732)) (node (lf 105015911276715) (lf 954863182198259752) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043033) (lf 123159664394326) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1155085) (lf 3162391) (lf 5682272796012252938260) (lf 1155085)) (node (lf 55528357437477) (lf 1117019160485757030) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758931077) (lf 7527091331768779194412) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191840) (lf 9150611997831264501844) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1543675923) (lf 3244363) (lf 7305703369191469744150) (lf 1543675923)) (node (lf 26941055131685) (lf 8855355973274968883224) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 102266661453876) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355549855972) (lf 1103472078054785036) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1253401) (lf 3408249) (lf 8781587012478017601562) (lf 1253401)) (node (lf 3691421747) (lf 7822257242551085383708) (lf 3691421747) (lf 3691421747)) (node (lf 963886882651390098) (lf 8412679167994082541622) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13577312605488510795824) (lf 936845487368699952) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1597587) (lf 1153055660864929980) (lf 6272559594774731063308) (lf 1597587)) (node (lf 10805829783) (lf 1106010) (lf 8781541999571487998020) (lf 10805829783)) (node (lf 12685107373) (lf 13690830888) (lf 12685107373) (lf 12685107373)) (node (lf 104576584816600607743361050) (lf 126459138850916) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 7527046280383705464964) (lf 3522845) (lf 7010483405318030360596) (lf 7527046280383705464964)) (node (lf 1026919682631049378) (lf 1008889885857480728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503777987) (lf 116559775957036) (lf 15503777987) (lf 15503777987)) (node (lf 15504007331) (lf 9150639020528540401750) (lf 15504007331) (lf 15504007331))) (node (node (lf 29139004497941) (lf 3539285) (lf 7969885235038023893014) (lf 29139004497941)) (node (lf 95119232770189) (lf 1116976278525394968) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 8265060178308352278580) (lf 6375989319) (lf 6375989319)) (node (lf 1062978719843958954) (lf 1103469879568367636) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 119307280507029) (lf 702645114081869848) (lf 8781442900588476366880) (lf 119307280507029)) (node (lf 4094074901) (lf 7822338307344378200092) (lf 4094074901) (lf 4094074901)) (node (lf 119311307415701) (lf 116560715481146) (lf 119311307415701) (lf 119311307415701)) (node (lf 974947) (lf 1103503968455868496) (lf 974947) (lf 974947)))) (node (node (node (lf 11074117765) (lf 2105585) (lf 7305604284502109274124) (lf 11074117765)) (node (lf 10625756950164884619280) (lf 16643981323) (lf 8191291228506517274698) (lf 10625756950164884619280)) (node (lf 12819292319) (lf 116554273030184) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9150548943038434689100) (lf 14832803997) (lf 14832803997))) (node (node (lf 1433739) (lf 3375405) (lf 7231817313704694988822) (lf 1433739)) (node (lf 8486322024707295297670) (lf 810731501850624024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1777801) (lf 9150503889449974857772) (lf 1777801) (lf 1777801)) (node (lf 15369543845) (lf 8855491120846208843872) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3490145) (lf 7674566195271317061658) (lf 117108525703317)) (node (lf 4228259887) (lf 10469310492) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 9150639001836842729524) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726061) (lf 972859990736568342) (lf 15906726061) (lf 15906726061))) (node (node (lf 50031738740763) (lf 954848892238331932) (lf 6494001601647080685604) (lf 50031738740763)) (node (lf 3691307031) (lf 1080949679992815644) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 8265105217603160948794) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 7010429355525432049672) (lf 1728691) (lf 1728691)))) (node (node (node (lf 9739988966106397196292) (lf 3293449) (lf 6494001588452941152268) (lf 9739988966106397196292)) (node (lf 2885984291) (lf 1053958870366240852) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1026943867054456872) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 9150666036628746534988) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 5435957257) (lf 3277119) (lf 6272640665065582018582) (lf 5435957257)) (node (lf 96218878664867) (lf 9150422813661565763608) (lf 96218878664867) (lf 96218878664867)) (node (lf 1053955576127045770) (lf 8412724198492798189612) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407143526599) (lf 747672313188892680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84022336846697872777953286) (lf 3457387) (lf 7674638252865355120666) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 9150359765465805717532) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 126456051843126) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090799) (lf 1103489671851704356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15944730714125) (lf 11543830572) (lf 7305703380186586021930) (lf 15944730714125)) (node (lf 3691421737) (lf 94564040146984) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769431) (lf 13690945612) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 8781325793804024987656) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1138821) (lf 761917) (lf 6494019600652427411464) (lf 1138821)) (node (lf 1302559) (lf 1116992771199516679) (lf 7969930285327948841008) (lf 1302559)) (node (lf 855787295844221082) (lf 1035927976698888232) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885013) (lf 131955757547606) (lf 16711885013) (lf 16711885013))) (node (node (lf 81000834017446539126980612) (lf 3293463) (lf 7010438369321756573716) (lf 81000834017446539126980612)) (node (lf 55528357404677) (lf 1117024658043895920) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377247941) (lf 8633895976193365557292) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 9150666041026793046100) (lf 1859683) (lf 1859683))) (node (node (lf 10403094675) (lf 3490125) (lf 7305766419586253045782) (lf 10403094675)) (node (lf 24741897609229) (lf 8412670144302153367576) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 112162266251316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133265261609034) (lf 792710508083281932) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1677910025) (lf 3506553) (lf 6493992592248802672672) (lf 1677910025)) (node (lf 12282405043) (lf 8855274910680699322396) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1026920777310224438) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107217) (lf 1103500668712976446) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1409359877) (lf 17248936127) (lf 5903633720499123699724) (lf 1409359877)) (node (lf 12819095707) (lf 15033171979) (lf 8781587035567761784900) (lf 12819095707)) (node (lf 12684992669) (lf 15033172008) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 128658296356966) (lf 6241869901) (lf 6241869901))) (node (node (lf 253969) (lf 3293473) (lf 8781505944386189901844) (lf 253969)) (node (lf 56628540153895) (lf 6715389545532692463640) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 125355869110316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1053965465221333082) (lf 1876069) (lf 1876069))) (node (node (lf 46732801187861) (lf 3490135) (lf 7969930271034297679894) (lf 46732801187861)) (node (lf 103915728511117) (lf 8855446045267516456984) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 7896161325630509187124) (lf 14027448519) (lf 14027448519)) (node (lf 7315742821) (lf 1103486372243030036) (lf 7315742821) (lf 7315742821))) (node (node (lf 88520954912905) (lf 10201653272) (lf 7674728328156437577760) (lf 88520954912905)) (node (lf 103915996995733) (lf 8633995046589074866204) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 125356808634426) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091)))) (node (node (node (lf 13221798021) (lf 17248952545) (lf 8781343810401557757964) (lf 13221798021)) (node (lf 123705863954585) (lf 1008918476045942860) (lf 8191327260602071187536) (lf 123705863954585)) (node (lf 5033730115) (lf 1053958868151468072) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 1117004865827717196) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1695879) (lf 3211569) (lf 8781343815899115896854) (lf 1695879)) (node (lf 3288670247) (lf 100065759117336) (lf 3288670247) (lf 3288670247)) (node (lf 58829979639883) (lf 8634031084182186917932) (lf 58829979639883) (lf 58829979639883)) (node (lf 65427854647335) (lf 8855491123045232099428) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 99516339626117) (lf 3391845) (lf 6272631660065350516762) (lf 99516339626117)) (node (lf 7449468971) (lf 85767947091996) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 7896044233139708969014) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906676941) (lf 1103496268250480666) (lf 15906676941) (lf 15906676941))) (node (node (lf 102815008792731) (lf 1105960) (lf 7969759141945038684196) (lf 102815008792731)) (node (lf 105015642841239) (lf 8855446047466539712540) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 1053944574500356154) (lf 118211661586583) (lf 118211661586583)) (node (lf 958565) (lf 5903633718300100444168) (lf 958565) (lf 958565)))) (node (node (node (lf 10268778629) (lf 3244301) (lf 7969759128750899150860) (lf 10268778629)) (node (lf 11208532131) (lf 1008923973335646294) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128261) (lf 1080989262411497512) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332689952801) (lf 9150548947436481200212) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9731940489) (lf 3178821) (lf 7305658333195195957270) (lf 9731940489)) (node (lf 129204227498147) (lf 10201284632) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 8634103141776224976940) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 1103490769484300296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546408279781031942) (lf 3408241) (lf 7305793443383040573466) (lf 84023517546408279781031942)) (node (lf 62125695672361) (lf 810733700873879580) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948497) (lf 7822338321638029361206) (lf 16174948497) (lf 16174948497)) (node (lf 16040943847) (lf 1103500666968145956) (lf 16040943847) (lf 16040943847))) (node (node (lf 85837127663781805736280084) (lf 1053936880133685292) (lf 8781532978078582079530) (lf 85837127663781805736280084)) (node (lf 8120623145) (lf 12080021544) (lf 8120623145) (lf 8120623145)) (node (lf 53332287332377) (lf 128656551526476) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130743) (lf 6125039683181291503624) (lf 16712130743) (lf 16712130743)))))) (node (node (node (node (node (lf 155653) (lf 16577781943) (lf 6125057697579801018376) (lf 155653)) (node (lf 86322065875085) (lf 12080734260) (lf 7969930282029413957674) (lf 86322065875085)) (node (lf 8120508441) (lf 1008905279020367912) (lf 8120508441) (lf 8120508441)) (node (lf 136903762043093) (lf 123159530176596) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 221195) (lf 3244303) (lf 7674737324360576057356) (lf 221195)) (node (lf 12013854883) (lf 136348770959450) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 1117024657037197352) (lf 14295802051) (lf 14295802051)) (node (lf 12986944727638820388896) (lf 8412724220483030745172) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 11879456905) (lf 3211591) (lf 6494019608349008805910) (lf 11879456905)) (node (lf 129205167022243) (lf 131951596797976) (lf 129205167022243) (lf 129205167022243)) (node (lf 100344827939107644646129676) (lf 9150638997438796218412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712081639) (lf 1103512759717183496) (lf 16712081639) (lf 16712081639))) (node (node (lf 118209782145171) (lf 3359091) (lf 7969885237237047148570) (lf 118209782145171)) (node (lf 97318457409680) (lf 7527091322972686172188) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 8855355989767643299894) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 1103489671985922086) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1204359) (lf 2105533) (lf 8781442887394336833544) (lf 1204359)) (node (lf 2080595991) (lf 1053944576715079738) (lf 7674737351848366751806) (lf 2080595991)) (node (lf 4094124085) (lf 963872580610506792) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930329) (lf 15704342618) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 112711552868493) (lf 3195163) (lf 8781325800401094754324) (lf 112711552868493)) (node (lf 125905692565667) (lf 8264843990133075312664) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 837764094731173932) (lf 1630279) (lf 1630279)) (node (lf 6913024035) (lf 8855446079352376918102) (lf 6913024035) (lf 6913024035))) (node (node (lf 14161207443) (lf 3293521) (lf 7305793441184017317910) (lf 14161207443)) (node (lf 90673421238059478307651620) (lf 8265105198911463276568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465227) (lf 125356405981236) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 1103492968776024076) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5972893717) (lf 3416479) (lf 7969741125347505913888) (lf 5972893717)) (node (lf 12282388643) (lf 10469720092) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400518164) (lf 8486529194683838267446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248952529) (lf 1103500669249847366) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 4630618117) (lf 16040845503) (lf 7969669056758351577100) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 15436177510) (lf 8781560015069509140550) (lf 8191210140627843104918)) (node (lf 11732412989545260630046) (lf 16643981352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820749) (lf 954875277229064268) (lf 6241820749) (lf 6241820749))) (node (node (lf 81605370723245044590002182) (lf 3309861) (lf 8781559987581718446100) (lf 81605370723245044590002182)) (node (lf 100617059360931) (lf 774702704831594520) (lf 100617059360931) (lf 100617059360931)) (node (lf 1777863) (lf 7822338316140471222316) (lf 1777863) (lf 1777863)) (node (lf 107598678076771388835266596) (lf 1080992560946430042) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 99516071190675) (lf 3490139) (lf 8781650060673777647638) (lf 99516071190675)) (node (lf 8707655931444491223180) (lf 8634112137980363456536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 9150548929844295155764) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 1103500665894404116) (lf 7584194605) (lf 7584194605))) (node (node (lf 972865490711134356) (lf 83571944144920) (lf 7674755349754201849888) (lf 972865490711134356)) (node (lf 1098977826827436180) (lf 8412670146501176623132) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775720983) (lf 918836584605384762) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 6493884492663606050824) (lf 2007251) (lf 2007251)))) (node (node (node (lf 581639) (lf 3318163) (lf 7453205258689818394636) (lf 581639)) (node (lf 725166411895472272) (lf 963886877550231636) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235326147) (lf 1026938369496236072) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 9150593979034708475980) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1187857) (lf 3522869) (lf 7231844335302459260950) (lf 1187857)) (node (lf 2751766537) (lf 8412535036313332006936) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 8855401020266358947884) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007367) (lf 134699570651148) (lf 15504007367) (lf 15504007367))) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7305676349792728727578) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 7527046286976412385308) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 9150422830154240180278) (lf 15101206735) (lf 15101206735)) (node (lf 62129856929895) (lf 1103500666699710496) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 837756402579759242) (lf 117657073008680) (lf 7453277330577507614758) (lf 837756402579759242)) (node (lf 135801968320663) (lf 9150638988642703196188) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 8855464078357723643962) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007253) (lf 7010438362724686807048) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 286731) (lf 1153058410315284696) (lf 7969732104954111623176) (lf 286731)) (node (lf 121506572181645) (lf 12214951990) (lf 7969876242132420296752) (lf 121506572181645)) (node (lf 94905178124558541550665770) (lf 837769590141796392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509721) (lf 131955623329876) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1269899) (lf 3178773) (lf 8191291194421656813580) (lf 1269899)) (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 8855247897879028072492) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 9150593983432754987092) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14027202705) (lf 3342663) (lf 8781415873493153955862) (lf 14027202705)) (node (lf 8633913990596238000266) (lf 8265060162915189489688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 819754094268170292) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974501) (lf 720652914045222924) (lf 1974501) (lf 1974501))) (node (node (lf 7896026202252887867526) (lf 3506547) (lf 7969903251635556663322) (lf 7896026202252887867526)) (node (lf 131953275027600) (lf 8855256896282189807644) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916691) (lf 8412670160794827784246) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 1103492970789290026) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335435) (lf 1941725) (lf 7674737322161552801800) (lf 1335435)) (node (lf 6375596055) (lf 14228185172) (lf 8781623061066245931070) (lf 6375596055)) (node (lf 4094074909) (lf 1053944574500093992) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961290) (lf 128657893703776) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 112711552966797) (lf 3391773) (lf 7969687075554907602964) (lf 112711552966797)) (node (lf 125905692565637) (lf 9150287705672744402968) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511622) (lf 8855274919476792344620) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 8855464093750886432854) (lf 15369789603) (lf 15369789603))) (node (node (lf 1220629) (lf 3424597) (lf 8781532967083465801750) (lf 1220629)) (node (lf 103915728511147) (lf 9150548914451132366872) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 136351522422836) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690250) (lf 1103512759985618956) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 84628054144109948558278664) (lf 3539325) (lf 7305703374689027883040) (lf 84628054144109948558278664)) (node (lf 1482805) (lf 128653330300956) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 9150639002936354357302) (lf 121510330785941) (lf 121510330785941)) (node (lf 958563) (lf 1103512764146368586) (lf 958563) (lf 958563)))) (node (node (node (lf 10000343173) (lf 140753462083774) (lf 6272586616372495335436) (lf 10000343173)) (node (lf 53328528777233) (lf 16107266160) (lf 8781623065464292442182) (lf 53328528777233)) (node (lf 12819325103) (lf 1080976068271767592) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 963882476483821644) (lf 15101305037) (lf 15101305037))) (node (node (lf 1433745) (lf 3162411) (lf 6125012669280108625942) (lf 1433745)) (node (lf 1035923583015338118) (lf 9150359763266782461976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613961) (lf 8412634126500250615852) (lf 1613961) (lf 1613961)) (node (lf 130307497681061) (lf 8855464099248444571744) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117110136283283) (lf 3408225) (lf 7010483408616565243930) (lf 117110136283283)) (node (lf 1433647) (lf 9150666008041444212760) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 9150593965840568942644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 1103469879702585366) (lf 16175177963) (lf 16175177963))) (node (node (lf 1269787) (lf 1116976279532273688) (lf 8191291205416773091360) (lf 1269787)) (node (lf 3691405335) (lf 8265105201110486532124) (lf 3691405335) (lf 3691405335)) (node (lf 103367511432038939215151126) (lf 8265096210403906191418) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 5534689829625983565832) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1630343) (lf 3211529) (lf 7453223273088327909388) (lf 1630343)) (node (lf 1008894837687255184) (lf 1008922873824018516) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161633475) (lf 125351037190184) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 9150621000632472748108) (lf 15101321375) (lf 15101321375))) (node (node (lf 5435957261) (lf 3506491) (lf 8191075027137100775446) (lf 5435957261)) (node (lf 58827831877675) (lf 837753099614896152) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 1053936877918961708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 1103469878763061256) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309060) (lf 3359083) (lf 8191120065332397817882) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 8486276978811053899804) (lf 12819226795) (lf 12819226795)) (node (lf 16174948557) (lf 12214550582) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090855) (lf 1103478676735262756) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143888236565) (lf 128652189450280) (lf 7674728331454972461094) (lf 18143888236565)) (node (lf 1107986125593821334) (lf 918828887084204072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 9150666026733141884986) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 7674521149379438624776) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 548899) (lf 1007709) (lf 7674593206973476683784) (lf 548899)) (node (lf 8117414157133615939724) (lf 1008906381149601846) (lf 8191246178216592326704) (lf 8117414157133615939724)) (node (lf 105015911276699) (lf 963870381587218472) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 125358687682646) (lf 15101272277) (lf 15101272277))) (node (node (lf 42334217805837) (lf 3211543) (lf 5903633724897170210836) (lf 42334217805837)) (node (lf 55528894308389) (lf 1080992562758418538) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369674949) (lf 7822239236948668891180) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005126304) (lf 9150621005030519259220) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1812111379) (lf 3342667) (lf 7674638250666331865110) (lf 1812111379)) (node (lf 33538393350187) (lf 9150503878454858579992) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886822541) (lf 837768492777685044) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 1103473177566429196) (lf 1925227) (lf 1925227))) (node (node (lf 1677910037) (lf 3424633) (lf 8191327230915257237530) (lf 1677910037)) (node (lf 3959857203) (lf 8412553052910864777244) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8486466144289054965814) (lf 1744981) (lf 1744981)) (node (lf 1657386792661942320) (lf 936845487771353136) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1597603) (lf 17249001711) (lf 7010429357724455305228) (lf 1597603)) (node (lf 12819112095) (lf 1138778) (lf 7969903274725300846660) (lf 12819112095)) (node (lf 12685107357) (lf 14227767336) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 128658162139236) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980976582794) (lf 3178785) (lf 7969714097152671875092) (lf 7527046286980976582794)) (node (lf 1026915284114751620) (lf 1026904284635398168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430101703) (lf 117659287601196) (lf 14430101703) (lf 14430101703)) (node (lf 15772442819) (lf 9150666042126304673878) (lf 15772442819) (lf 15772442819))) (node (node (lf 46731190542357) (lf 3359063) (lf 8781541974282720559126) (lf 46731190542357)) (node (lf 130303739125925) (lf 8412724187497681911832) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 8412634130898297126964) (lf 7449731143) (lf 7449731143)) (node (lf 1071985919098699946) (lf 1103472078591655956) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88520954929289) (lf 83572212170776) (lf 7674701306558673305632) (lf 88520954929289)) (node (lf 3557072917) (lf 918820091930968092) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 117660227125306) (lf 121510330671253) (lf 121510330671253)) (node (lf 974931) (lf 1103512764549021776) (lf 974931) (lf 974931)))) (node (node (node (lf 13221601413) (lf 2105569) (lf 7453178237092054122508) (lf 13221601413)) (node (lf 10625756950164750401552) (lf 16644137080) (lf 8781587038866296668234) (lf 10625756950164750401552)) (node (lf 860289795624386718) (lf 1008922871206674472) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 1008918473160212556) (lf 14832738461) (lf 14832738461))) (node (node (lf 1695883) (lf 3391789) (lf 7305604289999667413014) (lf 1695883)) (node (lf 26940786663461) (lf 8264952076524132401176) (lf 26940786663461) (lf 26940786663461)) (node (lf 972891882010476680) (lf 7896161321232462676012) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9003074083391570215076) (lf 9150639026026098540640) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 99516071190661) (lf 3514795) (lf 7969714100451206758426) (lf 99516071190661)) (node (lf 7449485359) (lf 918820090991149084) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418129) (lf 9150666023434607001652) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177957) (lf 1103500666028621846) (lf 16175177957) (lf 16175177957))) (node (node (lf 85231410240267290920763402) (lf 963856091224653852) (lf 7674593222366639472676) (lf 85231410240267290920763402)) (node (lf 7986405399) (lf 1116978477548650524) (lf 7986405399) (lf 7986405399)) (node (lf 135804250415255) (lf 9150548933142830039098) (lf 135804250415255) (lf 135804250415255)) (node (lf 1108019663920054450) (lf 7674512142180183867400) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 9740061023700435124228) (lf 3326217) (lf 6494019602851450667020) (lf 9740061023700435124228)) (node (lf 3422855203) (lf 1080980468130512980) (lf 3422855203) (lf 3422855203)) (node (lf 46734412128323) (lf 1053965465221333032) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 8265105231896812109908) (lf 1843297) (lf 1843297))) (node (node (lf 3288604689) (lf 3309887) (lf 6494001593950499291158) (lf 3288604689)) (node (lf 102816082665643) (lf 112160387203096) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 8634085127377715462188) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 1103475376321282056) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84023517438318590189256710) (lf 3506539) (lf 7969786158045244817434) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 98966515908636) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 128655075131446) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 1103490771363348516) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537051025429) (lf 11543863340) (lf 7674638261661448142890) (lf 33537051025429)) (node (lf 3691421721) (lf 1008900880973791272) (lf 3691421721) (lf 3691421721)) (node (lf 53332287348761) (lf 123158993305676) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 5903651732698609958920) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204357) (lf 14020074998952721350716) (lf 7969759126551875895304) (lf 1204357)) (node (lf 2214846491) (lf 1116992771199516683) (lf 8781587024572645507120) (lf 2214846491)) (node (lf 855787295844155546) (lf 1116992771199516712) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368537) (lf 136353804124246) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017453136398098442) (lf 3326231) (lf 7231799298206673846292) (lf 81000834017453136398098442)) (node (lf 88253503491431971867082756) (lf 6715317487938654404632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 9150404810258172526636) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 1008923970718351446) (lf 6913040483) (lf 6913040483))) (node (node (lf 12013707411) (lf 3178833) (lf 7674701301061115166742) (lf 12013707411)) (node (lf 33538124898317) (lf 8486457120597125791768) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 116560312827956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133265261609002) (lf 792710508485935116) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5972893719) (lf 3187075) (lf 7969732118148251156512) (lf 5972893719)) (node (lf 12550840499) (lf 9150422815860589019164) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 1053942375477100598) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194321) (lf 1103492972534120516) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 2483101701) (lf 17248805055) (lf 7231799293808627335180) (lf 2483101701)) (node (lf 14966579355) (lf 15033524320) (lf 8781623064364780814404) (lf 14966579355)) (node (lf 851282596235411612) (lf 15301640232) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853))) (node (node (lf 385041) (lf 3326241) (lf 8781532965983954173972) (lf 385041)) (node (lf 88858040197222780681601030) (lf 94568200896536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027382981) (lf 126455380754476) (lf 14027382981) (lf 14027382981)) (node (lf 55531981545509) (lf 1117015860944044122) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46732801122309) (lf 3359067) (lf 8191291199919214952470) (lf 46732801122309)) (node (lf 103915460010125) (lf 9150593950447406153752) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 8265096207105371308084) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 1103489670777962516) (lf 7315742797) (lf 7315742797))) (node (node (lf 119307817394325) (lf 10201686040) (lf 8781532972581023940640) (lf 119307817394325)) (node (lf 99517816152213) (lf 8855355975473992138780) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 126456320278586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811059) (lf 5682227753418909384712) (lf 811059) (lf 811059)))) (node (node (node (lf 7231862348606289805445) (lf 3162371) (lf 6125039685380314759180) (lf 7231862348606289805445)) (node (lf 88521223381137) (lf 1026932874555457612) (lf 8781623070961850581072) (lf 88521223381137)) (node (lf 5033746499) (lf 1080980466318344232) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 8412724216084984234060) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1433759) (lf 3309873) (lf 6125039690877872898070) (lf 1433759)) (node (lf 26940786663433) (lf 7527091320773662916632) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 8855392013067104190508) (lf 58829979607107) (lf 58829979607107)) (node (lf 13208400242012121219142) (lf 9150639028225121796196) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 117108525670533) (lf 3424613) (lf 6493992588950267789338) (lf 117108525670533)) (node (lf 4228243495) (lf 1008892084880736284) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 837769592289312822) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906676909) (lf 1103500666297057306) (lf 15906676909) (lf 15906676909))) (node (node (lf 102814874558611) (lf 327691) (lf 7674638258362913259556) (lf 102814874558611)) (node (lf 100617327796375) (lf 9150593952646429409308) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1080966172667232314) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 6051207670890045292552) (lf 958549) (lf 958549)))) (node (node (node (lf 10268844169) (lf 3260685) (lf 7305703363693911605260) (lf 10268844169)) (node (lf 11476967587) (lf 1008923973604081750) (lf 11476967587) (lf 11476967587)) (node (lf 11953868503918561476612) (lf 1117018059967332392) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332287299617) (lf 1008922871206723668) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10805715085) (lf 3195205) (lf 7453232285785140805654) (lf 10805715085)) (node (lf 129205167038635) (lf 123155503644696) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 8855464070661142249516) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 1103492968507588616) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 100615582834835) (lf 3441009) (lf 7674728324857902694426) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 8264952078723155656732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353681) (lf 918834385582129206) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994831) (lf 1103503965503078436) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85837127663780156267462668) (lf 1116987274648551468) (lf 7674737340853250474026) (lf 85837127663780156267462668)) (node (lf 8120623129) (lf 918833285130780712) (lf 8120623129) (lf 8120623129)) (node (lf 66526426865689) (lf 131955086458956) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023655) (lf 6493974564656153624584) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 286725) (lf 16577650871) (lf 6272631650169745866760) (lf 286725)) (node (lf 121506572230805) (lf 963869285364187188) (lf 8781623050071129653290) (lf 121506572230805)) (node (lf 1405152774043533336) (lf 1026919677798285352) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 119311441764505) (lf 125358553464916) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 352267) (lf 3260687) (lf 8781541968785162420236) (lf 352267)) (node (lf 15235080355) (lf 1026943869671735392) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 98967589650476) (lf 15369543875) (lf 15369543875)) (node (lf 123710025212065) (lf 8486511196778003169364) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 14026940553) (lf 3227975) (lf 7010528442413815775254) (lf 14026940553)) (node (lf 6862972516324592599178) (lf 136349643374616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 9150666019036560490540) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974503) (lf 1103463281961631756) (lf 1974503) (lf 1974503))) (node (node (lf 118209782210711) (lf 3391859) (lf 8191246166121964421146) (lf 118209782210711)) (node (lf 131953275027628) (lf 7822239228152575868956) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107619411) (lf 9150503894947532996662) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 882796794684669990) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335431) (lf 2007277) (lf 7969849198544423469064) (lf 1335431)) (node (lf 4228112411) (lf 1116994970222804999) (lf 7969885257028256448574) (lf 4228112411)) (node (lf 4094124077) (lf 102260621656104) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 16107044954) (lf 16711884953) (lf 16711884953))) (node (node (lf 95118293049477) (lf 3244315) (lf 6125012668180596998164) (lf 95118293049477)) (node (lf 125906229436579) (lf 8412417942723020161048) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664488512300269574) (lf 8412553061706957799468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504023779) (lf 9150593984532266614870) (lf 15504023779) (lf 15504023779))) (node (node (lf 12013756563) (lf 3342673) (lf 7453367393773962166294) (lf 12013756563)) (node (lf 90673421238057828838834188) (lf 8412679151501408124952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465223) (lf 126455917625396) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 1103496267310956556) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214797321) (lf 3441021) (lf 7674611234566125731872) (lf 2214797321)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237843) (lf 8634103147273783115830) (lf 121510599237843) (lf 121510599237843)) (node (lf 16174948529) (lf 1103496271471706186) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 2483200005) (lf 140753999085790) (lf 8781325796003048243212) (lf 2483200005)) (node (lf 1318945) (lf 15704580202) (lf 7969930297422576746566) (lf 1318945)) (node (lf 1432179319744348190) (lf 954875276826345512) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6241820701) (lf 8265096220299510841420) (lf 6241820701) (lf 6241820701))) (node (node (lf 1187979) (lf 3162407) (lf 8781587009179482718228) (lf 1187979)) (node (lf 127005875298467) (lf 8264916047727113371672) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630345) (lf 7896125292435443646508) (lf 1630345) (lf 1630345)) (node (lf 13134604257418382180388) (lf 1117021358502264922) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 117108257235091) (lf 3539291) (lf 6125039693076896153626) (lf 117108257235091)) (node (lf 8707709976289488486540) (lf 8855473066865280729112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 1008905279020679220) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 1103503964429336596) (lf 7315693645) (lf 7315693645))) (node (node (lf 972861642219094152) (lf 83572212580376) (lf 7969903254934091546656) (lf 972861642219094152)) (node (lf 9002857884217955877012) (lf 8486457122796149047324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9150503897146556252218) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7231754255613330292744) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1122439) (lf 3482023) (lf 7674566187574735667212) (lf 1122439)) (node (lf 1008894837821505688) (lf 963886877818667092) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13624729795) (lf 1035945568885194792) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 8634103159368411021388) (lf 15101321431) (lf 15101321431))) (node (node (lf 1140957193) (lf 3277113) (lf 7305631311597431685142) (lf 1140957193)) (node (lf 3288670217) (lf 8486322012608304431128) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 9150548925446248644652) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504007335) (lf 1103463281693196296) (lf 15504007335) (lf 15504007335))) (node (node (lf 7822230220957885309074) (lf 3408231) (lf 7453250302382673575962) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 7822194192156302082076) (lf 12819243183) (lf 12819243183)) (node (lf 16174948559) (lf 112162400469046) (lf 16174948559) (lf 16174948559)) (node (lf 62129856929839) (lf 1103503965234642976) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 837755303000948874) (lf 6040125451) (lf 7674638259462424887334) (lf 837755303000948874)) (node (lf 855784546461073558) (lf 9150666010240467468316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061472918) (lf 9150611983537613340730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 7231799291609604079624) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 548875) (lf 1007723) (lf 6272640657369000624136) (lf 548875)) (node (lf 6936696433977169445004) (lf 918834388870463542) (lf 8781532981377116962864) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 12214255656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 136353669906516) (lf 16711885015) (lf 16711885015))) (node (node (lf 1400971) (lf 3195157) (lf 8781587004781436207116) (lf 1400971)) (node (lf 1351717) (lf 1053967666459263076) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 9150395803058917769260) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 8634103163766457532500) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7674638256168252833928) (lf 3162443) (lf 7010555464011580047382) (lf 7674638256168252833928)) (node (lf 8633913991695749628042) (lf 8486421091800106762264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040037) (lf 1103469879031496716) (lf 2040037) (lf 2040037))) (node (node (lf 7896026205551489900678) (lf 3252619) (lf 7969930273233320935450) (lf 7896026205551489900678)) (node (lf 131953275011216) (lf 9150404801462079504412) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134467) (lf 8486457137089800208438) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662171728) (lf 1103496269324222506) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 1597579) (lf 1941693) (lf 7674755336560062316552) (lf 1597579)) (node (lf 6375858207) (lf 14228217940) (lf 7674737355146901635140) (lf 6375858207)) (node (lf 4094009373) (lf 1080966172666970152) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 131956428636256) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 6346382602072256233604) (lf 3440925) (lf 6125039689778361270292) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 10200875032) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165251) (lf 9150422824656682041388) (lf 13893165251) (lf 13893165251)) (node (lf 15772475619) (lf 9150611998930776129622) (lf 15772475619) (lf 15772475619))) (node (node (lf 46731190509587) (lf 3473749) (lf 7453376400973216923670) (lf 46731190509587)) (node (lf 97318390292621) (lf 1008889885857890328) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 7822338320538517733428) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690218) (lf 1103464382010146836) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 88520954929301) (lf 3383707) (lf 7969786161343779700768) (lf 88520954929301)) (node (lf 3557187621) (lf 131951865233436) (lf 3557187621) (lf 3557187621)) (node (lf 117112149942421) (lf 9150666024534118629430) (lf 117112149942421) (lf 117112149942421)) (node (lf 958547) (lf 1103500669920936016) (lf 958547) (lf 958547)))) (node (node (node (lf 11074084997) (lf 135255903944894) (lf 6493947545257412608012) (lf 11074084997)) (node (lf 10625473221738958618640) (lf 16643981319) (lf 8781650087062056714310) (lf 10625473221738958618640)) (node (lf 12819325087) (lf 1117004865827602472) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 8265105227498765598796) (lf 15101304989) (lf 15101304989))) (node (node (lf 1695889) (lf 3195179) (lf 6493947550754970746902) (lf 1695889)) (node (lf 1035927981061849222) (lf 98966247473176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777873) (lf 8633995055385167888428) (lf 1777873) (lf 1777873)) (node (lf 125909316706469) (lf 9150612004428334268512) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 86321931657349) (lf 3440993) (lf 7305631313796454940698) (lf 86321931657349)) (node (lf 3288719403) (lf 774704900767809564) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 8855464075059188760628) (lf 1712209) (lf 1712209)) (node (lf 15906726117) (lf 1103472078725873686) (lf 15906726117) (lf 15906726117))) (node (node (lf 50029725442067) (lf 819740903416971292) (lf 8781587015776552484896) (lf 50029725442067)) (node (lf 4228309031) (lf 8412679153700431380508) (lf 4228309031) (lf 4228309031)) (node (lf 122610110882003) (lf 8634031091878768312378) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 5682263782215928414216) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1122313) (lf 3227913) (lf 7674584201973245181964) (lf 1122313)) (node (lf 1335331) (lf 1008922874092453972) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 128649974726696) (lf 15235375299) (lf 15235375299)) (node (lf 14967038159) (lf 8855491109851092566092) (lf 14967038159) (lf 14967038159))) (node (node (lf 2214731785) (lf 3522875) (lf 8781370837496880168982) (lf 2214731785)) (node (lf 90067113590792198824411146) (lf 8264979098121896673304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576194228362) (lf 1080958476085837868) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16577781927) (lf 1103472077786349576) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3391851) (lf 8781415875692177211418) (lf 1237015)) (node (lf 16040452267) (lf 8633850931400998748188) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 123157516910646) (lf 14027432081) (lf 14027432081)) (node (lf 16175194347) (lf 792723702625468452) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143888236557) (lf 136348770959400) (lf 7674737338654227218470) (lf 18143888236557)) (node (lf 1107989974220062870) (lf 954857684640038952) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 116561923440716) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 7969669054559328321544) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 77978150488493595035746308) (lf 893021) (lf 7969741112153366380552) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 1008906381418037302) (lf 8781541988576371720240) (lf 8117414155484147122316)) (node (lf 105015911211163) (lf 1008906378532012072) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930389) (lf 126458199326806) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 80999653353768227677749252) (lf 3227927) (lf 6124994653782087483412) (lf 80999653353768227677749252)) (node (lf 55528088969221) (lf 1117021359509012586) (lf 55528088969221) (lf 55528088969221)) (node (lf 14295801989) (lf 8264961094718503436332) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397715736690848) (lf 8855491114249139077204) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1812127763) (lf 3391821) (lf 7969786155846221561878) (lf 1812127763)) (node (lf 26941055131661) (lf 7896161310237346398232) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 8633913994989921583156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930564976683) (lf 747674512212148236) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214797335) (lf 3449251) (lf 8781623041275036631066) (lf 2214797335)) (node (lf 3557187603) (lf 8486340029205837201436) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369477) (lf 9150548930943806783542) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792527724592) (lf 972874284790382640) (lf 1657386792527724592) (lf 1657386792527724592)))) (node (node (node (lf 7158066364012550996100) (lf 17249001695) (lf 7969660049559096819724) (lf 7158066364012550996100)) (node (lf 14966595743) (lf 15033171975) (lf 7969930296323065118788) (lf 14966595743)) (node (lf 12685058221) (lf 14362001448) (lf 12685058221) (lf 12685058221)) (node (lf 6510321755) (lf 131956697071716) (lf 6510321755) (lf 6510321755))) (node (node (lf 7527046286980775231620) (lf 3244321) (lf 7305703368091958116372) (lf 7527046286980775231620)) (node (lf 1026919682161262724) (lf 1035911484024356888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503843527) (lf 11543461932) (lf 15503843527) (lf 15503843527)) (node (lf 15772442787) (lf 1026943867054456922) (lf 15772442787) (lf 15772442787))) (node (node (lf 46732801155093) (lf 3408215) (lf 7674755344256643710998) (lf 46732801155093)) (node (lf 97318390243469) (lf 8486511163792654336024) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8855355988668131672116) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 1103473178103300116) (lf 1941613) (lf 1941613))) (node (node (lf 119307817394327) (lf 774702708119928856) (lf 7969849211738563002400) (lf 119307817394327)) (node (lf 93091568025196665124454420) (lf 8265060165114212745244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 12482986042) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007715) (lf 1103503968992739416) (lf 1007715) (lf 1007715)))) (node (node (node (lf 11074183301) (lf 17249018097) (lf 7674539165976971395084) (lf 11074183301)) (node (lf 88521357631641) (lf 954875280517398604) (lf 8191327257303536304202) (lf 88521357631641)) (node (lf 1597507) (lf 1026937269984591912) (lf 1597507) (lf 1597507)) (node (lf 1008927826794610844) (lf 1035940071327088716) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1302663) (lf 3457325) (lf 7674539171474529533974) (lf 1302663)) (node (lf 2751782949) (lf 8486313005409049673752) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8265096202707324796972) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9150666047623862812768) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3539297) (lf 8191075029336124031002) (lf 117108257235077)) (node (lf 3154468903) (lf 954848888546983964) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 102266795671606) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 1103469879971020826) (lf 16175177933) (lf 16175177933))) (node (node (lf 85232590831888008332066826) (lf 1116978478823964700) (lf 7969741127546529169444) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 8412724189696705167388) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1008908577555562554) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 7969660047360073564168) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9740061028098481635332) (lf 3178765) (lf 7305676342096147333132) (lf 9740061028098481635332)) (node (lf 6644080675) (lf 1117009264881107028) (lf 6644080675) (lf 6644080675)) (node (lf 55530505150531) (lf 1117015860944044072) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018385) (lf 8412679184486756958292) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5436088337) (lf 3350935) (lf 7010510428015306260502) (lf 5436088337)) (node (lf 129204361732267) (lf 116558433779736) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 8855446056262632734764) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 1103486371437723656) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 84023517546404981246148614) (lf 3162479) (lf 7453340374375221149722) (lf 84023517546404981246148614)) (node (lf 8781505959783715651750) (lf 7527082315773431414812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079633) (lf 131953610063926) (lf 16175079633) (lf 16175079633)) (node (lf 16175194319) (lf 1103492970386636836) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888187405) (lf 954857688331354156) (lf 7969786166841337839658) (lf 18143888187405)) (node (lf 8120623157) (lf 1080958476085461032) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882073) (lf 125358016593996) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 7969687068957837836296) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1335429) (lf 2105589) (lf 7453277314084833198088) (lf 1335429)) (node (lf 2214846487) (lf 1116992772475125814) (lf 8191327243009885143088) (lf 2214846487)) (node (lf 846779546229620890) (lf 12482723880) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903762026649) (lf 15033172058) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 112709673787525) (lf 3408153) (lf 7305586274501646270484) (lf 112709673787525)) (node (lf 88255274378863047984037892) (lf 85772107743256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 102266124582956) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 1117010363385856086) (lf 7181475939) (lf 7181475939))) (node (node (lf 14161191059) (lf 3211601) (lf 7969849206241004863510) (lf 14161191059)) (node (lf 33538393350181) (lf 8634031073187070640152) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 117659824472116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261412394) (lf 1103486371706159116) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2214797333) (lf 3219847) (lf 8191093047033168429088) (lf 2214797333)) (node (lf 12148170915) (lf 112160655638556) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 1116992771199811638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194289) (lf 1103496271069052996) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 4630585349) (lf 16577847519) (lf 7305586270103599759372) (lf 4630585349)) (node (lf 12819095703) (lf 15301927012) (lf 7674755370644922777670) (lf 12819095703)) (node (lf 1564735) (lf 15435874344) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 131957099724906) (lf 6510321749) (lf 6510321749))) (node (node (lf 647185) (lf 3195173) (lf 7674737328758622568468) (lf 647185)) (node (lf 88859811084653856798556166) (lf 7527046284777389129752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630405) (lf 128654404042796) (lf 1630405) (lf 1630405)) (node (lf 59930162274341) (lf 1080989262411497562) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 83417800140907063963435012) (lf 3391835) (lf 8781587010278994346006) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 8634103130781108699160) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 8486457135990288580660) (lf 16040730831) (lf 16040730831)) (node (lf 7315742765) (lf 1103490770289606676) (lf 7315742765) (lf 7315742765))) (node (node (lf 119307280490633) (lf 918817896196046872) (lf 7674737335355692335136) (lf 119307280490633)) (node (lf 103915996881045) (lf 9150503880653881835548) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 128655343566906) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395718072385586) (lf 5903588682303826657288) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 73735) (lf 3187075) (lf 6272613637970259607564) (lf 73735)) (node (lf 123705863938201) (lf 1053954472319729740) (lf 8781650096957661364312) (lf 123705863938201)) (node (lf 13356277955) (lf 1117009263874179112) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034719) (lf 8486511192379956658252) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1695903) (lf 3391797) (lf 6272613643467817746454) (lf 1695903)) (node (lf 2751782921) (lf 7896026202248525037592) (lf 2751782921) (lf 2751782921)) (node (lf 99739700883462732043010058) (lf 9150539918246993887276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400242012121219110) (lf 9150666049822886068324) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 117110136348821) (lf 3457381) (lf 6494001596149522546714) (lf 117110136348821)) (node (lf 7449468967) (lf 1026906483658653724) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 8264979114614571089974) (lf 14027448525) (lf 14027448525)) (node (lf 15906480301) (lf 1103472079396962336) (lf 15906480301) (lf 15906480301))) (node (node (lf 102815008776339) (lf 1138728) (lf 7969786163542802956324) (lf 102815008776339)) (node (lf 105015642742935) (lf 8855464061865049227292) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1116994970223067194) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958517) (lf 6124994647185017716744) (lf 958517) (lf 958517)))) (node (node (node (lf 684626317392527492) (lf 3326221) (lf 7969786150348663422988) (lf 684626317392527492)) (node (lf 12013838499) (lf 1117010364392734806) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512599404548) (lf 1117019159478976552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517712) (lf 1026937269984641108) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11879456909) (lf 3227973) (lf 7674593214670058078230) (lf 11879456909)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 9150611975841031946284) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175128805) (lf 1103496267042521096) (lf 16175128805) (lf 16175128805))) (node (node (lf 100615985504407) (lf 3457393) (lf 8781532969282489057306) (lf 100615985504407)) (node (lf 11216124826914795126800) (lf 8486313007608072929308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906966672) (lf 8265060179407863906358) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 131407411994799) (lf 1103512761596231716) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85837127663781805736230924) (lf 1116987274916986924) (lf 7969885246033140170794) (lf 85837127663781805736230924)) (node (lf 3557105689) (lf 954862082686615592) (lf 3557105689) (lf 3557105689)) (node (lf 66526963769369) (lf 136353133035596) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023639) (lf 7674566185375712411656) (lf 2023639) (lf 2023639)))))) (node (node (node (node (node (lf 548869) (lf 2039929) (lf 6493992579054663139336) (lf 548869)) (node (lf 88521223348365) (lf 1116991672963498036) (lf 7305766433879904206896) (lf 88521223348365)) (node (lf 1531963) (lf 1080962874132037672) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 126458065109076) (lf 15101272279) (lf 15101272279))) (node (node (lf 614411) (lf 3293455) (lf 7969903243938975268876) (lf 614411)) (node (lf 12013887651) (lf 1053965467436007520) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 7527082324569524437036) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 8634085149367948017748) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11879587985) (lf 3260743) (lf 7305676347593705472022) (lf 11879587985)) (node (lf 8633859947400709554314) (lf 7822338305145354944536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 100067638165556) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040039) (lf 1103464381473275916) (lf 2040039) (lf 2040039))) (node (node (lf 6715326495144419672198) (lf 3424627) (lf 8781541976481743814682) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 819740900128636956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 954863182601158710) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 1103500667102363686) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1597575) (lf 2007261) (lf 7453367386077380771848) (lf 1597575)) (node (lf 6375596059) (lf 1116994971498381370) (lf 8781541996272953114686) (lf 6375596059)) (node (lf 4094124061) (lf 1008908577555300392) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843240088) (lf 16643981402) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 112710479093893) (lf 3293467) (lf 6272586620770541846548) (lf 112710479093893)) (node (lf 99517413499013) (lf 8486204919017992585240) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 8486340038001930223660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772459235) (lf 8486529212276024311894) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161240211) (lf 3375445) (lf 7674728322658879438870) (lf 14161240211)) (node (lf 90673421238059478307602444) (lf 8634040080386325397528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6376005711) (lf 128654940913716) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 1103500665357533196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5972959257) (lf 3473789) (lf 7969759139746015428640) (lf 5972959257)) (node (lf 12550824099) (lf 125354795368476) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 8855464076158700388406) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464107209818288) (lf 1103500669518282826) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4630683653) (lf 140753999085758) (lf 6051225687487578062860) (lf 4630683653)) (node (lf 53328528793625) (lf 15704612970) (lf 8191291226307494019142) (lf 53328528793625)) (node (lf 105015911309471) (lf 1008918473160097832) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 8634031101774372962380) (lf 6241755165) (lf 6241755165))) (node (node (lf 1187975) (lf 3260711) (lf 8781623037976501747732) (lf 1187975)) (node (lf 127005875364007) (lf 8412490000317058220056) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712325) (lf 918828888023990316) (lf 1712325) (lf 1712325)) (node (lf 15369789637) (lf 1117024657037197402) (lf 15369789637) (lf 15369789637))) (node (node (lf 99516339626131) (lf 3277151) (lf 6272613645666841002010) (lf 99516339626131)) (node (lf 8707709974640019669132) (lf 9150620972045170425880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 1116991671688183860) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 1103512760522489876) (lf 7315693613) (lf 7315693613))) (node (node (lf 972865490711134344) (lf 1026904287253135384) (lf 8781559994178788212768) (lf 972865490711134344)) (node (lf 1098981675319459988) (lf 8634031075386093895708) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 52232641372183) (lf 7896161328929044070458) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 7453115184498247565320) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1237127) (lf 3514795) (lf 7969714092754625363980) (lf 1237127)) (node (lf 1008894837821505680) (lf 116557292978260) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 1117010363385823272) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 8855464088253328293964) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 2214731789) (lf 3359035) (lf 7674566193072293806102) (lf 2214731789)) (node (lf 1400875) (lf 8855256894083166552088) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 1008900880974168108) (lf 129206509461699) (lf 129206509461699)) (node (lf 16577847527) (lf 1103464381204840456) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 3424615) (lf 7674611231267590848538) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 774704903854850076) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 116560447045686) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856897071) (lf 1103473179177041956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 837756402512576650) (lf 123154631229480) (lf 7969786164642314584102) (lf 837756402512576650)) (node (lf 1107989974220161190) (lf 837764092583575592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 9150620990736868098106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 286739) (lf 1007707) (lf 6494001586253917896712) (lf 286739)) (node (lf 8117288054694580748428) (lf 963870385144250422) (lf 7674737344151785357360) (lf 8117288054694580748428)) (node (lf 94905178115550791936065562) (lf 918834384642424872) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384921) (lf 14362034262) (lf 14564384921) (lf 14564384921))) (node (node (lf 1663115) (lf 3277077) (lf 8781623033578455236620) (lf 1663115)) (node (lf 55528357404707) (lf 1080989264223535204) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369609413) (lf 100067101294636) (lf 15369609413) (lf 15369609413)) (node (lf 8302034753247350751392) (lf 8855464092651374805076) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1204243) (lf 3195211) (lf 7231916392896497319958) (lf 1204243)) (node (lf 1417261) (lf 8633995044390051610648) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 9150404814656219037748) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040049) (lf 720652914447876108) (lf 2040049) (lf 2040049))) (node (node (lf 7896026205551422750854) (lf 3375481) (lf 8191291202118238208026) (lf 7896026205551422750854)) (node (lf 1466419) (lf 102265050841116) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9150539923744552026166) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171696) (lf 1103500667370799146) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 1335443) (lf 1810621) (lf 6124985642184786214924) (lf 1335443)) (node (lf 10805829787) (lf 14362402902) (lf 7969885260326791331908) (lf 10805829787)) (node (lf 12685107381) (lf 1116994970222805032) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 136354475212896) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7526974222789667537028) (lf 3490077) (lf 6272613642368306118676) (lf 7526974222789667537028)) (node (lf 810742502000967812) (lf 963853888912687128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430036163) (lf 112161729380396) (lf 14430036163) (lf 14430036163)) (node (lf 15504007363) (lf 9150621006130030886998) (lf 15504007363) (lf 15504007363))) (node (node (lf 46732801122323) (lf 3490133) (lf 7674737329858134196246) (lf 46732801122323)) (node (lf 103915460059301) (lf 1053925882802683928) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 918833286070501428) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458493610) (lf 1103466581033435156) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84122774184073) (lf 1138695) (lf 8191147090228696973344) (lf 84122774184073)) (node (lf 4094074917) (lf 136349911810076) (lf 4094074917) (lf 4094074917)) (node (lf 121510599237781) (lf 112162668904506) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007735) (lf 972891876976427088) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000375941) (lf 2105593) (lf 7010456379322219577356) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 16644104312) (lf 7969930299621600002122) (lf 87046200935750735069642768)) (node (lf 12819292335) (lf 963886874261880872) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 8855401037858544992332) (lf 14832804045) (lf 14832804045))) (node (node (lf 1302667) (lf 3244331) (lf 7010456384819777716246) (lf 1302667)) (node (lf 1035927981531652230) (lf 7896017195049270280216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712265) (lf 8855355984270085161004) (lf 1712265) (lf 1712265)) (node (lf 15906676901) (lf 9150621011627589025888) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339658901) (lf 3473761) (lf 7453205266386399789082) (lf 99516339658901)) (node (lf 3288719399) (lf 837755296490520604) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 9150620987438333214772) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726093) (lf 747680009770287126) (lf 15906726093) (lf 15906726093))) (node (node (lf 50031738724379) (lf 10470121500) (lf 8781623044573571514400) (lf 50031738724379)) (node (lf 4228309015) (lf 9150548916650155622428) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748119) (lf 9150539925943575281722) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 5903624711100845686792) (lf 1859763) (lf 1859763)))) (node (node (node (lf 79790579942186610048679940) (lf 3260681) (lf 7969732107153134878732) (lf 79790579942186610048679940)) (node (lf 2617548835) (lf 1026937272601968724) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 136347495645224) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038111) (lf 9150639015030982262860) (lf 14967038111) (lf 14967038111))) (node (node (lf 3288473609) (lf 3244351) (lf 6125057705276382412822) (lf 3288473609)) (node (lf 90068884478223274941366282) (lf 8633913979596758794264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053954476615417994) (lf 1116987273641672748) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 1103473177297993736) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447000599) (lf 3441003) (lf 7305703371390492999706) (lf 47832447000599)) (node (lf 12819226791) (lf 8855211860285916020764) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 125356540198966) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 1103486373316771876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 33537319477275) (lf 819749699509993516) (lf 7969930279830390702118) (lf 33537319477275)) (node (lf 9076653868811560468630) (lf 963864884028997672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 117661435084876) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 8191029983444245594120) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1106053) (lf 892989) (lf 8781397851398063046664) (lf 1106053)) (node (lf 8117414157133615890572) (lf 1026920779927552054) (lf 7969903263730184568880) (lf 8117414157133615890572)) (node (lf 855787295844221098) (lf 1026920777309929512) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622493337) (lf 128657222615126) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 81000833945388945089052676) (lf 3277079) (lf 6493929535256949604372) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 1117021359777448042) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 8412535047308448284716) (lf 15369543813) (lf 15369543813)) (node (lf 9445746396616225063072) (lf 9150639019429028773972) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 10134659219) (lf 3457357) (lf 8191147084731138834454) (lf 10134659219)) (node (lf 33538124898341) (lf 8265096191712208519192) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117504253868195217548) (lf 9150422829054728552500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 1103475376589717516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48930482233367) (lf 3473785) (lf 6125057710773940551712) (lf 48930482233367)) (node (lf 3959873587) (lf 8633913981795782049820) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1008906378532306998) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194349) (lf 1103496270666399806) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 872488965) (lf 17249001663) (lf 5682272791614206427148) (lf 872488965)) (node (lf 10671579287) (lf 15033491552) (lf 8191291225207982391364) (lf 10671579287)) (node (lf 12685058205) (lf 737320) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 136354743648356) (lf 6241869909) (lf 6241869909))) (node (node (lf 139275) (lf 3277089) (lf 7674701299961603538964) (lf 139275)) (node (lf 1026919682631049348) (lf 1116976278524985368) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503909063) (lf 123156845821996) (lf 15503909063) (lf 15503909063)) (node (lf 8634112179769926238370) (lf 1035951066443415642) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 46731190509573) (lf 3424599) (lf 7969903249436533407766) (lf 46731190509573)) (node (lf 130304007577765) (lf 8634085116382599184408) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 9150503893848021368884) (lf 14027448523) (lf 14027448523)) (node (lf 7584194667) (lf 1103475377126588436) (lf 7584194667) (lf 7584194667))) (node (node (lf 119307280507017) (lf 837753102903230488) (lf 7453367399271520305184) (lf 119307280507017)) (node (lf 103915996995749) (lf 8412634117704157593628) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 123157785346106) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007699) (lf 1103512765085892696) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13221666949) (lf 17249018081) (lf 7969687071156861091852) (lf 13221666949)) (node (lf 123705863954589) (lf 112159514902604) (lf 8781623067663315697738) (lf 123705863954589)) (node (lf 4765294659) (lf 1035944469373550632) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1080976068271882316) (lf 1826911) (lf 1826911))) (node (node (lf 1433735) (lf 3522861) (lf 7969687076654419230742) (lf 1433735)) (node (lf 22542605918217) (lf 9150395792063801491480) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 8412670155297269645356) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808136231) (lf 9150621013826612281444) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136316053) (lf 3375461) (lf 8781370839695903424538) (lf 117110136316053)) (node (lf 4228243499) (lf 963856087935942684) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 7822257256844736544822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177901) (lf 1103472078994309146) (lf 16175177901) (lf 16175177901))) (node (node (lf 87421711769747) (lf 98965106622504) (lf 7674611236765148987428) (lf 87421711769747)) (node (lf 105015642841255) (lf 8634085118581622439964) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 1026922976333479994) (lf 122609976631447) (lf 122609976631447)) (node (lf 991349) (lf 5682272789415183171592) (lf 991349) (lf 991349)))) (node (node (node (lf 9740061028098951421958) (lf 3195149) (lf 7453250294686092181516) (lf 9740061028098951421958)) (node (lf 2886000675) (lf 1117009265149542484) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1053967664244621352) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 8855401042256591503444) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5436219409) (lf 3547567) (lf 7231871356900223533078) (lf 5436219409)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 9150593961442522431532) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 1103489669972656136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546408279848181766) (lf 3285391) (lf 7969849208440028119066) (lf 84023517546408279848181766)) (node (lf 1450033) (lf 7822230220953321111580) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 136351656640566) (lf 15101206673) (lf 15101206673)) (node (lf 16175194287) (lf 1103496268921569316) (lf 16175194287) (lf 16175194287))) (node (node (lf 33537319477269) (lf 1026915282369413164) (lf 7305793452179133595690) (lf 33537319477269)) (node (lf 3691323417) (lf 1116987273641295912) (lf 3691323417) (lf 3691323417)) (node (lf 66526963769429) (lf 126457528238156) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 6051252706886319079432) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 1597573) (lf 2105581) (lf 7674638242969750470664) (lf 1597573)) (node (lf 4228128799) (lf 12483387450) (lf 8781623053369664536624) (lf 4228128799)) (node (lf 855786745484361882) (lf 918836583665713192) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 15301640282) (lf 16711950553) (lf 16711950553))) (node (node (lf 95118293082253) (lf 3522841) (lf 7674521155976508391444) (lf 95118293082253)) (node (lf 88255274414891845003001860) (lf 7822122132363240767512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 7527109346167288709164) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 8412724221582542372950) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403111059) (lf 3244369) (lf 8191210135125922136086) (lf 10403111059)) (node (lf 26941055082509) (lf 8855392002071987912728) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 12080332852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288167125515646877738) (lf 1103489670241091596) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1677893641) (lf 3375485) (lf 6494001599448057430048) (lf 1677893641)) (node (lf 12148170899) (lf 116558702215196) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 8412724203990356328502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 1103500669115629636) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1409392645) (lf 16577847487) (lf 7453160222693544607756) (lf 1409392645)) (node (lf 14966579351) (lf 15301959780) (lf 7969903275824812474438) (lf 14966579351)) (node (lf 34638576148527) (lf 15704342568) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 136355146301546) (lf 6510321741) (lf 6510321741))) (node (node (lf 385055) (lf 3227941) (lf 7969885233938512265236) (lf 385055)) (node (lf 88859811120685952419553286) (lf 7822194189957278826520) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277897) (lf 131952938975276) (lf 13356277897) (lf 13356277897)) (node (lf 13134604257418382426180) (lf 1117018059967332442) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 8191327228716233981974) (lf 83418980840614172431630340)) (node (lf 6936768500368374268044) (lf 8855464059666025971736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 9150539922645040398388) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 1103492969312894996) (lf 7584194661) (lf 7584194661))) (node (node (lf 720660063086346376) (lf 954846692946640920) (lf 7969885240535582031904) (lf 720660063086346376)) (node (lf 1098981675319574692) (lf 954848888949997596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 131953878499386) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 6051162634893771505672) (lf 2023669) (lf 2023669)))) (node (node (node (lf 188423) (lf 3195139) (lf 7010483400919983849484) (lf 188423)) (node (lf 123705863938193) (lf 1080976070084001868) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 117653784674344) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001951) (lf 8634085144969901506636) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1695919) (lf 3424565) (lf 6493974572352735019030) (lf 1695919)) (node (lf 3288670245) (lf 819738701105381400) (lf 3288670245) (lf 3288670245)) (node (lf 99740291179273090748661770) (lf 963864884297777196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400238163494748198) (lf 9150639029324633423974) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 117110136283269) (lf 3506533) (lf 7969741122048971030554) (lf 117110136283269)) (node (lf 7449600047) (lf 1116978477548240924) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 8412553067204515938358) (lf 123709085573325) (lf 123709085573325)) (node (lf 8855504637150434525356) (lf 1103489671583268896) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6862900449933387776138) (lf 112159514787880) (lf 6494019617145101828134) (lf 6862900449933387776138)) (node (lf 135802505322663) (lf 9150611967044938924060) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 8412724206189379584058) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040053) (lf 6272568599774962565128) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1138699) (lf 3162383) (lf 7969849200743446724620) (lf 1138699)) (node (lf 15235063971) (lf 1117010364661170262) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 1080992560946429992) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12986944728738600517664) (lf 1053958868151517268) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 14026940557) (lf 3293509) (lf 8191102048734865047574) (lf 14026940557)) (node (lf 129204361715875) (lf 126454038577176) (lf 129204361715875) (lf 129204361715875)) (node (lf 100344827939109294114947140) (lf 9150620983040286703660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16711999717) (lf 1103500665089097736) (lf 16711999717) (lf 16711999717))) (node (node (lf 118208171548823) (lf 3482023) (lf 7453376403172240179226) (lf 118208171548823)) (node (lf 132503030849709) (lf 6863008536317934354460) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 8412634131997808754742) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 792724801734443046) (lf 16040943823) (lf 16040943823))) (node (node (lf 88521223397525) (lf 12080021511) (lf 8781541985277836836906) (lf 88521223397525)) (node (lf 8120606761) (lf 963869282075574312) (lf 8120606761) (lf 8120606761)) (node (lf 123709622509781) (lf 117661971955796) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023607) (lf 7969714090555602108424) (lf 2023607) (lf 2023607)))))))
set_option maxRecDepth 524288 in
private def p38281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e041ba48d592fe2352107c0fb04c50836107882f0419233646c88cc897301ac25c48ef912a23ba9d5c76d10a2212a479c94911e5407616c82dd2039244e47a8912a58b0134962407d809601f29d4c56b0a2922864cd88a0a74f0f4416c8c0ca74b01a41b886eb059d4e8e11880e0a74300cc250539f84f20aca9cec4b70bc549fe081836307152216046927e81872214061539b87f237029ccc6210d2d4e5e08593958a760382725c5c71c9521d643a8098a72715d434b407d835e01f2447c977111d4e463c58558a71f2404434535da6ba0942991c35526454e36481890f933a243a9c5c08d06c20382276c08f09d94e261c080e0a683030c9a0817289e3023c278538780d20d8c07053858ada03829c1c0cd071501c603884f0a70300dc04c53498a4601749a4537f80ba129a43fc0c310fe266c48d855880e3009c070400780ba001c03848899112030a949c67925254df643f80c280ef017403b537b818621fc4cd886900e54c9699282bc930b268c4c287bca6f31024221537780ba01c29bac05d007a01c29b9c6790ab523c64bb88f09167030c4598250a6e322544524881802a030c440885ea6df019c11f85d1031123f64c688fc921723d448548a791e62524453487590ea030a9b6c27b055d4cd620480c3266a074a949c0c30ab64a4c43f536b81fa0e0a9a6d34d04994da602a936784f20aba9b1c05d01ca4d8a9b2c0c907054d8e04a807126c321b443c535f8c6a161432c862ca63701a498d42ed810a0bb29aec89511694d6e07e833507054d6609c8e089193022407e833511914d5e40d8991134626829a2c0c901aa4d12433c867125d4c6e1b1931a927b268c49e4993932a264a443c887018524a64d18928a63f03ec98f53558a7a0382431c0f910c54d4e17780c311022332465c99b11954d4612080e0a69f09dc36b82c0a69b22d4436c98d10d9239e4d688e68d170424345826890ef267443b52818f7a206c9408982a67b1b04997c7bd265e255a464c0510159231610d81ed0186025c43ac87f133621d2431c089009202b242ec8c511922174431886912124cf2441c88301854cf699e8072a697030c2538883120b2634482534988b6129a9a3c115267d23664ce88d8a68b012c03e53438a6e038299fd33f018522564c68894a68322544c68882a67f221495c817091b7218c46d533d800e129a98fc089040e4c7a448c99b11214c86061932110d14cee1118170a673266c462533780ca01f2451c99d114524064cd8900a66b228c440c99d11014cce042834d01e64cc612680c311674c8445941e38116078a463c117030d225e44b8977118d22364ce888ca65f26b44c142b7811a0ada955c08f25554cb6138932b8766011414d532990c62322993c36f07d525b64d1896ca64b23240618863110d0ade1b5830885630ac400e82b683cf022c0f3532384ee0aea0f3c11f03cd4c864cd887ea63f013c056531d80d20dbc98dc27905914c66034836f04f20b2a4bec78f10cb21944be5317803e4c5601982aea627153428a53118116079a987c8510ee6211a986c7e3091a193c2da480b8fc6180c405428385060a143e9486790ce2662985c641049219fa984c18107d54c1e050851ea60b073c0fc48dd93462372981c437029e4c063f2839907814bce40d868125e6268297fc7f925d54bf60e284c50bc54bee9568034a5f319fc3ed8581129a24ac2cf52f780a20aca97ac433029e1f7c1cd83c0a5e7268c4a552f184b6054410852ef8fc6161c302865102a216da976c7e30736055c1e052eb8fbe202a4c3c9870f7922b6456892b932a24aa974c7f5108d4b9e4a1895311d54b96493893b935a24ea971c93b135a263a970c10707054b7e31692dd8f7a24fc4ca8986a5b7249c499c9ad12654b6620c841b074e0c1a46fc99511bd4b5e01780310d6d4b5632980a104be084a969c28906da0c1a968c7f30be605bc2e552cf86d60c12966c369060d4b2e327875909321452964c8090cfa264c4ca894c84fb09f413d841ca58f106420e808d04f60dac183432f84f60cbc18252c580ca040c03e45e588ca1792961c08f0a7e119427852c1822e058295fc43108394af606480cd0ce21ff42f152bb920e4ae64bb8896a56f10bc1cd83bea56b034c06c8034a5671cfc958c7d90d8a4abe40d895b132a2692956c27d04fe1f4a955c54109e14aa608082310366098a953c54901c14a9608e8590a547192c28d52a18f8e1f342f05295846a19c2000c0070002129494a8558a53f045c0b1529d8c96147a135c0c701aa099a132c26b0192099294dccc10862370294cc7df0fea202a94bc38b01b6099a94ac9012527266c48d529182860a8401a45e5811e14fc27445df8bca1f242ef528f8b1a163c3e887c3077e4a3615682a500694a2e329843910614a263298830a50f18e440784d70e764a163159283903624ec940c9ad133d49fe1b68308a4fb0a04182527b932225664d18958a4f30c8c93bc81b11aa25fc4d352758f861d74939c64b106149c63e887c9046e08e41f4526f901e18e426b8630a4db18d431645638ac615dc070526b824e078273bce771d1217b47514e778be217dc73b5269975a109c6df5267885a32fa932c5890b1600d2931c635101e19642c2862aa4c31d0431f84fea4bf497c1fc8d690be235b292fcc350be230e2404c7d71011) (ReplayFast.packedGroup 6 0x85c28f82450a9a1a0a9c4c37f2711511e2188830a84718dca1154458eee1dd407094410af61a4aa21c77701c1510612f825701c150fe0ae83c4a87b05442db543b86e61e1aa1cc6130d1912ee25d85b4a86f0bec3965435928618ba9abd357101150ce17d8416a863245c4a0542f8726103aa16c087010a5092a15c15d078d50a64c9896ea84f14ec2bd80e0a84b1a7438f54238b0618c2a10c7fd1099002e0308909120a4ca4441800b0579507e043852f12a5507604480fb01c1506e00d82aea83320b4417851493071b744b18982a82f014c057541589da13c422f929ca79b04249e6541390ee240a9c7c4a7271e01ca9cac23502124e52a08c7e50fc20ad2443c6ad0e55110e1a8888711e6110a04cc0e909f2010c04c540f81d213e40218874a81b193410b51b7807a129c9c79376a0c7418c27e91b6a817012405754098eba1472a03c3cf02e11a56310868f8d2a20843475405843e4d32a01c187031e17440e45401823208bc0ff81dea7ff0ac421b82b105664ff61ce83c0a7eb03ac02184fd01311e8e3a687a2a4a3214c9fa48d98d6a2362920d2410a4e14c491e5241a4a2149492046f58de21bd43e953fb8d6e1f4a9fcc65110614fde3ff8844a7eb181c9f9c6650d194fc6083826288d311a423387d2a66b02141ab9334a7df058c9f6c437077d4fae3258514a7d3059c3288212a7cf1dd442253e58f3a21129f1c399077d4f8608993bea7bf019c11e80e080ef0b7403b53dd8ffa214c3328848a7b708fc0c353d98e9e1cc29ebc77f10894f563a593d38eda1cba9d1c06727454f4601b9376a79f0d6444153cd8d12099a9e5c75510614f261208452917f193c418487b881208940e9424d88721d5c1a34095812a21ec45b824c912f090444b429d84e20bbc45f829ca78f058c0b5811b077d4f163568730a78718042c3930ca783115c2525355847a019c9aa53bf808a0ecc09e52a7806e07b49a643e187c20f643e9489786e64a9a3d1c6a70e610afe1e8933b112e0afa205c39308151e863d187a110610cf619e833b10614ef695682b2a77709f415753b7a76e114a9dcc4530ffa4ede1b98844a76b115c25343438a8e038219fc343105a0cfa9c0c05101f60cec104c20901594dfe3a78830a6fb24ec315537391224cea9b1c0ff0a1a02c29a7c75106894c96068845288c7118c23087d2a52f089c4a95291909e4a62936c85324e5499e42987fd0cca211245fc8bf119d498608081b900964cda4d6c9a512a219f24d5c207041d0fb60c4880507cd0f961f287cb07d926a6436807290eb020443a49a780c24c92462c0e711892176031885c8003149400049a382a64a424d0c52726e52676031934e933702049b14995820e4a5a4c6c52526fd261e040938080e70174039406f80ba01ba03ac05d00e91c76406871c8e3f203438f471b901a1c6a38cc80d0e3118be407862e8c57203c31546c38fb21b0a0e9c08303a50aee03082ba8133020404c42ef810a0bba0eac08303a912a603184a8894f018c25340958102025226fc08709bd129603184a48957018c25542c180c20b0215ec06105790afe03082be82f3017c0bc417380be05ca0bac05f02e905de02f817682e3017c0b844dd810e137204bc081012d026e040809a92ff154493043b58fba0ed22d1c7db0b4516863ed85a08b3f1f6c2cf440b9022102a318c80f0c6118b6407862c92ef203c936440f9022103a206c811081916763ed859c92eb499c5d646c58fb21b1235fc7d90d7d1b063ec86c080fb019c03e4971932a261a4b3c99512cd24de4ca893692b726544ad496b9346268248ac9a31229234e4d188d29157268c4554015931a005245fc98d117d254e4cd937c90b7266c42d490d933625d247bc99b121923b647b88ec91c723dc47148d791ee235a458c8f71161227e47b889e92a3254c4a8494392a6250a49cc953127124be4a9892e9233254c48c48af92a622ba4b4c97f12e1258e4bf8968922f25fc48b495d92fe2572430c9ad10c125264d6896a924b26b44b148f591ea2492461c9491185251e4bb894691cb25dc47248b792ee22da42fc99d10bd23ee4ce88fa917b267445e481b9356206a4d2c9a9103526864d0881a933f267c40d498b934e206a4c4c9a510351ef64c587bc930726243de486193061ef200ac8610029217e42f801490b7216c00a534d81da01749a653b3881208941ab8442a6470184991533b822a017c99d52f18ca24bc29d6c21b27594ec607c8049266d4d7e407935e90171fdc40552ed885e4bb2969c08d25a54b3604692cca59f0234967432f811a0cba274c08f09d102d604480b48163022405843c38fca0f0a1e2c7e507890b2603482c889d7023c27544ef811e13ba168c06905a10b3603482cc859701a416542cf80d20b3a186c08d06190c160468304860f02341834309811a0c2293ec08d24f90c2e046830a8b6f1f8c2db418780ce061a0c6c0670319063e033818e815f022405740ad811202b2059c0890165062e033818a8313019c0c446d38fc21b4a2dec7e30b7916e63f185b88b6b1f8c2da45bb8fc616ea1e0c7e507810f1e3f283c6877f1f941df526b811649aa0f0c08b03c1077e04581de83cb022c0f252b78fca4ada9d7c85310614d561b99354a69b4d3403748c78462019c0d688c6a75b020c08981eb03a52366359803486eb)) (q (ReplayFast.packedGroup 6 0x15344bec98b10ca1e322dfc757068907464be898a807f18443fb4001a452287c0e8803f139e00042df89ef039e28ca4f7c0cf0052063c4e7843d104203440628089011a022c3fe93dd109217441c489ef0c9e53e48b9916920ae0c544f949ef9476034c0628089011615f45148a4b13e61544049905490eb262c4ae86be8bb70224046808b2096451c0fa90a68b7f000450f80cf0052063c91481d1007e273c213843d0c66208441587d710221ff4423930f135e1d845238a4313de27ca000c0d1005602240e8882b105e02341a28a0d05921e2418780cf0052063c50f9229007e273c21e88210b7e03143fe93dd1092211c4d78a3304ce176c2e8879f039e291c51d8a110112022c26c84d71452193ca7c915f22a6460c82b918d00c20d6c10f80e7000221d2508c08f0116462c8a7867b231128360e8882b011a02244178a0b868a0344062838a93df1a7c39e82eb28961c6a4e8ca5d0f46296a4d7c08f011a4f4a220c4410e7e1ce45494441951a1cdc547403f941648a44e780cf01a2114c0e89229143e00fc519407f8112022c220807e807f109c1cb86330052033c0c3818f011e022404581cf209e45d420688e9125653ec4d7860b0c92192c01f8a2d145204ac2c184f90b4126be044808b209e033c06282671476452c0fa90a90362055c4e88a2c83a300a4067818703a2183c0c741d183a228ca220d033216207c482f41d1819e00a40c781d128d248a450f80d108a6282c01fc029019e063c01f93dd29f100fe4e78029019e061c0c8808d0116073c4d7916922ee4aa41ab8441007d01fea74914a807f0344047808900fe00ac04590ab2316415c7fa83f9079a00fc02e80e500de457c43482d1283e254c8ca852b0df2460a4d7c089011626bc85549d18c6a022404585830bee167c4d7d15303ea415a0e8c0cf01a2114c0e848c7925e167a21fc6650d2107460e8808f011a10fca7d843513e61cf43a38a470f4628fa21fc0cf0052231c0c341d1887e207c0e8443fa45210fc01480cf030e20c439a88c7918e055ca7d48c7819e00a40c78a33025648a450f89cf0fae2044213863b145a160c9ee94f928a110fe01480190fca1f8c0b441d183a200a4067818f27ba28ea0e8c029019e061c0d788c7025648a450f89ef02ae282c51986730322023c044807f011618d40e8843f0882273c0e794f9145a26bc8a98ff52316415c2c1885107f2092c01b806f0b3e292c434892912a6535c4a5854f0cf907460448a0d03a2073c4e885f7236a41fc81283f9254d2836339808b29f245da4f7ca03019e00a40c79229003205a42c385b50256287c4f783f5142127be3eb863507ea27ba4c3c03726ee4d844c349ef8726108c4088089011a27340e7848d0926283450b8745134a262445788df03f60ed4049828d068e27ba914ca1f0052033c0c3818f0112022ca7a94f729fe4c949148821104653f2992c0cf2649540e52c85f714a9540653485f7150153fe044808b105620b4a7ec213118e0852914c08f25de023404594fb0fca10dc0a783c1106253f43e786530e6253e45148a33148e135c90092290812462aa7ec0890116193412e8212a9f7282c1fa8a02a9f328ec2fb8a2ca9ef00a4067818729ea063ca7c882329ed53e601480cf030e53d40c78089011653ec46394f9042953ee01480cf030e53d40c780890116084ca7cc82129ef1fdc529486790ce167aa7ac089011606c40da820ca9e721944c55451a8a22622a78d47f0b3953be3b687a6a9db1f5c404899129d725644b587b50d8153a685481f5209d40ce0f581ed2065539e0f89066a9cb1ff442454e386d20a0416554e186c65362a6fc05301610a1e14382890fa55376411881d074e536e3e982890839536613c82caa907520c21c80aea9af021c296895281d303a40798fbc85370b5c137829aa9ab08e420a81dea9a7041ca68c23301c1533e083823501c153361b08329299709ec18254c9806252a49328162a98f04040269336a98b1cfca5054c3895e00d2a5dc0672975530634e86c2a97f52c4070808b083952f6399874f09d152ee03585dea973151c42254b78e2e137aa5ac223022a074aa59c95113491da638b8768a96302341b580e0a95f1d3c39654ad824a4c429a0c05f268152ae02c8034a9531abc466c8030fa50dee1a6837b119a0bb2a53c237023e063a1c6c399086e0f021c2c38d01960e12a52c6530156085aa51c04901614be640c85eb25f1528634d86c0a93f16042f5859ea67b1a6c99e549d829e0f02a4dc157078152663248830a92f19242da416b8232077a0b2c16b00360592a4ac48d0b790cbe1b6832ea9271d2c418549181fe15f2a47c5b5291b1f24975548b92b625baa44c10904d1521e42a8830a90b262c4328794a90703fc05854818f9e1b4aa3fc92f13491fde3fb92eaa8fb18d433f542d8e7250b2a3dc39b083951e649489590d7e1ee42ce547785520f12a3ac39b07811c764cf89490e3951ce40283e8a8e3124ca37c5870b7151b624985bca72721649c9546b931625a438f54698b0e16daa33c3990785519630985b4a8c712643695461900a06041f4545f85524adaa2ec2fb257d516e49588e8a8b31a9c3955457915e2692a2ac8050302183c2f05453929619f2a28c92b0b3d513e0ad85baa89b1aac3548034a89725244cf54498bee167c2ce812b08e2) (q (ReplayFast.packedGroup 6 0x266e01b899aa8cb1924a3254c1847607827ddc6531f75512e3a8944aa7a71ce4a6044bb8ffa12ea077c73727a503a607780e8a93b10dca4e549f8c7a527aa41c0ff29054f3611a93ccab530e6cad454598e9a5162abfc23b2afd55d63729574a3d310d48f4460990ae18222edc7490bb5541e4289506a5a708ec93547258e4a4b4a974c84f25d149f61b4927c800b1b5c00255b98f7218c2adbc5510cf956d61d083e6ab6704d454755b185261b02a47c82b103e523aad7c61525d556b630085b4ab57183c2ef55a9885e105aad3c2910e8e5282ad2c02f00360ad2aacc41f2ab2105a19cc36301fa0ce2104c0fb0411568e13c82ccab431cfc35f54bda97a1cb2acfc7d107d54d9e026936689530e6c2178418857b115c2544005800a0af215dc26f05aa0aea160c277058156762118accab37214c424559980aa05a2acbcdb1084e2e7aacac42717412ece31b8bb2ab2711dca6054e7a9ce564c3a0873f1cc9564ea738ed90e8a39b2a73c7370e761ce47334e9599b21d0c74a4bb38c8a190c5d95057a0ae539c8a94fcb8c9216da0d1c1a31f95564659f8b1108ee2c7aac7c1030715563674984771cd5562e33d855aa81703e4a0555898096045c0d78162ab0f09ec15953058c764c12ac2c7d308c6560e3588034ab0318f42fb94eca59b0a04966557f824e4c429fbd3f708a554d621a9534aafb1d3c35984e50e5555ee083826304d20e0c1c5902d8c9a10e442c902caaf355e470185ed1c5d55e62f585f11c1955de17d8340aaeb1f1c3e087cd050655ce1b182caa143014c0564fd59faa06648504881810604541118880aae317bc2f985f51d1529e63a286be94d729e453585f114c529e62fb85ed14f155be2be84d2aadb194c10b556b8c9e16eaab4c201015d559e31b85830b3952cea598682812b039c04a55658b221f4a82bc1f503d6415aab1c8511061558611585c702e50ce619c8382a82301ac00b802528223dca42fc08504ee217aaafc80507dd55763e685baaab701ac03387cd0f8e179aaacc43303c154b636b952ca05b1d5c4184fc9a05a13e47e455378ffe54da7fac6371fe9555e430898e8013241c48292b9110600240b955558d3a1ce436055538f9a1f1c2f152898fca4a227e7c353118b020c4624fcd8d361afa7dec21d22893eee3ae80ab0a3d137622d84dc9f733eec7e78fb903da3f327ddcfbb1f7a07c47f94fbb83ea07ac7dd5551852e1d1c362538fa52226e494880d5018e008c00b819104d254ec9c795470c32059a9c7ca0907ee2762002c013000a4e3aaa7c4f3094154ee03380652a75553643489010949025ea098096a1531cfc854554b8eb620c2aa4c5810b39551e3fc9532a36f115c8db554585a60b5c810554380d6019c2c385e2aa83213c975553f83363f62a9dd0932a760674a9ec1951f9554ee033909300ca54e67ec81931f9d424e0d2819f0332424a96dc63d25b526e631289b8a94b10e4a525289886e4a22a9bc06900ce11241d083eeaa6b1d6c1549481077d54ce034806707320faaa98c9b913b20ff450052db8b0254c496d92d0aa6304d4a4f485d905250441a342bd90ba0af2a97c43108312f365e685f117a954b6137835d057926a62ab89a9123d54ae00f8027005a00cc93285b8aa531bbca6c53e790a24f9aa93c5092a4b117c2745523820e099c131868703894cc610f9330aa431ffc423551f85060b22a8ec0ad0162546e219928882f3088c08a8178aa331634a8bc46d0fa50b061aa82c0aa2b181c34694bb0ac5544e21c8213281a046498844bb8cca214c2ff868d0b0e12ec2ee551192d22502a87d4152545543603482cb00560382a85c99112b21afa96fc63b101e0e5c0e792deaa131e5c97455078ee654163fd8844a9ff1fa440454fd8b0e53ee40287d2a9f3186498654f78d3a1afaa7ac64d0d2553a611994b0865f1a9c3d1832f0e55535e48c895ea8971a9c17a872ca83f20142ee53e9873e052c1e253d38ec61a7c38c53c5834a06a4341536188721d740558344a61f121424b8034a553014c05a52a7811e02349e2522992b625ea8f4c089011a1d6c1548346a36b11c42dc51778e2e47a28bac64502662a3a8b2c7f10d3e4a028afc7fb261d456e095859e94b71cec52d51598d361f64940514f8c4a4baa8a3d147208213d481d514789ee13e489350b182de43ac0d28feea15f15444d650a9a96619fa853c60d0fed424630f92ea8c1318243fb49f78c9627da83fc5690d2d26be3a589aea0bf1ef482ec92f0b39413e49787bca09b1d4c418503389ae498a506c6530a3527463a489d093f3186c2db49f78eaa40ca2edc08f011a1d1439d89f70f4627e203fc5db00fe102450648e192ba2382823c12b042940de32485ff28d10f5681b904907aa413a506c0890116283403f5033811e02242b7851aa0631a7436045db811a176c81881ed03e242ba818c5db0112023481881eb20b9290e044808d0116073c0498a43209a0c448254a3b839e28ea4e8c08f011a1cf43a389d0a04b135c3154ff58b06167a547c5810bde167a52dc69d05d6135c38f4a4b811200a400c808b27d20832521c089011a022c8239159062a456a51dc2eb09ae4592506ca0d07aa424486481f5206d285e32b862c94231b843e94001800200a40678187031e294c308884f0fed2836044808b228a42940fa904893df) (ReplayFast.packedGroup 6 0x13c0565723885232f2b90c1510b795c7e2c2862aae3b10a465d571b885232dab7bc429052e5bdab8cd7190c7218d473157199d7618fc72c571788665716ae28416ae2b10a4660571390065c4635887d2ae1f013c07e80acae1b4b3420b56fb8f9a1f24b7d56638742598c08c841cae17193c047944f006a117c28f82030b75351620e841906d60c1a5bccb7916f618ec6a24b798c6a19045bc570987ea100456c5707996e32d49318cb2ae0b5c0c6f986391c395c0e31a863f1be15c0693d8808adff0a5c5f856fd974618d45d256fb858a1bea9abc7d726ad5be631d86411c395bde4c496ed91be256c1da96ed0d855baeb758e2eadeb0ffc4ec56f388022bf2b78c8010fa55afe39c96beaddf0fec68356ed88e204ac2dd56eb8c822ebab74d6e9177a18fc5ed56e98c8e19047314d319a6237ccb73c647174934c631f864117392dd65ba8d310c8e2dea5bac63f0c822dd2af7d5ef060d361e6c386351b11334e2c28cd2adcb0e8420f56d58be25b52b71c95d2b4d5b863a3896aa0bb41744af56df8c6e5a5ab6ec5832db7160474e56d988ee37f2b6bc29705262fa2b49d69316e55ace21596b2ad631914b5853078ca64c1ab6ac65924c624fc49b89710796172ab69d25f10114b967148e1325ca387aaf7c6ab2bdd5b463a38cbc9d7318dc31e8eb8ad9f1d1423b94f0ad9b18dc31e8e1cad97072c173841cad93160ca7856c788ee51e2b4bc4292d2d5b1623b969fad3e24b42ce56c38c6e3872729c6370c8618f472956c1a846389ab31c3a1083a598c0f056bf8e7a32e2b52c64b2d495af61739424ad77262c4c4895d11be1eee1da87bb0d8159d62c088608a0759d44af432188ee190c4b7897312b62464a8483210a055ae61fa8c8ead6f200c1f556b581b6098aa78c7db29e15aa63ed96a913495ace2148b60ad6318f45d256af92ba5552b56c80503021782b55c3fd15755aa649795b2ad4f15bc34956a58ade1a32ae2d2cd2b69027604e95c4ad471fd442256a18a06535c361569f92ba53dab4ec05101695a6e23b873b0fb626944c495c11232256c28183192a11545e2359516ad3317b42fb8e9ead2f0a5cb30568d8e725a32b4ac47714f15a4e2168c84ad2326244ad8a78ad1f10a46584e659cca1d1c3a28ccc9ccb33e43a48e64ad1b1cf439d8ccaad170abc3694bc19c0619045cf4bb5976a5a2c5d8863f17815a2e32086471c892ed6321863d0c8a2ed2b44c051015d5a165d99684ad0f2f243238e48ad0b37b43238b9ead073834b40d63f1a3559fe47083b4acfb1ce46fa567b87fe30e2aecd5d91a4d59e639d87391cd159de07f80ae976f1cec39c8bb6aceb24bc2d156739a0e0fe45fc567187fe30c2b37c5370a861e9ab36c4490ffe2122b08c73b2c2151fea3f85a2acd73b342f58eacacd326442f68808accf119429f84eaaccb161494056638742111c20b5661901a1a7439c965ba55e1b02282c64f0a0a14dcb2d85b4acbf1ff43e9565d90021beab2dc58909e159662668fbaacaf34a43808d25285350a4077565589e214dc28f55d3aba62e9aa27c64f0936513ab29c96f12b653dab28c84f2b8d593e973840eac9b0d84186564b805e00c418680df09e1514e49e9452ac930ffc60e564788463702b22c3ff186d590e0179310ac83100457a563f87ea359ab1ec401160558ee1fa8d6aac731fb46b940d9804e0362b1bc7df10ae20c2b1ac58d0069509639c9424ac670604ad5563184aa038206cc0d909e158be23684f0ab731124adc54498ca626444cc892912a25122b15c8532a0957469c487a6ab7f56fcae855b98ffe2132a35c92f12bd1eb62a1836d2c551eaea3587ab0f5a1c7ca888630a8d7267ca35893b2b7158b63fd86faac570c3401984f0ac3b587449f561fac3e34aab14c58f0069589e3e687c70bb958961f49623846e047c0f0562188e21b4a972d26325ca527ab0fc42b175d587649583b10b3d586ea8c84f0ac33515c0fe56178d361cfc43a5615a8fe1682b09c96d12f21e32b08c69f28d555de34e9576a5b7196496d560f82160e2ab06c44707d1582e95287d2ac1300d41d496078b1e1f4ab02c58328464b942ce5603822e0faab00c0f710fd57fe71f8d732bfb0fe461f52e3a5c62022afdc8df127d521e3ef9486abf3007c15a55f790b21a4aafac93b284557ce60e83f91aa950be211942eabe325c44b7871e8e3b1cdc3b1871cabdf09ec36955ed8992147aaf5c999101157a624e95e785561b4aaf2c5690d25578e3eb87db1a7d578624786d2a8d72034a355429a85253faaefd48b0d81577639b8edcabb70ffc5a855d99c7e0ffc61f55d78ec6496aaeac9911011574e1248afcaba334442138b72ab9f1f64ae055cd87ea35baae5c28106d20c32ae4c4c10df61c42ae3c7f510912c562f88b14ab8b15b47dac4910a3d3d967da86750cf63d92ae1c96901dd570640687390d3a51aaadfc42308562e3aadec3f51ae556ee770873f1db53ed67b186791f6956c611782668e3b203438e49a981e226a2a89c64d2a25500e11f9402a66b089499a559381e2562aa02c1a528092176412885ca6f30d5c9bc55778e7e56c2a84c7392b254c16213930490bf1d44abb406180c2217a42ac8552a110cbe416832ea9fb1f8ca7e429b80760a6aa69c36529a510fe429843ea80f08a4a0349a181ea26824cec3591339)))) (q (q (ReplayFast.packedGroup 6 0x22406b84332e5a5d92aadc4330f9e1aac20b977f1076556abc5c4890da55e26b8a8d2a9d2b3a5439b873d19b55d96adc9672ad831f6cb8a899f12765b026c6c7ed0fd23632bacc6530eb2007c053849d2ca95d2e1bc9484ae8b0de4191536da6da0abc1d38416ad171f3c3558d44ac0b18f431b8eba804310cc20c841b00420e9c4e555ef82ce5e3aadcd53b07e335dc1f88c42aa770ffc1fa8c0ca8a70ffc55652f1aeaa2b32965c3ff1865035624780d49a1b152c070402181160084bc34ad78c6e5812544d773082d284e31a8e8093975e44bbf49c38ae6146a4dfc08b0056351206ac759029203546978a0115ad0366084930681ab194c3ac8149086634bcb2a8ad7014e028401180d501b254dc50985150a9a2a240b3976f04d2072ca9d89c11396270c4df85f11a192a263ac865301b2145403380651a5e5954544931f099a071256bd7370ca61d64219965515ae022405387cb106e035c20b4a89899a071a509ca8907ea284a697c033003e1aa4b454ad78ca61d64b2a8ad70112029cba5977e9a1b18dc56740d7abde035c17e977e95af10cc3e687d10b221b4c0ed92c68293124c0a44ad389ae493a568c65102a24bc4a6f821482931c340a44acfa6be1964a29414988665e5432895ad15a256e421986512ac6052456792cb0b7605445698d2f2e8a56e40a48d0910122644693893d1a3a347c93184d71a312b4e6a58d0d07f62b4a567c6510bd216f40a88acf1a96350c2f98ad6a59710cc328956302922b44adc8d211a5e4b2cba2cd511a8e354c69b97651a854b2e3e8857f1a12333440489911a52349c4b697890396107417387011a4a42c634f87630e3534263f687eb1a112b469e18ad09a17036c22692d895a31944685978b2e8a2b42685c4330ca216d4a2792ca95a356e4ba387590ca205242bf87d10b12162cbac978b2caa062c2de978f09a21334100851509aa5e5cbcc8ad115ae343c8588d4295a334743f588091322263c49e893324c6172c685816f15a15e6668e86591a3d5e5e0a48d20af2b0e6cbc9c15d07815e4606b8306959f34842fe85f1159d5e3e219976f08325e361198210af171d6432884330f9a1f442c49463258e080cb2a5789927a349c68c926f1a3d34be31f86351a5d5e1e20c841b011a5dcabc2cacb0be63392bc1c08b011a106abc0c5872cbd292e06280cf04d2292abbfc4332ee600d4bbec1db1a895dee219972f03b610ccb97970d03b206220a4c49302915de60668670aeef33bc9af8ce4aeeb10ccb815773874e0ea401a57718116022410a576184b6085c07c81c0ae671aac1455703874211243ff95c4aa8355041f983fd1819550656c83f1155936ae3f687eb1ad1180e134821282931944adc814925de180cbaa41498e1a19446d585bb2ec205442da85e92b72052421995632e125cccb814dabab72052421986512ac61f242c397612e8e36acaa085e92e060fc41f98aac961318fc31a8b089b575d1cbb085870afe56e40a487dd2ee25c54b998daaaee356e4ba39708aedf084410a80fb04d15c0eb818d6b1aca35a46ba8d732ecb1544bb2576d82a2194421982151a8a4bc400e80b0aed749bc9af8e50aed3203c4068ec49b5736746ca8d851b5619649435767901e2034711576589ae4d1abb1c63f0c6a35eabb0d5b92e6e213cba39755ae1235dcb99c3f316095956b2a851cab73194421987e1074211243ff972f082e0764adc83072eaa0a1aadcc4490742105cb8680df06da56e4b9986710ba216d2ba7d74f1ad95d7e1b0830682930524baec70d1c5d5d3e1f98afaae67161cbae536f86da211a0a4c4330ca25d3cbaf85b50b7605240a8936f2e665c361d084490ffe5c341f7575faeaa5ce2baec7d10f92105c20c823b0ce2037c2a495ef2eb7207c42357598fa21f3421987592e6e518c41d92c7082e08ecaf7975781be19c2baac7d10f9210cc22495c4ae9f10cc32887e12e9e16ec0a897332ea70e84adc84490ffe5d4620b87250fa55d3e21997392e171f44adc8449082e0db4b85574d933e24ec937570b8fa21f244248417103e57baa6ec7d10f924c5622483e8a5974c5426692caa62b1d64b8594dd262a518aab1c7e10ea6558a857c63f215d5cce1fa9732ae971f841d386ab0fa55c863289720ab5b161cad653478cb2514c9314ccd999a1cec39e8737199d3b0e02f934699d733ac761873d19d933ae39b874319d539fe73f873d0e6e3412ba4d7490e761cf466857499a061d2473757478ca2054430d85bcae8b17a42de5741ae825d0e39d873d195d5d0665e87491bf15cfe0e5926eae7b1cdc39e8cf48c07161c30185b4ae7738bcb9cc3f51ad95cde3f087592a355cd66cb86391af95cce2008ae0ae63072c31857178ff20e84b8b57218c3a5c82823c7dd1312262c46f88d5076a0c940489046ae5f0e842248418ae5b0e842248416ad93203cb6455858aa2024c2804e7f9dc21d0c6814e6d8c7a18d473f4d018ff65612666cccd1cda1d24680572b8c8218fc5dc5729927e24dc968572788be13ba666c7410e863332b51c937127d547642796a299f354743a1873f19f1547676c87471a01537632785bb0fc6023c06f80cd09c214dc28f804f2a3a02b4411814904064ad4a6e883725b14c5698a84f0ae17193c24c85bb0eb203643e786ab08da3514278811901ba14dcb8581e0ae4b) (ReplayFast.packedGroup 6 0x17e4719894188ee559ca3586c488e711dca84895f125e16741cac5811c1d0526974836d060d035e1088213009e059a06ac5f90bd62bda00ac149002a382400a8e23002a10cc23986532ac657d47688cf30e860e5200ac1491c42035400a8e0081ab388406a40159c4211ccb9b884f002a05244a080d702925cdc4278e0c81af17a421984732e6e213c00a839b137e5d640a485f101ae0094013806700d629ac4e585df107656a206bce21086611ccb9b884f002a0e6c4df97590292035c5154a758eb25782515c7590fc24c4c6ff4941a56e10cc1cd89bf2eb25cdc4278a2b14ea035c32995631d3218d43ac87e1258e0a9436881cb2efe5e9473c8acf26be1c042a689411d2614544b484d501dd28ae51592b708660e6c4df80d70fc24b1c15281cb2efe5e946ff87eb25c64d7a710c4732e6e213c00a973d1c3a32d451892b72eb25ecc21986532ac638941cd89bf01ae18f467587e1054a5dfcbcb97a51c1e1604b91897b0f1e1d8c710573d886611cc32995632bea5cf41ca8cb6a627123cb2f97a50da6163c9464395946e10cc2399737109e00541cd89bf2eb2035c1ca97a91c5d0e562399737109e0054219839b0ca6558c71692b7258e072c31b85830eb21b441ca9723127e25eca1193130f295ee639b873d197d5ede31b97b58b065e749af55f588e65cdc42780152eb257d4bd9c433073626fcb9b884f0eb21f842f585f71c36293c24787fd01ae1b4c3e982a50b1a5dfaafac4732e6e213c00a843307365a2c31b8583073610cc329875903960efc1e086d10256080c2cf851d124e1354afa4a4984060f02239c70b149211ca9a3c7610cae5472524d34714920e6c61c84032f5f527457d57a9946e1f842fd85ed15f638440a7965f0b1e0f14bd3c58d25195e7e13d92b694934d1c524839b187e100cbccd49d160129269a38a492ebb0e6c61b8403293a2be2524d34714920e6c0a48c3308065cfea4e8af49cf70fe46474a49a68e292461883f91aca4c0c2018af29493135c9a385f71492052466c9429086639ecbcd870115fd5c2e1fc8ad89cf717dc26b9429073626fc3f084032f4e30f44ec87fd0d4a5cfa524ce250292382c6fd84d714924d1c2fb85830736052466c84331606053c1e292c703965e7a524d3470bee10cc1cd95ef137e1f840c88a4901ae39ecb97970d2ef6072cb2f85d715ae11c4b854e7b87361f84bd48e7aa68f5d74bcc93472f5d5ec6696867caf5f1c3471f57ad8ff6211abd5c0dd0af94d1e9a381490e1a38329a3d3470e1a0e6cbd1d49d16094d1ebd1814919b21c342fc8433073657bc4df87e11bfa293c26b855101ae4d1c70d97a9a51e597abd3c4d70aa24d1c61a57a58b1a597abd1c70d1c8139ee6fd858309ae35d470c86591cf54c4e26a9312af4317ec57d579faab65e76b91893e9c431c04710579b87365272bccc70d1c4d5e5e1bc8c36af230de43c7576b8afe5bc2bafc58d0fa55cfe94787d2ae7308141e05723925656e6adc859eae2f0e6cb47c4332d174b1c95b5657927618b2b0ec93b2ab557be0ac82ad078956e609583c09cf75ca49314e53927e24acab34d2d92a22602661d6c100a6085250dc5850cb24b4250cc61115f1246626b926f0c5e1ee432b87190ec25472467c01d005e57ba275c4492e2d11ce3868014872b0de461c42e9891e14520e9c63f0c7a34b209dc54109d503560a48e02802b005468f80151a56035400a8d210292349c68d85f71a32135c3859656825f4b74937401581aa233c71397152ed25d243ee814919b210cc4d289191286330c2c1812f1c7e38bc2fc813b1bfa135c943867509fe14042cc870103a6005464d41d38fba0e448b28e3a802b11e426b87dd2e925da44c488df002a36a41ca961106320ed209dd72f03965dac9378b1303025c32097ccc30b06052466c87dd2ed25d244d28943125e5b242cf8471025604bc09d8e3f1c5e39ec72981d3193645943808cfe83a71f74bb49749134a250c2c184711ca600548b287011c7500562c197692e9226944a181e9080e361450c8a1b24de11cc26b92870cba1c040e98da9114a584417480149ca70e3c1c88e532e7e3612661c1491c19233e66195b885db09c400a88cf05d956e6bba963a9a5f09ecbaf4cc381aa330c69785f72b72587421496b8ac7f216c47c847cac3b10a42c1814919b210ccb9781cb2e4632bcb0e926eab7334bc2fb87dd2b7239ee407814919b210cc3f0972f2e1a5cb40e581d9277633344d296c9128611c4bb286572e165d4a729c4332d1534beb8d8e2b1a5e160c40787dd0292336421989a5128637cc93781cb2e5e5ce2661c1491ca658fc0a48cc3101e3364219972f2e5a072c173968f1cf63822729c1491bd933667298e449987330c3a4873b19b1330e723873d19855a2eb4592c71a8a1b4c00e882b2d815d962c18976ad83084410a80fb0161557e0c0955eaab7160c93753bb8ffe11241d088512cda54843ba87250ce2175c3e94e7b89ae1eaa722ce450c7e18d47214e459c8a18e473d536d8f6653c2466c7e10d4a2332697cd2f0e761cf46644d2f9cbe1d2467940d78d561aa4bbf40d58eb2123c69797370866194cab180d502925d64b2a80890142035caad86d327760abc9b681cb03b2009422580e10aba145426a97651cfe5da46958e0d2c0a5b02bb2c759091e194c69797592caa)) (q (ReplayFast.packedGroup 6 0x1ce434e84eb0292380c30e8c8919ce3254670971b0c6e160cbdd89888c3b035470196c301aa1f64b4b8d208293213c3ef8433106200540a497be8abb38745158df28a27029cab641498866035406b81d9257a0e6c97a855d0a26380c39c87d9146e38740a486372f29144e57d8e03103238442f78e1d0b0628dc39c814908e25a7a0a4c08b145e292206bc4eb01aa035c328879702921f4430e974f1a41052642787df086619444188a4b2e420524289976c94971f7c21987f525b61944427978f0b524baa3cbc65107364bd40ae978e81af1f7c27587f50d3a1ce440687d901aa10cc710839b01ae18cc3298d212e36262c4c4895d1c061e5c14b8ce7192a33842c197ba8f2f54246f940d7af66035a0a4c7f5109e085410981bb25d501c6047807081af213c3ef843310621fd47108149083611341d4839b002a292c96c80d72f86059c07d8109019a007c02b867109e2547428b87970ebd5f0e13480d6af83256ca6257bf8e1e1d7abdec3910fb25eec2bf96ecadff0a4cb7f57bb87221fcc4b857b583960e3c20c579588e2453ab4dc4d72d355ca6095828d07895a3602a939ea9671544a5955df851a0efa189c69d0f1e0c4c18e95df292933e667c87370e7a1ce467d54dba5064d7a823c297208d18760a8861d0b6d4b6621982112ede036c11992d8a90f1d54a4354958d3a1c6a96dd4db1a89453e40692af29ed39f631e86351cf933ce427880a8d17513c243977288e710ccbca43f392b640c20a4c3a70822052206ac84f0fea453c06a8473109e1f7ca8d84eb214e4a4430c97670bd20eac39a868b0396233c31e87dd07560fcc67989a5085232cc55d92db191d33ce2c1863d125e250c2cf935f026a2bda467d7291c011a2e2198a4b0ca6233c1d4868a81ab03546938473109e1f7ca8d875509d61fd4219839b25ea5704b8b81cb03b607640c394951c125ed43068707147a5a343c392e92a3a195c9c7931308e22c0471185f919e55256329861902ba5252bdac7f5109e4bac7048e6d039617a470b97b51c45035606a97b38c4a4a42b5ec69f0fe21d8cb51c2b90db94af642780df2579035606a84eb1a0e2fe41fb8accabeb213c97485492b8d4c4e0ec808b0ca610cc51795f5297d4af622586712b8d342e256846e94cf1234ba3468b9a16194c06b976f04d21a2c0b38207019a007c24884f10a2d233e21988cf1a890356239884f0fbe546c219839b25ea26fcae080d50c7a18d4b8b81d914ce4af49e18e00a57b18d431e855d149212347004a678ca615b42888a2f04d2299c0ae82168abb1fd43ef97b281ab5704219839b25ea11cc42787df2a361d54275801501aa5c5c0ec92bd0aba4f0c702455d839615742468b191b1639f49898e74ab735a8c2e5455d8fea5eec3ef9385149215743838786a57b1f7c275971703b24bd40ed818703960354ae08433073626fc239884f2a361d5439a87f52b724f0c30687072d1a28f470087872a3a195c9c78a2f01c2292423884bd29ee4af44ab857f2cad56e6b8b81d903b65704219839b137e11ccb5e848d090212449c7859108660e6c4df87df0fea56e4bbf56bd8fea5af4bddd51d0ce215742a08a48ad7b1f7c9c28a49271e28baafac0a10a2d28f633684b30bbd0356ae08433073626fc97a87df08e613ac3fa80152e2e072c0ed81d9030e0354afa96bd147a2924bd9d3852a3a5ea62a08670947b28f451756bd88e2384c2f585810b3a249c49d935f1c3d57d60e587f50fbe183470f8a3d145e5a345248471097a177c32b95f519e55a36961961b0cda177a06ac7df09d65c5c0ec92f503b6061c0e585932b8210cc1cd89bf08e6213ca8d87550e6a1fd4b4696bd2a3a03549c297a9149212042488591256e4ab45188034af5328c451753858a86545c2784a2f8aba4e1206ac7610d3a072c06a8659145e5e7426a8a4908e25ea42fc8af6af53160cb4f579da8465e5ea888718945f15742b68a2f01c103562c180d4aeb35e744bb56cb80661642b5ec473109e1f7ca8d87350eaa0e6c97a8433137e5704b8b81cb03b213ac0ed81872d1a164c3fa8671271e15742a08a4909021244bbf85912b734ab495b4a498ca6292428b40d592ee24fc49580d50b0656e2b46c60d0e0e5a3430686530fea1f7c32b866d271e586c07080a10ada145c23884bd29ee178c4ab857f12765a7cbb285f915f15a36a8e85df09661e1aafac5f915f9570622592e906da56a2729c5a128d653da679ce532ec90fce68f8af907e635aa56bc28d256d24663ec84d7101e267cae096cb123128ae26b84772ace2b5c49681cb12d25af420e44738fea213c8a784731456005442784330fbe1c3c3af88310ca23802239ca2b109e00543fa90a725d617a4711863d1c3e37c4afa8472945733cc00a843314565a32b9ec7f325015a3642787df0e1e1d7c41886511c1218d47028d1b19624b963ec96969ccb5a347324a2b909e429c38794e72e7a4b945158e332dae349a972c7f5109e4bac2f485830c6a135cb6292e515fa04d4691573d8fb618d46fc97379bea32bcb4b8d1899e700543878cf2ae53359c57a8dff2627161498955f5996a0a4461b4e219a8a10740178e20a6271964b94935ea5c74d7c49d89569da311a425c4e21806616441434cf387361f7c42784330ebe20c4b9c9716959f1f64b3049199276252448c4a2b9602) (q (ReplayFast.packedGroup 6 0x5d4c14485d102b616d4231977ea08f5dd418e963b26250c7618e8433208e20142ae5047851e0c7497780d52c761366baa8d2a863b5dd4b3a828f0ca20354b1d9729063a072c823431dae2a18d440783f30fb20c74b9c829719ca161426c431d87e61ee434e831d1d615ce631a880f2e2a0fcc3ec89891aee5ef470d5047ac7659d4219841d05ce5ca431a880f051e194406a971507e633042199047072235dab94c0d51a555a865339718aceb0354713563b92320a3ab1cc739119d57d63009468a5eb161497a55098ca210ccb86977b0b0e51a42e89752a9b711c4ba3542183fe0f029ddc28d119d3256b3a8956991320149844ad78b1a1abcb78450388ee140ca8447658b1a52a21f9c7470e72340a147c3f3002a0a3c3b284331a460fd4b818d6e8ecb00542199703073635bc1fd949d15f90fce1478015062f035471b428f862e32dc18b828f0eca1f647158c951c390a3e1f9828f062e4eec21987fd19122b5a9ddc44915af0e6c6b683fb2f5d0fceb508317851e10cc3b283f315ae0c5c9dd942086f703dc1bd5421990a1ff464496b8a777112493dd6b919090c5e3b28ad7051e4eec3fe8433062e32243a39638862f10cc3fe8c8907e6349c219863d0bee50842c197670ffa341c3f6869d0e8e1f649ab8809119e264418b89852f6a49eaa10c7fd19124c4a9ddc76515ae11243a396390eca0a3c1f98ad70892341c3f68d270bee1d1c467829117f14c4eb1d8d1e95af0354660828f15ae1d924bbc65712ed2b5e06a83f31a5638fc31e92e493ff24ecbb243f393fe2b5c1f98433262632d21f9c9ff15ae0fcc25481d92b521f9421994212e5238f49dd970ca8430fcc3a395a905ce10cc3f287fd2626389442884db108e37c43b0847729b50fce219931307e6388a989c4a9039656a42fb839b0c7a160c95b827b060e0db4afa9420a0631ec436043f3aece1d1c25481cb0c7a0c4c3b094210cae5d74bb292b7127e0a341f94ad7889240c456b85f707361f942198cbf2e5232d426d8a2b195d2b5e39f84490bee4c4c56b8c8ea0631124818972987365c866b983fb2f3140c68188747089217dc1cd87e50c7a10ccb8d8a2b256e0a3446787ed1aea136c6b2571b9ad638943f684db101237c4b638990abeb195cbac50318e8e1124225844d20624c4e224844b089a17dc219839b137e18f47118d73148a160c3f692b710125c8c14692c7132224fc4a081cb12b251e431694231bf25314238865709aa28bc71c84b726261e0c2a550318e8e17dc219839b137e18f440683130ec21d8cafa858314565a7c23892b7051a4b1c467903103961fb44ab8a091ae2359449d84b7145e18b4a11865709aa152c98955f58bee1d1c6b58ad78fda2b5c46749ffabea03544ff56619286285a4ffc4330ffa27fc6448d76ac3b58744ab56538cda2112afac0d50892339e6bb89ff8736310c1fb97a286271d1c3ec831312d6267cb30897912921e3c188949486433b1c26d8e5886371a743a38e271c82136c6fe84d708ee339c190871f062e0c6a3b2c28f08661d944ff95f486270c4c4bc895912da40c418b9494abeb57d43fe8c892d0157d62249680a9b7594ca4a49ff8eca0a3c3fe84330aba27fa93dc93d12da18b4a4a86570ec221324ffc39b1103359c1fd973e8ecb0354706455d8892322226dc8512d350c76bb487d9063a1a746818ec50852536a18ec4d908525ddc18e8c9a89b326244d297bb12864d7c6ce431daf7624fa147c55d051e03547178cb71c56384493d8d2085331fcc82f428f802a0a3c3a396bf19790a3eafa97210c7a1574147971b2ce656f497296b8851f10ccb81828f2c725ae2147d7670bee18f43ec8c8513fe349c6948d071a12347468f869d0b021964b6a88cf10124d5c26c84db062e0a64147831d1322265c4c7893d12da21944998977292a1e542e587650aaa2202aabd557101158e631e87d9052e10a4ac096972c715c86afa863d0aba1f6406a84331c3638fc6608d2b0b02203439c869d085226944c489432f7635dcb9781cb26be389ab8dc851086611243ff972f2cda211c0ec96c38eea19c2afac0d50aba38346ff8d1b1962382493dd5790fd60a5c3a388cf901249ec818455d919e0e6c3f280d5086657d4b6188512d3638ac70895790ab95b0e21980d50736233cafa801519f25c6cb614b238bf617b4591571b9c56384470e95790fd6160431b971790122644b6fc959125240c4b94859ead87233cb50c0d51c5d57d61cd949d01aa5decafa569b8eaa546aaface0d15ea0fec6b355c59266263a467c39b293a233c1cd80d508665decb8b81cb2b8a17dcafa969aab8b072cae28d76a5eb1fcc0b792f4ad3735acbdb8d68abeb17dc1fd8af92f6e2bdaae2c63d1c4e2c1470d86590b0617e4adcc7f32b71233e1cd949d119d4bd632c92f4919f5decb8b81cb119d4f2e42893caab7305bc97a5431a8d654229bec58525eb56e431652d9a8d64f4a95ed43109fd035e9be895681ab035400a8e2901ae03547154ce7901a5a6a18dc31b2d413256b6f8d2099130e84ae240d781ae292e30692908c3b0fdc61c4149886600bcbbe40d781aa10cc06b81d90f2e104c0a486330ca61874219814901ae07643cb84132e7105260a48a498c324a4248cc4332f251e5e42795c72bea19c230ec7391c3a34846f9971b1231052606a87d9101a) (ReplayFast.packedGroup 6 0x41fe3af93ae87e7181c83f437b802a5da41f983a107361f143ec864d08665e247068d2b1c4e18dc2c196c9134a11c449789430b3e04ac1bd82112ada072c31694230cae1354ae6881f0ad21452ae6c64d10621444a7a55b987420e6c1d487cb0fa21934219866524ce4f74225844d08264b540c3860b0687097421f41878c9a521c0c385e7149e0d0aa87d7690fb2351c69f8d511a86343cb8686370d3a5cf214cc4770531521e00c81672ee1511600a87cb1531456e326843322b54fce42993f2804f511401352d9a5b2559aa22c433137e0054326915b90a6199454889f12a294246b2b899e926b18dc2c087f302de56e42e581cb126a0844494915a8c47215c31192ea99df1fe454c44eb89d618dc31c8e4889d73a043218e58804f009c2758e270c6e3832669d32f29892a46219844d03b21062518c853086627c497b942129e9260e2b783210cd20384050950e92e7112c3bb88468f4310cc2ae461fa98a38ea275c0150637187c9484027804e0054429864d086613ac3df87f510621d7c4b987a10f121fd43df8e3f063638324b9c7f51c4d1e8666e8d0314563342275c0270f4238fc27580270f4210cc7068a2b1bf91e8600a864d08665efcb1b44eb804e389c51884330fbe38840ec80150c9a58dc3af8853137e0c8433484eb10aa1e84225896fa8821a5a275c61f00290c86429864d288a2112013c4f312e6009c3df87f506425c343fa8cc10fb21fd4bb483f32e2a267c49d84f30f7e0c8400a8853086626fc14b896f0396076431686310cae13544c1847109d627c6225841706da212a4c1c7d913162574a7893d31d2d25be3fa87ff002a214c21989bf08323514225844d1082009497b94f506f70974baa402792e60054429864d19de203c1bd83f32e2a009c66e8ce52d522b2c412c25d064b15a49cc4027901e0fcc3ec9715133e24ec4c588d512ba5c3400a8853029210cc4df8297064a072c0ec862d0c62195c26a88490896009c412896f149e4bda4b7c64d29ea080428d402783b2009c3e986990d8611c4275ca4f2b990c9600a8853086626fc20c8d45083a4b54710844b089a009417394b1104a4bdc1928669012221142a192a286f700540a48433137e19343ef94871c42009c67c87d30d3242444f88433002a1934a4387df09d633e44df81491c42009c3e9869903b2214cb6a844b21220e4465f84072e062a4435b8cbd04da0dea1c8c58319a50dee40787d9191e32ec65983910fe65eec3b1898312de25ec3c694950f1e0ae41bd5091901e1f6414b84292cb533be4b98e2325ca32d24b9ccef101e25cc84887bf0fea1fec26d8d51191a353cb3f8d52a12333bc4b98d2b002a2a664299090952b349cb3f8d24952300540ec92f708661ac4bbf80a7152219a4a20962f2ada015cae64a9190a62114a7a8783288125ce3f284db101e5bb43fa87fb2e1a25cc54a89fb153259fc5484973ad1e07640e587fb0fea005442992890e6a1f9426d8433137e5bdc66e8d031a0a33fc34e87632d3e5e7423884d52b9a112c20b82e706da5254425966112e55bde3fd87f50fca136c40796f6ae1b160c2c28e78adef5bdc72056ed8fca10cc710963b149e10cc00a88530fca26fc0a48e21004e5b5422596ed0fa60764b81977f04fe0efab81c46308da5732b7bce3f2cfe38eab76c159078158ee219963b004a005c15983be99df33bc68f56d5aea2211ab3ad3032ef533be518967486431fd43fd97691d8a0c846778ec12cff1d8c189567588665a2c713963b83b210cc4df80152b820f0497b88530c9a07fc30f8696804f076442984330f921644013846308d657349b7c44b26de105aae6c8530c9a4bdc28b8201014253d433480e0a5ef15c42af80e08d171f443454e75966617d474f4317aa2249ba0adc5f102b50a3e13d92f682b717f459240d58be239d200ac28f002a03540ad83a107365734691428f88665c0c147815b002a0354ae6428f81aa0054b1d8d2282b7005418b80d5851e056c1d080d52e76056c1cd828f1a41365e31b8d96851f056c14796752cfe0e84ade567f851e035471f49f982a227e2b3ac28f02b60e6c6934d09852e10a4b3f93d2851f3424b3a815b0742035414792ef2eaa0e841cd8d0725de0e6c1fd8acc9a130a3c32896750d3a1ce4406815b07420e6c1c787d11a124c4c31a96b90fb25bda684c28f2cea056c1d0839b26265b54684567581aa330406a96752e2a0a3c328869d0e7220340ad838f0fa21f6414b96ed13125bbe31a8e26aceb056c1cd97289233203431c974c82b724640ad80d52eea5ceaac1c8010fa61abe3579582a7531d5424693a8aaf3249c2cf5509aaf238429ddd7130069411e9dd83be92330a3c0ad89191a410c7624385ba82b7056ca84831d07ea5dd46b94c93957e0fec64948bb91ea22ea0adc28f208e4bbca84831d02b65c22823c28f2a12411c18e96750c6a203c21996ef2e065ae2b77c69d0e721f6414b84291312256ca6d86c2aceb542418e977b2e11542618e95090bfa58ecb3a96d525de2b32b6ac5f11a3959d618e95090bee58ec68d5509ac76349ca84828f063a58ec0ad92ef2a6f5bbc566550988665c0c823831d2c760a3c684cd071a121a7440787d91a3a19642c296d509ae3464404898f14ce24cc9688acc82b754dca7e858725de19443f18805086626fcb96970d2a12))))) (q (q (q (ReplayFast.packedGroup 6 0xbf612f83f11a55097ea9d967280e314442f685110bf62bda010c0210bd2097c038425784ae4a8a12fc433074226fc00a88532e5a1124a908a9106da1572038c0210bd2005432682fd10b215bc34b80710d19095ea0a84e1255501c600a88592d361f1412b825f0f7e15bc3aa843312e619a4038885504024a8a17ec02105fa17a400a8a310a1617a400a864d0866157c33293dd087e52ec226844b04ba260c01494868abf214c32688250abe14462888dfe8abf201c2fd92f08a2317d457a450b8bd20e6c5488433002a214c32685690d1a1a5c334825f28422152239c5830c6e424217ec0210bd2005432684730e3e27ec4fe850b05fa1a2c3e885b48a1727f44fd88530bd21934219850b2b721994933843f27e627c429e94408a171934412850a88e711cc67c80210e3e38fc2f489cb002a214c21986150ae2157c52785112b7219949ee8a9113e252fa288c0150bd2272c30a8e0d2f12214c3268433140e0e3c3e2950f1062389c14b85112e1a18dc26c825d0d22084c10b8657039604ac31695fb0769281e00a85e91396203430a8a4f0abe15c4706978910a610cc4df8a9110aa4bdc71381cb13e25c3431b8657140e18b230ac01510a617a432686150d2d281e3ec928290ab10646a288550839272e00a864d05fa1f441c785b70b6a293c09584710d162a5c6848a0685fb285c17e496fa94e070238fc01510a600842f4929888e700542b480210bd2193442993f30d2e0974239450b99ba33942f78aca88e711cc01080270fca0e6c21987f52c763882013ce0d1c3617bc5824021804e005432680210e3e1f441d0850b0b6e05444e547a18bc64f6c2ee4799a4c2134a38fc50b0866005401380210f325dd438f4799804e291401087a10fc6005442c969b0c9a12ecbba896f2a6e005412e879892df25bc00a471f8c9a5c24977815104ba1c7ca538210948b009c3f180150c9a10cc83f850b004e0054518c64d091a15a498685bd0b12214c32686970d1a081c955851693971e84b84953692df185ca9b441385ce104a42ac02529611e6600a864d08660544bb685bd042e529cbb094de8e3f05440e1461584ba1362285c0270c260052209c4d50e3d052614b829317ed00863d080270fc60054326843310a620c430a80210292104c3e887cb074e16dc4b98847060e1e644e5841a8827005432687e30866214c418814910aa5dd420987c90b6e054426c44138866105c4df801510a619344b98849108e0c1c3348799004a25ba0a4c7e3002a214cb4d864d0866112451881490fa2104c2da8ad109b1052600a864d0fc605242db850b03fe4e4a285c44d08960054429864d0866351496d8025108224d434641498a16005432684bb089211340a4818f08661f8c51888532d3616b426c825d03825d84a5182169463214c94c4a2b84ba1a5a285c0150c9a112442985b50b7a1f240a892eb09b1008630a80150c9a009c3f1843310a620c43af8a2b05fa1f442db85b5289e121c2858021139707fc34b42fd802a214c3268433137e2a4420b855d05fa0db442387c90b6a513c24389ca8abb15744c14a2b802a193401387e30866214c418875f0c2a1e842248a170fa216dc0a884d90f964baa50bc44d0896005432687e30866214c41889bf130600946a28a1703fe3f2c3e492eb149d285e42986970a16523c527498390a6193497b868d0d2e19a4a204615802a193401384bb0f42185430b977b09b124d62b3857b297d220634e87188f4311cc013455d804a0c1a0c3c58118bd009e013818707360e84440855d030e0e841cd838f004e49ec3ec93130c6e160cb4b869d101a1f6468387ed2aad1576013818707360e84b404313888e52fa0c3c313004e061cbba855d0f422206ade8d268f43061cbba927b2eea2a4421989bf262628ac00a93130c6e21649728d1914021e822aed7750ab91e86b4d87550f7e25cc4c1455d804e0c4c0c3968086f711248af4187830e2204b9080150fca061c2ae88592d3637c4321837a8abb005442c87e52d36061c2198a2b1aca52741fd8af286f7193442c843310621cd43c4971a86270dec01383131a520fd4bba8d748627009c1bd8cf90866285c18986371a3e388c65a829707ea233c2ae8d6a86275d9c67c87d90626349c65e8429052e26249ab895b20610c4e1898c852eea5ae2189d767002a214c21989bf0fb2193418996970ec2347c54a8a0124ce28ac3fd95051a3a5cdc42386570cd21e842259441064a341c49a8acc942f346c7048cb1052e0fd44678d670abb1f9c2ae43a98fd64d5a1bdccf9004e005432684330fca41fc1bd83a9142e18dc7114a178752061c548837b086626fc00a8e231ae629142c187ed2e46202449f89911252167c09583c5258e072c50b8a308753061c1bd83a90c6e10cc6b587ed208d0ea60c3837b086626fc00a843322b60e546d59716872b160c1ca437b9102061e00a844927ba59d2013c027288a061c1bd42998c424e4a0c3c0150c9a1f14219885910625a6c1d0839b07521f2c1c787d1002a2164326843312e65da42758e0d1a1e38fc14c866524ce4f743cc844d27e653d4305825f030d0a663ec869d1c4e160c69b8ce519a20a6464d4d37852e5b6496c4d0faed21f6469b8d511a1e351c23b869d0b06417c3f987f11a86353cab6c6652a0d0dee01394450f8a0054326843306f6) (ReplayFast.packedGroup 6 0x5f1e2c397c5900a06042f152c98fd6196496440f9905620bc1a24049809203e206bc6370b061a7423b8a7909ae035a812c58520491dae356876aaf8719442dd53eb8ade4faabdfc829104e0842824c1f503d641224f8c7c913e100162998004af7b1e1c2a48848a15b0db418650ab8c9e16f2852c68d02121a42817c7db0c8a25aa7f6cfed205d40d681a90ab03da42ca7f6d0a503da42b20d3c195034a069c7f657bb850e0c12bdbc5412a495ed637582ca91670a1c967435186a222ca867c21f219d5ebe22d852b094d5e9e3098fcaaf470e5c206579d847e0632a9ec19d048a424ca9e5799810a020c82554878a5214cc841535d843a4d740b8436985020da416452c1ae7601340659336934f5dbc1188210823f047ca43446580964b020b3c04b02cd004e29f84650971002e00584a7001a004c4d35795aaea538436956f58e9a5bd2bc9c11703155e3e1b882ceaf0f08f40c65785900212dc37d577f8302071abbec157078d51f632c947caef7148c2ac57779a9e00d40a183c0aedb10bc1e255cd8732573498957698e7e5d863ec94ed0f621ebcb2d575f82ae186c2dc575d82ba0e32bacc54109d1335666a8ac50bee2afabaaccdd19ee17e45654cd58bfa17ec66a54a98fca52a2b37c64f0a3d1dbeb37876f0e554d462b99350aea720bc2db49cb8c42272aba8c42712d55c0e34e895d12d25c0c3605613ac261c62a48c05923b1141e2839490a5cf4b9c316574f9db61d14737574d86020bcc00a5343845e022c0849342a72303dc9c8537b80ba4deab9fc28305995cf61579475259d5cee13c82c8ae7314c49e057378a4a17149e0572982021a5ab90c08d06d20382b8dc52b08b61292144c309060a0a2439556f58d4e1cb2a98c76d0e592806a988a012dea293aa98d7b32a6129ae3569436946f241c95c8172938328dc2fe85f10bd229aca1e89c0a71f5c6c9c78a4eae3728041fa87ff141150f6328943cab6f18fcadb5717839e4d7a4fcc65113f15c561c9842308195a4634d87452d215c3632285a2ae170e3c430486790ce2022b84c8512a415c0ea4a828d05ce0d02b7bc99112525522a19c431286550de3a89436ad671be468456b1856a0accb49c435260114b632b852c8ed71d2c3b5497390a225ca345c0ab0d1527ee21b89fa91031ce444054958e7252529d4c64f275157be21b95ee97835ac45e055e9ad665a4aae3c75d2bd11eb639387aca9ef1ce4a7b54638eb2518a42fc43110bd548e42795c6a8eb10bca3a44bb8c9212ea311c7f90c45532601994c8a2cb20348b250a98fb242a299fc2332a45146602f933e8887087c221400980be002228bc5191056145ab76c04d25f55b863ec96e0a9d71f64a7556db8c722622ae3c7f5108a0dccae356d98ff61e1442356d5886a20c29b7c66b0d25106e423836d26de106c09281e0ad930a3436256b98c2e3f2aa21c5750f4d1dd63ba9442915b18ec2c181330b3e22b4982569f86ce533ab4dd69b1dc21d04737569b8e6e1cec73846038116022430156978112023c28e4f919a1e3e42452c17b07d505e6a5a85c7114a22540bc40f981f202c2adcd5b91be2190c700568f8c6e190c52b5537ae76348226cc4d92eaa54dab40c6372d9159ee3e787c707d11bde37b87d2aceb195c3484a95893e2a52b39c22f262159c61d29310acc300d40ed9786acaf16342375643900a5d7ab1dc34706920dfc18649bf8abe26fab1bc15104ba185c348820d2afe16da818c2ad206158c61fd8aacac0f100cb8555fbace23462af1c2af2b9b09e464455bdac8a347aa54c39929511dc63b894a30f4d0c8e1758322ab7318dc31c8decaaaf5e1467b553b891616242dd476b8ed61cb2a87c8012c0d53ee045808d083953d64118216a4834904745863f1c91490631e86431cc547d6b2183048c0703140678602a3b3023c920507d84821062837d06f23ea41f418c91dca0df41bc188831f20f141be837831523b1537e658863d196d52ee31e8682a8a7037ca2954a386c20d9c396548f86c20c12a43c23703114d9606d9364a8a703341c1544f84f60c2a7eacfd5033e064c7f6544584724c42a0dc02f2835490622f80348a5b14b4920440b8846102aa20c36b0619508623584e8a82b019c11e81232c6a063aa01c7d107814f6e1f583e7047a06229bcc7e125e21f847c897a6a6c71f74af15031886e40c2989c181191251cc97bc36f0595157e2af8acd08062fe2453c11310f6229c9bc43eda6060e641f652f1873253ea1f6c3ed07c94b96b8696db1d0140c69468d4f20614b664018d0f0fa51c6e4a4871aa547500c0df52999a3a4a0e1ff8c34a4f74b2c68d515b87d641fe09187d2a08f1cf4a785031828e0f027c8c8052c0d38863988771060935460a380349a9f0e741cf8034952b10dc2458a949a1f0e8c6874d3780a64d8a2e9c5d30b9e1f4a687c3a5006934261b882ca99cb080410181c8952b0574522d3e9078a0e7401a45118a223482013c071004d285e402858f074a1f4a506c217042a09549884a07815628324fdc14f078d27c63e883e693970974347461d9ada187457d49bf9a56310c1fe8b04930735dc62183f716092156aa08bf8904b046c08e87d28e3f096cb18468b8ca6502230ac3f91411157e20094528abb0ffc6204511acf638ba285cf9129091386a2080e1013e544a1f8c74126ad)) (q (ReplayFast.packedGroup 6 0x86c7b793ad115222240ea83590c523df44218f7aa75b148c9d655938a4621cc9d6c8f52b2613247bc48a18f4a0dfc187878908e200f4c219847066a3ddc0d2937710da21cc48f88a12ef63dd2450c335034a4ddc43488a11eee0cb47b4980d0fc61f943ab878911ea26847bd8541309a13cc7dd80a90ab205a4a6085291e663d5c7be93ad108610247b7584d8f8213b4c25c79d0e59611e187837f0f4a610c01e8471104e1d5c3c4851f308e3c947888329306e21749bb887311ea268479498490a925dec2748f22aef713d4bbd58498f823cac39685290276156427a8f22b08f6034187803d308e3ddc9fa887910da06949bb5847807a1f8c3f2983726ee266c43581e903ea21dcacc93f51e81610e01e87df0fca3d747b0935b1e1a4fd443c886d305a4dda9d0c7e10fc600749d0583d8fc220a43f283810eae4e249c5808914d20d1ac0cd2b910de01d2c06c7e5005e1f7c1bf980b0e0a0b2cc2198309a7f1f7c3f187e5303260342f585f11a7d6036c0c87df0fca60f4c0658198fc21f7cc0c980d0bda3b341498c74b0331f843ef87e30bd617c4c0c58318f7e1f143ef87e530616026c2298090a2161163ef87e51f5a3d94288584382f60bf2c20d4d307d160fe1f482fcb07b17b46a5583b833e4ddac1cd4e329c20d1a42ec033003e2172c1bc7df305d60d61e482fcb06706dcc18c3eb05f960be3f2982d832226fa3b4c3590ed14d069a08009305700442524bc5a57e08e420b4b7d84b21a3a553c2590d2104d65538bc5026a2df2a9ed53d1559231602188c4b05318f43208b54aa7b30e41248b50aa732fe4b6b8c3aa127424ca9e953892331cec48c56f18b0e5bc2a59c267039129ee326825d053127ce0ae8a7a939f273c4f94a7b886e1944bb84a6d8c7e52ca511c811101a288a532ca650bda17dc53d4a6594ca17c45365827819e031413358258aa21a0a523c5810bda167a519c759304d287e2c181330b3d273e4e78a47146628a450f904b85d6412a953ca33139e27cc7e092a7143e0bac52352a79f8228a4825c08f01120234045809320ee412c26b81cf1445415e2b59824a06b415c81a44418e6a4a9c2204a6f938e17ec53758278c9e1264b4b568f8c9a4eba540c4932b592966324861328d9288640788111441295e5408a590c6a295a540c6390c7e2a02126c089011a0932534c01900560ad24e8c9bb0802280a2edc9d10bb632ba52ad68f14d218e452a534f811202349a7579789ae1cecbcb862ab04b023c044848f0a2d4a2e41088230c05416e044808d103e208c1a350178ea24a9a7e1c75d2515234617596108e370c8c175871b11a116fe044808d0b7d3efe3ac848f2d2d0c7e0f8905a86330c7c18c8fbf06223f0a18cc3150632401a806d00d0e2e405aa3dc1ed049d401647397149f830234045842f28f50c7e7e09005063e4062aaec64f09325574a315823901a1cec323896aae231fecb885821ae0253dab7ecbc90c7a2f6a5e1c6410c7a2f0ab7cd6f92df9607e3d1854309d16056046808f0f45579e3ad849f2bcd217e17d843110be604e1a380fd015d601635582a328c507463eb81d0b0034adca3a80552fe155d6a7195750e595fee216864112d54c262f89812a5fb4bf43f28d1d2612602c09597f78fbe1f9417e97bf83025efabfac47729ed5efe30781c2a5fb602c09587df0fca4a0c17e81810c1e1efc3e192fcad5b11dc5fd53098fbe4c24b569283a506386ab56c7e51a394c2609587df0fca26fc3078a7d8f7e1f7c3f289bf0f8a0bf4984806930025ab24e0c12b0bd2602cc0997f5138229f4b56d6ad2ff61f7c3f282fd04ce060408081c4ad5b209c3df87c510521f7c3f287c32ee2096c17e818128c24c24b5685e306de1514bdf4a7dafea1f7c4e9c7e5302a601428849c1afea17a43ef87c32fee274c4e08a7cb03b12cc2f14175822205d2c0dcf770f4a3daabfad80b0bd21f7c3f297f530020bf2c0cce9105263172bfad81330160974bfa58178fbe1f9417e5813b01617a409581c9301617a409587df0fca070cc09981503020bf2c0ac7df0fc61f946278e7907fe34e2c09c599099e60542f48827103a1a5c3ef87e5302560562658f5eb027132c7ce98118cf61442c07c67b1eed60363f087e30fca3a0c62982931a75602e3ef87e5137d4cbe99786beaa2b209c40e951501c160262f48f651ec219dc33d8fb0b00f142425048758d3621d2c02c5f71c35600e0789374a29f1ce48a758018f861994b5657ff8cda4f9abfec57b14095efe38f80e104765efabfdc7bf0f8608d411885e0aa2b198ca8a4e859d0a17f458d4b358bee17ec59a57f98bee17ec59c57f78f7e1f0c033806b0bc5298e2bb8a0584c21a5a4e9c7e30fca298c4e9813914095fd63f187e51bfe347409c8ba0afe71d44356872cafe30bec18182b2ad471fc4b5157ef8d5a5fb63bc872cafd7027c1a457e9848219c2bf3c3772e054fe63f1843927f1547e37d951f07ae1f4abf2c2912aa9547e1b7951eafc711ac27857e1904a00d2befc7e307ce0fac11e915b29fa0622191c42506455f76a3c95d4afb7013c05a57d9873a0efabebc64f093216d27c8cf9100695a7e2a4969eafab1ff43378848afa715242a08886a0fb08ec83e57d18446086c11390eaaf9f017402f80631fcd5f36111821b1fb15f2e292852924295f26415882d0425) (q (ReplayFast.packedGroup 6 0x1e244d094051e523c7412094b10a42150426485591e4613d478f4061a6763c2202ec1e9004a602c00380f1000600ecc1b937710e623d443588bd111a15343ab882900da603441387bf0f8a1f7c3f187e5061e1e2417e82e300ba11c4bbd851f1e4601847828169003a1c14c1c931300260fac0d884d280c31f843f2932b0766003c60296ad027d01760f48ee30fbe1f8c3ea87e51e3e22a4782932b07664bf4007827504e604fc60486450b021fac2f6905e804b001c0788003007660dc9bb886f11ca21ac43b886926721f7c3f2830f130e266c9fa84f309ee07a417e82e30792017401283b3080901763f287df05fa0f243ab8829051a0d1cc0687e302d2007c02b8f9b09de1c9c7d0870530723e0c1ae82ba804b60dc187800701e2261c27b84f3000600ec9bb886b10ee4fd443493390eae20a414683471e763cfc22f84ef0e4e3d1c25e87051e7a60e479a82d72a59001e3ef87e5305a1f7c3f289bf0eae20a4001828d068e60343f187e507020c3c003802500ee05a400f8057034203944c3899b27a221a402e94d50f4a3d840f68f5880bb13cc072808100ba1e947cb8f6103aa087c0f684ef1eb21c9ca608fb31f620d7c29a8952804b06ec0d68061004a01de0f4899b034100963f187e502d2005c02b802480c31efc3e287df0fca60fa012c827103a08cca5882670ace3c9434680e5130e15040ea40078eae20a4001828d068e0174c0687bf103a0c3c0038f411e0a1e7c072899b27a23d1c0f48869004a3cc49e68844804b07a404081ed1e5e535479c821f06be254c29a94c11e89001e3ab882900060a341a38381061e009400340398b8a2702012c08d00da1efc3e287df0fca0bf41d982e30aca275c9c5817d308206fa003c7df0fc61f94792899b03d207d40f88f611eb256c41d992fd05c630245fe86210bda3eb2001c06101e2009401c832910ba1f843f28a6900060dfc3ab878900ee602c0c880bd000e3c7c9ba887311ea156429085270a4a3ca4a0894ce800f1d5c0128039065221740308077301602f40c880f10fc21f943c48059056a09e4789879d1e5614a425e85591e42247c36b890510da001c4c640bd8fc21f8c27980bd0433016425040bd89e60644078805d0f123c7c27a93751e4621a443988f50f3a240478b80850f821cb479598492cce14a41ac8f291e42156c4a984570cbe129203bc0610a9a009401c832910ba209c3e08757061e02f428f807709ee13f47cd984b09dd01de07887df0fca01da05ec0f10fc21f7c3f187e500b21284279807680c3009401c832910ba1f843f1830f306e018402c84a109e615ac792806b81ca261a030c7e10fca00e4534802500060dfc03580611e4a1e7c79585350a663ca4a08939480c301ac05e8003007260dc012832910ba0c3c0308987133613cc0f484ef03aa1e7c9e682191f5614d47d442198a5e13e47d041d59f3a13e47d2406b804a0684c1b830f01ca261c012806b03431e94792406b89e6009401c832910ba000c3ef87e507020c3c3c4806109de01ac27c8f9d1f121e7c7d0982d006e4ddc434890d0ed101ae01b808100ba3e947c5879f1f560d64c05819126ee266c43481e912a608642ba826680c30ca43e08757309500e617780251e2200dc072980b03224ddc43988f5061e266c0f4898709e6000c3f087e307021e2427b84fd1eea3dc422f84bd09423dcc02b85251e66156c0f886732b623d5a012c0611142009419a832d0eae1e2401c80ab0f3a12f40ea8f708073018403588a1004a0cd41968f69010a0224001805d301a1f8c3f2837f0eae1e240898f330072068400e80a900a63dc40ea85472d3e5acca0e8f7b1ece60ec10c852706aa4c820eacf690f821cb47be96670a523dd422c8f5e8343018403588a10a9a009419a832d1ed20214001805d104e0e041bf87570f1202bc279879d097a3df428a852906b214fc43f8219283901863ce80608227013c0b4406191420cd47b98525004a0cb47b4800307020dfc3c48f7d119607547ba871708b60184279891d0ab101869d0941709921c1410082071ef20b2c7ab8f3303423d9c01c811326ee018443541d580a61f843f181d491970cd41968f691efa22847b98525004a022400187df06fe1e247b884571ebe3dd446580691ece1b5cc1791b69197232c2a094ce9ebf13d4bbd8717123b247448784de91971efc40e884491430cd4177c3773035009619a837701e2606a001c37f000603b40728f5d26b63c32001c8a10f4a1f843f1837f061e000c7bb8f9d26b60ca402c98371e4a2174aa78986800722843d2980d0fc61f9418780031ede00947af8f1f306e266c0f481f52b323cea012c32910ba209c3f087df0fc61f943ab830f00b21284279851b004a3c3403bd82d130d00963f087e500b20ad413c826d004a1f8c194885d094213ccc06830f0f1260dc03b9599130e3c5c7898f0506aa00e49bb886910e6232c47a82ef13421c4c9558f2880ef1f843f1885d094213cc4138829061e07a4109899b1e264cd448f886d00ed4cd63c489a10ab23ca4290823b30793dbe3f187e51eba3dc478881a5133607a40fa8f331153015c0b4400391421f843f183351ee2014c00181d588be601a001c8a1066a3dc4029832d1ed202147ae81a500ba60343f187e50f123dd4291959326ee000c01c8f3302d2080c0f48f57266a) (ReplayFast.packedGroup 6 0xf240368eeb0f7e1f14022802507d63bbc0338231307a14842b2879d1e060d7402e85450a823be477d86d708b6129c484932905760b0477683291de5017677e8eff104e20743ef87e50d1a3c0433a8510804b1e94022806d000600e4775980d07020dfc3ab87051dfe605cc0588270f821f14414881d0fc61f94c1c94e329c2022402e8ef31dda07147728a7d004a0ecc11893a307ba1a3412e8ef5082e15242a081e11e061cb477d8ee90e2e102468a40458072000cc05819100da3bacc0b87bf0f8a0dfc0dd81b51dca0fac1f48069046660f497e84c31df20114776870529c1011677283b3008a3b9c088805f0b8e3c0499f854103d23bec382813d010e116c165888b04da216a01cc7df0fca0bf4072806d0fbe1f944df84d1007206cc0378f3100ee3d8a01cc4d1098a1f943ef89bf01ca1efc3e287c303860fac1f485e303da00e40328233307a0f24072882907021d5c2b284cb0e0a60e4089813a80733de47a68f7300723cca089c7e50fbe26fc12e80251e86044c7a9413b904e2074a0582672d4a150428a411382220ecc02287e50fbe26fc0c881e90402097409e802511164dcc7ad40e580ca01b4c0688270f7e1f143ef87e30fca1f0c0b381b9035e06f414c8f6305fa0fac1f481ed1eba00942f085e309660904c1e406d8fbe1f94c1a8245027607c4c0581bf000607c4c05819102763b9c3d28efd302e03940368069301a1efc3e2882907020dfc3ab83e903aa1bbcc1c82cb022600cc290860f097107563df87c50276000c0f8981730160fa40c88ee70f4a3bf40368069301a0e0477c8525022607540364113843a03d43f187e501120cb408982031de607a47748085022a4cec28c889506b222d4781824f112e19e478041f189a203920f6c04d034104ee036981707ba1efc40e879d108d0396c0587a5103a0914413869701ca01b4034813b03e2605c1ee81ec83e31f7c3f2807903420bf40c081f083db207412288270d2e03943c498171f323eb4c22817d043e03d4c1e85210a8a15242a08fa309963edc7d380631f3e0d7c04384f510fd04ee12280e500da60343df87c50fbe1f8c3f2838106fe1d5c0e1804b02d2068412681d5065a02acc1f82450386012c0d0881d104e1a5c3e087bf0f861e2438282cb00664e843ce872d098a178c0f6824102764e1c29081f11f5a3e8c7c78f9f1f6e3e9c07a84571ebd07c63ef87e50a220094c0741ed903a091441386970fbe1f94c0441d590521d5c382983881cb0914c0580e5038d06863f087e504f20ad2036c24500da000c77781a11f0e1efc3e287df0fca0e0417e83eb00fa01bc79a807780ee14420d0c7bf0f8a1f7c3f29833137d01b61228003104e1efc3e283810eae60c4033806d3016605c0be983d01ca0f9c14c80d3104e1f7c3f285110aca130c77e8ef90cf23c042a088970e0a132428a8efb1e063bdc27a86d71bed039603380033016605c0be983d048a1f7c3f28eff00de1594c088efc80db60c403382450fbe1f941c0807d00da602c03780e51e860bf4288817d0cf660f42b28f4081cb0914c188757070201b4037980b00ce05b43ef87e505fa14440be983d00ee4bf43df87e30fca039493d87eb0b024f9c32b813f8b9624e4af540e581a6209c3f087c10f7e1f7c3f1877527ce3edc29d85410a8a132c28a8fa32c5a3e7c36b80bdab1a3b5a03bc7df0fc6270498480758bd63832037c067104e207434b86910ace08fcc1e406d8fbe1f940db89be80c308742e28176801f1494ac540078cd24f9a001d80b0fca1f8cc068007001e0174196808900061f7c1c0837f061e064417e82e300de06d49d18231030201840f4820104ba00947c78f431eb609c499593e1111e2302030c52105c600ec413881d04ce19cc2b3868d0a8a01b4a0b84f300ea26a443588bd00c101b603684d280df1f943ef82fd0fc60174044806d0f7e1f141f483eb04664e1c037933f27cd01be3f287df05fa0f2417181910076080438282cb00ea09b4434886b112222f49958f2d26763cba02ec2070225003e00788270532602a007c007065a000c01d806d301a1f843e087df0fc61f943ab830f0f1226fc17e82e30a2206440078113305206fcbfb806702fa60f4290856500ea21ac43988bd11ea018407885590f3a1cb461d8bf9186630d461f8745076611dc2c08e52801f1f943ef82fd079226fc0c8800305c6001c196803b00da0c3c0f4805d001e06fc101806f1eaa3d2cc0c933a80df0b8c01d806f1e92086c9a6406f843a4d32007c19105c600ec0d8807510d221ac99c888d117a01bc79b932b001e4efa037c3c905c600ec138932326563cd479883dd280a3ce2030cf8d265a3d0202ec1e90fca1f7c4df81910a22000c17182fd000e0cb4044803b00da1f1440e837f19ca071c95f806702fa0604c1e80251ec63e3c02e94051f5a3e643cf939727ed01761e487bf103a03c47b2806f0a9215144349339108e0f747c38fb7133a3e8a012c7df1a7e274a003c00300760a344138829103a1f7c3f283810eae0d1c003854d01e260dc9bb886911220094c05805d05c601dc7938b5100c23c3434b981080c3602c12e87e50fbe0bf41e4980b0a2234fc33a92fd1e523c1411a81ad04ce3c1c0ff806080ef0b8c078803b26ee21cc47a886b111a1f9450080771e1a06ec0da8f051e0e04449df407781e2)))) (q (q (ReplayFast.packedGroup 6 0x153426a8038a33b18fcc12519986ee15343ca4a078d36281ca359694a32f1d5c9fc5125802a1d74a8d46a38d361a8cb1f504d8fc241323dad35710121ed4a8550b182aa12542dc4f0f8e823c3a145c2c5051542ae3ed9450a1230624311818ea0ff120c2da506582a20722814c6172879409e1d0844907ce0fa4800d623083d3fee3ff972f07421124b124ff98c76073c8484ff78c865b1a742c7db1d093f5625b88010b0e17727e9c13310cd3ede3ae94469f6710b43a189889f631f84aa54fad8a7a266a7d5c60b0bbd3c2e3f18f0a9f53216432596a69f4f1d0cba24fa582725c327d1c1390c8a07e2470c6c111c23e0a43dd40726e221ea7d0c7392da13e7ebbb815326013e765d3873f17593e6e21680930c8e49dc1934f998ef2221c399875124f93e5e3ff93da9f1f193c2da4f8d810a4d4a7c5c10704d13e262f181170f413e1e181828a9f070e4c21183b491970fa41f5836f11953df61b782d0911f1d343e885890b164a3444785ad07893dee02481be83ef250c49e89a5129607dc33f4f7987324de27bbc74f2a353dd63a6888e9ee7060498b8ef71a1e578a7b8c811072e26127b7c28d13f53da64bd89672d453d9e98093e302a64e7a3ddc747052e256446e87ba9ecb383401f8af4919f17c44674a078bd6281a7b1c5d1023d3d863f588669ebb15dc34b4f5b8ba25e727acc7fb0cd23d5e3c1884480df01bca0f818329852d865b08425171d3d562168cb6995b10b42138cac9ea71f6ca3f49478a5e251a7a6d02909ee409a7a5d1472249025e0758037012e4d227a4c01d005e058a7a3c36f27912c6e06596b495ab05640a386ae826b04d458d813302722b5258dcb1b026234f2059c0fb01653d16408975082030404a744f438ff621227a0d3b710913cfe11e836f08a53cf629b84e89e7701cc292954c9e7301540288214980b0bac6024f3788ee394a79ac11d2c6914e6331868f0a72177a799c39929524eea798d44d05522f12797c42728ae4c12796c11903c13cae02796769e53470c27c9064815f013c0574f27855216ce415882f0b6652041e24f258fca353c3e94f238c1e4e72790c76d0ffa21444234f1f8e620d1c2a195269e3b00cc182830b06da55f216bc5f726ad0b4e78e82d31ff60b5c8cf42d385c20b4c7fc4f1da3323fdc16d91969e2f00bc00d82b29e2709048af4f118ea20bec21883469e1f15443c64f0d8eaa21649394f0b90b25262775c1591dd53c260ac890c9e0f1db44234f0582fa0e84b064f03886a353c1e24f01893655aa77fc8210a3d3bf61cc815307853bee1cc83bf28e60a9c0c180349df31ecc3d7864528a13bde02a804d03893bd641693e29de70e646444eef886a51da776c51f0a36117c2784eeb854e2432773c2610d293a16322813328a139ceab88ee70bf617f47394b35966a3a12773d5711dce3a92774c56925393b9eab885f91cf12cee59d909f033e3faa59dc19303323f4a58acb1516762c842f58b2a964708ecbd44b17874259c258acb1516462c5a58ac5f716293b965838b0b0bee2c4a771cee321d606648004ee3834a06547f74e4b8f921f441f44df781b60b2a6eccf0b1e1e586269fc6390e76135c95e90248367214c00397fd01c1069e0d381b29a2b1814a3445b38916127c2d98a4499cb10d41cf814728ed33563f296d4980b1cdc8584bfd891a42aa5e2c75b0da529f621b943e94d31d84a574a138bda281a508c4712d91281e2c084770c8616724ebc75105f61cc24e9c2a702be0f124e0d6fd0c8a190474540c7818e036408494910a3526a6b028a131d152686410881f0a2a14744cec0ff015911ce40787db08e51c6e3ae8a0683531f3c3e383e683471d0c3b1869f0e35066e7ea819b0352068a4cdc37329a1230607988c0931b0f3422246298c52392a4c3c82129e9251e22c94b6923b022421980a72cc124361cd976c921317c42fb8dfe91cb00f403948c386c20e2a1c3c361070d21c6461887091970a0c16548c186a6220a450c525043a065c2e288a1001a4d02450c197043a171400448978a4a4ed2447c6a70da5198633b8660911b0d94970488b8dca1f4a393c7ff07d11bde39390ac8de71bcc37b441faa5e4b3420f487f908a1f1c39547238a861c8c278422184421512439c3a32df65c4a252c5330dae129a004c009094921be2e2934090bb19ec0cb935c90b70a1c186481d9136242c25547d5a57605da330c5c12e7219844a389068f4b171c255479f91e611121c3c329070d1da6a5e97e289bf148c22c84de8dcf17140cd81768acf1e2cb004549824241fa2a2c5272525040e032810301c114fe2e08e1088b702141ab8882880b118ca55423f847e0622177c4492b9503c6119957a80e703c403942c18a825f8a15dc17d07d109d611e80670ac64942139c6e71421027e21c809f042d09b642880e10eea4f9c29d87a6808b2034022424f8cf619d48ce4207877e4c040fac05502c506f65798d19080237f202ec05d037a32120f8c5fb0bfa3a0a0f6ce3703ab38a42fb8e04837b01742128d10836b439c33a90ea836706cc7ff819921d106ce0d4953e82cf079409ec431178904ee7068baf027234aa089ccb1196e17dc66040e599aa5d5203bcd0f28e501be40285e080db2144bea405d8852108c64e4045901e20446ec40398ca61452012d59d15d1000e0018039302e) (q (ReplayFast.packedGroup 6 0x24ec45888e30c5a508c7918f830cb6197438a824b04e23e32457c73f22b120a6124882887274fe41c948298bf222b235ec80f1022344a317c7d90e7e3d12206c7d9229d0e4e21a80171a5509ae417882d1dd9019e00b84350e0e34ac852801708721c1cb758067100210d44118421061e1f7494d8e271c5e20441c981cf04d604ec7068583097e103421e84d92eca24fc4a188df12563e0c2d08701134a1af471b44d98cae212225fc8e911d624ac45789431fea3c8c33b97648803160c0e7881108e6514433b8f2e84d7005c383830f2536019c71381cf0726204485287dd08725bac4008823105a108413589a5133e250c473840d087a212442386570ef218bc71f84d7053b4f0c6fe426b84d610f4b8a88eb053a38fc3bc8845110e195c26a9434853b1ce439b8e370dfa3902135d15f108e39043bc87371c7d07ee1fe8c38824b30dc1fe8a190fed019e41184350872005c5d78b73008300fc54e83fd16a1008e5c187451711005e02090a50872008c00b8807086a20bc414842100ce049417e41618aa21e52092c601271e4f0cad684832bea125420096f91022201c3eb812527a22744b798af902c206f40e78d0f022e1d14a399005133d0496300938f2b5a34549cb9827097e5dfa033c067002e0ffc61981fb002e0ffc85284392df2008c0928807086a160ca0b8927126224ec47388b104d6091414e811b05f90a764118421280a4f4208dc60f0302070ca2b802f0b1e046c391931284d710e49828b5083f7591400b4041802e0ffc0208c3682d31cec7a94041905e005c54083ff214a10e4b7c806700460494210830f02d2073c020416988722d42020c3ff008223a44959417186501061ff86b9072620443eb840d285e0d5c61985830bee505ca288931125622c449f942311c607ec38a8f8300820a72033d0a5086a201c28840238862592400bd2cb086a42944038125087210c441180170322099426c8d111a42347c40285fd0492073c982941f116225549858657109211440f1860122a5005e21a8acd214a10d421c80171406515200bc01700460194033826b037e071c3028168a8ab10d42188d112596429421a843916f2049441788290842183c6908d1f039e51ec68a8d1b282e249c498893b11625d940fc8657048a51542c79456a8f7201ca3bc43505f9505e2fb8ff49a2b161c68a95ad2162120ca0b91251a1e0a1464452cb886a10e45b94125a14a10e421a92cb28fe51dc0928b72a8ef201c28885f724f50496092819d048a51dc21a92cb02565efc56654118ef2221a092d47728fe10d485292cb28f604ac21c84311046347ca0f81cf0302049430781c522a601eca088266824b04940f1823928c151de21a92cb28ee341a965c439259604e4aed52cba59651fe417812b2be951ee2188439105e10d4098c12b171e344409c81311b6234545745477886a0f2412f5471891e3dd221fc7fd0cca212421f82331e8151b625b9396a8d31f3c3e681830251511e4029446a8af06040e1977f009605a2a0bca1729fa0584687845d272d4fce32281cf0b064b9e97397a2a14b505c30590a5105e4fcaa23c5e3287f392c1b79316a64f03446879326a87b45cc3c59194a76f19949dc50a5a82e208c305882f0cca429421893dd276e0604000935524cd4c9e402932700ed507e68f8acd115a346aa0ec587292d505e3328607087220bc4118691280e504611997d4a80f42941318690a80b0e4c0e7840d0c5a10f432b94e4a00b10f48024bd98c7e191c5ec4b7b8c7a2dea9fcc823214d4fae39f8d349893312439f8c4aa7c33b542fc8e98a7a32dcc54e8401175d4f369df873f27694efe6208d2907fa2c0a9ddce350e7238f29c7d38f2a854ede26085dea76b348c57e83fd18751f163e587c50fa2216a9d6c66d29714ca63bc94bc824b04940f245c98fd6161432c88092b8a1722892c14502aa00d27fbc21b26513e663568f989f5b1d147fb4fa382123eb21afc22d06bd3c8e2158fa2943f18dc50f48a19eee4492391c8011e4511b623687228f4b14c43d2419781ea2282030c19700c1003e07a800ea7431f8cb7843238e7a0c8a812c63920494e4629493908edf1d2c3b740218d720082518c6131461137629584dc89bf13d426f50b18c3642c2773c5771dcd040603281009e7f14949e043dd87ba3cfa783c8511e0d0a3e198828e93a710d44e9431d8c9e0c72232c1af08c94e763aa93eaa72f1814be345078a6e141a9cac5c12e714e1e3a5953080d301a4b9053798c0251c27acc8531eb14dd63fe97fea6e70204bcc41e7846e079a9b8c02d29910fc63f483f08837112c20d535d80ca5bb282fc7db20bd1eae40787aaa6b710ccb30515b874a456a710c74b1c414d4e3ab963aa69b1ce4b624e538e72394a9a4c6412b09110e0798442914f0894453533f8c9a58da99cc80d2cfd25063a289408a07190c28152f18fca4bc23b8c74b0ee127464e88a52864b192c19243f38c960fca99ac0fb282d4cb607d9568a5f7015497d532b843a0654128532981ce51ea991c2cd05960f241a58518a643192c34b881f0a290d7e1af8444a3eb105406480cb288a47d408c809ea62f1f24acf53098c961d642b482e8a5fb2164b5252bd899e132c7dd42cf86de0b3a949c63f08ee17dcbee527782ae3452939c63d26da0b5a8e1c65102a246de30d946ca33f) (ReplayFast.packedGroup 6 0x9e403286d50dda1c1c38086eb273e0ad421a81210cc20b1cb58926102ae010c32b95ab0d2a02640f69139226244a42938c6d112e44dc48284f5123e155c07a90e883db195c1cc83e9036a2a2c2288c6d1a1906d670885ed1c05026632b80990cee06d204cd03f2271010e330812104f2013438082b5004e1bb4b58815724c204ac98182c7273e10d437586e50e0e1c1426884c5099e132c0d0828d00ca010c04c808906623e7c77297f310fa11bc5e096630afe086c5d28f9d03da2e845d58baf0ecb1fac467421b9782086c71581ed1c7a388c6de8e090fb21cfc200c4270801086e5e081ed159e5554acb842712be37046da8db7125e505a0f6c1ed1c2638dc7b08e04813309e402681a10996009c26784c500f6134437687050e0e1c0437286eb273e0ad40908661058e5ac49308043086a0c3c0328887066e0ccc3ae8c6d013628a404d839907d2055c0a193030daa06447cf8ee508aa598ca228765048203842908f4b0436444c86f80992229086e04d8353118a24c410d4f4b813644f48769141013319ec04c48c586a61e2c873912f224e435482080631189221e13c804d004e1c049cf82b50cc210d4032888718db023c43e8f9e910f19840908279009a1c0415a86ed07320fa4163939f086a1bac38288870892563c43cd5cb0689010e1cc83e9260601ec34a82410fa64b4cac78435061e010c046808901f20d1440f8696808719cc98186d5032201947cf80e108aa21f429093212816026c04c90e7227a444c897912721aa410403180431f9d026604c80eb01ea40e204cc8790aae247c4908905116e129c7f99123207a0264896421ba1d244c488a9129226e435c821821b00c6503a330c121009a1c0413c82b50dd61c1c01387050dda134426784cb00ca4c6c164931d01a2036c06f8ee51e9619847928c6ca07f19e487446618cae2132116c22d21ce44f489c912f224e14d43304f4ba4ca5d7a792c8532db13b96391858d2c5131b63388765a27e44ec88b8f652285048613c804d0e020ad49cf86eb0dca1c1c01387050dda134426284cb00ca06bcb5894751f7a0da416480010fa204846a797f301b6037cbaf818f2cae177432b8765257a13b23b2c4d528ea0a3402283db0eca23d46cd8c6d0c8a18ec7004d9b884e35549cd8c1c98db1cfc3ec8acf1312267c4ad893b0d821ee43158d9b18da0fe476248f59ade38dc1fc8c3a8ecb3894934863b1c7a2b3c6d38c7907f23b721edcb5117020fe45d74027809a068413c92c1266e031406594d91006009c1ed87010dca3ef477687650c21009e026933701965364383802690fb11aca5442058062049c792409ba28e3d2c43e903e804f4b0402693370196536440180c9018a531c0d0827900ca009c380939f056a10d41cc907b07d2046401a9371040a47d4b969310804f013499b80cb29b21bac26292c1009a4cdc06594d90daa041407193b1298e132c0d0827900ca1c049cf82b5061e10d41cc9301213211543b294a926e2162423581e91f76084c268864d004e026c8a38f4b10fb13f489a409b813621f489c852310f121f67398ee4804f009c821487990f221f448288f5094e155c898867b21c94266960804d266e032ca6c8803018a068413c86e50c2141ee3808fbca0db1d74774500582da0874be8822b22a93fde42988469e473c8c0b84ff3a42246ac8b7907b0cf63fda7ebc5ed0bee3182291c5250a52148c9214fd1832e48527dec279273e0ad421a83c09f470fe46ba4f658f1624c27a2c5290f16156a79fc53310393c8e2e2881c9ddb06bc08b9345031139de34b82350d1934562d692a49a2718e434f87632f2d1e669c985750f313286429959b0d223e8c3464c15ab3222a43694bd98c8617b41f8454393ae150ca1b4a2b81ba13a250cc63f2dcd2746130810c928b15ec3d349319cee3b5475985eb1d3123ae475821b0446436a475cfbd219523a6be68ff3043a3f5a470c7510d6a0be439648df832e45ca112c22504460874114914a844b237c10d822521c1237e86790c8917f22fc876821b21b122fe111821d22ad202e0cc81931fa11fde84c819f1fc51f765ec8bbb0c82398238ccf3f0e2b504c9fa465d81064a5a32dc71109864a4218ad1d720da0c548ed44fb89f613d438c462d8fc622fa308c06500965f822c9c1410419159eb4386450c862ef226ec42d194113662948566897f305460d85f718210e4e415881f14550d5e26e938d2e350a7628d90a10a2909c63a38745195d07eebe9867082635f5c3e69462824b186c5fe40678bd2070a020c4cf0a3d005e1c98017214a208c0208e2f0fee18440fd8afa8083010441180171c4e04941c94041802e04c40208e0d105e2a0400b81311c6e010470680670e8a0a72033c131002e0104706882f2bea04ac03380171c761a6c187929b07262384125c293188504c641180170082202c1c98c3307fa3d92020c823008217a43fb85f90b260e4c00b8439086a208c187929b175e04ec58281cf097e5c5421e9477100a1364bb2894511623c8c122811a80830e4c00b90a5087210d4187824b00824a6c0e78bae80830c3c21884350872429400b8393049620bc4118131039e0102098c593171e04c401f826502ca2ba4124860d2165092eb7c8823214e160c2c987dd08424a6c5d78a4d027612fc7fa84012e2a50bc493893106ae))) (q (ReplayFast.packedGroup 6 0x1e7e042808322d518a613c802702da568c97b84d1098a0b2ca2380df01b61d843ff81ec84371fe410d459980be14cc2e293c1118246e2283d20f243247cc8b892090b8a10246d94445a2de237c8a4435fa42648740cb91ae8403242c9ca41798c8e2b3a088c3791cf5038e960804d266e032ca6c8803020a038c06680c50792011c9a293b1258a1344930802702da132c0d0827900ca131438387010dca1bac2f1939f056a0eec1de83e92a3e1844932846b08aa4dc40f4811108921382088c6eb0dca1b54338853f022205d640f95048223145c1a2872b2b96101c20a9005022205e4043835f02ea496c100924486bf48ec917820186a6018a0bcd23f24aa05e48c5417580be13d40ba97af24960d4c222417592062414451891f296a4e448ca4111a422482c90e9217243245cc27a86288173017c9079083247a46f41a9852f043a503a023c4d1098a009c13c804d0342132c1af95732b464bdc68482cb01a2032ca90885310a220842de82010b3208a4a71881f266e05b43ff8251055e208c1a296b10d7206441a583c9008e044485d90c102ea153428380b90a56430a088c22902221e7a023c2cb01be032c68488c5249648ec863857d08ae044402384f3117605c22ccd22b217248842cc922b02da013403284c50bc6489c2e28dfe84030d7c13c92f72ae623cc100887b098a481a43dc201113223cc265835f2b4609e497b8d092a4220842de885110a64ba402682cb01a2009c0b681a100ca133c26292230bc63d92100c87b113223cc13c835f2ae6538cad192f71a12548440f804d0596032c99b802702da1ffc12882af10460d1426588210b7a214442992e901b603441e481a100ca070c26784c504ce178c0f4820112621e2c8c090bd114e47ea43dc02711e609e41af957329c6568c97b8d092a42207c02682cb01964cdc0b687ff04a20abc411834510a6064406d81c3098a099c85a91f103d20804088887b22dd2266479827906be568c97b804d0596032c99b802703220d2c1e488f9098a4894114879f82e21e7c44c48f98222131485f48f384f20d7cad192f71a120134165802702da1ffc42680df01b603440d080650946178c09040b98b8a1ae422b93c11206241c47d92b9017205dc11484cf216d236e218841682eb17140ba88db244248348fc9239045203dc0428525268105d60ba8177045242e246dc4571126226c47d890b01725cdc86248cf924a1b7a26fc71709bd178e40285e32aa61f442ab48c59a124bdca71925b243e48ac86392052496149407b82290222021499148bb912623ec23e46e7a5761b9a45cced91d563af48128e66916f1f643ed8e90910f0214040808720ed03ae07580f520cd1c9e30986490b791c6693285ba8cc3115c0314557ac863e4229fce73162911fe7e891b0840b0814988435f84f2013438082b51f7a0d7c1cc92c086bf01343808fbd0fa209e415a939f0dd6009c0b684cb051a1c1cb5883692fe61c8cbaf835e87c70f8c2e289310b86484c923878b24990f8e02f84450b8e49648c9925d07c64872222d2452306492c90883e3810613621afc38f11ea0d7c1becd691c360fe461a435f8fb20d7c1e9837d1c7e3834406869d192a55521bec3f9186630fc2f6963886bf35cc6b38d770bda0d463f5963884a7171438c422d83d2502a031c0630a664d2a021c80304a1009e02195a30ffe009a04cd1250b71009e013809904f2010c16595a309a21314116867301be036ca238670845b010c116425187320fa2116c2791a124bdc426421b8e1a0fa41cc82b4804f09e402182cb01be036c68492f72b46086c01342218b0a380204cc27900860b2c06f80db1a124bdcad180270132086e1f1818103db2134090cff70ce102e62cc804708fd026602182791a124bdcab984cf0132446c88681212241026613c80431a12538c01395a3009a0264b5896f50d720b2c1a580df079255cc26884c5099e132c0e181ed2226444488a90972206443cbe5804708ae166423f88ff11fa23cc48f93b3219a086c2ab80b9088907b602182791a12131426781ed225e048489941ed898a009c26880432b4609e416594470132070c68494e3009a5ac4b7a86b901be0f2426784cb03da44f489c91272212427c22b8599008e11fc47f88f911e623dc1af93b32276435410d8947226a2c8c955825d0062530210dc4f3265a13b404d41ed8132009c26881c30086568c02682792d623424a7186b90792132c29280f70242428c8a0912b2216011c22b859908fe23fc47e88f3123e4ecc2ab90d909e613f49969044824303dc13c82cb06964bdcad1878b1e8a248c46d837d061e4d9c1cc8726813309e402182cb0696568c1e48d0925ee538cab9802709a213142678191099649840d794470132048403181ed21ce437c87690eb21ba149407b878b010a3d14491891b11b6254c1be8225061e0464a60814f26cd07b603181ed227a444c884911b0a6603cc042821f06a107b607a852500c607b48869121220a447c7a28085123624844a988b7044a094c08c81e9298107b607a821f04a21e7c45c4121a25e44cc8729119222203d410f8f451176094204cc6570d2a0264090853f2266439488891070f1603d40428a3504410486116911a813344e487491412262447488a80f5043e018c51c878b0a89010e013807b09a2131426784cb009a) (q (ReplayFast.packedGroup 6 0x17e13c8701056a0ef40ab86eb0dca1c1438386d50792195c34a816d2b5608ac0c881a1110e017c1af801102ce018c2a9893101d5017e2968701273e0c3c36a822b0322017c2918171017204542e3817280c300b42c8400f808e09e4026800925ee1c0415a83bd273e1bac3728705263a0f5c1ef836f001a195c26284cf01c601ec0d08065051e0e1c199822d057a152c1894009804e05b413c804d0012538c1b4870100860ad2004c00d0cae002437686eb1099002607184c5004e05b400686572b5608ac26780470322134493084cb04f20134ab995a3059634241e4821b01b612acb72800f0a4e00442e3800902ee03dc07a889b235a08048d44011802203dc17740118a4e08ac02f847f230e11148a691630f1602142a2400f8456064403085070a6a003c8de91fb244603cc043400f8a6a08ac2e3800902ee02dc079889b112a47244858598801b1314267804701c606442689261004e05b4265804d034209e403484f3021e0044ab995a329c60b2c97b80db288e003c00684ab2dca141c07991c9234a46cc8a884091b6617148de400d81020f240738533001a11fc255918c81cf0f248fd9223095646049d988ef2675021e042805f08fe4ccc221918103d2101c0b5400d8a661714004d341001a0022040c21d045246ca007c16d01b6498400784ab0449003e1e49261001e03dc07a91ad235646a43739736801f49840b69447287e037c06d80d10ec2013422c800f029e0abc15a944b09d9003e0c88529079211fc02f940b09564dcc22289530f16246c2ad86730ce245548c9800f2309004602380e3009a068413c86ed0e021b949cf82b50286053c1dd87d3002214bc1b4931d11b60792008c06909e6043c3b0804d0342132c013804724c213440718191099e131436a86ed0dca09e438082b5029e0eeca0580e70a52081410e844701ea0ef49cf801107920da498d82c9263a4afc15e881f2db1004602f847f0102222428c890b0022129c8bf84f720a10206040808720a511fe0418ec2888f011c13c804d0e020ad41dd86e50dda06841164205840a418c116c08f0fa611ac308420589ee13d483040e789e6039c8dc91cb0fa6065c79440e7843a039c8419487211642242e281730fa60454969905481cf087404080e7040a48d4916853310dd081604084f309f21984923923d0fa6065e2a09420821f01a427984c5099e038c0c884d1008e498401384cb009a068413c810f0dda1c0437286eb056a053c1dd940b032e496c92491cd247242343e985c5043a115c07384f90012494c2909420832f08141168197247613f4847422da46213f48424205a37613f4834410f80d213cc26284cf008e038c0c884d124c2009c0b6805f0996013413c95732b46538c16592f71a120f2406d944704360184223847f01ee48ac8e7924b240a48ec292808509fa4cc4116908e80c3496c92491cd2436171403080f32506386c44a8d1d116a055c2954069898a133c02380e309a24984013816d099609e4026806500d2081426c83c9021e148c16592f71a1250fca23821b24b649248e6921b0b8a01840798e1b1bde225498688b50a5724249954523832209e438086eb056a496c92491cd243648e41de8c6d0b8a0874079845724a614ac00444d981c6009c0b6804d04f201949d282c9263a568c06880db01be1bb477281ec821f01a410284c5008e038c0c884d124c2009c02f804d04f201941e4835f29c60b2c97b8d0901b6111c07b847f2456473c925920504521494042851908864cc40878115080e07a40ef919488ff0f240c8847f0957046458b9559262111fe07b816d044a11fc2558525230e470408a885c8957017c28c8883022a22548c3806122ad11fe042808322d911660b6967b08de1ffc308435f879206440b681a104f21b5437687010dca1bac15a814f07760ef43e98c6d0a5e148c45f844701ee0d7c92b9243032e471a223c47f243d0d7e043805f1112146448581152f5e461a15ec72b10f10816a7083630e0a563a034c4c5008e038c2689261004e132c026827900ca18a437687010e0a1b9415a8069057a49fc1de83bb0ec205b40d0827902ce0b2498e80d101b6037cad48ee5024208143cf900506bd059e294814f0daa06441e487d318da14bc0b3844709565ebc44b85c52465111e223917f22f2116426c452fa4e23cb226cc529088a458c8bf91790f1603dc7af44478a52017c0418223022a136428c82ef81ea46aa15ec04704f2013438082b5077a038c9cf86e50ec2009c0b6806506d20ccc0218c6d0e560bba0b3c907120a4ae448f933b27221112034c04704f201343148701056a0ef41dd80e3029e050c9cf830f0dca1c1437686d50ec21314267807b03221344930802702da132c0d0806502ce02341c3836906660a3c30883c9008631b4395845529aa572c22380690a4202e4253890725724cec8c6806122a102e605c922c82e345ec8b89055281e46220b3c6d50ec25fcc0b8816703c105c615e852f044605c2297d18d22ce46048bd85c50a661f4c25582c1120620748c4417180be020c08a887b23f648b48de87d3058248f429789471222244c44a888902e203cc1e4931b241d21ee29981730b8a48d490187d308ae0b04253924f12062076487894682e720740b942bda48e496491b918f200a171415e8115146d0d7e02f84d906bd) (ReplayFast.packedGroup 6 0x29e60b5912494d705ac993488f82d6223a527c16b1ee529160b58f26947305ac7814a3782d63cc251ac16b1df528be0b58f348d5f05ac3574a2982d6560a504c16b15a901be0b5806e8b6705ac2d94a0182d63cca0d9c16b036524760b5891c880b05ac20249ff82d652424cdc16b133501de0b5807684db05ac13649d982d654524dcc16b25b1268e0b5944c92c305acb04495382d62a223bac16b0ee9251e0b5935a8e3f05ac38f493582d64762492c16b2061248e0b58f78924305ac6a7491f82d62a5248dc16b1269244e0b58a44922305ac68744e182d61382485c16b145d241e0b59772920b05ac68048ff82d64c3a47ec16b29d123e60b5938a91e705ac9b848ef82d652fa46fc16b29a5236e0b5938891b305ac4d148c582d64a32461c16b251d03860b580e08ac705ac2b1403582d600d2460c16b24c922fe42887ff089259b4b618846917725b44b240e38fca038a2bdc16b0af5229e22493dc8af719949ee92670c1611343ba857b114d22d60b5839b085e1ff49ba866527ba182c4b9844d126a52fc453c2610d1d228e1cd87f52629226e35997a491335cbc44ac11f07d1224e3ae8cd491130e842249460910f141ca1b48838b0217b4b91487b9f6e3ddc0104879851a2b3a43bc36b1e0d0c860b587ff2b361144190486f8fca10dca49485d851a555240ec69b0fde334a3eac16b015652947dd868b268608523e0c81908ee1e2c3d887b320ba56823dfc14f29491e9632184770e7e51e44a589792b6e4d1c787479f8c8611dc10087b10f66417453c478b9f5a57523b7c27b270d1c563e587cf073a3c1c96793868ddb1a7c82745bf90a23f0c3df800304364d8413d85bf0dcf0c34856836b108d16fe0b5843910a23f0c00185bf26c21f043df87550eda3c1c3b782f50f4e4d4442246a3887202ac345821509aa5cc2104c64b0ade1d5497e869704ae03ec104829d003e4aaa350c657088d07de3a797ec83e7073c50f945b2f4507be32c81f31fea4be449381ef13fd07ce0f981f72ec9003e00795548ce75abc49646298eba02ac1a3461590ca1cfcbf3878e8c230e642e2c435077d166614683c28b27208c9f1400f801e25822adc16b10a2001ca1395d08ab30dac144852d1165154e315951114b513669ea84d9270d15261cb87ed12e1010e26b80428a8b1f1c7834535825655e2297c02f2d9514b63e49421032e4f5a295c6ad0ef21cca293c7fb0ef25d6ca0845238bda219a290c0b5255201447ba4389a94603f41c445198fa6141e0b588d889f71de453544f996461caa26cc6b32eb112ae3bc9504894f34b4787447b83b6164a0bac6ad0ef205d43964459ace6085a22ac7552539111e4079284888b121c7c7444382d605646a84409820e230a1f1c11703110f7e2a4818887af3d347e243c985ba436a1c3c45708f50dbe3d787b710cd0d7e2c090aa86a71d54316434d84560f121a5c15d14fa1f44be143138cb2109c7fc42ef884e4fca174c75905d10b8611683c48593160c74242bd8c924eba157c427205d05de172817684a71a6c2c0905e845b1f447e5422b8fa216ea114c21129060832112c80f2db5086e21c80ab0eba0d22102c8532f5908063a292928343057421b94032f8505de16c901282e70b64803416b940227640b9816b149d05ce4ec8a012a8e282494883f7137105c6bf8839b11b505ae30a87ff2a65059e3ab8cd4822b2164a21410f8c9250e207bc6490d1903ce39c96de81d71a8435140e785c24052071c42f1e1903063ec9616817f10942138b7081771cac398836d2f7502e61b587c4816f357c1fc8c28810f085ca538f7a8103538cada4069824e5b02032c6510b79018e3b184fb0f1901363ff804c80bf1144036404d802a011e2248f06808753dc013d48b110100463058b7c801f235c191400d905e4c02004c04d034209e403284cb004e05b402384d101c6064403d84cf098a00241a580bf01825364b9d86d50dda1c0438286e50dd60f249cf82b5029e010c0078069001a022419a83312816268c279845510fa004402f85c50faa129a02fc05f242a0d648f8405f869a0d4c8ff4011818202ec008805f24220d348fe4011920e241495c891f267650f42ac400d809a09e40d0804701c61314004834b29b25cec37686e50dd61c0415a814f004e05b4021806909a2064403d84cf0e0a003c9cf830f07921b5406080bf24c2132c006801100c6492c91d908f0e2a017a031c063022a4cec79188932462421443b93f480c7461c8be825320b1004606080bf06b20d4c0318081010e17140084087a2de0e1c8b14081822a4cec7918893112a21dc45a8ff3070e41d49fa91f680c7018c99d889b112a242c45a805f1fe60e1c8fe40698a5e547a031d173070e45a202fc8972f5e48ca008cf3f02ed003e1e486d5018202fc0d0951f0a5e017c1ac835300220e1c9079219001e45c202fd19124b6003c9244011a406459c8fd800f822a3c8a006c0e300120d2ca6c973b04f2013438082b5008e0ef40328c6c801309e400492f70e0a49fc00780e3008e09e4026800925ee1c0415a814f0286055c9cf86eb0dca1c1438386d5263a0f241eb83df099e498400686570d2a1314013816d2b5608ac0c884d109960684032951f045a14bc03089a308aa017ca0584f307c605dc449889b121e242c3d28011247a148c916894723f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f2254c61b0b6e186c83f8a7883b312a4ad481d92e9a03827f6c2a702a6243218fcfed20920c7c8a24c0ba11e302a73ec69f09ae3cca615c811101a30aa6c9d0c71b15363673e8e289b031ecc3f687e91b1a364c6c040d5ad320352036c44d00d9364eb678da299771fa46c94ca7a1b22e9a5cad0eb1ae12dae5ca8b6b084e329a5cac42d084a2e52599c42d197507c60f88b329e07160c78151179aba17c46ac5115884a36da886c3c12217125424189209f13200425b86010b0e3e24afa5109ad0618f4a9b5107886e4fb41e381591241440e21b9102a20b090411e85dea207248422183c0a1db35542128c8e9f432a743228af49b4b2e043228d6694332864623864116a532661fd8b80992f369464b87391931369639e87471b4938ce7d096bf1c65425e1df83c11e2e07d2847c3f9183935e6b958bd6970b423c6bc86471709423e322864317053dee84b8645211d3a0e6fa8647174d2f0e5e18f7b1d054336866982918a53cce1cb8f329b271fac3f68d92a1d70fec57f4eb78c7218fc75b5063a0c60d02873c2a5118143862c588c4a1bf0e5c17581cf081d35d63ae862c97a3437c6ba4bbba1c22eec31c8bd0a1c3191c31d8e56a1bf0fec58149c38c9e270a07fc0ff2d1143761fd8c0c9af7191c31d8d7aa1b310b465c50d78fc21d6493650d5997e10946df442b8c8a10aa867c7b70b394336322863d16b543262168be89e270e5c7894b4d884e10945a650c78c6e3662862c3c1105e46da861c77710a21ffc32490550c2e06ca860c049042d0aee22882baa17f4b3c85ed81f2de942ee3bf84e8a107538c8414ff38ffe1124217972d29c63fca85cc82502c50cee3ad87e1091e49b419d906ca16f108c60e50b580a2015410b50a5940a19a458a4b7b96a230740e78c3696ef2dec5bb86411a75428e3ff8f27108e0dc41f750a18f9e232a7d5c1811f551dde22787772e11427e3328692a13323042da4e899bf61d2465f4e3d9c7a1cec6fd4b1faff23a242fe8b1e837706ec3465097988a191c5aa508f8c862d4a846c1af262d422e08c92c6a10b1aa43558fbca0cf1f1c3e787cd0fc2232c08b818901b608f4833508385960d8c1a050298196037c2be4fd79fae40a283dc8a5118941deb208d1a942f1f843538a16a0eb54f43418ab0a0d3538c684872c996b32d42168ba2a0cf1aac16581a8a0cb183cc0e4dc785963424a2549099b8e17c46e541b5921206d2831d6890689418646286a91245417e2b9856101c1417606680dd04cd416696b8824a0ab1ffc228866b1091414e65c84251b71414665d84251b7510ae21581392155413e1cc820725ae285a822c42d03f12cce59985f716312d865b08427085a3272821c033003e0aca820c2890e5d40fe46087d2830b0614121503d8c7a190c6234c01adfe300281cc451089e15962b2857901c140c6054851681ab03547415029989e17c4629502582fa0f92802c44f01c13fde78b859091e7007c4794ff387320fbc08f84a8883f0e8420f4fbd82be3ef27e9c64f093616dc2da848714f1126e3278589118229e424d85bc912b0e84ada841f912a107a7e8c6370c7a375237cc6f90bbd3f3e2218216977f608c1128bbe96f719145bd4fc984ba41927e3d39f1f213d7e7ac8d0d14093a8e08c81e4967320447af4b2996523a8c2fa8b38965317f42f88b28933709844cd4fc58cca2c527cdc7491f353ef60a580349d0b16047424a058c42214c5538563140922961d288a4962b214c58a4fb78e8208927cfc3a108665cbc224811f07dd3e763c2878301c129b63a08a6c9f070a340958f829f23456c9ed4f7b978619145ea4a29886a0e64b4988d9077d16362c68a289ef304640b14f77918211124d0c4e513413dce2fd8fd28fab194c3ea488787363baca2e81db110d17fe2ff941c9ecb21642b7864b0d2d3d8e39c97029ebf1094b704f578eaa4a227a6c81f0e59224e32588928efb193412e821103ce070a3bdc77b0efa0382789c2eb1e253d2e32c92de914759b422492ff11463d8c2544dd9812637627a2c5a929193cfe21b942a8ab321443b6874b0ab23c1a76cd5071db2457a79ac6711e8113e63b6874b1e423c1c9d587cb0f8e13e420c4f3385d657c218bc1cf0b0a0c5a789c4d70b0a073cb278630954f19ac5534d37886634da0fdd5071e2607ea798c405078508261048f0c862f0c5c52d45598ab21362794c1cf25e93c9ebde88469e4b255c4a49494940b28140704b15962a2112791c1cf0b0a2462781c1cf24dd3bee3fd86af0fa53b960ab94669db30904bab8452869b10d42dd834d0b16162415382a100693b0e32787e30fa64e142d385149d571bac37097de9ce7212c11993f69c471fec3bc884c9c23033406e82628cdb19b407043d787ae3f2427a84fd1f8d357ea2293110cd6566a6a8c7fd0cda3d5a22cc45904291e5e1d0844915221e5a6a7c38b067d34de0a8865110a6097430b82170d2e34dc0324d0fa3323eea686c44f1e49340631a92c899a7221415b884c941b10e40558a0c8c5310e43144ca186820d1c636c0fd071530fe08f89a6962f08e4bc6450d92420f02114c651267e40a40a8861704ba019434b869100a61434abf82288e3307847968f17121905ae0b587188bc705ac2f14b1582d632822abc16b0aad2b560b58c6c813305ac04c4a9582d63b92544c16b25f5) (ReplayFast.packedGroup 6 0x28564ac893d206653dcaaa8471051a44c2509d1e90552284c77787cf073e4602509c12b148e45fa42ec80d12d6608cb3e481796a22eb4b5e8ba8874f1a744068959130a53dc2bf91b4827b0e9c17b841d027a3cb2032cad900ca0974326825f029e10dc10894a70c42070a0e0c14f0c9a097421b82170c4233940e090d70091104e411843304510b863938a1505420b82032c3f918720fe403281b5101a1fb456c8807101226444ac8929082645f440b8c3305ae1cf417e8ce517d1205e40687ed100e205c16b873911e9205eb418e05086e21741e344138fda01940da8809132224a41fc880d100e30cc209881706fa527c0958a12902f205c00a916e9427339417e44138fda01940da8809132225b44ac8ad91426455caaa8413051a27ec84f4a138fda01940da88091322284c7d68e12942701941fc8c33103210843f681b510122644494898f07ea20343eb915701e6284a88ad115196d33968f482a919ca3bbc3e79181873a23fc5e2517f8e16382c61987012d7a381a8bec12b029e0fd468d949f1a393eb66f78fad1bfd019692f8064a2f35754ba3847112b224f4a7b917c80cb2b640a887ed1012264449e917900ca11c4c10917d94ce470c819cdf51c52384c8198e1ea2f3186c56c5157900e23d207bc8530c922ff4986848d0ad2162407b8e770d2e26ac9558516954711dc0214aa1954617c455051558552124c8904f739a023f047b94c7f80aa561a63bcc770e7e31fa79fc1a122ad28465088f3e95b345548bc8ad8a2f70a3415495551add45e68aa8403181945ce49083bea2e31a949d046f58dea179a8b7cc3918662fa460e916d884a0b5a8b5c21b081218a20d0c1a113e6122c49242af96a230741578c32a2d30d1cb268348a28f20343eb8b511872451c5f45167891624828b1d31d06d256a28adcfbb126a1c6a8abcf3f02ba068402c93fea2ab0fe4b185151adae54e41488c849427347468c8a131a35343e687821aa29f35b46b38d710fd20b5a8a6d2d72cbd416682c8162a2974adc7a051498e7a0b5a86fccb11c16381c6028db09eaf21447ab4f2b995e10946d74d7b8c0e35ea0b3c85102cd38763268fc89af7340406990ea9743387486f8db6970f21441a9466f9e561e9a336c66f0cd9104e39c841297070e3c1df46db8e7a1cec6484413ac721a74c10828d08e2104a1abcba11cbd0b061ab86da821f15a4a32882328320b0408742259af62e0c1128b86a28f1cf4bfd512790a2465a64ccc9915394216a318a33210a5572890c43527d228dc5e287cf13a5439eae98e289cdb1f44736509fa24e57a27e4c7fd2241270e3aa89c29f8b214c84f48879f82221a553c853154d345630b8fc89a031ff47e248a3909e228a3cfc5f70f3d21ee329887a928b21644a245c98be217223ddc4290f7511ae2a0846a923f17c46804667923e27cc87344558ade1152008c667002111862308d14a28b1ff49d65055901a349a45bc85320a910463eb88b68173104405c431d8b120c728a1c63d28913fe64088ff89e6f17dc9394f1f9e3e1cb2797c8111e5d28d621a8a34818f02840634ef98e8a3cda3d4c7a91df10b5e31e82d694031f9450042078732081a3b4c7372c2513de13d973c8837036c20d409789ee025a235c46b0ed126361ad898c90bf1d4442f400586ba0012654c39926252e5e321934c97231d249a4488fb02a223a522d1e9148928de8f48a3692a75e0c4a94925924a441a209c62908261a2a5b2c057278d13765b2842709b92d965c8842516c92db65b6842d084a2e5a5b6cca9084e2db2463d63912be1ecc4635141996210946d8513f81e644ea7aacb81085a323a659cf5517492e86659842d174103ce34e80f2a27b35542138b809c572a742138ae89c2f56546d94dbd9c563824a4f8e16923f27cc48f40f38b025c2c0794cbd997a10946de513b996210b45cf5139973a10b46575137a26a1e2cacb51359b5e109c5ce51339b7a109c5d5503f95f618f457a4fd188c6128602b84a09d0f1fec7434801900212dc2c386010f413c0650a9464942328440d04e878d5e40fa5e3ce870c822f1a75cc85d13f536663e8831d1cd92e265c4863b1b3139b61ce8fbd1e0224826e5d4df1b963ae41758fd09b9739b41758dc90c6a372a6c3cd871b2f18f46cb4f7390a6181c21f4e6d9cda3a1a7a1c853087d35266a48af49cbf37fc8178ba091df113422588ee9b9b113483e8f42844308846ff4aef90221ebc3db880d172e37347b98aee9af35cac6bc86471cbd285624a84831f7a2304bd349cd939a190450a51318b7a20bc1e3512d8c66295c2da85bd0b123ef25f3cc07084630b25a6cb4d169e10b45f3512b97f210a45f4406990561f4c4128068a2535c746925127802a01725c9d127172610b46525127884a109c5b44e759cea36e281ec01520a52e6681e8b99084a2dba81ec427085a32aa73ac427174d056e0ad8e749a9317dcbd04c53a07a314c31f8c449a7b352431e8d3ca24b1624462503782ae40da873c15d06965f0c15690e6a243181c7e2511f873e23fa7eac6011fa93e8e7d18c40a23b0e3c940511ba5a61f4a5abd54916ad390e31d8e429c8f391c5e386431771391e32286471c8d446609c8a469a8317dc2f68d409b3f367c3208b88a1d74f74a1d9266a1b3072408b81c6a18f1804a37507f9f7a0f02824c49500aa)) (q (ReplayFast.packedGroup 6 0x440189310853b07f456c804304be096c38597b906b1096e0fe8ad900ca010c12f824d0fda11ec2ca860b0c961df4157825b147e340212dc64b15b2182c5b08e3304b620b441185690d2e1a34130866304ae0a74056801f09e10abe5168d0084b70abc34e880d0fae2b3c9ab828d04b644741df477d80861654325806515b2182c12f8fc11a0116560fe8e3315b20194021825f049a20343f68b9f08f62b64032804304be09340fe8e330fda10bc1cd83f9077e0a3440383db11ea30cc61c90c92b0111ee12f806515b2053c21b847b0c165e6c3be447b84be010c56c81fd1c660d66032824d101a1fb400a8b9e83fb2b64032804304be005c0fe82eda3d20aa41768153028628dc244917285db0aa43ae83c505da1f3cbc542ed855247a41e28a390f9e571a0fec0650086097c3ae80170fca49b40fe42af8c8a25d212dc5830b2a36d45d18427081907f656c80650086097c0fe824d0fda0fe44038c33170623d439c880d101258e44c8828d256e0aba126c64f24ed07f600b8653029e5dc40fe82a905d907f640387bf25de1fb41fc88f513f630e4619828d0bee58e204fc25b013d01b60558653002e1d543fe85bf09b64dd44b9806d0006093438f905f26c242d423d827b22b5010e56c806503fa0d6412f8343254e182c3fe866510a62c544178043118605fe3fe87e50bc205fcb118f4107364b6a40bc73b177d143642c860b0cca14342ba8b7c8a1b1ff433288b51e810d6612f917d0087201c1fc88f518620d641fc8c3300ca07f423b92670ec2010c61b4501a82a177a1fad47502563be21a1c60b0c9a0d0a1cac6470c722e8a1acc1fd097601920fec50d06b2329c40b9743072a34c456c806506b232cc0fe8ba5196e203440387d7103654dc47692ed174107f6ba185e9101a1f5c1fa881b131622c448b81fd02ae49dca37882f254e44320fed74316e63464642809303fa11c4249840d1a4507f62f4946f0256347c0fe84d70cf61402659cb612bd232cc2fb92ed227532d63f68b9e994f17dc89f4881a28217dc88a4817902e097c1ca8065002e0d6440687ed0fae34c444083f922fa075439c869d081a2b3c4c4828d077e0e3c4b88595186522062f48ad9100e055c440946f08e2103447a481784be0e541ac8ad9102e0fe45dbcc33170717dc61c4817900e0f6c9768d9a872b0d641ca85f70a1b0fe461c439595b20194977913e86b3019440687ed15b20e545c19743176e34c412f850d26ae1f843f6842122722d8489d88091f820e6c4c88997125224f44b18ca7078a0d64095815302861d4c2cf89a32ed6205a653cb610736108496381cb2ab632d2286c25f176e2e0c1ca806515b218140ab927728de20bc953848b093e14325dbcb832e86019440687ed15b200549778b9f87f245ba1d3d357074e39125c1cad9072a097c4408b831a621fb43eb8809173e26425c1c39515b2097c509c2a913f50e9e3eb896b05ae190c6f9424d849a236cbf580e0872b20343f68ad904be0e9c71983951c5237d431f9357207a329a1cac7ed142634c41ca913916c232ccb1c879f051a44ec0ab890c94271fb47b79638874f1fb45098d31072a284c032825f15b2201c47a87ed10122644b1c828d074e4adc89b43a78c0a0e9a509c25f0fda455c404899112b23ae456c485d80f2016a1cac80d0fae20249ab899110ba2eda0e0c25d029e10dc10894a7038106e62b48853064a4c7c0dc83950a2d1efe12e87be92df16f441783c49103055c50943a7886a1f5c0ab8b83074d0d667e0890d0256054c0a185a313465882176c759086e0efc3e7839f073a1b4c244849d00690b86a168881284a0d6417640b98f9642b405c8846842f192430b815713e6097421b821704220b84024896e8933126415282ad02d52cce4f98157063a39b4a4e4a798eb21884380848f261215a4774801310c6134a1abcd411a7217c469d40f382a210c4a7d813d14f1019640687ed15b2201c3eb806501e60d5c72f825f1f960fe4620837d07b630cc39b86450bda20249ab8991173e43224bac6371745205e40b97b9101a44c4817897521925af4599517d855247a421a9535077e121424b89209f972b6430b864902ae284c7e5953b0b7a1f442c58499254e23141e151319c16381cb5e8c32a06728ccc02849b2fad397e3858357900e23d41fc903304be01943f688070fae397c89f91310d3a1ce44068357130a1604210842f1ee240bc5c7513f87f230ca72fc8070fae10d46199131130b1ce44068959130a55542c0828d1cbe4adc70b513193222024890c5ed06f9261634e880d12b22614aaa90e1871e577a847c01309a50e5696184d284430e54110503384be03cc3f68ad9100e1f5c30b864902ae16dc2de857f0fa211c41e084351c6640cc1cb8fad11e940ce976908e9f5b203434e932e973f24a421a91e9055254d495b83bf078e11c41cf839d0256054c01a85a309122e7cacb98231bd9291624c9085063a4384ab54a13948a47a415491211dde54ec24f892081e7019456c825f0fda0fe40798a15178206d44048991228e265c4b189911252201c509837c942b055c30d849322aa4bb409285b92a5644c44e790e081e72b6450a81b51782201c1be8809131e264440687d701e638cc4b58421227e329a079c80d100e1f5c21a88f501e630ca50ac1570c36049450a89912da5) (q (ReplayFast.packedGroup 6 0x5bd258ec0d129b12c3e490907e9513500c2dc4a458c9e147251cc4e701c10afe1a782be9463561c16dc72d0e5e023c28340e781ce551480582db23b9039e8f380e723a928b602b90b8942b145c32a496980aa4ab43e98a890d520aca48bc2d905ba25a246ac8d505ca245a509ca1305b20b748104a13a02a0b948f349cd99764d5a4a0cb1d167a2cbc4a08b0e930b00c400f81628b47264449489930b46137626e898892eb0ca4697412181be04824b9c2e505c60b748e84027804e55524b4d01d20461c5c80c4917a3be45dc8f148d5a01a4042463c05700b20f1a43cce7902de363a40ccc4d09ae31ba36dc1330db5205e1758cdc8f7f191431b8bd28f535ec43ca46eda93e16043ed87f3072e1bb239ec3bf0782015494f41f3884e07ca36dc6451022109c85545fb9cfe0bb4b4d4599aa6a0aa45b283c685833da47874063a852018c3b182c08b2b15d442c93931cee4fc2190c665064115c64d1891129f913c69ce84f1255638447d445399d6e395431a8e5c84af206440b8e431761083e32588591eca15bc12b8e77041d06e657c85f51c1d043e70785ed1c0103de429848d021e4c3407b8bfd24ea06e20d9c64b116e1ffc4fb877703650fd61fa86470c722d9a1facb630c76331a1cac3951be218ec5ce434396b218dc5aa410f891a043a12bc56f04ae4bf2191cb5b0c7631a218ec7e90fd63852112c7a926ad085e6f984771c0507063f585f126ad05fe27a84fd210d05a66a485fd0bf6380a021d0b717f100860218d73042e097c0e0802102d22b648be860b10a63dcc9ee8665105e05fc4618fc12649085e56c81c1068605a20e0c217004205a40218ad904be08940e08b8514f20bb45c24225842e203402181c11b5608947aa86db0a71089612f917d0041070612f802102d22b6432681c0842f00840b48ad904be055c52c4067ab86262a010c16904be008456c80670086085c1a18da480cf2b6402181690042097c10b8da515b2010c0b4802104be085c6c9825f086e05a456c8dab00cd085e319881510321f5c30b81570b7a11c410b8b8929ee256c0928224842f40dc518821684574c7c05685710d2d079e1b888468043010c6b7816915b20084305825f0646079c3eb8739101a262c4ae822b00860c720f3c16915b20084305825f0456079c191c64b1ee5079e0b4804315b210846b38d6503ce44f41fa85831ad5079e305825d0c9a053c0e1821128ea079a010c80711ea0c8c12f8dab045620340218739004214e69ab8d670bda35a2010cdab02d2010c56c87d7084200846b38d69130a59a2191c0431ade010c4b9825f1b5608ac0b4880d15b21f5c191898b12ba0c72191c42100ce44f46b394751ad2359409585811df1019e12e864d029e27ec108828d294e019cb1c40218f7e0084876431d9aca5fd46b3422b82d22b6412f81572d721f441e08421100e08ac47a416980862b64403816906460c746c3877d05f90c760b4804315b2165418e853914290c761918043063a365c48b431d8b2a0c8c0b4804315b209340ab8dab063a2ccc6cf89cd2c7239b42cc4595864605a40218ad9100e4424a9b864114ce2e02191c16900862b6412f88790efa28542ca8ad902d2097c43c82ed0086284c3ac880d0fae35b4647873d13163cdc9ab88d508e21ecc3f490ab1ae204ac35286fd28ea1b4c6068fa31aaa0a341bc832285db10d41764879808620343eb88c7192e21e44c4895b22ae55540218c8f052230322cac595122f010c6b348c7808635b456c804302d2097c2ca88c71ace10d42fb8d6f101a1ce45679357051a1ecc1e3812b2155231e6b38d6d0bee35bc48b913d256e51d4146917b0256231a48bc4350156053c32994a5293a0854a3a82552959165612f859502d121e64ba8f548db71cf464741698086245c0218969142a010c43c8a2d101a05a436d93570fd2010c3808d7082d3010c43c8969145a097c4068435055254d41e38471025628e46c481691af928e6a9a8471008620346b28d670e763cda516c87900862b6412f8a1394263d54a2f913c9427284c4ba4a159ada17dc6b3496995b221e412f81a1142921e60218879122f5d8cb9a4879808621e451648b59b024d5a43cc04315b2245c45a8a39100e4bb443c89688457055c567840d051a11c4bbe83c3105e08aa4b4c80d0fae25cc4c589691aca35bc6478d5514b635aa43cc4352efa21e447a4a39945a4bb489e4a2d9ada35946b78a0b8f3e359a45ac043116a2b624bac01521d922d66b288b51add25ce39c873b1afd245e0218d0707fe303245acd6d0f3e359c9778d691b5617c48bc47b9978e18f43228bd68efb28cc0ab8a448d7f182c680459595b214e60ab812488f70224505435987160d121a3c61b09261b4c3e685b8855f1afc3dc85a0853b17dca5d4043808657f212dc5ed0f1507f62c0914280cb023404483468087010c032880d15b2097c12681fd04b60a74bdc8cb50c16192c1fc89dd1a010a7614e81fd15b20194021825f049a1fb428683f918662e0c40491471321096e14e804304b607f456c806504be093421782af21ae5ee440687ed100e0fe41ed8c391866432416b42af95b2097c14e81fd00ca010c126880d0fda201c07183f907b630e46198be92192452214ec25b04be010c0328ad90ca6053c21b979b053a182c12e821103ce14e4984856909e2) (ReplayFast.packedGroup 6 0x24c1ea4a398e921d0c738420387362434a2e82031e2120d6273877f0e5520ce42f804f1e21090e4198835106e1cac1218a389c8f1d4464b87310e5a007c85d4e45908e2ece9e488448a2b5954027899d015a1454066962e84af1f5c9ab88091c8e2ecc4c8899304ad1ece3d989a487ab073c1ea4e438fca33a4bc04e319e7a1a4a710c3951399382623195648177214c3e887cb0176117c27497b701ba3d0241ec83d2eb21caa593c4e92f6e2c9a6d7c7e5105e413a6bcc15f1eee3ef229cce091d0635e46d785389103161c30281571bc5140e0228e6519b2140c4408b308a0739942818e099c124d5a598cb35166207c2707c57524a11ee65b087b91c131ec43f489a11c6137ee3ff8f9725ae3e426c9c7d7134a4d5c3d9c92f0f661fa46c94df38d6e582a65bc507196e00d20ddc1bb2bed2a263a588510eda2a243e087a70f8e523c9c3456190a21db42b785611be24e1c3e38f072fd221126f8d4cb259e036c33893aa95131f0479e8a889bc75d4c9804cfb8296057c3f2803508c633ea6edc8b70cca501a6ebc5071b6a1f4c01992a49b6b141c01a95170e561cc43c08304890f20b42439517148a2674a0c4a879b6a2a1c9ab87eb0fd23a9a6eac31d26ad37266da9053150e4d5c3f48e309b6b36d43d887af0fd241444d04db5901253b44c889591b69370e3d889a09b6b435482994c520a11b7634d86dc9b5f1fa4b1c4dab8f6642aa6cfc42f1ff5365e4ce85149b272f042cf8e06916b437c704443f977e1f9421f8c9d2b7222d26c4d08f0a290e9e1d389909b0f1ab43bc87fb24fa05d43968f472eb5326665c8b611782361a484c9090bda17dc6e84a07a942154420783112909080640788110f5e2a1c6e48dc30402375233bcb61177e32ec5da87d70a9220444b58991036a20222a4cdbb1b6236cc6d78db9140e36da0dccb6119325be465c93c3193a1f5c4e689891b1217a40ad930d17fa06e45ca857f02561a6c2a48ff91e5e19dc6b64d899b6607046db4d87a6ae1fa43f68d70993b203c4088db4972336dc6d78b9119391566428876d0ffa15623e0c8510eda15662ac8844887f214c010842121aa2d8482991411586193479587c10bd210fc0384cbfa22a414c8a0879f1e552b0e3a7926c83b3031c0ec4abf95863fd455f462d885e3f040af8fbd0e9e18b265cccb90e861d1c71a4cb9997e1cfc65c4d8190b215d43098649046110b62168cc09afb35141838f2c81d33ffc8d691cf234646fc07480049a93107467e8f2c981f2c146078bae9a831d542b5848d2cdd0c1e06d830719f92d1e71f933919810b265a382c919fd34ee71d8dfd08ee585a69cc057009e324a595cb2b24d1016e054805a99fb105c11c841c9657565c5958e74974b2e94682873f19f934be327937e994b32946604b418fca3cc2531c621105e208c5314697898e1a5a118ce7704c61a5a0c6c82f1046062c7ad818d0062037411895e509d12b1e0af8b4093d727ac5638ac89a3f04249d14cfb82be4262678c699134133a624f916699bf4a8c3494cdb9bca0bac67e480b88d24ad476840b1816211623fbc80b0fed335e1cf845912425b04058c0b1199f03249884ca5884a370240bce97102e373a5a4cb49194a3b72665c6b3196f3c745e14503a07a450465e85031e5532d613081c696fb41f45be4cb3a56238da656ce8b1d3215447244cabab2e17b470b4ca79c2a17b47034ca58e7e1d147384c97b0260d02578c73f0e8a37ea3dfc7bf1d0218ec5e4422d8c2e055c1164a898f8e2bc2463cf750e9a24d405d45b787821f3c3e587d10fca16dc544882b118e02ea649c5690e9e4a7258cc7d90fb62c62216c42d175d0afe8a991a321d20afc8d64c0f849238ba5eec7470e7e32fa5ebc1eb21512a7e31e8a9e96931d0439f8e68968323047804b3d8e8e2cc634d89a096571f0489a422d845a0f02490c39b12423c7459e49a18fb2596a316c487134218b2578c74b1c421caa565cb4915562cac5988af116822c4c18b8aca96535b748554b278efe212a542cb6d166e070459347dd96521f7225cc4b909a51f7654287dc96df1ff43bf965296d3203c4088ddc958f1d0c39f8ac7194a335c6748cf110522da24f5c9eb17412b265648b6f1956336c67a882919d92cf63e78bc312412a1e40788111bad2a1640788111bb51ee63dc8b3c94ff540c2fb8a871df22a12532ca6514ee2a2c2f58a7e978713949ec4b47968e3a4c2fc8ece96974f845a542c997c22d1c7498ec1085a0b223dccbc32c721ee25e3c4b50d5a52f25dfcbbf0e861d0439f8cca977f2efc67d87491ccd2efe3a28747199d2ec65f28e991d8e37ac5a588291da92e963a187471db90e4665d8c9310ce16041c88cde974717d42fe8e4c97431d0c3a38b3e93d71d0c3a38bdd1d96378c74788291d7927a62e783ea93bf277c4f489eb0a06278248bd10705420a9c88140bf817e32b45cd48d5922e235259ecb3d26ad2e7e3f682d6973b2e7c17182dd23a51f763ee8b9926ad179e5ce85e6863f3ee416e831e973f402416a9012973b06c42ee472990323202284c509068a1ca4b254b93a4ce14f4875458daa1e163401a4b898d5a4e825c2c7390e6e31e25c1c5b510561b4a5c0c015060656a25b3c6a520cd2d961fd8403181d2cf65b6963917252cce3a986ab0da5231e463808f08be2c3a597c369274a)))) (q (q (ReplayFast.packedGroup 6 0x26c2038c0710781249e4938de512762f7a464ca3919a21d04682476f8e921d0c58846318c6255544ab89490ede2bb45628b0b14b62cb23b7cba30bea33846e88a5b1d3518c675085f5166d0c5e7528de11d763b4c5ed83171cc5158672d8e9f1d923ad46ef856117a9068e1bc81a28ac3073c2c284d70c61129e253919c893312642b0874919c633b49318cf48e4f2d344e68677901e204461244998e861d0424c8abc8ac3398472b92631c9d12663a1874116c633146488cc9193e3ca466341298e861d045f54071905a208c41783c300e204a42b08455031b1f943b6818d1e2e410c24c856b0c571e9c46494cd0a3e016416d418d8eda1f9415286a72dea063441a8df08ac31154210828d0cee18ac2b04677978214fc4f58a87130518ae6658385178214fc31395a3105e208c41682a5065e004c5a0862b1426134c2a68c43197620244cc895121ba41d2315d3b10081158629f862704ca208cb4e89830cee0ab419784f70062079481a83da89ef42f4bac84f70f5a212a094c82f104620b4094856108a916ee15282ad092605aa2b0c4f10fca1db424c8d410ad623243d344998f822a243e3876e825320bc278849902521152278d53b2085126624c8710825304a4388419b8c820702094c82f10460a94156832f217a05ac27b8b2680e31154094882f0786410ca9d803103161aa44168ccb106a0cbca9280130e1620bc411898300e213442678ea680e3108427884cd03363e84575807117a227343a08af289e320bc41184211d4e17a464e8bd12d0a2e544e683f10e862d9455e420f841e1324278412982521156010898282530f0c3f281290d4e1ad4159805900a21c4422a8a88887f17a421f41298b760f0c411882d0fca1c9c09482b31e2e016402885910fa6324c00f4129878616ec3938129118906365448561270e1dc4a654129865e004c26a882f10462d047128ea70bd2063426881290afe1f246d690930d263e8432b8983197620244c8893d0c562be2753c4d32e5208c2712c5691e7904a64178823031a133409481e3045e4dba5a0c48f217e2c9a393c27b054a4e1c38845bb878620bc39387cd0f8e1a9c35a85bb1e2e2d02393c3c31c4a296415980590e4d38961e1882d003a00bc13d80f71d6d1bd63fd92670cca1bd2678c7e507861f4c1468cf090033e24400882f27d138160678e1c88cf1ab43bc83e12c5a119c2c84dbf975e109c6e04d8d90a61de4bf984ab040a0bd47534ba78fb235dc70d8e271c7e1fcc2c28fac83e72ebc5828d7703e63702594ce1f1c0a160c59448ada1ce2bf470f8ba71b7222b470248299c1636fc5818bad1c4a20a47164d2d901e42aa594d0531b1a42aa3c9c67d1a5a1e4a575c80f10222baa590cfc1121a3c240a3844317020c0c41c82da943756ec39c95dc927326a429f89a5165224e46c78b211cf23a2c50d8e8090f31f6c7a88879164139f65b489a9165139b63298437073e248405384589be72e6c31d8ddc85771ffc15d4d99930a3d246f94a8b87c60faa0f3c39d1b32079c73e49458eaa13c422a876d2e1e25140564a839cda370253bc73f1c811efe3df89d514ee289c5418401151539b64e08e6d175d187e5b4861e9d9b182c7804ead9c121b4a5f0cbe11d5e3b04b8b8ece97bf2f7c75f8ead2e2e3b32795cb6908222e945b0861f9316257430f4f1d97922f3ca4f8bda9ce739e474097171d15187e720861f1c6d0616070866d08a20612164c411174a2d845b487bf176238dc16497c1131108ae34d8e3a81ef184c5fe88530c96123430980f70456324a06ecac301b921de4288e8310ee2eca58dce1116352d1eb758b4696372c6c3c38e729e03192c7a141f383e6389a770d5230f0d3b5e326843707825b043e5839f1abd0b4620e82d1082d2a5e7348edb1dae2a5cb084edf8ac6134a76ec6010b0e57d42dc882f22193b5630095f5105e16de9fe85b69cd7379c5f08eaf1d8236a47358f1319fd2ece428876d17663c1a765cead1d22527c7664ebd872e20723d5ce6516c239a476d8de517be3afc54b81cf09ae1eaa66dc62121492a5e66d8eda8e6741743994a619d5e3a4c2f58ece8e631cc43958781299508fe3ff83e9047e21224feca9713aa289c4fe8a6120962a0a2ccc4350b31117e85e845f0f453ae606480cd1e693ade16d90bb0e61037642980dc96df2dbc3bf8f4c88371ff420d8b6f01c13ace2c7914c9a77104469d8e409cfb000499289d5144e01fc50e4e7196d233046bb8e3b1bfa38346e082211c4e38fc3f887db1cf91b0e36193d30d363b7a399d2951ced0b4620a883f0e65079e1688f7d03cd37662168cc1175e35dc6fe8e1b1b820e547138f131c7d36b63438e7697cb0994b74842d1bb12eee7708e711b5a3acc6828be517763b1c7898dea9d4f19ac2294e8f902220346f44b479c8238dc5a38e3a9d07221415b88469cef3d04119884881bb43ac9ee866501ba4ee21eac3d5198139b67138e0d080238ba733c851292537666ec8cc083db0c1496780db01be1e040f64cd7aee2335a69dce371a76383272fc305259e1c9406d8e5d81be07b2459c8b30f5a211a6eccbaf1bfa303c6ec401f803e1f1c41e8e4d10fe1cb472aca2b1095393600f801d0f021dfc18284e90e6108eebce88488473078c11c823b109128ae967836b08a600cc51543d59bfa2ebc6bb8dc11c4e) (q (ReplayFast.packedGroup 6 0x15144418727224230ca2a2c883025102ee3f2807109ee1f3c3a680bb1ee9148ec0a8ce91ee913764938eca80c71f5c0228bc1101226444cb8993125225b44b188650a464d5c2d184dd17322dac5b68ff5148e018a291cceb1fea3a5224cceb11da617ac74b40bf919202fa1eacb4d18564d5a031c69f00c50b066198c390f3e30c2107c0211d1e38bc6bb8e3b1c36370470686ed1c7d06ee0c68e3e825304a45fa8749189501c60dd87e5041e01c416086c311f90b06385820e80e3083c0dd80710fca055c47e8b0b08a9083e0dd80710256083c160841119222e9454142c1841e06ec03882c102860f5424c80210bf60c4a24cd81519962314a3843d5841e06ec42581bb041e0e465b085448583083c0dd8b6100e204acbc986270a7e0b046608e4116d221e43a18938858301c410781bb0a7e2f045b0812b193a27345e887430721083e3888071041e0b048428a33054a35e2160c20f00e206ec2498157029604ac3f297db08aa1a9cc0a874d1eea1cc446282a509aa545c89687e7058223245f242c196c20b045e787dc85832a9c5e8420f80e2055c0af814b041e421451982a5196e1152107c0710b5216bc2f481bb0926055cbc98ea30fca5f6c22a86a70e9a3dd459787310fa60ef426a87e7106220dc1ea8b611012264449e820f0fba38844098b90841f205424c41bb8a4601c43f2820f02a606ec1de9587056609fc3468f0d270e13da0ddc071041e050c0a988530fca0efc417868d0aea188414c81bb24c219a416089f704122814283877085830b0427b420f8a4601c43f2820f077a425c15e868d0e961152107c52300e20efc416882f0f5a26143888999041e15d4429876d1a721e9c4a284c90b29266629187ad00e23d2438889850fca2a2422a47ad80e2057c07b83bf105a214c03887e50d1a11543e089af0eda2d8c3e487c7158e1cb4a32803313311a3638885238a4629e43d6452389ee1c2c03887ad0d1a0a340ab852315632cb462145238f5a01c4346874d02861f941de828d302a054c0ab8dd70fce04ac29188839cf61f5c1ed8fa3193a0fe41bc8f9b1ac9148e3f2874d275e18cc4418bed17e22fbc2c1852291071f5c3f2874d275e18cc1ed837d1f4632747d9888318651eb603887ad21ae0ef4a3884548f5b11543a686a710a601c43f2868d00aa0ef439882bd130a42e485e883d0f5a3952346c74d0d4e214c3f283bf1eea20bc23087d309921214263883d0d192abe0ad829114b7296c2fe85f11581296e56285f519c128ae51585fd0be22aba515cc610bea2ac24bdc63516b11b0e5858c98817b0a4405e86c292cf308452d8c508f6f522c52d4343868618ec3228c50817b569c05e432fa4c23d7499b42c1935e1d2c3b68b630a0e1cb40098a2b275615d4bdb84d2831f311462d87410f6d02feb7480bf1776063c34f8763031a326c67b82c119a1063e05f8e6a831b0de43b1878f12f225ec4b68967180a5af46b14101817e063a038c07107820f0c4168823105e04041978c1b082232540c68ba2993310445d1c0211d1e38345a08e371746330264ac28d192227047954c91993a497c64c4c1b8e2204943f288fd911a13da3bec021168d0cbe385810107860f0403888fd0efa0cbc55e41a39c82330471d8dc1034638fa55ecabd1c812f7e2f58da0865f10840108cbb065e13545e0925f1f46327440489cd13221d0c49e970697ab3abc2f58e92965b2cb45d74bcfa4be2e4640493571322204448a8b91171d2a9e3a18741195d1ede4049357132220443db89290b3a308247ec101078220bc03891b70842212c2a2c54519b2497c7d18c9d07f227343a18c8e8a8b1514425c8c9062515165b28cd90e4e04a47d141018782208c03881010e2215143f2801f0c4208222a2c07102021c4400f84f780423762080c70b0201063e2a28bf682030f0c1e08071109629e40808a59004239fc7384101855a23f453c8823065e605435395a3105e20b4b4e84f70c42298c0188835154e03840f2818f0f02070c0e296f502020f5247eca7914b2108464e837d1f460fe46b88d6717b23592425cb4100e229e41e183c1065e1354c0a86a700e2208c52c82ad105e20b421084f70c42298c0188835154e03840c7878103865bd447e884b0cae310c7bd87d7193a0df47d181290e4e269408789432e3d2e8e6bb8e3b1c3637041cb87f10d363254ad34b95990231d463d8b5f0c8210325b2cfd718ea319c2f58c5c96c71db43a593d50e561f1c43b4b418042310a59bc0211aee38ec72096bd1c7d2cb67068cc11b8237f472087db06f220447cd4b278bd63942588c69b1e952c2e3aa88510eda15ac3d3945326ca19c49d5836527ed22363a5876d0f821f1c9c3872b14564eac2a097590ce200cc06d83048a8b31bc5af863b1615007e42889af0e961db400f864b0ade1e9ca298325140a22342a294a2803f1db43a588510fca1f043e3801f270e561c2ba83c50ee21e9c5318382961731bc6408b5f18ce306c6178f1318992be65b48e271c6e310c6608d771c76386c6e08e410b0a1f641488ebc95db203c4088ca2957b33043a1831396d2389c7068baf1c36370471782210fb60c4a543c5eb179d28e644786d12ebd28c61bc82b9012641c24ccca2b164d01c64cc807093673c5c5184999811600ac00c8089018a033c00082cd04c64cdc84989b3063e) (ReplayFast.packedGroup 6 0xe1411c8c431c8233041bc8baf1b8238fc1db8e268a8b1a7415fc2911341068e15f81a31306055c0928dd8876f0bac0e79160857f008c0d187fb0ef21ab46c386fb096212f425a84c3265207b413d839d031625ba0d1c1a30041066e6388b5d0336318a0f3c4b50a823e64b1641a380461fec0d188770ed5068e01187790ff61ab46c386fb03461b541c284b1097a12d426184c5265207b413d802f073a07944b781e724be039a0f3c1572f260994a9e8a2b034e0afa0d1c021030f214c255866b0ff61de410286ad1b0e114c37d836b09622f1a06bcc4d18de31ec6408aa318b902de07788bb2d7901c62c181868047008c0108d7700e2008c1db80b710a2035c0108e2f034638dc0f38dc0834701c401183b7016e214406b81670c66068c1fdc2ed0b31068e0108dbf0e16068c1e7cdd31bd237946f08dcf1b8a16040b5c5eb172d035e0108e8f112638349728b412bfe1c2cb3c8e3701ae358c5c68d851b3a073cb0e97f481af05ac6fe80d7079e38ea06bc4770d3a379c6e98ddd05723f345cb80d712ae170446743cf872e1f6c34f8971127e389c7818bae876f01c41e781670c661d5c21a8f0b10a20d4c1db816b00463a3c8aa8dbf1c5e57fcb3c8e370fb20fec34e838f0a8a079c6ca96651b3915166f38d631ba637742c29164879f008c1db8071079e455462188f51b7e3a3cb7587d9143625ac4b28b36879f0edc4c18071086a08b2166c2cd2b465f621dbc02300410e4655085fd076d068e408816b08220e5c47a8e0d03460f3c23b874514c21a6c1c8932e879f2c9c73141a39022068c70643918b020df20d1cdfd08ee1d14b6788750b023aba087d66b1d2102de038917d0e21008e0118071086a043c0d1917d016e10445b481eb1c6e0f3c1c88b650a8a2a1c5ed4545879e16541cb893102d64b945e084270a8a25942b785a3115e2f522d1cecf1d4a1a6c15c92df0b821b7a2cacbdf1b2914d629a83c68adf3b044578ec68a8b05ac49e8be10d363dc46ca8d9d2e2e36821e7c16b25ca3a4c7458bc91b1e39e45888e80872305ac9728b6908222f046df8e0d14ee187c541898929e20a3435d812b079e25c20f5cb6908222f045cd8ddd1ba637946f08dcf1bd619642f5873f03de39f485481eb08e502de0388023021e068c8be8391016d0f6e48585168723497c47a8cbb178220244c883db0c5e3e8a0d1c10f004601c43a8843510a2059c3b6865509ee15ac1c840b7821e008c48487d7178201c40d1822b016e15241fc8d571ab635746ac8b7f0a8a35822a4c9090fae2f046108c27184a308c5a78c2d0a8b203c39f81ef03810f3e1c783c484570aa4a3841a38046043c038917d0a91043e08781a30fca01c421a8ac300461514115807109ee0f3a115ce0d1c6e05ac972841114ee35dc5b483971bfa11dc115932e8a8b043c6df802316d2068c20887e500e21d4421a93af0c662b0c6f38de51b9e3714291c4772d21043e65d81a30fca01c43a88435275e18cc56180232be62044291838f09ee151489e856f0b2a4d5c1be8fa3021e329c2c288ae8a8b151447a4523abe6204465d81a30fca01c43a88435275e18cc5618023079e148c89e856f0b2a4d5c1be85ed1acd16563a2873f1b0515be6d18d911b16369c5ec8d7e8a470f3caf987e500e21d4421a93af0c66008c2a28522879f0f3c0384545872e204465d83db07f2366c7d18221115e30f2291c1a311e913de3e787cb17660bd49c343cf8eda10d442987510aea0e463d3837f17661f1c9c38329077d068e3f28071086a2b0c15486a71c8e0be41548f7523d2447c15485c480470e441c7807103461f943a88435057a008c5b4816b1c5e370471b87d903ce36546ce8da9171a1614b8b869b25b9079e7138baf02d60df43ec85850cb208ac96f402387221f4403881a30fca1d4421a82bd03ce13dc29183cf07f2008c2fe85f1141e2b74885975e879f32ec6068c3707b6109c32081cf06fa17c42c2865926fa0f3c97345238a46445c011452387f2302a27bcc3907f235b21c8c39107f701c421a949b13050e4603881a30722079a1dcc74518910ede2fa8bca87231f943a88435057a0e446b6925f004744f465d8809132224f46b5880f0c6a273439f80231ad25c5c6aa402397162e1c011439187f2083e1fd83c102ae2ab20f3c07111ea068e21a82a90a460efa0b5c16b1b2a1fbc6d4416b8fe21fcc75740bb81762aca05fcc5912ce311205dcc5518d6287c5ae407180e21f2c05d816b017e068c3be885100421b0c39983530772079a0d1c0bf004205ac3f280710f960e7c429864b0346001c786856f04120ee41358dad10c6337c4c141a3817e02ec0108af88317055c4c1416b817e13da080c291001e370205fc0bb00e21c5438840bb80e202ec05f828d055a0404c0a8920817f1d643e795e0817702fc14680bb02031c2c01081a3188502ee05d80710e2a04041c88abc820301c438a87cf0e9a02fc1cf839d0e6227fcc0a80bb055a0eec1db8b61147216dc0b58265031617a426886332126260c5758dd502521dbc73d40bf817601c42a280bf073e0e743e781010256083a080c021078e20b452988ff0da502fe01087cf017e1d4c36989fd19d102fe0108101017e57fa2a2c39f073a1f3c3e587d10fca3dd424b88c6817713dc05d8071076e0a343f287150e9a0af49d78ab10c66))) (q (ReplayFast.packedGroup 6 0x11dc99741cf96ba2d6c5aa879f16a506e674b8e6f1a0604b63ed85512e950306060812d1c8103060608023025a36fc0dc80eb1d1e07cc50d8dc11aee2ebc6218e3f1c6e0e5c3ec81e72dd6151440d899f13163304476893b086a1d7430a823d1c1a389c0e7840f0e2e508a0f3c4bb03ce38320f9c023018206e4075812d1b7e2ebc71f8e371bfa191c2068acf08e211dc1468e0d1002161cbaf41e7a7ba3b34780843d0bd207ca0ddc379198106e638080c0825b0304011802101d71ab43bc978501bb1de41b497f31b0d03060968e41025a36fc075843500461f9406080dd030e5bac71b8dc11c7635dc3ec873f10221a6c3f8839725024f0c71385831c19061e8aa83fa818306e40968dfd0e822ebc3238d771c761fc462182b91b8220446df80eb086a008c3fe8e370d3634ec060862f1342161c2388965051a1b7c300975f27d2128c3d0412d9f4600840758023025a061c0dd822b193a4f0c0f383f9227a453a0f3c73f11e906ee0c3812d037234c464e81bb07f244f20ddc1370fae26244ad83f91ade35946b68d712942154414a41b9a2fa03aa0c3c12d004203ac21a8023181a30f461c8c1d16a21fb41cb86411022109c0c38c31045630ec39f80c1115e08e49ab84710afe17a47c7418793ba30e43a083f1047217f41078aad2efa0eec76e412d81d600843a887d7086a008c3f284bb10a6224c9d7917d0c6604b464e83f9227a35bc6b28d670a4635c209bc7410e7e37d2096c7d7186630f460e8b511862327461d84270a4504463a08c4881d703ac0108e4101d6008473f8c431c7606ec66040eb830e39040c3811116c2310c0dc81e709e65bac7178b6919820de46e08e3b1aee2ebc5268a511c4e0e5c3f881cf068638343ed8583080211cc4c49485250204dc096892b0cea03acab343438046061c11ec24d1305079e0c38111188606e41c28b612dd2370471d8e2f198235dc6fe881105720de42a894850fb23dfc5978e3683731d0c66041879f46061c0888b61004632740f396f9037204bc1fc914e83cf061c3a18e7a83731f5c4c4895b07f223d464795a71ae1061e0888187068606e450c418796c204445f48743181620443eb89891326061c0dc81e704731fb45db935683cf306425f94fe83730444011824d025e06e20c3cb6102222fa460588110046061c0978743181a30cc5cf8c38830f1f5c3a18c0b1022206c476898912b6303461e8c3916f630c461d8397140d04be2c387e50d4e6054721965f1eea0eec76a41118222390401188530ffa08e4933978f070a310c66083791c7637046bb8baf1c4e0ae40e7915c8223008c08881870a9a3e8caf988110fae499c3b084bb16c204bc0f3897c830f1ff442986651cee4f749dc84bb00223f14347864b087d04467d180232be62044933876109762d84097818703ce04440e84187804604bcaf988110fae1ff442986651cee499c3b084bb16c20d0c0c3864b13de1a4a0c3cb61004604bc3eb95f3102212ec1a1898913261d3435393dd10a619949dc823d0ffa39dc9338e4d030e181c2609104830f03243f280110d1e4cdc85c85e9212653fc55a412f90a619943fe8e7707e62a9a011c023030e10d4097950722be21443b981670482114c170c75701960dfc1b59063068a143c3d3429585be52120f5ce0d1c6e38bc6fe8e1b0b0217acb6741cd97c63ac476285b71da505ae9728ec51d3a3aec740816b1cb104be01183b7039a04bc72087011c6e1cfc189418b8e0207aa097c3b71b7e0edc01181870752073414a915511ea2da4b758435025e35d43278e3f159e1034146847120b6062c1a64295876e008c0c383a922aa286c5b481cd2dd610d46b18dd31bd237746f287f30b0a1f6434e8acf21c24a020e6c3b71b7e0a541db92e50046061c42988930b821c0418781cd05c23a3c09741cd8ace3a3cb4d8c2f173637a45128ddd1b8a07346f242e180461c041db8e36852b0edc6df8023030e0edc42988930b82455471b969b061e0a540c38853112611d4170412f825e35da23ac47517a618e45de44758c8e18ec72c412f872e1f646fe8baf1c3638fc71387f30d3a073c2c2812e85c31f6401181870b82214c44982e11b2a35cc5c68d9d1e463612170c023030e17041cb82e10fe6386a170ce8f0fb238fc713869d2502161470d42959d1e5a6c6178b9b1ba637a45128ddd1be637142c281cd89ae1f644cf8acf081a24644a4829508ea073417043b78042168c25881b500461fec0c385a30ea21ab43bc872d05ea1c041b495c90df612f4a0885e50b8a130c26284b10ade3e8c1db8e750a92109c5a8456f86d2284a1dbcbc111ea1cfc2b783b68b8b0e2c1968eff1d71168e0c385a30045170642988930ff61f9435687510ef212aca088205032e1794a8f45a39b1a0082258c187004600841d4c7fb0d5a1d4480b877928221cb447083690df6130c2588fbd17fa17920f3c34307f236920d1c7790d5a079a0c3c0230e0a068c01181870752168c5b08e7f168233044e08e8f1c7e15143808e368b6f19647fc45a38346008c3fd87e50d5a1de46c385958df612c425a86ad0ff64ca40f682ff2f7600bc2c843a9870a1fec01086ad0ef2361c37d83a9098a130c2b7c1b514250ede1be87eb26ae204460543a996ca2f041d4870119710ea65b08c9d07520df20c3c0230ff6214c0c38e830042) (q (ReplayFast.packedGroup 6 0x35240c681530286079c7e087e50e961db41818507022a00d4395936528a623e4a8b8f2d083221047734295a0ba4a52115c39b085e1f94ab18e6704564b1c13d81f9860e1c6208ac76d0e9604520f3c18d00020e6c217838504863524bed836903ce07e4621424da56e00020fccbaf1bfa38ec7208d77146233020f3c15703f20df47d183f91aca35ac7aa8d7103ce359a121d475000102de0108e3b016e3902115c39b085e107467e871883f32d4461b8c35186230f46198c412192079e4078bd8816f38fc6bb80b703a337f471f84d71c4d0636000839b085e51d46a4818d034600041cd92b7085e51d46a480550e16561a0c6c00128ea0e6c2178d49031a068e17d8454831b000495b839b085e51d46a4827b00aa1f94ac38d7d0d4e063485c888f0fa5063600092b7073610bca3a8d4904f635f402a95870e9a1f940c681a30caa3de441888370831068e0c68001085e51d416681a313065e4cb038265070a54f451591ad23464e9c87441a380024adc1cd842f28ea352413d8fc11f7a063413280552b0e1f9c6be83010d4e1d341c280b52f2604ac3f285e9099a16bc2688831021a090c0e589831012581c4c888ab143254f45a890c903f10636000839b085e51d46a492b700aa561c3f3827b1afa0c04353874d02563f043f282bd275e26147bc8633107a1064226883f0ac651642748e110d1e17a44c18071ac0e30cc0388866825b4ab49fd40eb9e725b0206ec7810efe0382060c7b7017902e67408e991d2639246898e9680471fec3bc84ab108e068cbf4401fad82330c028834a8003000401188511eae02e400f91970182008438282e1008a104471d8e271b8235dc6fe8e371c1a1a6c2c187f1072e079a060c001086e01fc0a7801f004613dc1e0401f817200040118f5700fe007c01080c10ff6541c0c686572e323b649778e371c4e37046fe8e0d198238fc2c184d70aa50306000801f0042008c7ab9749008a02e406084111c6e38ec7138dc11aee37f47068cc11c7e1a6c2c184d70fe23cca060c001052a008a043d71918fa30bc6268c7b17ee1ca464087d911a1007e05c800100463d5c03f814f0fca021c38a801e8173008c428800100fe053c21b875301823bbc15487cb073a13dc05c834106fe1e7472240c18002008c21b95630ca21f943a9968f0dfa3d5c0438021008a5d2471d8e271b8235dc6fe8e0d198238fc34f858309ae1fc43ed8f32810f15644464023800201fc0a784370182194cbb88023141a00c448b40238182000403f80230ff604b40c6808716d22e9453380dd135238dc6218ca5045638fa060c00100fe008c3fd812d031a021c5a4971901d607440608e411c4e37f471b8e2f1c1a38fc2a884d708ee13fca6b97f481831ab43a880c083a303ac043800100fe008c0968b49029e4bbc4f9865107520d342388dc11aee38dc1cb8ba681d7021c000807f00461fec096818d2e322d245b48ca503a203741268e3681bb008c3fd87e50d5a1de406e80eb0b29074679f8000831b053c21b87e510a6193412e940d0422357c1cf83c5067a3c5a096c701004503063fd877901ba50442f286fa8047021c5b4800100fe053c0608653004606347208e3b1c4e37046bb8e371c5e1a6c1cb87f10fb21cfc31a812d1c1a160c3de932f115e250c23886a319490636000813790a609741924023800210dc03f814f0182194cbb8808705da390471d8c4319821d0c0c680231c7d03060438b6900fe00040608b491c76389c6e08d771bfa38dc34d87f1072e1f640968e0d0b06079a096ce370fb235dc6e083971c761fc434d8e2714a62da40a792ef0ca2386c57c8585069a11c499740c1810e2da4000807f029e33944648ca5293a27ec0d0839f09d60ae47208e2f188637f4660812d1c19021e000843700fe053c0108087078210dc0a786532ee20e7c5068e6c810f0084000807f029e10dc04387fb0d5a1de406e86fb0bca14ac293941106d6114c4158b16810f021c03f8001018204dc47a82c107f235945058d6c826f4bbc65d813711ea497cb808a10826f04dc5788e348183021c010800100fe053c21b87e50d4e1d340608cd919ca3e8c64e949d13f61f443e582ad0e62335c41088b30e5a1d841a183b707f2323c876837903a10ede61e8c39186630745f487e922d90d0e5538e88818310dc51c8666810f0084000807f029e10dc3f2864d2d1e097456180c104221d4404342e1acf25d3a15cc64d086e3b5c0288458852b449c79f424d9c7e310c115c545198108667698cf70a8a31d2088c3b9022231e2060d3dd10a638149db407f95b2260a011c22b19962492000c0c10e0a030401182950a1a08640108001049a3834aff870b1c6e5bac6df8dc11aee1ce41cb87db1c4e160c8b28e3a8003030401182950a1a086401096eb1b7e01140008e0d0caa1f6c0b38b412e9233043858e37255e02f2000c2190042030401182950a1a1ff43f2858702ae5cfc15c80cf01a20004c138a27143a2754229807e8573008c14a860502ae51bc93b882f0b0e08643f282b92162442c24189131d6600d413f965e857316cc3668e42852b115410cc0c110a2008c3fe874b17663c843b6821906ca15ac3d3423d988e31a46398a3b17e508e614386e6843321443fe87e50f822ecc790876d086a0b840b3420f9cc639242fc8b1283e7128410c83c483cf) (ReplayFast.packedGroup 6 0x1ffc1cc82cd295e1e0416842cd800208843e6807f0686189c2c5858905990d365b085bb144228cc2ed8a571baa294a1a1c0012d26090c1a1834b9e2e410c11086130b210b36166882d26010d0e110824300021ffc3f287cd116e0f7c15283338f9a0e643f28f91287e0b2a0f3c5a7086a208c41687cd00021ffc1cc81e7099a3b0c180d41908d62112166c72d1c9a3ada110c0012d2600041108301059901069d8882f105a0102166c2cd04421f9400083990ffe1f4c12192ad2d260cca1a0c56b09a50cce82182b30d6e014402c8c9316161c42020c4cb00810c4629f826501ce54f45f4919b234e0c448d642cd80025a4c1108001059a0c0612183991e2e0f047cb882306020f7411f4307995636fa180c7e507321ffc3e986e507d50bb614786710706034c13642e18eee0b46a6c93da859b08843f2800107321ffc3e98243255a5a4c160c7e520861adc544871084fb1f9413e428f81925de2143d0292c1d09f63798d088487519c000422180021f941cc87ff0fa61b24a33420d81a61e1a03fc0012d2601fa08fce2b15562a94bb48aa880ff00043ff83990fca01fc2178ff308925cbc08f83ef259a1ab488d8e2280ff00043ff83990fca49f403f87cd1f21079e00087ff0fca1c443098b0b0f8101fe3ff87d3050e397a000c00107360084a4e807e834717342ea84d2804300041cd842f041a08840f380210ffa00041cd842f1f821f9417b82f30486068c7f68157028608ac5178efb2f4a546423484630d52179c83e866d1e5a106441d92b706620ccc41886550a2e15cc38841a38002068c110c001085e0e6c110820c849b1814a37422180421ff4000839b085e3f043f292b728ea015413d8a2f2b0e1f4c4b486a72115079e01087fd00020e6c2178fc10fca4f74332844d03ce08847f6860b04fa15ec126841c84fb49acb1185e0849b19949ee926710a61ff417d82f7049a451423490eb0de22582126c5010bb908860f3802100023f0425d839b085e1f9439e8599256e51d415082a7145e3de40b186f528ba3aca0f3c001073610bc0f3820d9a9251d20f3c00100424f74226839b085e214c7e084bb0cca499c3f284150e4a597c0f38ee708365a2a0f3c8c3212d061e27e84f520d505c65158ab718ce17cc63a414f959e38fa09ec79b021a1dd208ac76d10a215943d340b783763902038ce691d7e135c76d4021816e0004217839b077e01c408a814f004204f4121414f85420004775839b1f821f94a2e888702e2076c41f80350a0e545c4eb4115822a01c4000842f073602dc1df8fc10fca410c0a7824302ba110c95297110e21053e00a839b152210bc7e087e509b621443a5876d09f2112c2b287a728a619c4274887e822b01c4000842f073602dc1df8a911f821f94429864d022a40b44379043258e090c0ae815908864a940ff9587255a105c420844b123657da08ac0010fca02dc4298071022a21ec47a4115800210bc3f280b72d1e04543a8802119cd04f60a78982822b000421787e5016e5a3c326885300e20e6c1df8fc11e2e410c3af824302ba056422192a52b0e141c13e92ad082e0b440ff88411c6101c6385807081c74b841064071800210bc1cd80b7077e0aa48b18a911f820e1403890d7002a038c225830106e9038e3ac848f121600e498380d789c60382038c701016e090c0ae814f01ae260c29f8cd9025632ec03840d7800210bc05b8243029e1f94b47874d08a902de121812b000202dc09e842f030e0e6c6a482210042035c17392b7051a0ca4071842f10a20d4c5e092e50eaa15ac3d38761022a079c2cf892d1c7e3d8c71b40d7800210bc121839b1a92061c06b422b8286054c01a41dd99022fdc8238c5c830f1c2c09ec001073610bc1218d4906d202dc7e087e5030e0b043fd822b09f604f4179824d00aa0a3c22a814311b21abc20284692a2e1bec28b81dd1b9a242a160c1870e2108ae0c38001073610bc1218d4901af0884bcf80d68443600400041878e0202dc000842f21ae0e6c1218d490256061c95b827b1afa18b45e0822125ca10b47208cc11c36389c7068e2f0e8617ac6964221816e000421790d7030e090c1cd8d49256e09ec6be862d17820a34173812b197608840da88091322234c494859f227632c47058fa7186507e6971955483bb20843ae8839270a54bca04851b080a077448541e79d2e063474841158932063408740b78486093402a828d000202dc08a842f07361fec0f38d4906d213ec0108fc10fca07e40a188d90d5e11a437d8761004d07e60008115016e13ec22a41e78fca1d6c15486a522aa209475640279c7e38dc0e88026831b3c94aaa4115816e00041cd842f048635243808c7f0499035e1cd842f03f2351205bc001073610bc7e087e5031a04547f682431a92055c0a1813d05f600d405b81670eae1954a2f80d71a920bcc2ba862116fa3cb420c81e71dce1a540709261095a134a0f3c7571082210c2ad40d790a25c9c7e8845d0aea18845be8f2d083220fc42087a70d2a152c46f40b7831a090c0ab811500020e6c2178d4905f6008409e8fed1f82050c01a81e7016e035a0f3c485146d035e64080d719061d8c63e4115831a00040f3824302ae045432a822b256d04561218001073610bc6a481152f3e35f215ccc5d17ee2d7c626872918f6024c23b9080822b00041cd842f0486))))) (q (q (q (ReplayFast.packedGroup 6 0xfba0b8c38b269d047603f8001073253f4121827f01ee0acc081c059218d03de9bc807f80021ffc03f8399089210bc44c407f80fe00043ff83990fca03dc08183bd00aa05c40b190b90e7a04741f586e5119505c602a877710a21ffc1cc87e502964f6c11f94d904f21144a8388f3256a19c432486fd02ce0aca081c00101ee1ddc03f81031e9205c438282ca82e301fc00080f70ffe0e640b8915f08a22a2a0b8c0010c2200041cc87ff00fe040c7a481e701ee1f940b882091e0e4e1c22887cd07c6232a104c07f00021ffc1cc87e51b3105c603f80010ffe0e643f28b671f21056e6e284d71bb9040e00080f70eee214403f87ff0732052c0af81030c9e1d540b38f97047e49f422883dd02b605c4176950682e31f94327816700020e643ff815f10a20d4c24387550eee232c1658b0b0b5216b4015965520be218c110415b8fca193c0b3800107321ffc4288353090e27dc01a82850c264e1c104410380fe057c0a5800101ee0e643f281032a0e457c479845104620b147de92b5018a3604338410380fe1f9400083990ffe03dc08b814b0eee214411894e3059600ac14185a90b5616b40b38b3316c25f6c197826506b211441df882d05da4f9c422950d027a040c082836902e20d340ad8e37062e0a44127831486d339945b0804520de0fd46ea8cc0827b1e7409e435990a20e6411f432f8ffe0e643f280071da21e62118c00107321ffc03f814b27b5056e557815a822f057c0a588510fca26bc3a585070f8233542d587d281ef01fc00087ff07321f9407b811704620ef402a90b90e7a1b94b5b431186f24772118c7e500020e643ff8117046201fc07b8985254a222a0bac6ad02ea1f4a118c0010c2208c2144cb2b1b7d08c6000811700fe03dc7a487ff07320e140f382310c4e0c4477696b6846322dc1f196b683cf0c14967823107dd05e63538a2d1ee9045e000807f01ee3d243ff8399022e0b2c97b80db07c60fa208bc07f00021ffc1cc87e502f2047408b88ca82f300043ff839927b503de03f800107321f940a5815f01ee10d414488f302f21d740f382a11f2e2c3c163808d057b0224062835884c7184400041798fca00041cc807f051223cc07b9155086a057c0a582bd03ce0a341508f97161e002406280cf202e062413181a71c5626f44e389c902f226c217fc08d011203140688d4e857b0a2403f814b00021ffc1cc87e50b520ade3e986e51f2d0a2607b91550e2108c606d83e283cf000430880f780fe057c00087ff07321f940f3823101ee4c343e68fc700021ffc3f2839900fe0af447980f7051204840f3930d0b5a1f34327828b1f7a3bd4b4b42898002079c15e80f7261a1f340fb927d07321ffc3f28f9081ef1f94000839900fe0af447980f70ffe0cbc3e68289056e0b147c842b7939e3ef2090c88506120adc66980db02410a263e6877902ea49f40f680232c5a0bfc40f85e505110cbe15e800100fe057c0a587ff07321f943e98efb0d5a273a15ec7110463000407b826503ce01fc0a587ff07321f9415e823111e6233435285ad06d20cbc4628f91019e00240c481a7137a26d44e489b1138a412c4db432f80fe00041cc8231119a16b4352837e857b5f5c0988a33224908c603f814b00021ffc1cc87e504621f4c2c482bd118a2c747c842bd80fe1f9400083990ffe08c43e9846106fd08c6000906700fd03de03f815f01ee079c000807f07321ffc45b814b03120dd43f288f3057a08c423087cd02be214c324832f280e0e141be8e830ebe4ebc1de8f9105161bbc7de8ea70d12069c4de89b51362271452189b686fb00043f2839900fe23cc42988b7280e19a427487ff1f323e42118c15f10a619240a587e5292e241406284c704610af603f800107320dd446684610d4a0dfc3f283bd0d9e0af21bac71100021ffc3f28853116e079c1cc807f029606241be87cd08c216241b490a306ea0dfe77a86d286fb124ca4b4375a6323e421b4d815118a3dd20f3c00100fe057c0a587ff07321f942d885a90fa6079c35697111d0e022404789cf099a145a0f3c1e70e210d0e015802d0d6d0c063f293bc83cf00043f283990ffe01fc2d490670fa501fe000807f03ce10bcb964221a11e506208fcafb153e047a030c02900c1079e000969303ce0d0c180822083cf0004110834303ce1f343ff837528cd056e0ad836907221904318437587321f941e08f91105e4e7c02c85bc86871c041a1434b8aea134a1a1c00104421f343ff83990fca0d0c3bb834b04850da6732804502b618c42fe8acf15090d0e1a18710869b296caab434ba9b23e421a1c2210f9a00043ff83990fca090c15283c11f220ccc4119319024608fa180c24320863fda170c85316361a3a166c52d0f45079e000969300fe08843e681e705c2189c38282cd0b4e00043ff8399099a0f04755882306010b3611082e10c4e01fc0f38175008a0b340008b610b160994121828d0f9a1ffc1cc87e5177e0f047c88823001208fc1ee909315f62b2c5848a8503822b3c592417582ea065c29542e180025a4c12182cd06950b463f58dfe859b1c040f3c22100020e641a186270b4a079c77781670e21079e11083430c4e162c2d282430bd201fc0008399069a0b34168871103ce2e1a168c28d0bd21ffc1708e65008a2d8429c8b46859b000403f82210f9a090c1a186270b16) (ReplayFast.packedGroup 6 0x272020c00d0e0a010421a800d00020e64031873d2d6d018e03f800d00c6010415480f7054e0a8421a828d0fca00041cc8ad70ffe53f425d869902163ef41f3808d0112023c06280d1144611041c59337068a1d7452b8a531faa1804421811f025e44cc71588d50bfa279a097c9a1147d047e06280d10716284c4ee410b80025a4c020c00d0e0a018c006807f013a03a478b81f500c601fc00680e91e2e027400082070002042c074807f001a03dc67c8063013a10445b087ff073201145e0898b10ca010408f87612f0a1f3467881f11c6d047e072816918865e445d84041821601fc0068063013a000407480f70ffe0e643f288231aa2586cb5b8f1703ca0994a278385051a04bc05d8a132762010481a811f080604ca05dcbc1082233e45b08045134a24bc62183d51b8602ea097c7e50ba2173c08bc2731089042e074807f001a018c78b809d0002081c081c07f0002181c10440e98e02003204ec0010ffe0e648b885870602057c0814063800218440068705013a090c7a4807f001a03dc1858001070a0e643ff8063077e0f9cb5b882308a2113c0c195891aa2058c00c804f01c2042c132810d096e05c41c286e1099a03a2085c243013a01fc000800d07325adc0c1816300321ffc1f3844f077e20bc13a406380fe003403180f7008a02741218f49061633e4000838516c210443f2839915ae1ffc9789785217228b43b0804b009e0efcb5b882d105e173c2ec96550412134c5da854d12fa2ec45648b1f20dd040697885d52cb903de35687792f090276000800d00fe0e643f294fd17121ac404e843513a64fa4743808926a60bfa04ec00100fe00341cc94fd0d622e243f28ad704863ef49e189ce80c701fc0008399001a45c435287ff0fca090c516837e801b01fc00087ff07320034031809d04f2536498c8d0901a2548441180f7212e04044c28a348203003404e827900020e6498c8d092a42208c1e040f7873241840c183e8813b0004031800d0ffe090c7a492f71a12164c4234063801a538c03f80010ffe0e64a7e8587050a09f416592f701a2032c1b18847103e20844118063013a4f0c831409d800201fc1cc94fd050a02749cf815f2be90276000807f073253f43548fbd01ed018e00087ff073201fca7e82850b0e09f497b88471046208416580d1078e180467d400d80fe00043ff83990fca0034031805f10a21ddc9ba809d077a0f9c1f5873d29fa0d4c13f8117061a04040b38757055216bc35b834308d2236cb138345108619ba080c27f00aa1b24159409d801a04047a48985013a0004031807f0ffe1f9408590590d6e00640258057009e4bc44f8812f04ca214402f87ff027a40e40d18844825f01fc0318001020202740858daf1c1d03a61328a132a7a03a208ecc331b564d5a080c09d00c62144006807f00021ffc3f2858702be08e408084350eae35d464b410180024f8c0858001013a018c03f858726ea0e64a7e962f09761ddc006812b105e04741bb838326d6270c30085b508e204bcb748c430f5633040808e3e825f39945b08045029e04bc5f4414f88062c0457e96f9081904be3eb8b612a7a286440d88b116f641145a8411d80fe4f0c00087ff07320f9c417807f097609942c394fd26ea017c3f297db0c0216d408e846300561ada08ec77701c240e4265810c82171c2c031409d800201fc03193750eee017c00687ff07321f9444d89af0e96038408e8f49022a0e049b5948f021615649ea93e3073220bc28f809d07d6060c49a411d873253f435a8fbc80c7018c08e82a90e2103f607e8506823b00043088063801a01fc00087ff0732018c1de805507d61cf4a7e85870d920c02031c71100024f8c08e807f000204bc0ad814f001a3d241858985070a04ac3ff8399105a20bc1f581832b12058c02b804f0da61454666806302e3039418c816912e6310a031c38501ce018c621415b8cca2e4c170414f800201fc540882f27c504be006807f00021ffc1cc812f077a0fac300873c825f00049f1807f001a000408e812f0c0e17a409587ff07321f9441183e707d6113c2e881830ba621140b1846d0f0e015c027853d283233345f28063808a2f045b087d70f66018a097c60100fd0476006871100fe00043ff87e5025e05e2006c0012d26003207ec0c502e1003608e820104860a3407e815b03ce00341068e3717822d840a7420d808a2f045b0820d01ca07c459e8b34841b01145e08e330f710036000807f1e2e017c3bb88510fca15644d7874b0eda417c006862a83cf000418b807e81fb0004100824300fe1ffc1cc87e502b6410c0f3807f26ea00043bb805f0fca15643a5800d01f9079e4f4812c82b7090c100800100fe079cc0a9057139d03f62b589af022a038407e95ec826738fc1328c0f2166469c8e2881702b604cc1758b708403000408e807f04860a34106824f04020cbc164816904610cbe42988b70cca192ca034201800201fc18b8bb5177e2d84164823104022cc218bc2092601093e121800100fe079c127800d1f7d093e121800100fe079cc0a89ce841b090c146811d00fe17a41068607046327ac1648bc11b910836121800100fe083498041e7873241840f38922841b1ffc1cc87e510460f9c1f5844f0ba2060c2e9884520c21a9c1064209905e208c6ed411d80025a4c08e41e78ffe51a40c181e308a2)) (q (ReplayFast.packedGroup 6 0x137456781cc821b043408b8e171cea0d448994117a1560b449ab410da7761cfc39b8ea91ec23a32081cb8518ed03565e0804501aa0c1c0da81ea81ab539c5e0804508220a2485580d5133e2f246e7893b1ce5039637580e5040a1884b15868507ba071a013c00d0002008cb49814302ae04ac05682a705520a8421a828d00821ffc1cc87e507ce5adc2278467036206bca208103004e043406282bd14ca0e2c3ae810f9426277a013c00d0002008cb49815702061f943ff839907ce050c02096b708ce06bc0d8844f015a0aa4095828d05761d8437082730dd238242bf806109a6242c01381b501ab539c5e08045051242ac06a4103815a008c15080010ffe0e6400683e70fca5a4c0ab814300825adc2339441008a06bc0d8844f055210d456a812b054e0a3415d885311263f44a738103021a03140308a5507161f4c34c8117021e27b208bca1311aa0c1c4d08a8c821f278c4f085ed13bd04360a187e50d5e08ac234962c820709cc37480611dbd03560228102804702b401180090002010400686eb01aa054c380939e81ab1ffc1cc83c11046548442283dd038a06fc3438294804702b4020800d00021ffc011815702a6043406a92a4821b0e64085c8cd0601035602080ad0e02410a011c0ad008200041cc802301aa00ac00c8061119a5ac206ac7e5008200041cc800d2d6e1ffc1f388a50046119c02283c1105e208c41680ad089e532c1c28b610576078c0748411208633e42c88f5f2e223bec139935d17821014028884519e2267c4d296550cae0a3c95587ab1276254445c826701aa066c2b095b7063e23545dc40e98e020102011c001015a0104011802b00321c04b584023800200341cc83c1105e02b427888230ffe0e145b0828d008241ec7af861b024a008c2de8bbf008a11c426580bb142634c40228bbf16c24ac43d587d7133e24ec2b085f11c2502ee50c8b952562066a056c00d0002519c0ab80e917824f8c21a80bb24fa1f941cc80411dfa050c4168823105e1c04208842102561ffc37286eb0fa65fb4704884508d615fc67c80450cae0a3c4d280ad125e147408581b5021e0f3c78e8ff902d5042e5e0841119f201144d2892f133e24ec8558103079e39cc78e410385a2095a074c001001a4f8c05d804128ce055c41780e580021ffc1cc87e50dca1f4c0308f5e81771f940008399001a0104a33815702864f8c411882f086a1c043ff83e72d6e113c0d684670612011405d8001001a4f8c21a87e528ce055c3ff839907ce050cb5b846719f2104441182bb01ca034c0308671022d0396006800128ce055c5e083992d6e06c40d793e3086a0e1421081431dfa1ffc3f286af1402382495284690df6134c3b0854d133a25f44988a1320de2fd205dcf5f064a273a05cc90b0a3d0276431931f2efd0106000800d00822204ae68ef30ffe1f941cc8181119632a401580331452519c09593e3084220b4411882f0e2215fc14294e314ea1b4c1668ccd08e212f40228d7b2c662f0432b809d01721f6cb0a409d8fae267c4d28949125e168445a404180821c42031d3e31046519c0ab87ff0fca018c1ee88471a1214bc141406387321f9412888cb0a5e4bda020c04100020e6400682bb0ffe018c98c82a529b2342472e40638002003402083990ffe1f94a3393e31dfa055c0a1882d00c63ab203fcb6520de2fd45f984a717d5018e14289a301a20b2a020c0410e21015e3a6805680831f94006804102a600043ff88a507320274152880b02ae018c8be83e7089e0fac0d781b105761b2436787d309a6015c0308563121601fa04ec001001a45f43ff83990082054c0ab88a50fca4f8c416882f1d5a1a9c4d186a901121b1cb2a89ce80831c443f2800107321ffc00688a52d260f044169467054a0ab402b8041105e0f9c22782bb0d9202743e9859100c2545c03f890b05d101fe666831316c206d403f409d80021ffc1cc87e50d921f4c0308cda80ff011418e825680c71b347044057b02a36d2020c0410e21012eb58802b105e1ffc66d4041800200341cc90c4801b00346cf8000801b003438280410fca000403f800d0096015c15380630ffe02ec08f405784c6012e000807f001a0104031809d2d1a00049f180631d4600041c2800d00820b1c03f88231aa2040c13281330096013c02b8019021a061202bc0630266013c416882f0fca01fc0008399001a2b5c020927d0216015cb2a809d19f22d840748411008a040c5e0898b12ba047407281691c6e310c5d882192fca06e208ec0e90206000403f800d0082018c04e8133009e1f941cc8ad724fa042c0228bc119f22d8420889a5125e0e1409584cd20de0472099c001001a010403187e501d21ffc08fc6e5217104765b08cc1157e100c08e40e980020104006807f01770e6437294fc813b1ffc1cc87e50d4a45c485c8a2d055a0dfa031c0012d26000404e8243008203a49cf8059001249f45b0806308221f9403f8399001a2b5c4f58bc1096e042c022898b10ca02ec2f484d30a9a05a46218bb103761e5205dc06301d210440008b61013a2f044f5807f001a1f941cc8ad7008249f4085804513162194121939f00a23c5c0f28265003200241468385058e02ec1e088231aa20614086854d10521e540dd97691159042e3568b6f26510276020800d00fe1bac93340638002003403f82432d26) (q (ReplayFast.packedGroup 6 0xcf4a898029005a27ccbb89261112601a4933876114a604ac52a83370e6a09cc375857f24a2181c2a6810f14de01c43c6897912b21b14aaa8a5d08ee29c2038ca9314be3be453940698ffe164415b40598fca003400f902d004e3d640008d0d116e0bfc270401f8062009c7ac80011a1a22dc0068437003e008c78b93110c9a3ce496a82b30056038200fc4370fca5a3c32687ff003a02d48218f17003e1d7cab685911abe3ce41804031801a10dc3f2968f0d9e008a013c001001a10dc3ff8399004e1124b9694e307cd009e018800d004e3d5c3884031801a009c329802300024c0c7df80b7028e02fa013c0310046000400693030ffe0e643f2806910a21ddca6c80b7028e0f9c1f593db08a24dd405d80270542059c373820b01f2236c016812d0bae4f92013c0b7001a057400087ff0176008c034930302b204ac01880d5051a0c042bf8cd90a06329402c802700e2083a05dc70b00d101c62088045017601c454b40d58eee53644289303086e0e643f2864d205a413478b80d502b20acc6fd802b06410356326805680d301a438840c1a6225dba034c0310046000400693030ffe0e643f28069016e051c05f80d101a64a2ca6c878707d64f6c42285d70d921f4a05fc2a505521ffc1cc87e520c225a47cb8df7017d01a601182a50552003400087ff073257bc0189303086e1f94326968f116e1b2c3e9806900ae35ec05fc3e3066500c60118001001a4c0c21b87ff00623f04224972f1fe63c1c0ed90610e2100c6011800d00021ffc01888510eee3d5c783874b135e1db42288845022a533426c4031801a000401180310e2102f63f28653086e4dfc3a780b526061ffc1cc80bd294a02ac22c821503ae049c13487d301b2041c08485090e3502f632986030e9e1ffc78b8459014201449cf89b3107203741f78237134d02de006838d0001015e075845900a202c2018c0b5260610dc3ff83990fca57bc15482a50e9a1a9cc0a805720d21f4c4918031028e048c1f7812703da1144bb78653217902d698184370ffe0e643f2864d2d1e2b0c3a8874d1e2e02d40ac82b3273e0c0401583eb27b6173c68040b58c9a1ffc6af80ea803f3c5c326843702ba11646af801e815b32b47408e4915a63a5a043c2f91e3d01666528086804f4904ba48e8f194a009c8558058813b02dc62140599d023a4466e8e491b9e030474b4027989a31ec6408b9718b9008e000800d003b0e649f6400d8002367c0118705001a0004013802326ea3bcc3bb8399057632a4ae694e32a1a00ac019828528ce4f8c5149387003a15cc135860f01390076000800d0046009c4408ef326ea32a4ae6877707320aeca8681810ffe1f94465946727c600bc0ef802b006628a4a718285270e586c41786bf0e162f040228421025615fc00e80b51fa2016405682b90f5637f405dce650822262c4ae80bd19fe148c66e40ad8bd239942088bc1008a02b408981d50af201ec14881c725c20c549588217030e17dc6f640ad9cca2f0402281cf133e252403185f7047a309a031cbed017e315202cce6508222f04022805905721eac855898b1d265b8c66e4059978201146c9402780461c1400080230eee0e6400682bb0ffe1f940139693086a059c3ab81570286054c1df82a929b20a841f5880b036206bc02c8063001a00043ff83990eee53641f581af0362055c3f2865506821184231812c80c7214400087ff07321f944498fd1069501664d7876d022a533416d404b887a5c22013c0270046000400687ff07321f940318f172086012c02c85910fa64ab40968b0b05810166056800d0046009c031804b00021ffc1cc87772996214415d87e502ae378c1e087cd105a20bc9c382ed0b7a21149f38059270a0acc01580e100f620bc2de8471008a53641468b6103924b849c089c31cca02ec50980d52dd24ac43d540d5808a1f5cb7c899f256224ec7098e29179a36e4b8b8e1e815b0034011802700c6012c00087ff07321ddca6c83eb20863c5c15d88510fca06c41e0882d05da21143b6812d0c361642025d0431e2e00043bb83990ffe1f9431081b30f8204b42c890c302ae08b400c804a80c70004011877710a20e6400682bb0ffe1f94a3393e300c620b441783eb036206b40d7829905da21149f38ed1015a1e6c26940ad80021ffc3f283990046003415d877727c620b40139467105e018c1f581b1035a06bc14c82ed10a221143b681570256118c250856b0f3a02b45b282d3173a19eca8440ad808a2f045b080e7188638cc6c940418fd604fa013c70b0047000400683990fca010401188811de6060456b82c7015a009cb498435145204ac1df808d144247a415e8441304e0a340048bc108221d74bbf87bf0bd22cac9ab87b1025d009e0068041004600047798181058a03a401382b30c1e3bda013c7e500020e643ff8041001a008c779927d004e03a467c888108220e145b08181015a0b1456b946727c604ac11587bf011e2884c138bc1134a24bc30781c70e4612dc2bf96330cae133c265941901aa540ca808a7f250e29c206ac08920de167c4fa40ada4ce199430586f8804f1ab40fb81748047003400080232d26055c05682a908220104150843515aa050c095828d07320aec3ff87e5004e0b1c0048f992a521b9402287d31c1215fc03080e51782035448584d30bd204346df8a1b0316) (ReplayFast.packedGroup 6 0x27c2063cc3d07fe349205bc8072bb24a6428880c70381025e50183ff13b9013e3ff83a1089254848518f2702f60db4aac400d809e0032018d8151eea285c04b401b804e002400d8031016e1c2c05d8087063a0364adf96852ece4d5a06cc4311ff503562ae8d2881031ffc218844901025cb2063c73b2bf502de004927b018e201c004802700621c2c2fb89bf016e1442063c0090062201c013870b010e0364adf968501aa2bbc9e880c720ed0356018802700361c2c05b860f01a903661d0844928c226fa043ce3d0e821cdc6fc40238fae008c4c888090f5e4db2018c009010e02ec004927b0012021c18e801b00621c2cadf8f7508e25a143eb8809132224a4011954901b1008e4948022810f006c0438026806300c47ba40d99c321d046f740d5802e1d6c0c086551f623fec06a86d30f9e1aac95090831076557a06ad05b0302005c3ad8485092e325c48895cb2abe20ec25e85de810f005c3ad98151eea1a9c50b808711fd031e3229357044a1fa409a401b803602fe004855e80ff4d5c404880d1322349c4948bab26b236f200dc0bf001202ec004801b017e1c2cbb3831d199a01fa05fc01b001257a401388070fae183c0c08a3d09da1c2c66680b7176a5d9c08d89a5048a02cc4a8851124f63cdc14e85f702fe57ea05bc85321d619948a28faa80ff57a412b401b8012201c4df80b70d4e3dd4c0a874d004e00243f0807f0ffe113c224870b015a12f424b8485099224443e980bd2c6602fc0178c15036a006c1ee81c480370e147ba84710012039c00d87eb253102fe182845e817b210c0cb872a80ff02dc29086a71eea60543a680270fc21ffc7838497090a24443e980bd017e1d844f894e3036a0e142648009100e41bc02b824500fe03061ff8c84817f1cac0cb884c817b605448886a70e9a285caaf94e31d6d02de0048807137e60547ba8497004e1214488870b070a131c3a686a7015a14843f089d1016e1ffc228885301ba1f4c296872a817749ec2f69298816f14843a686a7015a3dd4263870b070a2744c0a8027116e214c06e9520816b186c38584930fc20d1c3698155028a1f3c3e386ab0d5202bc4d192b5101606bc062956e815f1f3485040ad89961b4a050c6d3210606a204cc4c91789025e24f848b0ae101c61d1828a80b32dd41ff8a18803720244c88929176a016400d818f1f4a2d5a030c30300c101a602883ff0251018e264869680c3125c242894680b3006c5f3842300b1006e6038bfb0036300a02ccc27183e006e4cb88651322245400d405180a2322c3a48d3480af132c26481c921b222a2029c61b013101463a08743190d00c642f80531e21009e004825e8047433c4b5401b92fe3c3c26a801a803f538c1618ca080371d84a2c400d992e02bc065830c8013201c000c7e500020e640068437004e007c0048fc12e5e5cb40ed801b1dd60bdc357858d0ffe10dcb9682fb08924c0c20f8f9e803710dcb9781db2e5a11247e087ff002a2e043bc85271c46211c43e87210a825d64410891d1f9e07645904009803e00040069303086e00243298603001a00243298f57004e10dc00087ff003602ac0118147006245ac10d862904260d84667838a8063051c1cc87e50542110c202887d0d15008e004800d003602ac3ae80010ca6007c98184370ffe0e643f283c71dde529410a82a1045e09a406580c7020e049c9b080bd10b5006e00f800d00123d5c00080270daa4c0c0f487ff07321f941c2803115ae006c05b812b02ba056450484431df60b142bf8023051a4184ac3978501ee0f9c1f587830f0a4e1441c804519f21144a2293df0b9e176494480a12f92242c93084d308e201440b48ca5135232ca028c045142601446e5805900ae077202cccbd2282394c8294057aec23d4c62a4051a402406c8fe9079012e480a018c00d0002009c1cc87e50062051c0ae80568063000400680090ca6007c98184370ffe0e641e38c3f00b23c5c22c80c100a211449cf83ee8013009c3828031003e00040069303086e0024016c08d0c0620ac23d400980020034013803100121f941cc8ad7122d002601387050062007c0138001001a4c0c21b87ff07321f940048019005a031406989f323d201840f993370afa189c3e986e309a50026018801f004e000400693030ffe0e643f28023051a0aa415080630c4e02dc0a38fd108863e5c43e846900123e64269806900e20324bd54071831252240d34069a9ce14fc4a08afb160a2bf43b28af680c70004bae800c806300c4015801900460acc02cc701004d00c6013800d00020e643f2805915ae006c01895070ee602dc5048443058a040200dc001004e003421b87ff0732006c0a3858f02160f1a018c01f00021f94013839900b22b5c3ff800d0062336498180b70256056450484431df60b142bf8701177e104403480f72f0a011427787610f061e14442896b051625e414683eb07ce4f7c2e7806302d202743c78b4a80c72efc66c8069082201144cf8949070a42ac0318a13020a02b4bb08b2880d332fc652405980020e640068031004e1f9405b814700af056477d852f00461c041594031886e05743288a7d03423c5c02b401f8002003498184370732214c00f84492e5e229c0ed823e803f00c400684370fca5a3c00f8751205a016414680271eb2000445b8d0d09c20e6498188530c9a)))) (q (q (ReplayFast.packedGroup 6 0x40c495a405980c6025c382861b0fc6018c3ab8059024a193c246930d0ad64ea46a087c90fa2004c05184d300fa0faca1f93cb05760ce4136405980c6449c0108063051a201c040912700b202f494c85112b7e1d142f8976080c700242af86b9100e1c44031801728da12dc30781812f8a511c7259317220a0b1407981270eba019454a890b00f212442694127a7c6021a079cef700020ad2031c0630c221ae44038063024e03cc3ae8157087202ac0c188072532144493d87eb03fa20220abc0d90306201c94c851124f656fc3f58809132224a40cb819b2b0103ce3ae87111006186c092864f0226123498696970fa2126c079807105020bc417c96b7035a02e4776890b0146063c070412780c61ae4403871100424c0c04384390fc6186c0a8809f2e8e1944bb884cb097a12540c381c510e605f47ce40f7a19a0ffc5bb40638d72201c38880631006049c00081b50eba201c14686b92b4a4a64288927b0fd603dc2c0863d101257644c8892902ae10e4055914282af065cbb095bf07423c140f0945c824f1ae4403871100c60a34092815702aa4a6428882b501ee09ec09395d880c7201c0318001010f201c05e85110f3e49ea031c06302ae5a4a031c807051a1ae405e817f2532144404387eb01ee17c431f97612bb22024356899112b2018c36294db2b7d027e3288151013d06b606d817d0f8a0faa0a2c8510eda051478388450482417a0d3c4512049068e53584af288d04b69ab9761076604b20cbcbc10e7e065c694419b9782066a0d0c4492b69066eadf81b510122644494935710221af41d98db31b6e527c6d84197975a386488c8e0a80df181c07089d90cc612cc03796270fa2155a0c3c8c109510506326825d2731035e0a0825501ad00e63a784e5090200e20a0c4330ca60502053c653014e3ed20a6ce010c6a380a0a0c14d0282061a0c2c1850ada4c1a0a0c1db028208420c7c711096a134a0c5c4c92cb1061eabe94af060600d20c2c77b01ad05360a6851283073f5c1ff835681af1d3ca57872b2e9a035a0bfc0332bf105e6408842312d505a62178168817f02fc8ac41758e8e0afa06ec74f08620bec78880a90146045c044890712a633f447780dd09c61cba0b8c7d912d653ac35e829715d905ae191864112f505a6a3a9801073635220b3c8db0229057e61d840315f900864038001002a0084028cd2307fe30ea011c853029d0086011842100424f8c028400d801a45a20aec7eb04b5014601180510041008e00480232bf502fe1d689a08047008c69888070002008c3a28807017e4a6428881c102b7203cade40bf817e008c0108807012e14443cf927b027f51b40304023872a008401180bf1dca185c32487450fae1ffc42980971ebe336c0a9844f2ece04fca90847106e227c4a4b415390a61ffc66d80cb029d008e05f8021100e00043a2880724f6025c42984770046103405d95d9023609840a7c8b70ffe037442295210cd240120a2c74b29dd050e23b85a0827f103443a8e38827b1ffc023410b90b21ffc45b876d135e042a09ac6ad1371042e3bb810b108904ce3f187c08043097c4038020810f021c1ff8110804711dc0114087810e35343a08d32825f1ad47c3412d90260dba094c4390fa901c63588070824f1ab40fb41238d6620d208fc7e31a5d04764518000822f1acc5e141138b121112087d5c10001043640781ee82171d5c2ad41098e8242ba082c5ef1d0904063ec881c81ef1ce43b240f18e9607ea075c36501e10396111847e817b57ec6fe40a58c863be2043c74527d501a63bc820480c7275c2a184e880c31f8c2c3880503024e5c85888cb008312bc48840318aee01ec4e8402787425374466401b88665cb200ac7010012201c4df80152386006a00ac009100e26fc01880150036009c2f480090fc2201c93d80bb0bee20140c08511015e0974369977f099e0e4a018c0bf002a006c01380090e1600c43ad8439178a029400f80970f8e22944d14031801200547ba870b010e006c01388072bb22034bba805d006202f43f480c68063009c0048807002a1c2c7ba80872bb2006cbba805d101a025c70e8068802b002440389bf0082006c00a84390eb6009c0048485092e1c2c04b801f006202ea020c009100e26fc24b84850036005421c875b08e2009c00487e1100e1c2c93d8097003e2444644831d25325a3c28888090c7a5bda018c91119110056238801b00120104ba08031213e0054022880724f63cdc28840318062006c3268009012e3f2405d40318e1611c4004806100ba00c400d864d04ba214c0314069863a56e49ab40618082006cbba8026808311c4004880700c20174020870b24f61444034863d0bee008a018c807006102f61d3880880831a9c3a6801b004e002440384cb097a131c26489bf24f6272c05e825d0cae4a6405d81c70b0205b40204031a0ee06f401886430045018600d802708665cb4c0a844900c102f60c097c50bbe02f472540b790a634dc11440a5814a053442e401f803e420a028c4211ff656fa00dc01b017d00c640381bd00a21d04b1e401b8036009c00480e51a6200c43ff80e901d656fc02280b681d71ffc81340e98fc2161c3028181092602bc5c140b5a53217c4288403181ca006c013874d006202d2072c01b004e002432487ff09262964a328155012e230466d844f0586) (q (ReplayFast.packedGroup 6 0x1fe43ef82690c064a2c01697c901f24bac38180630f3a538439783ed07d60d0c0b540bf8ff202fc42b95ae817f33cc031c02b0732034c06880cf00521fe49ed86712f6a547202cc7f91532018a010c7f91532008200ec399003a5a4c21a817305424f8a010c05900e2008202cc021017e0164b49843527c6015415088c12eba53e469840bf804201c403180212df20544092970480c7061c9488625004218f4320863f00b21f7c05f884f25223f0c30c8062817f06145a8406398a6074c1fe8b0680435ecc010402588ee0532010c02100b21fe4b49843527c60a841cc8707149605ca010ca4900b21ae43878187279a4efc01280631a36213c94890a70bd2008468e87a5159a344468c881103160614adf810480c701645248bf9004b1c3c35c93cd00c60ff457a884f214e1c1c57b802115fe16040128ae90fde204405f40639866213c3fc870f0d724f3497590a70bd21c1c61a85810102010c33b96a9025a1a6c55a402181ce008202cd7b300b100fe779803f10463d9a02cc06314921c1c3878059022d00761cc801d02fe0f0c0a3cf17023b4f6c98c94d907d2036c0c44059a5221fe438786b9073217a4306801d212e10842178bc10d7232e402c811d1c0e38545d48dbb0b021b6a08ec69b294226844af8811125e36c46d99175171d00761cc801d071a05640a3939f27b5016635c8cb9157604745748811084a016208bc707252218342f48187277e1ae49e683850562045c268819b031e0de47b6900700b20ff40cf8d1b1a3a18f41af40598fb240fc957805883372fe46198aad187a30d431e94c528d656ca0cbc2e70d3229a20c7d6ab1909061e61c8d2107fa2bea0c2ca9d07fa2dca031c28d030a00740314185851a1fe4031839927c6519c41192eb214e1864383817f9e9205ce0b992f72c064f6a0b9c3e907ce37dc1f1417182e225cc0b9900282e30b7c16a82e3201d05ae2e783e082bb108c695415789ce120c6854143a862050a0a6c7d9256226241d9895b12560aba05fc69b017d05166e080e71c7d04be1d8949f1c3504b64d083b32155049e4078e26822f57a43cb805c81e71ffc0d040e787421124a1940cd8c9e365c52240478ffe011c3e040c1a9b64ac205ac39927de519a004c009100e000404b40b18fb24cf2043c297002101f60b583ff16f101b60c08723152a0b1498b40118fb25aea004c0090021016655d8aad2b4e2bfa010c7ff08922252008c55f100e000402c802100fa1ae4008805900da49ec40385110c7a17dc031807f0e8e5d84444805c80ff03045f4407d8c961afa038d6cd0299008635c801100b201b415880870042193435f406da786161c30292ef0fc6060440280211dee4ef202cc00900da01640089299017649ec3f5807100fa01fc008927b0fd601f4404899112b21ae4158880700c632145fc96390d8a528436095d908e2031c34c874f1dd218843828389062234a203ec809132225641ff912b17d21d1caa887bb0b3604b2038d2990fd601b405d8809132224a493d8011100e144431e949f00fa01c403fc747190901c6008806d017649ec40385110c7a4a643f58809132224a4a4f807d2a9211c44ac805900c658e403897612bb2200c35695e900ba1d3c782818480fb0ffc1d983b117d21d1cbb04071a94244a469e976080db0164008806d00e2186c0928d41091a044c43197250e0a01da038c8070d721c4402c861b261a1f247e983a3091a00441c292990d720ac45ee806d0c9e0b1403896b707ce017c1b5817d1216134c2518f5f0d720ac4af488070a225be42f885c92ec2039c6004077819a15b425c406d94ce0162031c6b922a101660048059100e4a6405e815d24f50166403800100da004403b807d0042192430b904900b20e8c13c806280fb192412e81512182345203bc06d0022104c21d80210c92185c824805904f20e84031406d900e000400886b9056201dc008806d00420544328974713f21254568858b24e222fc058407780221ae4158806d0e0a0c742108011100e008421980b504e220244c8970502e101b60368421100e004435c8bbf00ee0084ba384710a224a6405e85f10c7e1fac3da407780221ae4158406d80da201c00886b9056200840a886512e8e27e4288929908e2125456887d10b1623043f585f1304202c4162812f2bb101b640386b90e210196240811709ca0cc417a83da80c71ffc66d844f07cd017e7c7908d0b7901663248186802300242af88070002017c02c86b9012e004430581810e4612dc3e18e4b262e50fcb199105058a198c2f180e100f232d2008c807027e182c0c08017100a1c4403288590aea29ec0108011023601b493a826103464194070405f80124a6402f80bb00c649ec3f5809700b2201c3c580bd0c963d7a036c0a9092241b2031d27b0b02016435c88070c421c440d9810b017a2e5caec405f812e016402f86491ebd017e02c8097100e1ae4861871080b3002440389bf00c6025c35c8059027e021c04b813f00bd01960c0817f1dee01dc48893191911017e3078181002e1d5c036805f0eee4dd408d80e111b603ec03d8349038a5694acc405980c61c140318059010e201c2b5927b0a2218f494c858103060c744048991125216742388fbb012e0204adf80652bb21ce403f40658eee1ffc3ab8f070eda0514470957d08a255d446d88a509c6) (ReplayFast.packedGroup 6 0x17400c909e809b000c028881120aa344400cc6a70e9a3dd400c80f280971fac214815b05ad011e01680090a2226fc001805100724a642f887eb1012264c3eb804b238602f4af48fb72b7900e63078059149e0052016c009000638dc3858009007226fc0018e37008e4d8c6608059017a1d2402685111c8215440164047900a51b402340198e02006202cc48f0e021d643f088050302183c0578a4f0da500e600480031c6e01343858038809b14444df96eb0c7a470c7064039801233047208385013a5e24288804d26c6383401c80bd00b234ac2a892830bd61ffc0318f95099a3e4a031c5eb0aa21d0c084881b13160d7c536865711ae219409583b3048a1e4419387610122261c422405f901e196408440399c1a4d8c6608e410e86144402c8d2b000638dc3ac97892506389c2f58659007101667068cc11c821d0c2888d2b175e5e2494181390b0217ac09390aa809b00246608e410e860e1404e80031c6e5e2428889bf2386186c0258baf017a004404985511e323c6ca42401190c602cc008404b8c36470c24987590262049432787010226506c8249369019a012c02f85051b11012e30d81250c9e16d47e9815500be27c498b827b05b601dc9aa8d88808f03a43028a4e8073160c4079681135a111c238919e805b1e2404e9789024e5212015cf930a1500960018e3680135ecc00440218e8653ccbc8401984f241a2004c70d00064ed2003c489093a2442001c019000200640048a530032002469580250006188442988b700320024713800704ba193470e8a7b02820c943488f5f02a64a0c720854d017a195caec804f0b0a34fc68982292b19001e0048019000600943108e27175e001c01090c3021606cc70695d9017a04e42c180a48043002400c8003175e00b4706961f1c4e18ec407802b0c96008405e402b804a000c00c86b9005500b600c8003004a1ae4324802b9ebe1c42003c009003200940018baf0c42389c31d87ff0d72052401590c3000e1ddc0d98e0d140a02f409c8583104e050c02395d88057188445b83850e223d646868f5f01c2192c00dc261006201ec008d7db0391000e00c80091a56006c00c8011001200ac00191270b7e02f492096471b823834408802080570dec040400380320094008801b000657642888009175e1904b0f806c80071ddc3ff87571e0e1144001937502cd000e3ff8f0708a21db44708851108a1ddc3ab80f1051e19c408a82cb04ce048c29d8541000622949ea872b256a0cac19687cd2162399c02b8a14803700640048d2b0022006c02680110eee21443ff80250032006c0048cc10e8e0524bc4802d2bb21d2c3b68f07108a410422885410e3e03840158039030226a45b48087025601ec0df40398eee1d2c3b688510ffe2114783845105d900ae9778151005500b600c8009188600b46e0402b8eee21443ff802a805b5f941758957031a239c3b0804b081500ae3a5876d1e0e21148208451022a2c8c9b580e28037002400c81492f1214440088baf0c822b3caec813d002200642888009175e19040a49789159e5764660874708761ffc428801b16d200b200dc11f0265004600c80091a5600ac012801900120164008801b1352006c20380190a22002401c83af1c1a22240a28673025d00e62038019001200e41498acf0289006e00c851100124bbc04f928300c65bbc00d4063880e0064004851108720ebcb9781451c4e072c0fc401b8032002404080e701e6006caec82c705ce2b3c1c595cf051a0a4c10d88188023006402c802b001202244d496471c821cfc0318acf2bb21d446e08e0d102200444d092b302561a6c23884771c7602f4bf782f50251018e1498063102230ba031d6471c821cfc146829318ba018c0a6916b08ee02f2044c0190a2200ac02c8025011218fc53380bc8113006400496470a22390439f80891b8220440604089a5de4a0c0a886511c821cfc3ec828d052630bc4088c6f134a250c21c865926be072c108824522d64bcc2a880bc80c71f6462e8c2f084605e440d814d12f2238c2388477189a343c7c194a480b300ac00c80090a22587c5d7864100b2018c07395d900db092c567406380320024720873f16d20064004961f049600b202cc0190a220024720802b01b2002400c8baf2c3e2da4320873f004a006400487d9131626944ae894300720a4cabb801125625284aec812b08e238ec3a89411049a135494192631c4d00e600c8009188500ae00c80091a5600ac00c80090d722e9415881492f120e1404e8e411ed63db4388802d1352200c00480192f12144401287d9159e53ac4d092b1290a57644bc869908e215342a8878f017a1d843a78039295e4c1c053813501ae01b42c8927d114900b64e0813b002100ae00c80090d722e9415880250fb200ac6a98c091a9632341bc82912f120e147b6813f0e22350c6a386350cb216142238acf24f21354aec82e70a5500ae00c80090d722e94158802502921444bc48385013a39047b6861b00565a84b75402b8fb20044a42812b0aa22ff405e4025803226fa010c74500490066948862500420344067808900520064015808b0ff21ae402c83991f8202fc05a82b32d2610d40b1802d10ae1824848864d25d64f6c00e83e904261bac34393f6805b02fc0148019005602d4159969302c610d41cc80cf018a023c044808d0116))) (q (ReplayFast.packedGroup 6 0x5a4c0a340078006004400380090c4600543f0875b001a10e4b47400d8012001c31080110006188c00a875b0fc21c0400680170302007c00985ff00721b4c08d82ab04b209840d1806e80271c2c3ad8493092e123c0138056801b001c00486230096188400180150022016c01280bd0ffe0204adf8013101e00bc01c802d0e164d8c00d805917b200c40118dc704c2298c03d88a5001a0722018c0bd00b21d040098639101e57640e88066805f1f842498497090a2444023802f0d563822016c03900625192013d3350da2013c64b4025800e002431186210022000c00a875b0c964c2424787ff162a0cec0a986692c5e1b4a00fc7c7015d00560288e36800f00540048181100a0044012875b0fc2001c380860f015e007c01c86d326260aac020401f8c1e1c2c38081810eb610e436884bd2f8a007c98b4015802a1c0401240158012009400380110e1a470c3858511009601749b18059002a00e401392f700be0094004800700221d6c0558653034e113c05c40278022009400a803900c61c342888009000e470c00d863d0e16016402e805b009606443ad843903d20c3c02482ab004e0ddcbca833507ca05f40bd802d017a0a1c3a0855102c248d484487a9130211e432f8951012a4672016c03500ca456c34595d90a9a0182013c02500220054003843900920aac01c80630e1a144400491c3003618f4385805926c6017402d804b0eb6009c1f2817d02f600d402f80ab0ca64af4032868b01724d8450995d909aa0bcc17380430e39009ea7193610089005603180250e1a144400480072386006c31e870b00b24d8c02e805b00221d6c21c84970da2123c24284c7005a007c00a80bd12225ccc02682f7004d018e012870d0a22002400391c30e1601649b1805d009600440c5805f817a020402f801280c313543b1869f0ed1017e2a8805f123e009a029c27706aa3e32027c4090691001e012870b000d012e94c8e1a800f0044012875b000e1aac15180390e021c340568493091e131c28889bf00b202f402b8551132a4cd419f94e300a500ae770951c800f00943808006803749ec7064013ab7a389a003c009002200943ad87e1000e20140c093130c1e02bc3e883a52f8a01842628c150389001e00480250e1a016c02c851100221d6c01593630096001c02e87ff010256fc00980bd0e82154402288a5009a0a1c81484cf2b7e012c9b18a1300361a9c60a81c9038a417468f401babb230ac00d404d8aa21d047d791ef07e2521416c8c42808b144402c80bd0aa2016c6e382cb1a12576481495d68027004400480250e1a00ac02e80812b7e1ffc02c804b005a001c9b1805b0eb6013c0d388a5002601e44d18047008a1b4a009c7ff114a069c3ad80130ada242c133844f039206a460a40138eb6134c1108013009a145c60a80a329650176288818300ea386a003c009004a1c34015804b0a2200443ff8081009e069c0038059017a154400880812b7e17a49b1805d2532247cade405d9c36017c7134053802a2e746214007ab7e17a4386936300b6016400880070132571c023804580ca0114aec873712d62644a7f8d2b1c1a2ebc972842a809f1ffc16592f71a12036c06f8671109900b624284970ffe011a015c009004a1c3402c851100221d6c3f080310926186c01684a900a616e48198821105e1aa409580bd009e1b4c14687ff0102069c3e995bf00ba00ac03d846507ca113cac780e120c6055c373405d850e130407f846f068a14dc37b8671108900ae1c787ff0aa21d042698013095a19c442288490ec20dcc1ec8f0f01c2071c4bc898101f6041c12288dd12a2026c1eb802b094e0ed434082e50b862ffa02dc0c71c75016606a8e40801b1d6c60a95990d4e0032027c75b29c60b2cbca80cb20c5011e4888046800f001c3f086a9015e1b240bd81b70362016c01a40078912001c24e8046801300244df404d8eb61a9c4d186c9015245a2020c0410bc5012e07b89c0809300e43ad80a0808f00d40bd88a525ee0fa201cc75b0d560a8c36940318f9a579c460402d80fa5baa012c00300a2009400197b32769009e0ae96471a2d006e3b1897c80331f7c4278fc28023000c008801b003200e402840198032000c008870b00a1006600892990fd6000c028801b0032188401395fb005a19348e1825d24f602ec321858110ce2024095898f0392070c499804902da261cb3a85ca805b000c0088051004e0054afd801b003201fc06a8743070a4a643f588070fae57a4b4e803110a6053c1ca95bd2bb25d9c9ab899f09ae02ec4a480ef0c923d7c063402780360064008800300a215a453c88530281004600c801b0c46389c00880b71c1a009c05e864319821d2432686bf1c3616049b197890ffe18840a98b1503a21a82013c019002204dc00dc0470031004600c80110c1212ec33293dd24ce26fc7d585471336046a008c02d0e16006445b802d070a011c0088d0d1eb20384013843b21ae188400d402787421124079802700d24002008c019005a011c311809d175e33041c28853116e1ffc53c80bd012618840088031029e5764027812120e60bac6e0404799de26fa016c01900064ed43118e368033000c01680510e1600b400489bf0006014401c851101aa011c93d863d00fe03543a18511253217c43f58809132224a400180512a9211c4025804d0382) (q (ReplayFast.packedGroup 6 0x43bcc01800b10d221b487888f70066137c4758b2321f5004e07a824505ba0b541ae8fe51fce3f6c22b86d7001612945208fdf1206198448788e909be2c8c7f4400f870a087c389830f00a50036022800c80175334c008974800f01240258003005e0004022861900e20044002884f214e134426480090bd2001c58c8af500162b8c5738ae5004e2b742aa854f0b02003c55c95a70046255c3b0876712765474072897715bd003e0228ae70e7e000400c8a9b15be010c407865908e62f5c1af400b8002213c02290a707a20f4c1e5800b15ee004c27985512b222cfc5a28f85001d004e0098afd15fe003e58c8045001e2c0a009c04510223bc457482e500d6043c7c08c6d1e29003e39f869b0b0204048ac8861051a108429a400b8002213c8538af7008a002c27985512b222cfc5a28f8504a5002e2c08afd008a2e841878b190002213c3f2800b15d210bc1cd8af310f6425a005c291102210940588b45161a0de4007802102ea49e40cb8b42800f000430c85e907ee00d40038193293e24a44a5819507ee51f46b5400787ee000442790a71ad10016000884f214e2ab400385e90002002442787f5008a429c01c86190992196c26897cf155a00147ee8fe51fce002c09594752126005400986571e81004e0ce85e90cfe253449b80131832319462b859725a1004e7f7812b0bd21b5c36c8ff110861fdc1e68c131822165c2e5400b808a000432d884f0fea429c01c8fe700123f74620854f0aaa2ab4be78013048a091c33c8ee3002e276c005401786ba0d6c00b8ff08017002c06186d711e23fc44c6801790863f8a009c001109e1fd402290a70072310455681ab1fb2227444f801512b224a44aa801d0cfe0a3432b914a800b0114620854f0aaa154455681a5033e066400d80051e9e436c87b909511ca00f422b801710d221ac79d90cb120223ec44b838708fa1fbc54785810e7e24b4855896325f21b743b3865c800b2ab40228c410002213c853800512b224a400e803b00e621c40094005808a31042a7855500021f944a5867f0cae594400290e321360054075910f069e005c8688083044e4dec01b89ab207500164a5867f12f21554002854f0aa2239401e845710d63cec47d947d0cbe11f439f878f069e27949bd401b808a31042a78555155a000432d884f214e1f9487c9123213a4394472803d10d221ac45e8013129619fc32b965101d644441a7865d21a6005e08c940103fe00b2009c3ab12b224a400e828d04de0a6c95b829f1672005a008c00100920114017861900e2134426684c9109e000c3fa90a70072196c004804b0bd21f9400886572ca254743b0801318822ab459d812b00361a0c9e281951fd5006e4a5894f12522194012878d293e1cfc631401382ee013c07580130052404c8f691eb21fa069400d803e80530b747f5902b07a206542e38adc802300040248045005e186403884d1099a213c00187f5214e00e432d8009009617a4008817718822ab459d867d0256252c4a7892910ca0094a4f8ff518bd00966088c5718aa313c0b7873f004a1e3200ec01d151e315ca628c54804b43f436b912e803b3194a628c62802f3084a4f8c22802300040248045005e186403884d1099a132442780030fea429c01c865b0012012c2f4804f00221d84974843d002e31043d487350222040c39f928902d2305c6148c6b18aa0bbc5ae40178fca00043b092e901d600240098b9d003a005c16e8feb20560f440ca86d715c9005ebe7901323da47ac87e91e101da0694299821d004a21b400b401d808a0ca41c240118002012430c8071009617a43c98045188200040018009109e1fd4853803900921334268804f001a004400e80139ffa0b748d04011808a00040018009109e1fd4853803900921334268804f002600441c2804d0652011c33880290055013e80f91e522260b74027404d8002012426884cd109e000c3fa90a70072002495b804d02e2407c889804f83322ab2026c0450002004400980468097000c30e402f8e1a0002014c02f054e10bc1cd841d1f82043c02280010fea213c3f2802903b603f428c852d13ad01269488000808f1fd44278f34808b1c3c0004023ab4e48a401140438c6e0432020d54110aa0fdc683403f90d2005a01cd787047500d60018d668063000c01840338a520092018d541159900be48680dd040620ca016c16502c6015495b40298fbe213c450400f86f20a44007401d803a2c0a013cae115b615445734025810a4f3a011c7432f21007e001800105f900765d682491c59006e44889010b8e14c4c159560802f00f49bb980301da468200ac233046a5942009c0db01920e2a008c0df270500367c580db020e0e2a004c2cf2f1e4ba2003cc0d02de30d2001c00900065ecc0004003800e000c51f870d012e294a004c007001200344dd8a5308062772006c0110dfe0032008c399000e0034c0a80d301a2033c06280292a1a00043ff92911f2e1c241f585d1005500360038003147d001e009800700021c340068007002232a40198a29007e0002008c01500061c3c0084015801a001c00a8ca9006628a401f8710802b000c0088a4b001b0034009c0070e0e0002006c00700021c340038001000e5ecc001800d0023057c71b400d87321f943fc801d001a05cc0a5811d27b64f8c14288231e8a1f4a006c3990786) (ReplayFast.packedGroup 3 0x2000c00f92910c4a00c2001c00303220102000c00106360004bd980010e0e0004001804b00921fd44278009005e429c01c8619099213440388011000a001c007800d00160f247ec400b801e19e4005400f801e0b6416e8fe0801f3f7417290f2801703d4022865b2f9e004c00a800f21f243dc7ee90ff0a4a0b8c0d2884321de600c87a800b10da087c22d90f0801f0d9c07a80450002196cbe787f5109e0b7416a8fe71fde3f6c292884300163f8c793800f1fbd005688082dd1fe1004e07a8245008a000432d97cf109e429c3b0951d002643dc7ee82e3034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38281 : (runProg 6 (evenMask 217) (s38281,get4 s38281 0) p38281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h84 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3058 121),Z6790,(R u1 Z3 1)⟩,⟨Z680,(R (R Z4262 u32 32) u96 96),Z7674,Z680⟩,⟨(R u28 Z1410 28),(R (R Z5080 u84 84) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2270 100),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3384,Z7010,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),(R Z4624 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1739 100),(R Z5188 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2478 u64 64),(R Z5766 u109 109),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z3642,Z7226,(R u71 Z365 71)⟩,⟨Z1064,(R (R Z4834 u32 32) u96 96),Z1064,Z1064⟩,⟨Z1948,Z5307,Z1948,Z1948⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6018,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z529,Z3831,Z7378,Z529⟩,⟨Z1224,(R (R Z4953 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z5459,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z2866 127),Z6407,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u126 Z3202 126),Z6835,(R u65 Z24 65)⟩,⟨(R u7 Z714 7),(R Z4392 u109 109),Z7775,(R u7 Z714 7)⟩,⟨Z1500,(R Z5105 u84 84),Z1500,Z1500⟩,⟨(R u100 Z2286 100),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z288,Z3441,Z7049,Z288⟩,⟨Z895,Z4742,Z895,Z895⟩,⟨Z1763,Z5225,Z1763,Z1763⟩,⟨(R u57 Z2521 57),Z5798,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3692,Z7264,(R u65 Z427 65)⟩,⟨Z1093,Z4866,Z1093,Z1093⟩,⟨Z1977,(R (R Z5345 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2755,Z6074,Z2755,Z2755⟩⟩,⟨⟨Z561,Z3874,Z7418,Z561⟩,⟨(R u121 Z1274 121),(R (R Z4982 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2161,Z5492,Z2161,Z2161⟩,⟨(R u116 Z2916 116),Z6626,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3256 127),Z6912,(R u1 Z41 1)⟩,⟨(R u71 Z751 71),(R (R Z4451 u32 32) u96 96),Z7820,(R u71 Z751 71)⟩,⟨Z1565,(R (R (R Z5124 u32 32) u84 84) u96 96),Z1565,Z1565⟩,⟨(R u62 Z2364 62),(R (R Z5650 u32 32) u96 96),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3493,Z7157,(R u7 Z316 7)⟩,⟨Z943,Z4775,Z943,Z943⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5245 u32 32) u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2582 u52 52),(R Z5830 u109 109),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z467,Z3738,Z7289,Z467⟩,⟨Z1124,Z4892,Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z5383,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z6150,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z594,Z4014,Z7473,Z594⟩,⟨(R Z1337 u92 92),Z5014,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2194,(R (R Z5519 u32 32) u96 96),Z2194,Z2194⟩,⟨(R u121 Z2951 121),Z6719,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,Z6938,(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,Z4548,Z802,Z802⟩,⟨(R u65 Z1694 65),(R Z5158 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z5735,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z3568,Z7193,(R u71 Z333 71)⟩,⟨Z982,Z4806,Z982,Z982⟩,⟨Z1898,Z5278,Z1898,Z1898⟩,⟨(R u116 Z2640 116),Z5869,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z487,Z3783,Z7332,Z487⟩,⟨(R u71 Z1158 71),(R (R Z4924 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z5428,Z2059,Z2059⟩,⟨Z2825,Z6330,Z2825,Z2825⟩⟩,⟨⟨(R Z647 u109 109),(R Z4152 u84 84),Z7573,(R Z647 u109 109)⟩,⟨Z1386,Z5049,Z1386,Z1386⟩,⟨Z2238,Z5570,Z2238,Z2238⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3092 u52 52) u64 64),Z6801,(R u1 Z12 1)⟩,⟨Z692,(R (R Z4318 u32 32) u96 96),Z7700,Z692⟩,⟨Z1461,(R Z5086 u84 84),Z1461,Z1461⟩,⟨Z2274,(R (R Z5613 u32 32) u96 96),Z2274,Z2274⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3390,Z7027,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z856 65),Z4666,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z5201,Z1744,Z1744⟩,⟨Z2489,Z5771,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z369 71),Z3649,Z7233,(R u71 Z369 71)⟩,⟨Z1073,(R Z4851 u109 109),Z1073,Z1073⟩,⟨Z1957,Z5318,Z1957,Z1957⟩,⟨(R u116 Z2703 116),Z6038,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z541,Z3839,Z7383,Z541⟩,⟨(R Z1232 u96 96),Z4960,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2117 121),Z5466,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,Z6462,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3206 126),Z6858,(R u65 Z28 65)⟩,⟨(R u7 Z722 7),(R (R Z4428 u32 32) u96 96),Z7783,(R u7 Z722 7)⟩,⟨(R u62 Z1518 62),(R Z5109 u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2310,(R (R Z5632 u32 32) u96 96),Z2310,Z2310⟩⟩,⟨⟨Z292,Z3449,Z7059,Z292⟩,⟨Z908,Z4748,Z908,Z908⟩,⟨(R Z1789 u36 36),Z5231,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2541 121),Z5803,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z436,Z3708,Z7268,Z436⟩,⟨Z1103,Z4873,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R Z5349 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,Z6090,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z566 28),Z3878,Z7436,(R u28 Z566 28)⟩,⟨(R u121 Z1280 121),(R (R Z4986 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,Z5501,Z2166,Z2166⟩,⟨(R u57 Z2933 57),Z6662,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R Z3260 u125 125) 127),Z6919,(R u65 Z62 65)⟩,⟨Z771,(R (R Z4458 u32 32) u96 96),Z7826,Z771⟩,⟨(R u127 Z1592 127),(R Z5142 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),Z5715,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3505,Z7173,(R u71 Z320 71)⟩,⟨(R Z964 u84 84),Z4781,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5261,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2590 116),Z5839,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z473,Z3756,Z7296,Z473⟩,⟨Z1128,Z4899,Z1128,Z1128⟩,⟨(R u71 Z2023 71),Z5398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z6170,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4036,Z7479,(R Z598 u92 92)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨Z2210,(R Z5543 u109 109),Z2210,Z2210⟩,⟨(R u121 Z2956 121),Z6726,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,Z6945,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z809 u96 96),(R Z4560 u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1701 65),(R (R Z5165 u84 84) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2435 127),Z5741,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z337 7),Z3593,Z7198,(R u7 Z337 7)⟩,⟨Z1030,(R (R Z4813 u32 32) u96 96),Z1030,Z1030⟩,⟨(R Z1919 u109 109),(R Z5286 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2645 116),Z5966,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z491,Z3789,Z7339,Z491⟩,⟨(R u71 Z1167 71),Z4931,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2067 100),(R (R Z5434 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2849 u63 63),Z6354,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z652,(R Z4168 u84 84),Z7587,Z652⟩,⟨(R Z1390 u92 92),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,Z5582,Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z6758,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 (R u57 Z3131 57) 62),Z6812,(R u1 Z16 1)⟩,⟨Z701,(R Z4340 u109 109),Z7714,Z701⟩,⟨Z1484,(R Z5092 u84 84),Z1484,Z1484⟩,⟨Z2278,(R (R Z5618 u32 32) u96 96),Z2278,Z2278⟩⟩,⟨⟨Z247,Z3422,Z7037,Z247⟩,⟨Z877,Z4702,Z877,Z877⟩,⟨(R u100 Z1751 100),Z5211,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2503,Z5777,Z2503,Z2503⟩⟩,⟨⟨(R u1 Z389 1),Z3665,Z7241,(R u1 Z389 1)⟩,⟨Z1077,Z4856,Z1077,Z1077⟩,⟨Z1966,(R (R Z5327 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6046,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z546,Z3859,Z7391,Z546⟩,⟨(R u57 Z1239 57),Z4969,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u109 109),Z5475,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2902 u64 64),Z6513,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R Z3210 u125 125) 126),Z6889,(R u65 Z32 65)⟩,⟨(R u71 Z736 71),(R (R (R Z4438 u32 32) u96 96) u109 109),Z7802,(R u71 Z736 71)⟩,⟨(R u126 Z1535 126),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2320,(R (R Z5638 u32 32) u96 96),Z2320,Z2320⟩⟩,⟨⟨Z296,Z3458,Z7073,Z296⟩,⟨(R Z912 u84 84),(R Z4761 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1794 100),(R (R Z5237 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2548 121),Z5812,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z452,Z3715,Z7274,Z452⟩,⟨Z1108,(R Z4881 u109 109),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5366,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u125 125),Z6110,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z576,Z3976,Z7443,Z576⟩,⟨(R u28 Z1300 28),Z5002,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2177,(R (R Z5511 u32 32) u96 96),Z2177,Z2177⟩,⟨(R u57 Z2939 57),Z6678,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u126 Z3292 126) 127),Z6925,(R u65 Z67 65)⟩,⟨(R Z783 u32 32),(R (R Z4463 u32 32) u96 96),Z7834,(R Z783 u32 32)⟩,⟨(R u127 Z1598 127),(R (R Z5149 u84 84) u109 109),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2393 126),Z5723,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3527,Z7180,(R u71 Z325 71)⟩,⟨Z969,(R Z4791 u109 109),Z969,Z969⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5266,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2602 116),Z5847,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z479,Z3762,Z7302,Z479⟩,⟨(R u7 Z1137 7),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z5413,Z2044,Z2044⟩,⟨(R u126 Z2807 126),Z6217,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z615,Z4084,Z7490,Z615⟩,⟨(R u28 Z1349 28),(R Z5033 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,Z5552,Z2222,Z2222⟩,⟨(R u121 Z2963 121),Z6739,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3357,Z6960,(R Z163 u36 36)⟩,⟨(R u1 Z817 1),Z4576,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5172 u84 84),Z1712,Z1712⟩,⟨(R Z2449 u109 109),Z5750,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u7 Z341 7),Z3610,Z7215,(R u7 Z341 7)⟩,⟨Z1050,Z4824,Z1050,Z1050⟩,⟨(R Z1923 u109 109),Z5292,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2651,Z5979,Z2651,Z2651⟩⟩,⟨⟨Z514,Z3806,Z7348,Z514⟩,⟨(R u71 Z1174 71),Z4935,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R (R Z5438 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2855,Z6370,Z2855,Z2855⟩⟩,⟨⟨Z657,(R (R Z4202 u32 32) u96 96),Z7636,Z657⟩,⟨(R u28 Z1396 28),(R (R Z5065 u84 84) u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2248,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2248,Z2248⟩,⟨(R u57 Z3033 57),Z6763,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 Z3193 62),Z6818,(R u65 Z20 65)⟩,⟨Z705,Z4361,Z7723,Z705⟩,⟨(R Z1496 u125 125),(R Z5097 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u100 Z2282 100),(R (R Z5622 u32 32) u96 96),(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨Z270,Z3428,Z7044,Z270⟩,⟨Z883,Z4722,Z883,Z883⟩,⟨Z1755,Z5218,Z1755,Z1755⟩,⟨Z2507,Z5786,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z418 65),Z3677,Z7258,(R u65 Z418 65)⟩,⟨Z1082,Z4862,Z1082,Z1082⟩,⟨Z1973,(R (R Z5341 u32 32) u96 96),Z1973,Z1973⟩,⟨Z2740,Z6057,Z2740,Z2740⟩⟩,⟨⟨(R u28 Z554 28),Z3863,Z7400,(R u28 Z554 28)⟩,⟨(R u121 Z1265 121),Z4976,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R Z5482 u109 109),Z2151,Z2151⟩,⟨Z2907,Z6586,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3246 127),Z6902,(R u1 Z37 1)⟩,⟨(R u71 Z745 71),(R (R Z4443 u32 32) u96 96),Z7811,(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2356 62),(R (R Z5643 u32 32) u96 96),(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3473,Z7144,(R u7 Z304 7)⟩,⟨Z926,Z4769,Z926,Z926⟩,⟨Z1817,(R (R Z5241 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2560,(R Z5819 u109 109),Z2560,Z2560⟩⟩,⟨⟨Z459,Z3722,Z7283,Z459⟩,⟨Z1116,Z4886,Z1116,Z1116⟩,⟨(R u71 Z2010 71),Z5373,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2777 62),Z6134,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z583,(R (R Z3998 u32 32) u96 96),Z7463,Z583⟩,⟨Z1320,Z5008,Z1320,Z1320⟩,⟨Z2186,(R (R Z5515 u32 32) u96 96),Z2186,Z2186⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z3304 126),Z6931,(R u65 Z71 65)⟩,⟨Z791,Z4528,Z7843,Z791⟩,⟨(R u1 Z1666 1),(R Z5153 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,(R Z5730 u109 109),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z329 71),Z3546,Z7187,(R u71 Z329 71)⟩,⟨(R u28 Z975 28),(R (R Z4800 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1885,Z5273,Z1885,Z1885⟩,⟨Z2633,Z5857,Z2633,Z2633⟩⟩,⟨⟨Z483,Z3776,Z7308,Z483⟩,⟨(R u7 Z1145 7),(R (R Z4913 u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),Z5422,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2815 126),Z6274,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z628,(R (R (R Z4138 u32 32) u84 84) u96 96),Z7508,Z628⟩,⟨Z1379,Z5039,Z1379,Z1379⟩,⟨Z2230,(R Z5562 u109 109),Z2230,Z2230⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6749,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3375,Z6978,(R u100 Z182 100)⟩,⟨(R u65 Z840 65),Z4594,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1730,(R Z5180 u84 84),Z1730,Z1730⟩,⟨Z2463,Z5759,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z361 71),Z3632,Z7220,(R u71 Z361 71)⟩,⟨Z1056,(R (R (R Z4830 u32 32) u96 96) u109 109),Z1056,Z1056⟩,⟨Z1931,Z5299,Z1931,Z1931⟩,⟨Z2658,Z6002,Z2658,Z2658⟩⟩,⟨⟨Z519,Z3827,Z7370,Z519⟩,⟨Z1195,(R Z4944 u109 109),Z1195,Z1195⟩,⟨(R u100 Z2075 100),Z5454,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z2862 127),Z6386,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z675,Z4240,Z7666,Z675⟩,⟨(R u28 Z1403 28),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2255,(R (R Z5604 u32 32) u96 96),Z2255,Z2255⟩,⟨(R u121 Z3048 121),Z6780,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3059 121),Z6793,(R u1 Z5 1)⟩,⟨Z683,(R (R Z4264 u32 32) u96 96),Z7678,Z683⟩,⟨(R u28 Z1414 28),(R Z5081 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2271,(R (R Z5610 u32 32) u96 96),Z2271,Z2271⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3385,Z7017,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),(R Z4644 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1740 100),(R Z5190 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2480 u64 64),Z5768,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z3644,Z7227,(R u71 Z366 71)⟩,⟨Z1067,(R (R Z4835 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1949,Z5308,Z1949,Z1949⟩,⟨(R u116 Z2697 116),Z6026,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z535,Z3833,Z7379,Z535⟩,⟨(R (R Z1229 u84 84) u96 96),Z4955,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2089 57),Z5461,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z2868 127),Z6418,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3203 126),Z6838,(R u65 Z25 65)⟩,⟨(R u7 Z716 7),Z4408,Z7777,(R u7 Z716 7)⟩,⟨(R u62 Z1507 62),(R Z5106 u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2287,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2287,Z2287⟩⟩,⟨⟨Z289,Z3443,Z7052,Z289⟩,⟨Z897,Z4744,Z897,Z897⟩,⟨Z1765,(R Z5227 u109 109),Z1765,Z1765⟩,⟨(R u57 Z2522 57),Z5799,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3694,Z7265,(R u65 Z428 65)⟩,⟨Z1098,Z4869,Z1098,Z1098⟩,⟨(R u7 Z1981 7),(R (R Z5346 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,Z6078,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z562 28),Z3875,Z7419,(R u28 Z562 28)⟩,⟨(R u121 Z1276 121),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2162,Z5494,Z2162,Z2162⟩,⟨(R u116 Z2921 116),Z6638,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3257 127),Z6913,(R u1 Z42 1)⟩,⟨Z754,(R (R Z4452 u32 32) u96 96),Z7822,Z754⟩,⟨(R Z1574 u32 32),(R (R (R Z5125 u32 32) u84 84) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2365 62),(R Z5709 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3495,Z7162,(R u7 Z317 7)⟩,⟨Z954,(R Z4776 u109 109),Z954,Z954⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5258,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2585,(R Z5832 u109 109),Z2585,Z2585⟩⟩,⟨⟨Z469,Z3739,Z7291,Z469⟩,⟨Z1125,Z4894,Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z5388,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z6154,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4018 u109 109),Z7474,(R Z595 u92 92)⟩,⟨(R Z1338 u92 92),Z5015,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2196,(R Z5534 u109 109),Z2196,Z2196⟩,⟨(R u121 Z2952 121),Z6720,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3326,Z6940,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z805 u96 96),Z4554,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1695 65),(R Z5159 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,Z5736,Z2432,Z2432⟩⟩,⟨⟨Z334,Z3570,Z7194,Z334⟩,⟨(R u28 Z984 28),Z4807,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,Z5282,Z1900,Z1900⟩,⟨(R u116 Z2642 116),Z5879,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z488,Z3784,Z7336,Z488⟩,⟨(R u71 Z1161 71),Z4926,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),Z5429,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2826,Z6334,Z2826,Z2826⟩⟩,⟨⟨(R Z649 u109 109),(R Z4156 u84 84),Z7582,(R Z649 u109 109)⟩,⟨Z1387,Z5052,Z1387,Z1387⟩,⟨Z2239,Z5574,Z2239,Z2239⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6755,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3120 u92 92),Z6802,(R u1 Z13 1)⟩,⟨Z696,(R (R Z4320 u32 32) u96 96),Z7708,Z696⟩,⟨Z1469,(R Z5088 u84 84),Z1469,Z1469⟩,⟨Z2275,(R (R Z5614 u32 32) u96 96),Z2275,Z2275⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3412,Z7028,(R u71 (R u65 Z231 65) 71)⟩,⟨Z859,Z4668,Z859,Z859⟩,⟨Z1746,Z5205,Z1746,Z1746⟩,⟨Z2498,Z5772,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z370 71),Z3651,Z7237,(R u71 Z370 71)⟩,⟨Z1074,Z4852,Z1074,Z1074⟩,⟨Z1962,(R Z5319 u109 109),Z1962,Z1962⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6041,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z543,Z3840,Z7384,Z543⟩,⟨(R (R Z1233 u84 84) u96 96),Z4963,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z5467,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2888,Z6470,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3207 126),Z6864,(R u65 Z29 65)⟩,⟨(R u7 Z723 7),(R (R Z4430 u32 32) u96 96),Z7793,(R u7 Z723 7)⟩,⟨(R u62 Z1519 62),(R Z5111 u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2316,(R (R Z5634 u32 32) u96 96),Z2316,Z2316⟩⟩,⟨⟨Z293,Z3452,Z7064,Z293⟩,⟨Z909,Z4749,Z909,Z909⟩,⟨(R Z1790 u36 36),Z5232,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),Z5804,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z440,Z3710,Z7271,Z440⟩,⟨Z1104,Z4874,Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R (R Z5350 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2766 u125 125),Z6098,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z568,Z3879,Z7437,Z568⟩,⟨Z1288,(R (R Z4987 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2169,Z5504,Z2169,Z2169⟩,⟨(R u57 Z2935 57),Z6670,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R Z3261 u125 125) 127),Z6920,(R u65 Z63 65)⟩,⟨Z773,(R (R Z4460 u32 32) u96 96),Z7829,Z773⟩,⟨(R u127 Z1594 127),(R Z5145 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),(R Z5717 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3517,Z7175,(R u71 Z321 71)⟩,⟨(R Z966 u84 84),Z4782,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5262,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2593,Z5840,Z2593,Z2593⟩⟩,⟨⟨Z476,Z3759,Z7298,Z476⟩,⟨Z1129,Z4901,Z1129,Z1129⟩,⟨Z2024,Z5401,Z2024,Z2024⟩,⟨(R u126 Z2800 126),Z6174,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z599,Z4042,Z7480,Z599⟩,⟨(R u28 Z1344 28),Z5022,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2212,Z5544,Z2212,Z2212⟩,⟨(R u121 Z2957 121),Z6731,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,Z6953,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z810 u96 96),Z4562,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1703 65),(R (R Z5166 u84 84) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2437 127),Z5745,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3595,Z7199,(R u7 Z338 7)⟩,⟨Z1032,(R Z4818 u109 109),Z1032,Z1032⟩,⟨Z1920,(R Z5288 u109 109),Z1920,Z1920⟩,⟨(R u116 Z2646 116),Z5970,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z492,Z3801,Z7340,Z492⟩,⟨(R u71 Z1169 71),Z4932,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2068 100),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2852,Z6358,Z2852,Z2852⟩⟩,⟨⟨Z653,(R Z4176 u84 84),Z7607,Z653⟩,⟨(R Z1391 u92 92),(R Z5062 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2243,Z5584,Z2243,Z2243⟩,⟨(R u57 Z3021 57),Z6759,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 Z3182 62),Z6813,(R u1 Z17 1)⟩,⟨Z702,Z4342,Z7715,Z702⟩,⟨Z1485,(R Z5093 u84 84),Z1485,Z1485⟩,⟨(R u100 Z2279 100),(R (R Z5619 u32 32) u96 96),(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z267,Z3424,Z7038,Z267⟩,⟨Z879,Z4712,Z879,Z879⟩,⟨(R u100 Z1752 100),Z5212,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2504,Z5781,Z2504,Z2504⟩⟩,⟨⟨(R u1 Z392 1),Z3670,Z7243,(R u1 Z392 1)⟩,⟨Z1078,Z4857,Z1078,Z1078⟩,⟨Z1969,(R Z5332 u109 109),Z1969,Z1969⟩,⟨Z2719,Z6050,Z2719,Z2719⟩⟩,⟨⟨(R u28 Z549 28),Z3860,Z7392,(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),Z4973,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5476,Z2136,Z2136⟩,⟨(R (R Z2903 u52 52) u64 64),Z6515,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 Z3242 127),Z6892,(R u65 Z33 65)⟩,⟨(R u71 Z739 71),(R (R (R Z4440 u32 32) u96 96) u109 109),Z7804,(R u71 Z739 71)⟩,⟨(R u126 Z1536 126),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2348,(R (R Z5639 u32 32) u96 96),Z2348,Z2348⟩⟩,⟨⟨Z297,Z3469,Z7078,Z297⟩,⟨(R Z913 u84 84),(R Z4762 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1796 100),(R (R Z5238 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2550 121),Z5814,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z453,Z3716,Z7277,Z453⟩,⟨Z1109,Z4883,Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z5367,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2771 u125 125),Z6114,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z577,(R Z3980 u84 84),Z7456,Z577⟩,⟨(R u28 Z1302 28),(R Z5004 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2180,(R (R Z5512 u32 32) u96 96),Z2180,Z2180⟩,⟨(R u57 Z2940 57),Z6686,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u126 Z3293 126) 127),Z6926,(R u65 Z68 65)⟩,⟨(R Z784 u32 32),(R (R Z4464 u32 32) u96 96),Z7836,(R Z784 u32 32)⟩,⟨(R Z1600 u96 96),(R Z5150 u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2394 126),(R Z5725 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3528,Z7181,(R u71 Z326 71)⟩,⟨Z971,Z4792,Z971,Z971⟩,⟨(R u100 Z1866 100),Z5268,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2611,Z5848,Z2611,Z2611⟩⟩,⟨⟨Z480,Z3763,Z7303,Z480⟩,⟨(R u7 Z1139 7),(R Z4910 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2046,Z5415,Z2046,Z2046⟩,⟨(R u126 Z2809 126),Z6218,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z620,Z4086,Z7496,Z620⟩,⟨(R u28 Z1351 28),(R Z5034 u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2225,Z5557,Z2225,Z2225⟩,⟨(R (R u121 Z2964 121) u125 125),Z6743,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3359,Z6971,(R Z164 u36 36)⟩,⟨(R u1 Z819 1),Z4580,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1717,(R Z5174 u84 84),Z1717,Z1717⟩,⟨Z2454,Z5754,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z342 7),Z3611,Z7216,(R u7 Z342 7)⟩,⟨Z1051,(R (R Z4827 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1924,Z5294,Z1924,Z1924⟩,⟨Z2652,Z5982,Z2652,Z2652⟩⟩,⟨⟨Z515,Z3808,Z7349,Z515⟩,⟨(R u71 Z1175 71),(R (R Z4939 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,(R (R Z5439 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u127 Z2856 127),Z6374,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z658,(R (R Z4204 u32 32) u96 96),Z7638,Z658⟩,⟨(R u28 Z1397 28),(R Z5066 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2249,(R (R Z5601 u32 32) u96 96),Z2249,Z2249⟩,⟨(R u57 Z3034 57),Z6764,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u62 Z3194 62) u64 64),Z6825,(R u65 Z21 65)⟩,⟨(R u7 Z707 7),Z4363,Z7726,(R u7 Z707 7)⟩,⟨(R Z1497 u125 125),(R Z5100 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u100 Z2283 100),(R (R Z5623 u32 32) u96 96),(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z271,Z3430,Z7045,Z271⟩,⟨Z885,Z4736,Z885,Z885⟩,⟨Z1756,Z5220,Z1756,Z1756⟩,⟨(R u57 Z2509 57),(R Z5789 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3689,Z7260,(R u65 Z421 65)⟩,⟨Z1084,Z4863,Z1084,Z1084⟩,⟨Z1974,(R (R Z5342 u32 32) u96 96),Z1974,Z1974⟩,⟨Z2741,Z6059,Z2741,Z2741⟩⟩,⟨⟨(R u28 Z556 28),Z3866,Z7407,(R u28 Z556 28)⟩,⟨(R u121 Z1268 121),Z4977,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,(R Z5484 u109 109),Z2154,Z2154⟩,⟨(R u116 Z2910 116),Z6606,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3247 127),Z6909,(R u1 Z38 1)⟩,⟨(R u71 Z746 71),(R (R Z4444 u32 32) u96 96),Z7814,(R u71 Z746 71)⟩,⟨(R Z1547 u96 96),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u62 Z2358 62),(R (R Z5645 u32 32) u96 96),(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3475,Z7151,(R u7 Z305 7)⟩,⟨Z938,(R (R Z4771 u32 32) u96 96),Z938,Z938⟩,⟨(R u100 Z1845 100),(R (R Z5242 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2570,(R Z5821 u109 109),Z2570,Z2570⟩⟩,⟨⟨Z460,Z3733,Z7284,Z460⟩,⟨Z1119,Z4887,Z1119,Z1119⟩,⟨(R u71 Z2012 71),Z5375,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),Z6138,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z585,(R (R Z4000 u32 32) u96 96),Z7467,Z585⟩,⟨Z1322,Z5009,Z1322,Z1322⟩,⟨Z2187,(R (R Z5516 u32 32) u96 96),Z2187,Z2187⟩,⟨(R u57 Z2946 57),Z6715,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨Z87,Z3317,Z6933,Z87⟩,⟨Z795,Z4532,Z7845,Z795⟩,⟨(R u1 Z1672 1),(R Z5154 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,Z5732,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z330 71),Z3550,Z7189,(R u71 Z330 71)⟩,⟨Z976,Z4802,Z976,Z976⟩,⟨Z1888,Z5274,Z1888,Z1888⟩,⟨(R Z2634 u52 52),Z5858,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z484,Z3778,Z7309,Z484⟩,⟨(R u7 Z1146 7),(R Z4914 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),(R Z5423 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2816 126),Z6278,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z631,(R (R (R Z4139 u32 32) u84 84) u96 96),Z7517,Z631⟩,⟨Z1381,Z5040,Z1381,Z1381⟩,⟨Z2233,(R Z5563 u109 109),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6750,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3376,Z6985,(R u100 Z185 100)⟩,⟨(R u65 Z843 65),Z4596,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u36 36),(R Z5181 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2472,(R Z5761 u109 109),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z362 71),Z3633,Z7221,(R u71 Z362 71)⟩,⟨Z1058,(R (R Z4831 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1936,Z5300,Z1936,Z1936⟩,⟨Z2665,Z6006,Z2665,Z2665⟩⟩,⟨⟨Z522,Z3828,Z7372,Z522⟩,⟨(R Z1203 u32 32),Z4945,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2076,(R Z5456 u109 109),Z2076,Z2076⟩,⟨Z2863,Z6390,Z2863,Z2863⟩⟩,⟨⟨Z677,Z4246,Z7668,Z677⟩,⟨(R u28 Z1404 28),(R Z5077 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2258,(R (R Z5605 u32 32) u96 96),Z2258,Z2258⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6782,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3060 121),Z6794,(R u1 Z6 1)⟩,⟨Z685,Z4278,Z7684,Z685⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5082 u84 84),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2272,(R (R Z5611 u32 32) u96 96),Z2272,Z2272⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3386,Z7021,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z853 65),Z4652,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1741 100),(R (R Z5195 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2484,Z5769,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z367 71),Z3645,Z7229,(R u71 Z367 71)⟩,⟨Z1070,(R (R Z4836 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1951,Z5310,Z1951,Z1951⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6030,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z538,Z3835,Z7380,Z538⟩,⟨(R (R Z1230 u84 84) u96 96),Z4956,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z5462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z2869 127),Z6419,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3204 126),Z6852,(R u65 Z26 65)⟩,⟨(R u7 Z719 7),Z4413,Z7778,(R u7 Z719 7)⟩,⟨(R u62 Z1509 62),(R (R Z5107 u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2288 100),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨Z290,Z3445,Z7055,Z290⟩,⟨Z899,Z4745,Z899,Z899⟩,⟨(R Z1787 u36 36),Z5229,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2535 121),Z5800,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3696,Z7266,(R u65 Z430 65)⟩,⟨Z1101,Z4870,Z1101,Z1101⟩,⟨(R u7 Z1984 7),(R (R Z5347 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,Z6082,Z2758,Z2758⟩⟩,⟨⟨(R u28 Z563 28),Z3876,Z7429,(R u28 Z563 28)⟩,⟨(R u121 Z1277 121),(R (R Z4984 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2163,Z5495,Z2163,Z2163⟩,⟨(R u116 Z2923 116),Z6654,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3258 u125 125) 127),Z6916,(R u1 Z43 1)⟩,⟨Z758,(R (R Z4454 u32 32) u96 96),Z7823,Z758⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5138 u84 84),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u62 Z2367 62),Z5710,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3498,Z7166,(R u71 Z318 71)⟩,⟨Z958,Z4777,Z958,Z958⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5259,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2586 u52 52),(R Z5833 u109 109),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z470,Z3741,Z7294,Z470⟩,⟨Z1126,Z4895,Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R Z5390 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),Z6158,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4020 u109 109),Z7475,(R Z596 u92 92)⟩,⟨Z1339,Z5016,Z1339,Z1339⟩,⟨Z2198,Z5540,Z2198,Z2198⟩,⟨(R u121 Z2953 121),Z6723,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,Z6941,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z807 u96 96),Z4556,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1698 65),(R Z5160 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2433 127),Z5739,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3585,Z7195,(R u7 Z335 7)⟩,⟨(R u28 Z987 28),Z4808,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,Z5283,Z1903,Z1903⟩,⟨(R u116 Z2643 116),Z5958,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z489,Z3786,Z7337,Z489⟩,⟨(R u71 Z1163 71),Z4927,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2062 100),(R (R Z5432 u32 32) u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2829,Z6338,Z2829,Z2829⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4159 u84 84) u109 109),Z7583,(R Z650 u109 109)⟩,⟨(R Z1388 u92 92),Z5054,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2240,Z5575,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6756,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u62 (R u57 Z3129 57) 62),Z6806,(R u1 Z14 1)⟩,⟨Z699,Z4328,Z7711,Z699⟩,⟨Z1470,(R (R (R Z5089 u32 32) u84 84) u96 96),Z1470,Z1470⟩,⟨(R u100 Z2276 100),(R (R Z5615 u32 32) u96 96),(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3413,Z7030,(R u71 (R u65 Z232 65) 71)⟩,⟨Z864,Z4680,Z864,Z864⟩,⟨(R u100 Z1749 100),Z5206,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2501,Z5775,Z2501,Z2501⟩⟩,⟨⟨Z386,Z3661,Z7239,Z386⟩,⟨Z1075,Z4854,Z1075,Z1075⟩,⟨Z1963,Z5320,Z1963,Z1963⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6042,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z544,Z3854,Z7388,Z544⟩,⟨(R (R Z1234 u84 84) u96 96),Z4964,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2123 121),Z5468,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6474,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3208 126),Z6869,(R u65 Z30 65)⟩,⟨(R u7 Z725 7),(R (R Z4432 u32 32) u96 96),Z7798,(R u7 Z725 7)⟩,⟨(R u62 Z1520 62),(R Z5112 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2318,(R (R Z5635 u32 32) u96 96),Z2318,Z2318⟩⟩,⟨⟨Z294,Z3454,Z7069,Z294⟩,⟨Z910,(R (R (R Z4755 u32 32) u84 84) u96 96),Z910,Z910⟩,⟨(R u100 Z1792 100),Z5233,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2544 121),Z5805,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z447,Z3712,Z7272,Z447⟩,⟨Z1105,(R Z4876 u109 109),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5363,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2767 u125 125),Z6102,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z573,Z3881,Z7440,Z573⟩,⟨(R u28 Z1290 28),(R (R Z4988 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2171,Z5506,Z2171,Z2171⟩,⟨(R u57 Z2936 57),Z6674,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R Z3263 u125 125) 127),Z6921,(R u65 Z64 65)⟩,⟨(R Z779 u32 32),(R (R Z4461 u32 32) u96 96),Z7831,(R Z779 u32 32)⟩,⟨(R u127 Z1595 127),(R Z5146 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),Z5718,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3519,Z7177,(R u71 Z322 71)⟩,⟨(R Z967 u84 84),(R (R Z4786 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5264,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2596,Z5841,Z2596,Z2596⟩⟩,⟨⟨Z477,Z3760,Z7300,Z477⟩,⟨(R u7 Z1132 7),(R Z4904 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5405,Z2030,Z2030⟩,⟨(R u126 Z2803 126),Z6178,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z606,Z4064,Z7482,Z606⟩,⟨(R u28 Z1346 28),Z5023,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2216,Z5547,Z2216,Z2216⟩,⟨(R u121 Z2961 121),Z6732,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z6954,Z141⟩,⟨Z811,Z4564,Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z5168 u84 84) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2444 127),Z5747,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3596,Z7201,(R u7 Z339 7)⟩,⟨Z1044,Z4819,Z1044,Z1044⟩,⟨(R Z1921 u109 109),(R Z5289 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u116 Z2648 116),Z5974,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z493,Z3803,Z7342,Z493⟩,⟨(R u71 Z1171 71),Z4933,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2069 100),(R (R Z5436 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u127 Z2853 127),Z6359,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z654,(R Z4184 u84 84),Z7613,Z654⟩,⟨(R Z1392 u92 92),(R Z5063 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,(R (R Z5598 u32 32) u96 96),Z2245,Z2245⟩,⟨(R u57 Z3022 57),Z6760,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z3191 62),Z6814,(R u1 Z18 1)⟩,⟨Z703,Z4344,Z7717,Z703⟩,⟨Z1487,(R Z5095 u84 84),Z1487,Z1487⟩,⟨Z2280,(R (R Z5620 u32 32) u96 96),Z2280,Z2280⟩⟩,⟨⟨Z268,Z3425,Z7040,Z268⟩,⟨Z880,Z4714,Z880,Z880⟩,⟨(R u100 Z1753 100),Z5215,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2505,Z5783,Z2505,Z2505⟩⟩,⟨⟨(R u1 Z398 1),Z3672,Z7244,(R u1 Z398 1)⟩,⟨Z1079,Z4859,Z1079,Z1079⟩,⟨Z1971,Z5336,Z1971,Z1971⟩,⟨Z2729,Z6051,Z2729,Z2729⟩⟩,⟨⟨(R u28 Z552 28),Z3861,Z7394,(R u28 Z552 28)⟩,⟨(R u57 Z1245 57),Z4974,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2138,Z5479,Z2138,Z2138⟩,⟨(R (R Z2904 u52 52) u64 64),Z6519,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3243 127),Z6897,(R u65 Z34 65)⟩,⟨(R u71 Z740 71),(R (R Z4441 u32 32) u96 96),Z7808,(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 Z2351 62),(R (R Z5640 u32 32) u96 96),(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨Z298,Z3471,Z7121,Z298⟩,⟨(R Z914 u84 84),(R Z4763 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1797 100),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2551 121),(R Z5817 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z456,Z3718,Z7278,Z456⟩,⟨Z1114,Z4884,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5370,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,Z6118,Z2772,Z2772⟩⟩,⟨⟨Z579,Z3984,Z7457,Z579⟩,⟨Z1313,Z5005,Z1313,Z1313⟩,⟨Z2183,(R (R (R Z5513 u32 32) u96 96) u109 109),Z2183,Z2183⟩,⟨(R u57 Z2942 57),Z6690,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3301 126),Z6927,(R u65 Z69 65)⟩,⟨Z785,Z4516,Z7837,Z785⟩,⟨Z1659,(R Z5151 u84 84),Z1659,Z1659⟩,⟨(R Z2396 u109 109),(R Z5727 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨(R u71 Z327 71),Z3531,Z7183,(R u71 Z327 71)⟩,⟨(R u28 Z972 28),Z4794,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z5270,Z1871,Z1871⟩,⟨Z2613,Z5850,Z2613,Z2613⟩⟩,⟨⟨Z481,Z3764,Z7304,Z481⟩,⟨(R u7 Z1141 7),(R Z4911 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,(R (R Z5418 u32 32) u96 96),Z2050,Z2050⟩,⟨(R u126 Z2812 126),Z6234,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z621,Z4116,Z7497,Z621⟩,⟨Z1358,Z5036,Z1358,Z1358⟩,⟨Z2226,(R Z5559 u109 109),Z2226,Z2226⟩,⟨Z2965,Z6744,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3372,Z6975,(R Z165 u36 36)⟩,⟨(R u1 Z821 1),Z4582,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1718,(R Z5176 u84 84),Z1718,Z1718⟩,⟨Z2459,Z5755,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z343 7),Z3613,Z7218,(R u7 Z343 7)⟩,⟨Z1053,(R (R Z4828 u32 32) u96 96),Z1053,Z1053⟩,⟨Z1925,Z5295,Z1925,Z1925⟩,⟨Z2656,Z5994,Z2656,Z2656⟩⟩,⟨⟨Z517,Z3818,Z7364,Z517⟩,⟨Z1177,Z4941,Z1177,Z1177⟩,⟨(R u100 Z2073 100),(R (R Z5440 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z2859 127),Z6378,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z663,Z4216,Z7639,Z663⟩,⟨(R u28 Z1398 28),(R Z5070 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2252,(R (R Z5602 u32 32) u96 96),Z2252,Z2252⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6775,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3200 126),Z6833,(R u65 Z22 65)⟩,⟨(R u7 Z710 7),Z4364,Z7727,(R u7 Z710 7)⟩,⟨(R Z1498 u125 125),(R (R (R Z5102 u32 32) u84 84) u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2284,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2284,Z2284⟩⟩,⟨⟨Z286,Z3433,Z7046,Z286⟩,⟨Z887,(R (R Z4738 u32 32) u96 96),Z887,Z887⟩,⟨Z1757,(R (R Z5222 u32 32) u96 96),Z1757,Z1757⟩,⟨(R u57 Z2512 57),(R Z5794 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3690,Z7261,(R u65 Z422 65)⟩,⟨Z1087,Z4864,Z1087,Z1087⟩,⟨Z1975,(R (R Z5343 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2743,Z6066,Z2743,Z2743⟩⟩,⟨⟨(R u28 Z558 28),Z3868,Z7408,(R u28 Z558 28)⟩,⟨(R u121 Z1270 121),(R (R Z4980 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,(R Z5486 u109 109),Z2157,Z2157⟩,⟨(R u116 Z2911 116),Z6610,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3254 127),Z6910,(R u1 Z39 1)⟩,⟨(R u71 Z748 71),(R (R Z4446 u32 32) u96 96),Z7818,(R u71 Z748 71)⟩,⟨Z1553,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R (R Z5647 u32 32) u96 96),(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3489,Z7153,(R u7 Z306 7)⟩,⟨Z940,Z4773,Z940,Z940⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5243 u32 32) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2579,(R Z5825 u109 109),Z2579,Z2579⟩⟩,⟨⟨Z461,Z3735,Z7286,Z461⟩,⟨Z1121,Z4890,Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z5377,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2781 62),Z6142,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z587,Z4008,Z7469,Z587⟩,⟨Z1331,Z5010,Z1331,Z1331⟩,⟨Z2188,(R (R Z5517 u32 32) u96 96),Z2188,Z2188⟩,⟨(R u57 Z2948 57),Z6716,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,Z6934,(R u7 (R u1 Z89 1) 7)⟩,⟨Z797,Z4540,Z7850,Z797⟩,⟨(R u65 Z1689 65),(R Z5155 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2405,Z5733,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z331 71),Z3564,Z7190,(R u71 Z331 71)⟩,⟨(R u28 Z978 28),Z4804,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1893,Z5275,Z1893,Z1893⟩,⟨(R Z2635 u52 52),Z5860,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z485,Z3780,Z7321,Z485⟩,⟨(R u7 Z1148 7),(R Z4915 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2057 100),Z5424,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2818 126),Z6294,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z637,(R (R (R Z4140 u32 32) u84 84) u96 96),Z7518,Z637⟩,⟨Z1384,Z5044,Z1384,Z1384⟩,⟨Z2236,(R Z5564 u109 109),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6751,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3380,Z6988,(R Z188 u84 84)⟩,⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u36 36),(R Z5185 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2475 u64 64),(R Z5762 u109 109),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z3635,Z7222,(R u71 Z363 71)⟩,⟨Z1060,(R (R Z4832 u32 32) u96 96),Z1060,Z1060⟩,⟨Z1937,Z5301,Z1937,Z1937⟩,⟨(R u116 Z2693 116),Z6010,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z525,Z3829,Z7376,Z525⟩,⟨(R Z1206 u32 32),Z4947,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2080,Z5457,Z2080,Z2080⟩,⟨Z2864,Z6398,Z2864,Z2864⟩⟩,⟨⟨Z678,Z4248,Z7669,Z678⟩,⟨(R u28 Z1408 28),(R Z5078 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2261,(R (R Z5606 u32 32) u96 96),Z2261,Z2261⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6788,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3071,Z6795,(R u1 Z7 1)⟩,⟨Z689,Z4308,Z7698,Z689⟩,⟨Z1447,(R Z5085 u84 84),Z1447,Z1447⟩,⟨(R u100 Z2273 100),(R (R Z5612 u32 32) u96 96),(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3388,Z7023,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z854 65),Z4660,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z5197,Z1743,Z1743⟩,⟨Z2487,Z5770,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z368 71),Z3647,Z7231,(R u71 Z368 71)⟩,⟨Z1072,Z4849,Z1072,Z1072⟩,⟨Z1954,(R (R Z5314 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6034,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z540,Z3837,Z7382,Z540⟩,⟨(R Z1231 u84 84),(R Z4958 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5465 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2874,Z6434,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3205 126),Z6857,(R u65 Z27 65)⟩,⟨(R u7 Z720 7),Z4416,Z7781,(R u7 Z720 7)⟩,⟨(R u62 Z1510 62),(R Z5108 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2291,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2291,Z2291⟩⟩,⟨⟨Z291,Z3447,Z7056,Z291⟩,⟨Z907,Z4746,Z907,Z907⟩,⟨(R Z1788 u36 36),Z5230,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2538 121),Z5802,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3707,Z7267,(R u65 Z431 65)⟩,⟨Z1102,Z4872,Z1102,Z1102⟩,⟨(R u7 Z1986 7),(R (R Z5348 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,Z6086,Z2761,Z2761⟩⟩,⟨⟨(R u28 Z565 28),Z3877,Z7430,(R u28 Z565 28)⟩,⟨(R u121 Z1279 121),(R (R Z4985 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z5496,Z2164,Z2164⟩,⟨Z2928,Z6658,Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3259 u125 125) 127),Z6918,(R u1 Z44 1)⟩,⟨Z765,(R (R Z4456 u32 32) u96 96),Z7824,Z765⟩,⟨Z1591,(R Z5141 u84 84),Z1591,Z1591⟩,⟨(R u62 Z2368 62),Z5713,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3503,Z7169,(R u71 Z319 71)⟩,⟨Z961,Z4778,Z961,Z961⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5260 u109 109),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2589 116),(R Z5835 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z472,Z3754,Z7295,Z472⟩,⟨Z1127,Z4896,Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R Z5395 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z6166,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4028,Z7478,(R Z597 u92 92)⟩,⟨(R Z1340 u92 92),Z5017,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2207,Z5542,Z2207,Z2207⟩,⟨(R u121 Z2955 121),Z6725,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,Z6942,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z808 u96 96),(R Z4558 u109 109),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1700 65),(R Z5163 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,Z5740,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z336 7),Z3589,Z7197,(R u7 Z336 7)⟩,⟨Z1023,Z4810,Z1023,Z1023⟩,⟨Z1909,(R Z5285 u109 109),Z1909,Z1909⟩,⟨(R u116 Z2644 116),Z5962,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z490,Z3787,Z7338,Z490⟩,⟨(R u71 Z1165 71),(R Z4929 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,(R (R Z5433 u32 32) u96 96),Z2064,Z2064⟩,⟨Z2832,Z6350,Z2832,Z2832⟩⟩,⟨⟨(R Z651 u109 109),(R Z4164 u84 84),Z7584,(R Z651 u109 109)⟩,⟨(R Z1389 u92 92),(R Z5059 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2241,Z5579,Z2241,Z2241⟩,⟨Z3018,Z6757,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 (R u57 Z3130 57) 62),Z6807,(R u1 Z15 1)⟩,⟨Z700,Z4336,Z7713,Z700⟩,⟨Z1472,(R Z5091 u84 84),Z1472,Z1472⟩,⟨(R u100 Z2277 100),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3417,Z7033,(R u71 (R u65 Z233 65) 71)⟩,⟨Z871,Z4684,Z871,Z871⟩,⟨(R u100 Z1750 100),(R (R Z5209 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2502,Z5776,Z2502,Z2502⟩⟩,⟨⟨Z387,Z3663,Z7240,Z387⟩,⟨Z1076,Z4855,Z1076,Z1076⟩,⟨Z1965,Z5325,Z1965,Z1965⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6043,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z545,Z3858,Z7389,Z545⟩,⟨Z1235,(R (R Z4966 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5471,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6478,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3209 126),Z6888,(R u65 Z31 65)⟩,⟨(R u71 Z733 71),(R (R Z4434 u32 32) u96 96),Z7799,(R u71 Z733 71)⟩,⟨(R u126 Z1533 126),(R Z5113 u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2319,(R (R Z5636 u32 32) u96 96),Z2319,Z2319⟩⟩,⟨⟨Z295,Z3456,Z7070,Z295⟩,⟨(R Z911 u84 84),(R Z4759 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1793 100),(R (R Z5236 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2547 121),Z5809,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z450,Z3713,Z7273,Z450⟩,⟨Z1107,(R Z4879 u109 109),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R Z5365 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2769 u125 125),Z6106,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z574,(R (R Z3922 u32 32) u96 96),Z7441,Z574⟩,⟨(R u28 Z1299 28),(R (R Z4989 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2175,(R (R Z5510 u32 32) u96 96),Z2175,Z2175⟩,⟨(R u57 Z2938 57),Z6675,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R u126 Z3291 126) 127),Z6923,(R u65 Z66 65)⟩,⟨Z780,(R (R Z4462 u32 32) u96 96),Z7833,Z780⟩,⟨(R u127 Z1597 127),(R Z5148 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2391 126),Z5722,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3521,Z7179,(R u71 Z324 71)⟩,⟨(R Z968 u84 84),Z4790,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5265,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2599 116),Z5845,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z478,Z3761,Z7301,Z478⟩,⟨(R u7 Z1135 7),(R Z4907 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,Z5410,Z2038,Z2038⟩,⟨(R u126 Z2806 126),Z6183,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z609,(R (R Z4072 u32 32) u96 96),Z7485,Z609⟩,⟨(R u28 Z1347 28),Z5027,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2219,Z5549,Z2219,Z2219⟩,⟨(R u121 Z2962 121),Z6733,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z162,Z3355,Z6955,Z162⟩,⟨(R u1 Z814 1),Z4568,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R Z5170 u84 84) u109 109),Z1706,Z1706⟩,⟨(R u127 Z2446 127),Z5748,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3609,Z7202,(R u7 Z340 7)⟩,⟨Z1046,Z4822,Z1046,Z1046⟩,⟨(R Z1922 u109 109),(R Z5290 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u116 Z2649 116),Z5978,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z503,Z3805,Z7346,Z503⟩,⟨(R u71 Z1172 71),Z4934,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,(R (R Z5437 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2854,Z6366,Z2854,Z2854⟩⟩,⟨⟨Z655,Z4196,Z7623,Z655⟩,⟨Z1393,(R Z5064 u84 84),Z1393,Z1393⟩,⟨Z2246,(R (R Z5599 u32 32) u96 96),Z2246,Z2246⟩,⟨(R u57 Z3032 57),Z6761,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3192 62),Z6817,(R u65 Z19 65)⟩,⟨Z704,Z4348,Z7719,Z704⟩,⟨(R Z1495 u125 125),(R Z5096 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2281,(R (R Z5621 u32 32) u96 96),Z2281,Z2281⟩⟩,⟨⟨Z269,Z3427,Z7042,Z269⟩,⟨Z882,Z4716,Z882,Z882⟩,⟨(R u100 Z1754 100),Z5216,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2506,Z5784,Z2506,Z2506⟩⟩,⟨⟨(R u65 Z415 65),Z3675,Z7245,(R u65 Z415 65)⟩,⟨Z1081,Z4861,Z1081,Z1081⟩,⟨Z1972,Z5338,Z1972,Z1972⟩,⟨Z2735,Z6054,Z2735,Z2735⟩⟩,⟨⟨Z553,Z3862,Z7398,Z553⟩,⟨(R u57 Z1248 57),Z4975,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5481 u109 109),Z2145,Z2145⟩,⟨(R u116 Z2905 116),Z6582,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3244 127),Z6901,(R u1 Z36 1)⟩,⟨(R u71 Z742 71),(R (R Z4442 u32 32) u96 96),Z7809,(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 Z2354 62),(R (R Z5641 u32 32) u96 96),(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3472,Z7140,(R u7 Z302 7)⟩,⟨(R Z916 u84 84),(R Z4766 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1799 100),(R (R Z5240 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2556,(R Z5818 u109 109),Z2556,Z2556⟩⟩,⟨⟨Z458,Z3719,Z7279,Z458⟩,⟨Z1115,Z4885,Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z5371,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2774 62),Z6122,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z581,Z3996,Z7462,Z581⟩,⟨Z1319,Z5006,Z1319,Z1319⟩,⟨Z2185,(R (R Z5514 u32 32) u96 96),Z2185,Z2185⟩,⟨(R u57 Z2943 57),Z6698,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3302 126),Z6928,(R u65 Z70 65)⟩,⟨Z788,(R Z4524 u109 109),Z7839,Z788⟩,⟨(R u1 Z1663 1),(R Z5152 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z5729 u109 109),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z328 71),Z3534,Z7184,(R u71 Z328 71)⟩,⟨Z973,Z4797,Z973,Z973⟩,⟨Z1879,Z5271,Z1879,Z1879⟩,⟨Z2632,Z5855,Z2632,Z2632⟩⟩,⟨⟨Z482,Z3775,Z7306,Z482⟩,⟨(R u7 Z1143 7),(R Z4912 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),Z5421,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2813 126),Z6238,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z626,(R Z4126 u84 84),Z7507,Z626⟩,⟨Z1378,Z5038,Z1378,Z1378⟩,⟨Z2228,(R Z5560 u109 109),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6748,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3373,Z6976,(R Z166 u36 36)⟩,⟨(R u1 Z823 1),Z4584,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5179 u84 84),Z1729,Z1729⟩,⟨Z2461,Z5758,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z344 7),Z3620,Z7219,(R u7 Z344 7)⟩,⟨Z1054,(R (R Z4829 u32 32) u96 96),Z1054,Z1054⟩,⟨Z1928,Z5296,Z1928,Z1928⟩,⟨Z2657,Z5998,Z2657,Z2657⟩⟩,⟨⟨Z518,Z3823,Z7366,Z518⟩,⟨Z1182,Z4942,Z1182,Z1182⟩,⟨(R u100 Z2074 100),(R (R Z5441 u32 32) u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z2860 127),Z6382,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z664,Z4232,Z7660,Z664⟩,⟨(R u28 Z1402 28),(R Z5071 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2254,(R (R Z5603 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u121 Z3047 121),Z6779,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3201 126),Z6834,(R u65 Z23 65)⟩,⟨(R u7 Z713 7),(R (R Z4372 u32 32) u96 96),Z7729,(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),(R Z5104 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2285 100),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨Z287,Z3439,Z7048,Z287⟩,⟨Z888,Z4741,Z888,Z888⟩,⟨Z1758,Z5224,Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z5796,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3691,Z7262,(R u65 Z424 65)⟩,⟨Z1088,Z4865,Z1088,Z1088⟩,⟨Z1976,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1976,Z1976⟩,⟨Z2744,Z6070,Z2744,Z2744⟩⟩,⟨⟨(R u28 Z560 28),Z3873,Z7412,(R u28 Z560 28)⟩,⟨(R u121 Z1271 121),(R (R Z4981 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2159,Z5488,Z2159,Z2159⟩,⟨Z2914,Z6614,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3255 127),Z6911,(R u1 Z40 1)⟩,⟨(R u71 Z749 71),(R (R Z4448 u32 32) u96 96),Z7819,(R u71 Z749 71)⟩,⟨Z1564,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1564,Z1564⟩,⟨(R u62 Z2362 62),(R (R Z5648 u32 32) u96 96),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3491,Z7154,(R u7 Z314 7)⟩,⟨Z942,Z4774,Z942,Z942⟩,⟨(R u100 Z1848 100),(R (R Z5244 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2581 u52 52),(R Z5826 u109 109),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z464,Z3737,Z7287,Z464⟩,⟨Z1123,Z4891,Z1123,Z1123⟩,⟨(R u71 Z2016 71),Z5380,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),Z6146,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z593 u92 92),Z4010,Z7470,(R Z593 u92 92)⟩,⟨(R Z1336 u92 92),(R Z5013 u109 109),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2189,(R (R Z5518 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u121 Z2949 121),Z6717,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,Z6937,(R u7 (R u1 Z99 1) 7)⟩,⟨Z799,Z4544,Z799,Z799⟩,⟨(R u65 Z1692 65),(R (R Z5157 u84 84) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2408,Z5734,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z332 71),Z3566,Z7191,(R u71 Z332 71)⟩,⟨(R u28 Z981 28),(R Z4805 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1894,(R Z5277 u109 109),Z1894,Z1894⟩,⟨(R Z2637 u52 52),Z5864,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z486,Z3782,Z7328,Z486⟩,⟨(R u7 Z1149 7),(R Z4919 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z5425,Z2058,Z2058⟩,⟨Z2821,Z6318,Z2821,Z2821⟩⟩,⟨⟨Z646,(R Z4148 u84 84),Z7567,Z646⟩,⟨Z1385,Z5045,Z1385,Z1385⟩,⟨Z2237,Z5566,Z2237,Z2237⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6752,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨Z194,Z3382,Z7005,Z194⟩,⟨(R u65 Z847 65),Z4616,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u36 36),(R Z5187 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2477 u64 64),(R Z5764 u109 109),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z3639,Z7224,(R u71 Z364 71)⟩,⟨Z1062,(R (R Z4833 u32 32) u96 96),Z1062,Z1062⟩,⟨Z1945,Z5305,Z1945,Z1945⟩,⟨(R u116 Z2694 116),Z6014,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z526,Z3830,Z7377,Z526⟩,⟨Z1212,Z4952,Z1212,Z1212⟩,⟨Z2083,Z5458,Z2083,Z2083⟩,⟨(R u127 Z2865 127),Z6405,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z679,(R (R Z4261 u32 32) u96 96),Z7672,Z679⟩,⟨(R u28 Z1409 28),(R Z5079 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2269,(R (R Z5608 u32 32) u96 96),Z2269,Z2269⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6789,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38281 ok38281)
