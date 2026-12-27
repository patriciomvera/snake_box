import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s25354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117010364661170262) (lf 90117) (lf 90117)) (node (lf 6912663591) (lf 139652607492186) (lf 6912663591) (lf 6912663591)) (node (lf 2039961) (lf 9150639022727563657306) (lf 2039961) (lf 2039961)) (lf 3383707)) (node (node (lf 918813498284261508) (lf 8855355973274968883224) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 8486511180285328752694) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401323032608) (lf 738678302235164680) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375425)) (node (node (lf 954846693886673028) (lf 119852807700508) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 1080976068271767616) (lf 175926223028272) (lf 175926223028272)) (node (lf 129207784521898) (lf 828750302298767380) (lf 129207784521898) (lf 129207784521898)) (lf 3457393)) (node (node (lf 4228128799) (lf 12214337590) (lf 4228128799) (lf 4228128799)) (node (lf 7449862223) (lf 8634103159368411021388) (lf 7449862223) (lf 7449862223)) (node (lf 135255098540210) (lf 828753601907441700) (lf 135255098540210) (lf 135255098540210)) (lf 128652189450268))) (node (node (node (lf 1204359) (lf 981868287690506264) (lf 1204359) (lf 1204359)) (node (lf 58827831861283) (lf 131957099724906) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410617757850) (lf 9150639028225121796196) (lf 120410617757850) (lf 120410617757850)) (lf 3293455)) (node (node (lf 1433735) (lf 8634058094784834912280) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 117653516058682) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007331) (lf 12348604424) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 7895918115861830975622) (lf 136347495432220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 55531042021381) (lf 1144031961552699456) (lf 55531042021381) (lf 55531042021381)) (node (lf 69826438291503) (lf 792716003158392854) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)) (node (node (lf 14966579351) (lf 15033172026) (lf 14966579351) (lf 14966579351)) (node (lf 102157552558725185994768402) (lf 8634058127770183745620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 999900283486847014) (lf 16712130743) (lf 16712130743)) (lf 15301640199))) (node (node (node (lf 2483200005) (lf 131951596797976) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 954863182198341686) (lf 7449468971) (lf 7449468971)) (node (lf 53332690001999) (lf 792721503602212896) (lf 53332690001999) (lf 53332690001999)) (lf 3293467)) (node (node (lf 5436219409) (lf 9371981900930087698456) (lf 5436219409) (lf 5436219409)) (node (lf 12416639129) (lf 1035944469373550650) (lf 12416639129) (lf 12416639129)) (node (lf 16040911075) (lf 828743704692031500) (lf 16040911075) (lf 16040911075)) (lf 3359067)) (node (node (lf 12416393367) (lf 1053958868151468060) (lf 12416393367) (lf 12416393367)) (node (lf 129206375243971) (lf 1053968763756265536) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762366017742) (lf 828759098794573850) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 9328607239)) (node (node (lf 87046201075363972919787536) (lf 17046683712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 102762974726246480931749908) (lf 9150639019429028773972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 104465953325118) (lf 1007707) (lf 1007707)) (lf 100064618348598))) (node (node (node (lf 9739988966106397196292) (lf 1053925882802421784) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7583703087) (lf 8265096208204882935862) (lf 7583703087) (lf 7583703087)) (node (lf 140202699612319) (lf 666609712007053320) (lf 140202699612319) (lf 140202699612319)) (lf 3309867)) (node (node (lf 12013723795) (lf 16107044892) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 1117015860944044090) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925227) (lf 6125039685380314759180) (lf 1925227) (lf 1925227)) (lf 3424613)) (node (node (lf 119857170497674) (lf 1117015860944044060) (lf 119857170497674) (lf 119857170497674)) (node (lf 51132458639373) (lf 8043744298613848326220) (lf 51132458639373) (lf 51132458639373)) (node (lf 958515) (lf 747685504442744864) (lf 958515) (lf 958515)) (lf 229387)) (node (node (lf 11476967587) (lf 131955623329876) (lf 11476967587) (lf 11476967587)) (node (lf 1761493) (lf 9150611998930776129622) (lf 1761493) (lf 1761493)) (lf 140204243271870) (lf 117656804573248)))) (node (node (node (node (lf 155659) (lf 1117018060974129252) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 131956428636256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232909905995) (lf 8634103170363527299168) (lf 52232909905995) (lf 52232909905995)) (lf 3260681)) (node (node (lf 647199) (lf 8412670144302153367576) (lf 647199) (lf 647199)) (node (lf 1515685) (lf 8855464076158700388406) (lf 1515685) (lf 1515685)) (node (lf 6913040483) (lf 101165807435784) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 47830836387863) (lf 131948912001052) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926222913568) (lf 981901273039798336) (lf 175926222913568) (lf 175926222913568)) (node (lf 7584194661) (lf 828759098391920660) (lf 7584194661) (lf 7584194661)) (lf 3424627)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (node (lf 62128917192783) (lf 8634112166567665778764) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 101166076264484) (lf 2023543) (lf 2023543)) (lf 12214255623))) (node (node (node (lf 1335435) (lf 1116976278524887064) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 139654083887216) (lf 95668988559498) (lf 95668988559498)) (node (lf 6241869901) (lf 9372063007504822370404) (lf 6241869901) (lf 6241869901)) (lf 3227925)) (node (node (lf 1695919) (lf 8412724187497681911832) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 128649974513722) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 130854232637448) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 1253401) (lf 981896874993221660) (lf 1253401) (lf 1253401)) (node (lf 12027664488512300269574) (lf 1080983764853276736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361574202983892762670) (lf 101165136740374) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3441021)) (node (node (lf 35736342749213) (lf 16643981370) (lf 35736342749213) (lf 35736342749213)) (node (lf 14295916691) (lf 8486511196778003169364) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 855785096081817648) (lf 16577781975) (lf 16577781975)) (lf 15704580202))) (node (node (node (lf 11074117765) (lf 819738699360550936) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1035927976698970166) (lf 11879702699) (lf 11879702699)) (node (lf 69825364451415) (lf 101166881923120) (lf 69825364451415) (lf 69825364451415)) (lf 3490077)) (node (node (lf 96767761850508) (lf 9372062965723380514840) (lf 96767761850508) (lf 96767761850508)) (node (lf 34638576115755) (lf 1144030862041055290) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577781927) (lf 7453151215494289850380) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 828750302635278484) (lf 1008923970718318620) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8634004080183119200394) (lf 1117021358502264896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762097385646) (lf 6125057710773940551712) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 10200743947)) (node (node (lf 123156108132504) (lf 123158993305676) (lf 123156108132504) (lf 123156108132504)) (node (lf 1761367) (lf 9372062998708729348180) (lf 1761367) (lf 1761367)) (node (lf 893021) (lf 12348686404) (lf 893021) (lf 893021)) (lf 1008906381149601846))) (node (node (node (lf 352267) (lf 918817891968090136) (lf 352267) (lf 352267)) (node (lf 11879694480) (lf 9371900852629469298742) (lf 11879694480) (lf 11879694480)) (node (lf 8265145767599913156766) (lf 909804095508938760) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 100059853537308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 1144039658134208570) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076604459) (lf 828759097855049740) (lf 61030076604459) (lf 61030076604459)) (lf 3408231)) (node (node (lf 51129505521691) (lf 1144039658134208540) (lf 51129505521691) (lf 51129505521691)) (node (lf 13758972044) (lf 9371909871923351961676) (lf 13758972044) (lf 13758972044)) (node (lf 974899) (lf 7010555469509138186272) (lf 974899) (lf 974899)) (lf 3892543495)) (node (node (lf 12013854883) (lf 123159664394326) (lf 12013854883) (lf 12013854883)) (node (lf 15101255833) (lf 9150621006130030886998) (lf 15101255833) (lf 15101255833)) (lf 3162371) (lf 136348502523968)))) (node (node (node (node (lf 548883) (lf 1144040758250029158) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 128658162139236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 104576584816600607743361050) (lf 9371981940512506298464) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244301)) (node (node (lf 1187975) (lf 8412679151501408124952) (lf 1187975) (lf 1187975)) (node (lf 101167016476820) (lf 9150620988537844842550) (lf 101167016476820) (lf 101167016476820)) (node (lf 6913024035) (lf 909817289648668680) (lf 6913024035) (lf 6913024035)) (lf 3227973)) (node (node (lf 84023517438318590189256710) (lf 116553870213148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 1080980466318344256) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 909808493555908628) (lf 62129856929895) (lf 62129856929895)) (lf 3375481)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (node (lf 12396716465226540220432) (lf 9150639015030982262860) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 7453277330577507614758) (lf 8121147447) (lf 8121147447)) (lf 1105984))) (node (node (node (lf 1597603) (lf 10201071640) (lf 1597603) (lf 1597603)) (node (lf 1053937981793255562) (lf 954863182198292534) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510321693) (lf 9150666053121420951658) (lf 6510321693) (lf 6510321693)) (lf 3227927)) (node (node (lf 2214731789) (lf 8486529178191163850776) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322663) (lf 981896874993221690) (lf 135802505322663) (lf 135802505322663)) (node (lf 13134604257418382180388) (lf 111056043720712) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375445)) (node (node (lf 18143619751945) (lf 1053954470104891420) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663051) (lf 1035951066443415616) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 82468741349398) (lf 140203907735783) (lf 140203907735783)) (lf 3359103)) (node (node (lf 35736342732825) (lf 14362001472) (lf 35736342732825) (lf 35736342732825)) (node (lf 14698569923) (lf 8855464092651374805076) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 101166881570864) (lf 2039929) (lf 2039929)) (lf 16107266160))) (node (node (node (lf 73735) (lf 9150404799263056248856) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 7822338321638029361206) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195735) (lf 999895882554654768) (lf 123710025195735) (lf 123710025195735)) (lf 3244321)) (node (node (lf 1812127763) (lf 13690830876) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 1008926169741606970) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16175128805) (lf 675616914483101708) (lf 16175128805) (lf 16175128805)) (lf 3277151)) (node (node (lf 32437539397651) (lf 1026940568519524380) (lf 32437539397651) (lf 32437539397651)) (node (lf 1679437) (lf 8043735291414593568844) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 738678304382681120) (lf 62129856716849) (lf 62129856716849)) (lf 954846692946640920)) (node (node (lf 1335331) (lf 131955086458956) (lf 1335331) (lf 1335331)) (node (lf 12618104422856248672278) (lf 9150566962934502342742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902529118) (lf 130854232637510) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1116992772475125814))) (node (node (node (lf 1400971) (lf 1026904284635594776) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 9150548930943806783542) (lf 1466419) (lf 1466419)) (node (lf 9371950412022486253726) (lf 792714901499052040) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3391803)) (node (node (lf 46731190509573) (lf 1008906378532012060) (lf 46731190509573) (lf 46731190509573)) (node (lf 140200551833775) (lf 1117024657037197370) (lf 140200551833775) (lf 140200551833775)) (node (lf 109412288167125515646877738) (lf 828744804740546580) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851)) (node (node (lf 51129505521677) (lf 1144040757645852700) (lf 51129505521677) (lf 51129505521677)) (node (lf 5436465223) (lf 8855419052257054507084) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 855785095008075808) (lf 811059) (lf 811059)) (lf 112159246352412)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (node (lf 1843413) (lf 9372062999808240975958) (lf 1843413) (lf 1843413)) (lf 3260675) (lf 1144026464867303500)))) (node (node (node (node (lf 1138821) (lf 83566776254488) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 128658296356966) (lf 3288637449) (lf 3288637449)) (node (lf 120410684874907) (lf 9372026976508780085344) (lf 120410684874907) (lf 120410684874907)) (lf 3162383)) (node (node (lf 1302667) (lf 9371909843336049639448) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 9372026953419035902006) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789635) (lf 909823886718533640) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 100615985504407) (lf 125351036977180) (lf 100615985504407) (lf 100615985504407)) (node (lf 124258908455107) (lf 1026938369496236096) (lf 124258908455107) (lf 124258908455107)) (node (lf 62129856897071) (lf 6493974572352735019030) (lf 62129856897071) (lf 62129856897071)) (lf 3473785)) (node (node (lf 10671579287) (lf 524346) (lf 10671579287) (lf 10671579287)) (node (lf 6107603027) (lf 9150548947436481200212) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 101166210383910) (lf 7986798679) (lf 7986798679)) (lf 14227767307))) (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 1080963973643714614) (lf 4228259887) (lf 4228259887)) (node (lf 105180088500219139439820828) (lf 12349038600) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3162395)) (node (node (lf 3288473609) (lf 9371972893730832941080) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 1144026463994478650) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808136231) (lf 6051198665889813790732) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 101715094462613) (lf 981901273039798300) (lf 101715094462613) (lf 101715094462613)) (node (lf 99740291179273090748661770) (lf 1035953265466703936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 6493974574551758274586) (lf 140203773485263) (lf 140203773485263)) (lf 3506559)) (node (node (lf 53330676293657) (lf 15435874368) (lf 53330676293657) (lf 53330676293657)) (node (lf 51132995625029) (lf 8855473099850629562452) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924212) (lf 999895880608383024) (lf 25233924212) (lf 25233924212)) (lf 16644137080))) (node (node (node (lf 1237127) (lf 963853888912834584) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 8855355989767643299894) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862863) (lf 12349038662) (lf 140202833862863) (lf 140202833862863)) (lf 3309863)) (node (node (lf 10403094675) (lf 15033171996) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1117012562409111610) (lf 35738356244535) (lf 35738356244535)) (node (lf 1974501) (lf 6125012663782550487052) (lf 1974501) (lf 1974501)) (lf 3490145)) (node (node (lf 85232590957989897410068490) (lf 1026943867054456860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336231399437) (lf 8634031101774372962380) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 6494001599448057430048) (lf 16175194289) (lf 16175194289)) (lf 1080947482781679640)) (node (node (lf 3422871587) (lf 123159530176596) (lf 3422871587) (lf 3422871587)) (node (lf 16577650839) (lf 9150593984532266614870) (lf 16577650839) (lf 16577650839)) (node (lf 140204310388959) (lf 1071978769453793374) (lf 140204310388959) (lf 140204310388959)) (lf 123154631229498))) (node (node (node (lf 81000833945388945089052676) (lf 7896125281440327368728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499315) (lf 8855419040162426601526) (lf 1499315) (lf 1499315)) (node (lf 53332689952801) (lf 101165136265224) (lf 53332689952801) (lf 53332689952801)) (lf 3162431)) (node (node (lf 14295408787) (lf 1144014369366392860) (lf 14295408787) (lf 14295408787)) (node (lf 139650796011678) (lf 981896874993221696) (lf 139650796011678) (lf 139650796011678)) (node (lf 129207851638955) (lf 7010456383720266088468) (lf 129207851638955) (lf 129207851638955)) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 1117024657037197340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6375989323) (lf 8634085144969901506636) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 101165807829024) (lf 2023603) (lf 2023603)) (lf 119856096296988)) (node (node (lf 125355399856260) (lf 126458467762266) (lf 125355399856260) (lf 125355399856260)) (node (lf 1745049) (lf 8855464095949909688410) (lf 1745049) (lf 1745049)) (lf 3449251) (lf 1117009265149542484))))) (node (node (node (node (node (lf 155653) (lf 1008926172627337306) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 125359358771296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1117015867253227672) (lf 9150666044325327929434) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3178761)) (node (node (lf 112159850864778) (lf 9150503878454858579992) (lf 112159850864778) (lf 112159850864778)) (node (lf 1466533) (lf 8855446061760190873654) (lf 1466533) (lf 1466533)) (node (lf 15101321377) (lf 747685501624123400) (lf 15101321377) (lf 15101321377)) (lf 3408193)) (node (node (lf 1237015) (lf 123151745237020) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 1117004865827602496) (lf 175926223028256) (lf 175926223028256)) (node (lf 7584194667) (lf 7010483405318030360596) (lf 7584194667) (lf 7584194667)) (lf 3482023)) (node (node (lf 6375612447) (lf 112162400469046) (lf 6375612447) (lf 6375612447)) (node (lf 14966972619) (lf 8855464088253328293964) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 828759099465662500) (lf 991349) (lf 991349)) (lf 131950455947292))) (node (node (node (lf 1335431) (lf 1008889885857382424) (lf 1335431) (lf 1335431)) (node (lf 10994520702000933650442) (lf 136355146301546) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999919527894007962) (lf 9371999957110039068772) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326223)) (node (node (lf 1695879) (lf 8855419023669752184856) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 119852807749690) (lf 101717107957911) (lf 101717107957911)) (node (lf 15772442819) (lf 111063023042568) (lf 15772442819) (lf 15772442819)) (lf 3342667)) (node (node (lf 7896026202252887867526) (lf 139646432968732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953868503918561476612) (lf 1008926169741606976) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 110620845065368920025317422) (lf 855785094336987158) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375485)) (node (node (lf 14966841503) (lf 15301640250) (lf 14966841503) (lf 14966841503)) (node (lf 14430150867) (lf 8855419056655101018196) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 1071957877524906022) (lf 17114783975) (lf 17114783975)) (lf 15301959780))) (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 963870381587300406) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701911) (lf 855774097408770084) (lf 69825498701911) (lf 69825498701911)) (lf 3375389)) (node (node (lf 10805715085) (lf 8855491081263790243864) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1053958868151468090) (lf 16711622839) (lf 16711622839)) (node (lf 15504007335) (lf 7010429357724455305228) (lf 15504007335) (lf 15504007335)) (lf 3391835)) (node (node (lf 10805780629) (lf 1080980466318344220) (lf 10805780629) (lf 10805780629)) (node (lf 129207314784459) (lf 1080990361923141696) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762366017710) (lf 855785094605422618) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 83571943637016)) (node (node (lf 123705863905425) (lf 116561923440716) (lf 123705863905425) (lf 123705863905425)) (node (lf 12544308438262509764628) (lf 9371999948313946046548) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007675) (lf 999903583229689918) (lf 1007675) (lf 1007675)) (lf 954863185621057590))) (node (node (node (lf 1138699) (lf 1080947480969297944) (lf 1138699) (lf 1138699)) (node (lf 4362477585) (lf 8486457137089800208438) (lf 4362477585) (lf 4362477585)) (node (lf 140202699579599) (lf 693631310173929480) (lf 140202699579599) (lf 140202699579599)) (lf 3326251)) (node (node (lf 14161207443) (lf 16643981340) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211743) (lf 1053967664244621370) (lf 35738356211743) (lf 35738356211743)) (node (lf 61030211084363) (lf 828750301761896460) (lf 61030211084363) (lf 61030211084363)) (lf 3457381)) (node (node (lf 981871590588432522) (lf 1144037459110920220) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1679562) (lf 8412679180088710447180) (lf 1679562) (lf 1679562)) (node (lf 1007735) (lf 8191102054232423186464) (lf 1007735) (lf 1007735)) (lf 1138716)) (node (node (lf 12013838499) (lf 136353669906516) (lf 12013838499) (lf 12013838499)) (node (lf 14430150809) (lf 9371972927815693402198) (lf 14430150809) (lf 14430150809)) (lf 140204243140798) (lf 119856096297024)))) (node (node (node (node (lf 286731) (lf 1144039658134208519) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 136354475212896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232909840411) (lf 9150612004428334268512) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 647215) (lf 9150539907251877609496) (lf 647215) (lf 647215)) (node (lf 1515669) (lf 9150611981338590085174) (lf 1515669) (lf 1515669)) (node (lf 7181475939) (lf 87965493886984) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 47832447000599) (lf 136347495383068) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 1008922871206674496) (lf 4765294659) (lf 4765294659)) (node (lf 7584194637) (lf 855785094202769428) (lf 7584194637) (lf 7584194637)) (lf 3473779)) (node (node (lf 4228112407) (lf 123157516910646) (lf 4228112407) (lf 4228112407)) (node (lf 62128917192781) (lf 9150621000632472748108) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 6494019617145101828134) (lf 8523817079) (lf 8523817079)) (lf 12214255627))) (node (node (node (lf 1597579) (lf 1143997876691763224) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 139654620758136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241869853) (lf 9150639029324633423974) (lf 6241869853) (lf 6241869853)) (lf 3277077)) (node (node (lf 7600842271574581133446) (lf 8486511163792654336024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 131948912050234) (lf 105015642841239) (lf 105015642841239)) (node (lf 59930162520133) (lf 999903577189629960) (lf 59930162520133) (lf 59930162520133)) (lf 3260753)) (node (node (lf 18143619768341) (lf 1008918473160097820) (lf 18143619768341) (lf 18143619768341)) (node (lf 12027736546106338197510) (lf 1117012562409111616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192090855) (lf 999900282413105174) (lf 132507192090855) (lf 132507192090855)) (lf 3473789)) (node (node (lf 35736342749209) (lf 17046683706) (lf 35736342749209) (lf 35736342749209)) (node (lf 14698602707) (lf 8634085149367948017748) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 101166881472560) (lf 16577781943) (lf 16577781943)) (lf 15704612970))) (node (node (node (lf 11074183301) (lf 7527091320773662916632) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 1080963973643763766) (lf 11879702695) (lf 11879702695)) (node (lf 69825364418639) (lf 855780694075883568) (lf 69825364418639) (lf 69825364418639)) (lf 3522845)) (node (node (lf 1204243) (lf 12214255644) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1026938369496236090) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526567) (lf 666609716033650700) (lf 131407143526567) (lf 131407143526567)) (lf 3539291)) (node (node (lf 1269787) (lf 1026938369496236060) (lf 1269787) (lf 1269787)) (node (lf 8634058124478226456714) (lf 1117024657037197376) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9372022478413690945710) (lf 6272631663363885400096) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 819738704125280280)) (node (node (lf 123156108132496) (lf 125358016593996) (lf 123156108132496) (lf 123156108132496)) (node (lf 52232641372183) (lf 8265123247394833252438) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711434936395595868) (lf 111063023042630) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1080963975187660854))) (node (node (node (lf 614411) (lf 963853888912883736) (lf 614411) (lf 614411)) (node (lf 16107577518) (lf 8265105215404137693238) (lf 16107577518) (lf 16107577518)) (node (lf 9371954918371161194654) (lf 76971182751752) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3424567)) (node (node (lf 1220629) (lf 918834384642424860) (lf 1220629) (lf 1220629)) (node (lf 96111964126363120197550110) (lf 1117019159478976570) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 109412288176133265261609034) (lf 855785093665898508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424615)) (node (node (lf 15944730714125) (lf 1053968763756265500) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679500) (lf 8265123241897275113548) (lf 1679500) (lf 1679500)) (node (lf 1007715) (lf 792721500045443104) (lf 1007715) (lf 1007715)) (lf 9060171804)) (node (node (lf 15235080355) (lf 125358687682646) (lf 15235080355) (lf 15235080355)) (node (lf 2040023) (lf 9371981935014948159574) (lf 2040023) (lf 2040023)) (lf 3187075) (lf 136348770959424)))) (node (node (node (node (lf 548899) (lf 1117024658043895920) (lf 548899) (lf 548899)) (node (lf 3288653861) (lf 131956697071716) (lf 3288653861) (lf 3288653861)) (node (lf 122610245066955) (lf 8855491120846208843872) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 1302673) (lf 8486466127796380549144) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 9371981917422762115126) (lf 1499191) (lf 1499191)) (node (lf 7181459523) (lf 101166210138120) (lf 7181459523) (lf 7181459523)) (lf 3162439)) (node (node (lf 84023517546408279848181766) (lf 117653516058652) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644392003) (lf 1117009263874179136) (lf 6644392003) (lf 6644392003)) (node (lf 69826572574827) (lf 81369229721620) (lf 69826572574827) (lf 69826572574827)) (lf 3408249)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (node (lf 12396716473473078771728) (lf 9150666036628746534988) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523800679) (lf 8191147093527231856678) (lf 8523800679) (lf 8523800679)) (lf 524299))) (node (node (node (lf 7158066364012550996100) (lf 112160387203096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 963870381587251254) (lf 1433647) (lf 1433647)) (node (lf 6241820749) (lf 9372063010803357253738) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 3288473613) (lf 8634103130781108699160) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 1026932871938015290) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789605) (lf 5534689831825006821388) (lf 15369789605) (lf 15369789605)) (lf 3391829)) (node (node (lf 1261025489527685140) (lf 1080976068271767580) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 58829979623499) (lf 1080987063388209216) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735759) (lf 909809593470238742) (lf 140203907735759) (lf 140203907735759)) (lf 3383707)) (node (node (lf 53328528777241) (lf 14630469696) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698569875) (lf 9150611997831264501844) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 1071957878195994672) (lf 206716307161204) (lf 206716307161204)) (lf 16643981319))) (node (node (node (lf 188423) (lf 9371765728147973521432) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 8265060179407863906358) (lf 12819226795) (lf 12819226795)) (node (lf 123710025195727) (lf 104465953628222) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 3422773267) (lf 14227767324) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957843482) (lf 1026940568519524410) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892581) (lf 7453160222693544607756) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 50031738724379) (lf 1053962166686400540) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921925) (lf 8265096220299510841420) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171728) (lf 738678304516898848) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 963853892201398296)) (node (node (lf 2617548835) (lf 136353133035596) (lf 2617548835) (lf 2617548835)) (node (lf 14967038163) (lf 8412724221582542372950) (lf 14967038163) (lf 14967038163)) (node (lf 14093884496544902529086) (lf 111063023091786) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1144014369366392839))) (node (node (node (lf 1663115) (lf 1035911484024553496) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 9371909859828724056118) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 101165002031112) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 10182728842672787832836) (lf 1026920777309929500) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 140200551833759) (lf 1144046255204073530) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407411962059) (lf 6051225691885624573972) (lf 131407411962059) (lf 131407411962059)) (lf 3441003)) (node (node (lf 51129237020685) (lf 1080992560946429980) (lf 51129237020685) (lf 51129237020685)) (node (lf 6376005711) (lf 9150566957436944203852) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 101165807730720) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116557292929052)) (node (node (lf 6778298403) (lf 139652339056726) (lf 6778298403) (lf 6778298403)) (node (lf 16711950549) (lf 8412724223781565628506) (lf 16711950549) (lf 16711950549)) (lf 3318163) (lf 963886877550231636)))) (node (node (node (node (lf 1204357) (lf 83567178907672) (lf 1204357) (lf 1204357)) (node (lf 162730942447652) (lf 131956831289446) (lf 162730942447652) (lf 162730942447652)) (node (lf 122060489244874) (lf 9372063005305799114848) (lf 122060489244874) (lf 122060489244874)) (lf 3211535)) (node (node (lf 1433739) (lf 8265123213309972791320) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 9372062982216054931510) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 999895880608120840) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 118209782161559) (lf 126450682822684) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412128323) (lf 1035945568885194816) (lf 46734412128323) (lf 46734412128323)) (node (lf 69826572574767) (lf 828750302432985110) (lf 69826572574767) (lf 69826572574767)) (lf 3506553)) (node (node (lf 12819095707) (lf 13690830906) (lf 12819095707) (lf 12819095707)) (node (lf 5704933443) (lf 8265123246295321624660) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 101166210400294) (lf 7986798647) (lf 7986798647)) (lf 14362001419))) (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 1116992771199549494) (lf 7449485359) (lf 7449485359)) (node (lf 1826911) (lf 104461859536904) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 5435957257) (lf 8634112137980363456536) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 981901273039798330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400242012121219142) (lf 6124985642184786214924) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539285)) (node (node (lf 10268893333) (lf 1008922871206674460) (lf 10268893333) (lf 10268893333)) (node (lf 99740291233317385788735498) (lf 1080989262411497536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485231) (lf 828750302701420570) (lf 140203773485231) (lf 140203773485231)) (lf 3539327)) (node (node (lf 53330676293649) (lf 15704342592) (lf 53330676293649) (lf 53330676293649)) (node (lf 51132995510293) (lf 9150621005030519259220) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039993) (lf 104465953226814) (lf 2039993) (lf 2039993)) (lf 17046683655))) (node (node (node (lf 1368199) (lf 981868287690752024) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 9150503894947532996662) (lf 16040583343) (lf 16040583343)) (node (lf 140202833862815) (lf 12349038672) (lf 140202833862815) (lf 140202833862815)) (lf 3457321)) (node (node (lf 12013707411) (lf 15301640220) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 1144034160575987770) (lf 35738356244527) (lf 35738356244527)) (node (lf 2040037) (lf 828747003226963980) (lf 2040037) (lf 2040037)) (lf 3514795)) (node (node (lf 86871821664394) (lf 1035951066443415580) (lf 86871821664394) (lf 86871821664394)) (node (lf 59928551710733) (lf 8855392030659290234956) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175186096) (lf 828753601639006240) (lf 16175186096) (lf 16175186096)) (lf 1116976279532273688)) (node (node (lf 6644097059) (lf 125358553464916) (lf 6644097059) (lf 6644097059)) (node (lf 135804653068439) (lf 9371954913417183887446) (lf 135804653068439) (lf 135804653068439)) (lf 140204310257855) (lf 128652189450298))) (node (node (node (lf 9887797105876965343236) (lf 8412634115505134338072) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466531) (lf 9150566945342316298294) (lf 1466531) (lf 1466531)) (node (lf 53332555735073) (lf 82468069883912) (lf 53332555735073) (lf 53332555735073)) (lf 3277119)) (node (node (lf 10268876933) (lf 4295442460) (lf 10268876933) (lf 10268876933)) (node (lf 139650795946142) (lf 1008918473160097856) (lf 139650795946142) (lf 139650795946142)) (node (lf 130857656139978) (lf 6051252713483388846100) (lf 130857656139978) (lf 130857656139978)) (lf 3309935)) (node (node (lf 1302559) (lf 1144046255204073500) (lf 1302559) (lf 1302559)) (node (lf 7449731147) (lf 8855446073854818779212) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 999900283084193824) (lf 1859795) (lf 1859795)) (lf 125353386082332)) (node (node (lf 3691307043) (lf 128657491050586) (lf 3691307043) (lf 3691307043)) (node (lf 2040033) (lf 9150612001129799385178) (lf 2040033) (lf 2040033)) (lf 3482023) (lf 1008923973335646294))))) (node (node (node (node (node (lf 286725) (lf 1117012563684425818) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 126458870415456) (lf 100617059360931) (lf 100617059360931)) (node (lf 1794139) (lf 9372026973210245202010) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 112159649513604) (lf 9371864807339775852568) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466517) (lf 9150593966940080570422) (lf 1466517) (lf 1466517)) (node (lf 15101313184) (lf 765699900402040840) (lf 15101313184) (lf 15101313184)) (lf 3440961)) (node (node (lf 30238247673875) (lf 125351036928028) (lf 30238247673875) (lf 30238247673875)) (node (lf 1441187619047604256) (lf 1144026463994478656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7315742821) (lf 7010501419716539875348) (lf 7315742821) (lf 7315742821)) (lf 3359091)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 7453277329477995986980) (lf 958565) (lf 958565)) (lf 136348502523932))) (node (node (node (lf 1597575) (lf 1026904284635299864) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 139653681234026) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510321755) (lf 9150666049822886068324) (lf 6510321755) (lf 6510321755)) (lf 3178773)) (node (node (lf 1433759) (lf 9150566928849641881624) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 125351036977210) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772442787) (lf 12348686344) (lf 15772442787) (lf 15772442787)) (lf 3178833)) (node (node (lf 7896026205551489900678) (lf 954875276826345500) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11953940561512599404548) (lf 1026940568519524416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110621361578709332567638062) (lf 101165136642070) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391869)) (node (node (lf 1318945) (lf 15704342586) (lf 1318945) (lf 1318945)) (node (lf 14698586323) (lf 9150566961834990714964) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 828759099868315690) (lf 17114783959) (lf 17114783959)) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 981884780365217846) (lf 7449468967) (lf 7449468967)) (node (lf 53332690001951) (lf 101166210834470) (lf 53332690001951) (lf 53332690001951)) (lf 3391773)) (node (node (lf 11879456909) (lf 9150638986443679940632) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 1080980466318344250) (lf 16711622809) (lf 16711622809)) (node (lf 16577847527) (lf 666609715228344332) (lf 16577847527) (lf 16577847527)) (lf 3440987)) (node (node (lf 12416393365) (lf 1117009263874179100) (lf 12416393365) (lf 12416393365)) (node (lf 129207314768067) (lf 1117019159478976576) (lf 129207314768067) (lf 129207314768067)) (node (lf 8855513644349823500462) (lf 101165405175834) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 83572212072472)) (node (node (lf 88521290481808) (lf 117661435084876) (lf 88521290481808) (lf 88521290481808)) (node (lf 14295916693) (lf 9150666041026793046100) (lf 14295916693) (lf 14295916693)) (node (lf 1007725) (lf 1071961177267748926) (lf 1007725) (lf 1007725)) (lf 963870384875814966))) (node (node (node (lf 106507) (lf 1116976278525132824) (lf 106507) (lf 106507)) (node (lf 7583834161) (lf 8855392018564662329398) (lf 7583834161) (lf 7583834161)) (node (lf 140202699579551) (lf 720652908340805640) (lf 140202699579551) (lf 140202699579551)) (lf 3277107)) (node (node (lf 12013756563) (lf 17046683676) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 1080989262411497530) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030211084331) (lf 7010483400919983849484) (lf 61030211084331) (lf 61030211084331)) (lf 3506533)) (node (node (lf 18143888236565) (lf 1080989262411497500) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758972044) (lf 8855401037858544992332) (lf 13758972044) (lf 13758972044)) (node (lf 974947) (lf 6494019613846566944800) (lf 974947) (lf 974947)) (lf 100064618266652)) (node (node (lf 15235063971) (lf 139652204838996) (lf 15235063971) (lf 15235063971)) (node (lf 1843415) (lf 8634112172065223917654) (lf 1843415) (lf 1843415)) (lf 140203706269886) (lf 125351036977159)))) (node (node (node (node (lf 548875) (lf 1053968765702455398) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 139653010145376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 104576584825608357357961290) (lf 9371972933313251541088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178765)) (node (node (lf 81605370723245044590002182) (lf 8043744270026546003992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491669) (lf 9371972910223507357750) (lf 12416491669) (lf 12416491669)) (node (lf 7181492323) (lf 87965628104712) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 47832447049751) (lf 139646432919580) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033730115) (lf 1026937269984591936) (lf 5033730115) (lf 5033730115)) (node (lf 7315693645) (lf 101165002522644) (lf 7315693645) (lf 7315693645)) (lf 3506547)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (node (lf 62128917192721) (lf 9371981929517390020684) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 828755801064947750) (lf 8121147495) (lf 8121147495)) (lf 475143))) (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (node (lf 128654538793098) (lf 100059853570102) (lf 128654538793098) (lf 128654538793098)) (node (lf 6510321749) (lf 9150666050922397696102) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 1187857) (lf 9150593950447406153752) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 136347495432250) (lf 100617327796375) (lf 100617327796375)) (node (lf 13134604257418382426180) (lf 111055641018376) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342673)) (node (node (lf 13745439023113) (lf 1026932871938015260) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504854511622) (lf 1144034160575987776) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140203907735787) (lf 1071957876451164182) (lf 140203907735787) (lf 140203907735787)) (lf 3506557)) (node (node (lf 53330676293663) (lf 13690830912) (lf 53330676293663) (lf 53330676293663)) (node (lf 14430134467) (lf 8855446078252865290324) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 101166881488944) (lf 16577650871) (lf 16577650871)) (lf 16107044871))) (node (node (node (lf 90169886736517) (lf 8412535036313332006936) (lf 90169886736517) (lf 90169886736517)) (node (lf 12819243183) (lf 1116992771199598646) (lf 12819243183) (lf 12819243183)) (node (lf 105785658228184424664121374) (lf 855780694478536752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178785)) (node (node (lf 1543675923) (lf 475164) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 1117010363385823290) (lf 32439015923739) (lf 32439015923739)) (node (lf 135805726941351) (lf 8191020978444014092300) (lf 135805726941351) (lf 135805726941351)) (lf 3178845)) (node (node (lf 32437673631771) (lf 1117010363385823260) (lf 32437673631771) (lf 32437673631771)) (node (lf 8634058123378647646346) (lf 1144046255204073536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 6493992592248802672672) (lf 1974385) (lf 1974385)) (lf 83571943882776)) (node (node (lf 1008894837821472912) (lf 126457528238156) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 65426780905495) (lf 8412697199984778100822) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 12348686406) (lf 2089087) (lf 2089087)) (lf 1116992771199516679))) (node (node (node (lf 1155211) (lf 981868287690801176) (lf 1155211) (lf 1155211)) (node (lf 131953275027600) (lf 8412679167994082541622) (lf 131953275027600) (lf 131953275027600)) (node (lf 9371954918371161129118) (lf 693635708220506120) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522871)) (node (node (lf 46731190509587) (lf 954863182198259740) (lf 46731190509587) (lf 46731190509587)) (node (lf 96114251527134608588390430) (lf 1117021358502264890) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 109412288176133265261609002) (lf 101164465651724) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457383)) (node (node (lf 18143888187405) (lf 1080990361923141660) (lf 18143888187405) (lf 18143888187405)) (node (lf 1695823) (lf 8412697194487219961932) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 792721500716531744) (lf 1007699) (lf 1007699)) (lf 9328607260)) (node (node (lf 12013887651) (lf 126458199326806) (lf 12013887651) (lf 12013887651)) (node (lf 1761433) (lf 8855491115348650704982) (lf 1761433) (lf 1761433)) (lf 3195139) (lf 981896878281670732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050654123114616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 136354743648356) (lf 2617548809) (lf 2617548809)) (node (lf 122610245066907) (lf 9150639026026098540640) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 1433745) (lf 8634040080386325397528) (lf 1433745) (lf 1433745)) (node (lf 34638307680295) (lf 9150639002936354357302) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504023779) (lf 101166478606344) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 84023517546408279781031942) (lf 119852807749660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 1144030862041055296) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929839) (lf 909808493958610964) (lf 62129856929839) (lf 62129856929839)) (lf 3424633)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (node (lf 1728595) (lf 8412679184486756958292) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8781442903887011250214) (lf 8523800663) (lf 8523800663)) (lf 13691347020))) (node (node (node (lf 872488965) (lf 116558433779736) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 981884780365168694) (lf 3288719403) (lf 3288719403)) (node (lf 6241820701) (lf 9372063014101892137072) (lf 6241820701) (lf 6241820701)) (lf 3326231)) (node (node (lf 5435957261) (lf 8855464059666025971736) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1080976068271767610) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369781412) (lf 5682263784414951669772) (lf 15369781412) (lf 15369781412)) (lf 3424597)) (node (node (lf 1261025489527668744) (lf 1117004865827602460) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 58829979639883) (lf 1117015860944044096) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735727) (lf 6051252716781923729434) (lf 140203907735727) (lf 140203907735727)) (lf 3408255)) (node (node (lf 35736342732817) (lf 15033172032) (lf 35736342732817) (lf 35736342732817)) (node (lf 8043744303020015894674) (lf 9371972926716181774420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161204) (lf 8781505959779352690736) (lf 206716307161204) (lf 206716307161204)) (lf 16644104312))) (node (node (node (lf 319495) (lf 83567179153432) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 8412634131997808754742) (lf 16040452267) (lf 16040452267)) (node (lf 140202833862875) (lf 104465953677374) (lf 140202833862875) (lf 140202833862875)) (lf 3227943)) (node (node (lf 5570256915) (lf 14362001436) (lf 5570256915) (lf 5570256915)) (node (lf 11585104749883086422042) (lf 1053962166686400570) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1974503) (lf 675616915288408076) (lf 1974503) (lf 1974503)) (lf 3408225)) (node (node (lf 85231410240267290920763402) (lf 1080983764853276700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 51132727140427) (lf 8412670172889455689804) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657386792662171696) (lf 738678305187987488) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1035911486239457304)) (node (node (lf 2885984291) (lf 139651667968076) (lf 2885984291) (lf 2885984291)) (node (lf 14430134423) (lf 8486511197877514797142) (lf 14430134423) (lf 14430134423)) (node (lf 14093884496544902398014) (lf 122058139484240) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 9328656442))) (node (node (node (lf 1155085) (lf 1116976278525181976) (lf 1155085) (lf 1155085)) (node (lf 3959840803) (lf 8265123229802647207990) (lf 3959840803) (lf 3959840803)) (node (lf 53332690051153) (lf 720658405899026440) (lf 53332690051153) (lf 53332690051153)) (lf 3506491)) (node (node (lf 10182981046450943836164) (lf 1080963973643681820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015575691422) (lf 1144050653250650170) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407411962027) (lf 6125012668180596998164) (lf 131407411962027) (lf 131407411962027)) (lf 3457387)) (node (node (lf 10478164982626875818004) (lf 1117021358502264860) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7449747535) (lf 9371927886321861476428) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 101165807747104) (lf 2023651) (lf 2023651)) (lf 116557561364508)) (node (node (lf 15369281699) (lf 123159932829786) (lf 15369281699) (lf 15369281699)) (node (lf 15101239449) (lf 8634085152666482901082) (lf 15101239449) (lf 15101239449)) (lf 3326211) (lf 963886877818667092)))) (node (node (node (node (lf 1335429) (lf 954846689523630104) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (node (lf 122060489244826) (lf 9150621013826612281444) (lf 122060489244826) (lf 122060489244826)) (lf 3244303)) (node (node (lf 1695883) (lf 8412697165899917639704) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 112155286831162) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772475619) (lf 104465953177608) (lf 15772475619) (lf 15772475619)) (lf 3342663)) (node (node (lf 118209782145171) (lf 128649974513692) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042021443) (lf 1080981565829988416) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438324327) (lf 828753600967917590) (lf 69826438324327) (lf 69826438324327)) (lf 3539321)) (node (node (lf 14966579355) (lf 14227767354) (lf 14966579355) (lf 14966579355)) (node (lf 6107619411) (lf 8412697198885266473044) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 909828290939273254) (lf 7986667575) (lf 7986667575)) (lf 15033491552))) (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 1144014369366425654) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034775) (lf 747685507328426016) (lf 53332690034775) (lf 53332690034775)) (lf 3244315)) (node (node (lf 3288604689) (lf 8855473066865280729112) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 1008922871206674490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400242012121219110) (lf 6272559594774731063308) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 101715631349911) (lf 1026937269984591900) (lf 101715631349911) (lf 101715631349911)) (node (lf 120410416455883) (lf 1117018059967332416) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 7010483408616565243930) (lf 140203773452495) (lf 140203773452495)) (lf 9059926027)) (node (node (lf 87045020344130017658339344) (lf 16107044928) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12544308438262509879364) (lf 9371981933915436531796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040507) (lf 104465953243198) (lf 1040507) (lf 1040507)) (lf 17046683659))) (node (node (node (lf 1677795333) (lf 1008889885857628184) (lf 1677795333) (lf 1677795333)) (node (lf 1450033) (lf 9371864823832450269238) (lf 1450033) (lf 1450033)) (node (lf 140202699612375) (lf 130854232744046) (lf 140202699612375) (lf 140202699612375)) (lf 3195179)) (node (node (lf 14161191059) (lf 15435874332) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244511) (lf 1026943867054456890) (lf 35738356244511) (lf 35738356244511)) (node (lf 2040049) (lf 7010456379322219577356) (lf 2040049) (lf 2040049)) (lf 3375461)) (node (node (lf 981871590588432522) (lf 1053965465221333020) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 59928820162629) (lf 9150539935839179931724) (lf 59928820162629) (lf 59928820162629)) (node (lf 974965) (lf 747685503771656224) (lf 974965) (lf 974965)) (lf 1143997877296545816)) (node (node (lf 3422904355) (lf 126458065109076) (lf 3422904355) (lf 3422904355)) (node (lf 1108007568553951382) (lf 8486529212276024311894) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140203773386943) (lf 136348502523962))) (node (node (node (lf 112709673787525) (lf 8486421091800106762264) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466515) (lf 9371927874227233570870) (lf 1466515) (lf 1466515)) (node (lf 1585320401457348688) (lf 720660604922314760) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309887)) (node (node (lf 14295441557) (lf 112155286781980) (lf 14295441557) (lf 14295441557)) (node (lf 1144019320927797406) (lf 1026932871938015296) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 130857656139946) (lf 6125039689778361270292) (lf 130857656139946) (lf 130857656139946)) (lf 3342703)) (node (node (lf 2214846491) (lf 1144050653250650140) (lf 2214846491) (lf 2214846491)) (node (lf 6375989319) (lf 9150593979034708475980) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1071957877122252832) (lf 1859763) (lf 1859763)) (lf 126452897726492)) (node (node (lf 6912532515) (lf 131956025983066) (lf 6912532515) (lf 6912532515)) (node (lf 1843353) (lf 9371972930014716657754) (lf 1843353) (lf 1843353)) (lf 3514795) (lf 1035945571099918422))))) (node (node (node (node (node (lf 548869) (lf 1035951068658057312) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 128657893703776) (lf 127005875298467) (lf 127005875298467)) (node (lf 51133398278171) (lf 9372063002007264231514) (lf 51133398278171) (lf 51133398278171)) (lf 3227913)) (node (node (lf 253969) (lf 8043735262827291246616) (lf 253969) (lf 253969)) (node (lf 12013838485) (lf 8486529194683838267446) (lf 12013838485) (lf 12013838485)) (node (lf 1859683) (lf 792721498568917000) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 30238650343447) (lf 128649974464540) (lf 30238650343447) (lf 30238650343447)) (node (lf 1441187619047604256) (lf 963886874261880896) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7315742797) (lf 828753600833699860) (lf 7315742797) (lf 7315742797)) (lf 3391859)) (node (node (lf 4228112411) (lf 117659958689846) (lf 4228112411) (lf 4228112411)) (node (lf 16040845519) (lf 9371972922318135263308) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 855785095276511268) (lf 958549) (lf 958549)) (lf 136348770959388))) (node (node (node (lf 1204363) (lf 1080947480969052184) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 136355548954736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241869909) (lf 9372026978707803340900) (lf 6241869909) (lf 6241869909)) (lf 3195157)) (node (node (lf 1695903) (lf 9371927857734559154200) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 126450682822714) (lf 105015777091735) (lf 105015777091735)) (node (lf 8634112179769926238370) (lf 122058139484168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601)) (node (node (lf 7896026205551422750854) (lf 963882476215304220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 56630687883331) (lf 1035947767908483136) (lf 56630687883331) (lf 56630687883331)) (node (lf 110621361578709332299202606) (lf 101165136658454) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3416479)) (node (node (lf 18144022470681) (lf 16107044922) (lf 18144022470681) (lf 18144022470681)) (node (lf 14295916739) (lf 8412724220483030745172) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 101166478917674) (lf 17114783927) (lf 17114783927)) (lf 15435874315))) (node (node (node (lf 10000375941) (lf 819738698957897752) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1026920777310011446) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701903) (lf 101166881873968) (lf 69825498701903) (lf 69825498701903)) (lf 3440925)) (node (node (lf 11879587985) (lf 9150666008041444212760) (lf 11879587985) (lf 11879587985)) (node (lf 136351858475160) (lf 1117009263874179130) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040911015) (lf 666609715362562060) (lf 16040911015) (lf 16040911015)) (lf 3473755)) (node (node (lf 12416458905) (lf 1144030862041055260) (lf 12416458905) (lf 12416458905)) (node (lf 8043708269824413548682) (lf 1080992560946430016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762365821102) (lf 8191210137324945391642) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 10201653272)) (node (node (lf 1008894837821472912) (lf 119860458373196) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295908500) (lf 9372026969911710318676) (lf 14295908500) (lf 14295908500)) (node (lf 1007709) (lf 12348604484) (lf 1007709) (lf 1007709)) (lf 981884783653765174))) (node (node (node (lf 221195) (lf 1143997876692008984) (lf 221195) (lf 221195)) (node (lf 7583703057) (lf 9150539923744552026166) (lf 7583703057) (lf 7583703057)) (node (lf 9371954918371161194702) (lf 76970377445384) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3359031)) (node (node (lf 14161240211) (lf 100059450884124) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 1117018059967332410) (lf 69823350956063) (lf 69823350956063)) (node (lf 59930565173291) (lf 828753600296828940) (lf 59930565173291) (lf 59930565173291)) (lf 3359079)) (node (node (lf 18143888236557) (lf 1117018059967332380) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758972044) (lf 9150548943038434689100) (lf 13758972044) (lf 13758972044)) (node (lf 974931) (lf 828759099197227040) (lf 974931) (lf 974931)) (lf 100064886702108)) (node (node (lf 11476983971) (lf 119861129461846) (lf 11476983971) (lf 11476983971)) (node (lf 16711950551) (lf 8855473100950141190230) (lf 16711950551) (lf 16711950551)) (lf 1148553160883421374) (lf 126452897726528)))) (node (node (node (node (lf 286739) (lf 1117019160485757030) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 126459138850916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 104576584825608357357961242) (lf 8855473106447699329120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195149)) (node (node (lf 1187979) (lf 8265105198911463276568) (lf 1187979) (lf 1187979)) (node (lf 1351829) (lf 8855473083357955145782) (lf 1351829) (lf 1351829)) (node (lf 6913024067) (lf 101166075904008) (lf 6913024067) (lf 6913024067)) (lf 3195205)) (node (node (lf 84022336846697872777953286) (lf 112155286831132) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570601027) (lf 1035944469373550656) (lf 5570601027) (lf 5570601027)) (node (lf 1957999) (lf 8191210134026410508308) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (node (lf 12396644407632502292496) (lf 8855491109851092566092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 828759099599880230) (lf 8121147479) (lf 8121147479)) (lf 475147))) (node (node (node (lf 1597587) (lf 10201022488) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 918834384642457654) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510321741) (lf 9372063008604333998182) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 1140957193) (lf 9371954879332323426328) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 954875276826345530) (lf 105015642742935) (lf 105015642742935)) (node (lf 13134604257418382426148) (lf 5369266184) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342675)) (node (node (lf 18143619768329) (lf 1035940071326973980) (lf 18143619768329) (lf 18143619768329)) (node (lf 98531217821735768159698950) (lf 1026943867054456896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090799) (lf 909809593067536406) (lf 132507192090799) (lf 132507192090799)) (lf 3539325)) (node (node (lf 18143888220177) (lf 14227767360) (lf 18143888220177) (lf 18143888220177)) (node (lf 14430134419) (lf 9150593983432754987092) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957162926262) (lf 909828291610361904) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 16107233392))) (node (node (node (lf 1105927) (lf 8855256894083166552088) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 1144014369366474806) (lf 16040468655) (lf 16040468655)) (node (lf 105785658223678075989245982) (lf 96764875636784) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211553)) (node (node (lf 1812111379) (lf 524316) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1144031961552699450) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108016365720846502) (lf 8781316788803793485836) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162463)) (node (node (lf 50029859676187) (lf 1008926169741606940) (lf 50029859676187) (lf 50029859676187)) (node (lf 8634058124478159274122) (lf 1144050653250650176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946225) (lf 828752502127362080) (lf 62129856946225) (lf 62129856946225)) (lf 83571943931928)) (node (node (lf 123156108083344) (lf 128656551526476) (lf 123156108083344) (lf 123156108083344)) (node (lf 12618104422856248672326) (lf 8855419057754612645974) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826438225983) (lf 122058139484230) (lf 69826438225983) (lf 69826438225983)) (lf 1116992772206690358))) (node (node (node (lf 1269899) (lf 1008889885857677336) (lf 1269899) (lf 1269899)) (node (lf 16107577488) (lf 8486466144289054965814) (lf 16107577488) (lf 16107577488)) (node (lf 9371954918370892693662) (lf 720657306387382280) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3359035)) (node (node (lf 46731190542357) (lf 981884780365135900) (lf 46731190542357) (lf 46731190542357)) (node (lf 96114251522628260181950494) (lf 1144042956669141050) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 109412288176133265261412394) (lf 6493929535256949604372) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359083)) (node (node (lf 51129505521685) (lf 1117019159478976540) (lf 51129505521685) (lf 51129505521685)) (node (lf 5436465227) (lf 8486484170782192386124) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 8191147090228696973344) (lf 811091) (lf 811091)) (lf 9328656412)) (node (node (lf 15235113123) (lf 131955757547606) (lf 15235113123) (lf 15235113123)) (node (lf 16711868569) (lf 9150639020528540401750) (lf 16711868569) (lf 16711868569)) (lf 3252619) (lf 1008918476045942860)))) (node (node (node (node (lf 1106053) (lf 10200776728) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 139653278580836) (lf 3288653833) (lf 3288653833)) (node (lf 122610245001371) (lf 9150666047623862812768) (lf 122610245001371) (lf 122610245001371)) (lf 3326221)) (node (node (lf 1695889) (lf 8855401009271242670104) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 9150666024534118629430) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772459235) (lf 101166881308680) (lf 15772459235) (lf 15772459235)) (lf 3227975)) (node (node (lf 100615582834835) (lf 123151745286172) (lf 100615582834835) (lf 100615582834835)) (node (lf 15235375299) (lf 981902372551442496) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574823) (lf 6125039690877872898070) (lf 69826572574823) (lf 69826572574823)) (lf 3449251)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (node (lf 5839167571) (lf 8486466160781729382484) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 855785095410728998) (lf 8523800631) (lf 8523800631)) (lf 14228185172))) (node (node (node (lf 1409359877) (lf 119856968712216) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 1026920777309962294) (lf 3288719399) (lf 3288719399)) (node (lf 6241755165) (lf 87969184874504) (lf 6241755165) (lf 6241755165)) (lf 3490073)) (node (node (lf 2214731785) (lf 9150611964845915668504) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1117004865827602490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 5903624713299868942348) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 88520954929301) (lf 1144026463994478620) (lf 88520954929301) (lf 88520954929301)) (node (lf 99739700883462732043010058) (lf 1144037459110920256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485287) (lf 6125039693076896153626) (lf 140203773485287) (lf 140203773485287)) (lf 3441023)) (node (node (lf 53330676293661) (lf 15301640256) (lf 53330676293661) (lf 53330676293661)) (node (lf 1744981) (lf 8634112170965712289876) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 96762392526896) (lf 206716307161204) (lf 206716307161204)) (lf 16643981323))) (node (node (node (lf 581639) (lf 918817891968040984) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 8486421108292781178934) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862871) (lf 12349038660) (lf 140202833862871) (lf 140202833862871)) (lf 3260711)) (node (node (lf 10134659219) (lf 14630469660) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1080983764853276730) (lf 1564735) (lf 1564735)) (node (lf 2040039) (lf 6051225687487578062860) (lf 2040039) (lf 2040039)) (lf 3440993)) (node (node (lf 85232590831888008332066826) (lf 1117012562409111580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535388921869) (lf 8486457149184428113996) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527724592) (lf 8191093047033168429088) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1080947482513244184)) (node (node (lf 2886000675) (lf 119860995244116) (lf 2886000675) (lf 2886000675)) (node (lf 14967038103) (lf 8855446079352376918102) (lf 14967038103) (lf 14967038103)) (node (lf 14093884496544365527102) (lf 130854232637520) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 119856096297018))) (node (node (node (lf 9887580933094851559428) (lf 1143997876692058136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 8412697182392592056374) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332690051105) (lf 792716001010696200) (lf 53332690051105) (lf 53332690051105)) (lf 3522875)) (node (node (lf 10268876947) (lf 1116992771199516700) (lf 10268876947) (lf 10268876947)) (node (lf 139650796011694) (lf 954875276826345536) (lf 139650796011694) (lf 139650796011694)) (node (lf 131407411765419) (lf 828747003763834900) (lf 131407411765419) (lf 131407411765419)) (lf 3244399)) (node (node (lf 10478164982626875817996) (lf 1144042956669141020) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 909828290536620064) (lf 2023635) (lf 2023635)) (lf 117656804573212)) (node (node (lf 15369281669) (lf 125358956118106) (lf 15369281669) (lf 15369281669)) (node (lf 2040021) (lf 9150593986731289870426) (lf 2040021) (lf 2040021)) (lf 3350935) (lf 1117009264881107028)))) (node (node (node (node (lf 1597573) (lf 963853888912588824) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 139653412798566) (lf 58827831894059) (lf 58827831894059)) (node (lf 122060489179290) (lf 8855491123045232099428) (lf 122060489179290) (lf 122060489179290)) (lf 3260687)) (node (node (lf 1302663) (lf 8486484142194890063896) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 116553870213178) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 12348588040) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 6715326495144419672198) (lf 131948912050204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55531042086981) (lf 1117010363385823296) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438291535) (lf 828759098526138390) (lf 69826438291535) (lf 69826438291535)) (lf 3187075)) (node (node (lf 12819095703) (lf 14630469690) (lf 12819095703) (lf 12819095703)) (node (lf 5839151123) (lf 8486484175180238897236) (lf 5839151123) (lf 5839151123)) (node (lf 17114800375) (lf 101166210482214) (lf 17114800375) (lf 17114800375)) (lf 15033171979))) (node (node (node (lf 4630618117) (lf 128653061865496) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 918834384642506806) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701915) (lf 792721503199559712) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 5436088337) (lf 9150620972045170425880) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 1026937269984591930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400238163494748198) (lf 6493920523659648335884) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424599)) (node (node (lf 10805780631) (lf 1035944469373550620) (lf 10805780631) (lf 10805780631)) (node (lf 120410282221763) (lf 1144039658134208576) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452463) (lf 828753601236353050) (lf 140203773452463) (lf 140203773452463)) (lf 100064618266635)) (node (node (lf 87046200935750735069642768) (lf 16643981376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12544308438262509879316) (lf 8855491114249139077204) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007723) (lf 909831590682116158) (lf 1007723) (lf 1007723)) (lf 100064886734902))) (node (node (node (lf 1677860873) (lf 1026904284635545624) (lf 1677860873) (lf 1677860873)) (node (lf 4362477615) (lf 8043735279319965663286) (lf 4362477615) (lf 4362477615)) (node (lf 140202699612367) (lf 999903578733396030) (lf 140202699612367) (lf 140202699612367)) (lf 3260715)) (node (node (lf 10403111059) (lf 15704342556) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956091) (lf 1080987063388209210) (lf 69823350956091) (lf 69823350956091)) (node (lf 136355549855972) (lf 6051252709085342334988) (lf 136355549855972) (lf 136355549855972)) (lf 3391845)) (node (node (lf 119857371897994) (lf 1080987063388209180) (lf 119857371897994) (lf 119857371897994)) (node (lf 44535388872717) (lf 9371900864724097204300) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 7453232291282698944544) (lf 958547) (lf 958547)) (lf 1105948)) (node (node (lf 11208532131) (lf 128657088397396) (lf 11208532131) (lf 11208532131)) (node (lf 15101255893) (lf 8855464093750886432854) (lf 15101255893) (lf 15101255893)) (lf 140204243271902) (lf 139647305891898))) (node (node (node (lf 79174300680324) (lf 8633995044390051610648) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388643) (lf 8412724203990356328502) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457348640) (lf 101165404733448) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3350935)) (node (node (lf 14295408773) (lf 116553870163996) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 1035940071326974016) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857655943338) (lf 6493974571253223391252) (lf 130857655943338) (lf 130857655943338)) (lf 3408241)) (node (node (lf 2214846487) (lf 12214288438) (lf 2214846487) (lf 2214846487)) (node (lf 7449731143) (lf 9371954907919625748556) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 8191210140623480274976) (lf 1728691) (lf 1728691)) (lf 128651921014812)) (node (node (lf 3691372583) (lf 136354072559706) (lf 3691372583) (lf 3691372583)) (node (lf 16711950489) (lf 9150621008329054142554) (lf 16711950489) (lf 16711950489)) (lf 3547567) (lf 1117010364392734806))))))
set_option maxRecDepth 524288 in
private def p25354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194e37c86528bdb1c842f6468f8e421a3a2e5c72f0b951c3639685ca8e171c942e547058e46172a366c72b0b951abe39485ca8ae71c342b946658e1615ca2fac7050ae510e6366843887431abc1d042778cca09da00ac5f5002917c62f880148bdb17b400a45e98bd20052770c2cb030e08fc175469381a2014c3494e8780b63a1a74cc5c11d3117562de85d49c3301c470c4e1b80e2386a707c0711c1d0d1e0398346810b01b4042420980b608221a4c07306910d36039834c8423016c108420d80b60832105c05b0415083e02d820e845301c4114422b80e208aa116c071045937c60388df0845f01c4117411f80b2047a092c0590249049e02c8126810301b4040408380da020a091c0590245048602c812082bb01bc0ae415b80de056a0b0c06f02c1195e32881bc826f064c02c81370cad3b7e251803280ff01b403f4edd80923b6e03680c300fd3b6624181c89daf0eac2104e8d8a5a179231fce8d0c7d19f6369867c9dab110c4f346a38cfe1a8a31cc71f0c713b4e0c980aa9be7077c0fc465d8cba089a30fc0711be5023630f808c9cdb39b403d4eb591ce0b9447d463181e618ae37c862a8c3b014404680510c3a1c3c3188eb5021d3b460348e789d9f17bc3014ecd80a201ac2fb8ec09d6f0c4475b46a18e421a8272fc071049202aa1a5c07306951a5e0468e5f0221186604686190c3a1c7c38786030d2e01840038328869f01cc1a74ecb80b6092c0554ec7830e019c7634ec988e60e4a763c0d1052e39e2762c09704d90096012834e9d8700d403d4ec186de0144188832a9d7f01441954ebd8d4a0e42012c0250155188e311808c9d770a3415c4eb980a204bc0884eb789d20cea75ac293041111ae23c846a9d67181c3544eb18bee0cb2757c61901191c1e39387070ae53ab616082b89d57014401d80609d5311e41c94ea785be28d233dc6f90cf53a96730863c9cab00540468e550bd919863698660846301c41184ea380b206841eb81208d231c3c348469d8cfe1a72750c55904d939b6736808c8c37186c046446b811a0e4c23586189d3f00dc02880b702ca018431380f29d3b3a241844e5983be396274dc6070c21088e16582229d3310941ce843d081d3a5e21e8c0c9c97016c7254e9580d2088a749ce831d23086c32d87189d07160c7414e8f85be0c02338c7270ce13a3637c865e8c2b198436986149d1703141344e7180da03147384e898e2a1a12743c24b041116d62da85cb0e261c9c392465b8e06196a2dbc5830732109c2db45fd8bfa1ae2725c24b1c953a1636b847e9d07162c2da4e818e6a1b0e39386c28d030994180466f8cde1ccc34047158e2e1c52310c62101191ace39386b28c030c04300866e8bab165422185d49cff09cc17482d09cfb030c72d47318e661cc471e46278c4e1c843024e4d812602647264e7b844a19760468e550cb9195638786548c0f1c3c3034e7980a6023472f81149cef1ccc337460f8e42183a6fac5730b9637d43824e758baa39ce2e58df50e6139c6024807e9cdf1c8432e4e6d8c321c7c30645f78d3a02342fb86229cd718740464e69811a0cac30e8e678e1e1a5a732c0d11cb9398e72f808c9cbb39740464e618e1e18c272fc6310e1e187272ec61f1c16043a72dc06d1c9918b638f862c9cb3095c02d82a50411395e37c863e8d270614087463b8e4218ea118c1e1046117be38f86928bd70dc402b8189011a186430e85eb0bde1a9434b838f087a0ca272ac7210c35057e037815e9ca7024c134465781ae047a319c6330df2195a327c1bd01e6193c727c7210c4d38160388e4e8cb301cc70245f38be61962378c7270de1394632c808d0be61882727c2530459058e03780df02c53936023807e9c97077c1044e4980b6095c0ef820a8e0315542fdc5fb0e01391e2c585d31c8b379c2d94de980de058a17cc58b1bd10bde17c80a505ed19b629885e08bff17fc3364e4383d207ac2c045b7877e1ae42db85fd8bfa1c6a720c431036611fa340c681060538fe0a981749c7b162c7174e279c4e19ba2fcc7150bf21a141804e3b815211ba300c6010d0138e61328a129c6f165c2ea4e3586060a74719c6810ccf1ccc3334e318d661c9c36a4e2f8b7a1752716c10b05391c2638485728c8f191c35ac7170d6938ae2cf85e08c6f17f431b46758d921b6c33a4e298d621b0639986c09c4f1ccc3884e25818e09a2711c15311b538862fc866b0539387e20785730d8a1c5c38446bd8e661af270ec02d005e129a70dc25304513866128822a9c2f0c8c00a868d0e3e17a270ac34306c5384e2d9847d0daf1c5438b86d69c23165c172829a9c1f078411446798e3e19e20e3c097014e071a706c6991c171be43194e09813a028c0194e078b961b8438b872883c7078c0f285809c0b0e0c1a74e03870e02aa700c0dd076937fe0cb8468850f0a1c2c046cf8e3e1b3a0e7c091013e072a0e4c1cf012607226fec0a5039537ee063826c88d71c7c352446788d6029c2334df98b960c0439287270d0537de0fb81f5006537d639987229be709541164df183ce08a26f7c5830b6a12bc6f6c7130dbf1c9c36f4deb8b8210a419984109bd316d42e98de78e22379639987309bc7160c2c785b682bb039c0ae4de18b0616442db4ddf874e0ea40194ddd8b8609cc16c82ce9bb710942e0843d073a10322d9c5830b65) (q (ReplayFast.packedGroup 6 0x3b5a67cc03500c23a6c38447bf8b2209cc16c8e348edb17f41df40638eda1efc0314cdd9ed21aba3efcf7f07791f662c185b30e261f5636f86db0ad612ba3dfc0270132050408f4741829e17de67c816d19b9053e0b28167198504de26a826c80c71f543df80270132049c04d82f500e601b403781371fa2018c0a783ab08460b9422e87de826f1f543df8099004e049c04d82f5011e01b4037813703963c343ef82e51a8633ac0b58d0a80c701b47e8814f05b2018c3eb414f99d6059c6b840639fa2053c3a083c900e601b403182e105ca1f7c78687d9036e338c6bb8c891aea02bc18883770bee0ca27e8c06f1a76350c0db82d905ca1f6478687de9f9f09440f3820a9f9b092c7e24fcb83da07bc2c04fc99bb610f436186d508fd3f1e03482350c413f160ef820a9f87120c2374fc189720cb27dfc0d10d2d3ef603583790d3d3eee2c985d29f73031c0ca80aa9f6f031c7dac19701553ece1248e0e9f6306547cd4faf805e3e4c6ef81009f5b14247c647318e621c427d5cded0b653ea61ab835319893e9e2aa8fa58bf61c6279bcf3706513a06740840e8c4f03cc31380609f47030c66546638df2198a30ac0770c2a3a527d0c25705e93e7e36c870c9f3b03340688cb49f37093417a4f99832a0bd27cbc5ed0c091a5e02986969f2b115c17b4f93893e3e462d585809cc705fc73181129f1f066c12982f484df0314040426b84de02541354f8d891212ba7c5c397077d3e1e1cb8f869f131b6439c4f878baa0efc35a87369f0b0eac20e4f8384aa383a379c6e10de53e0636685fb0aad3dfe35c870c9efb10fc212847e9e9b14147a64f7b8d661b7c256856f07793de61d283c685a70b7c1694f778b5a0f727bac44308fd3dce13c82909ee303640ad4f6f8b5a046c15c4f6d8d6a19ca7b5c34308353da635a83be9ecf094c17d4f65893612640194f4b88623d2a7b1c3a5083513be03580690a0613ba7a0c4271e813d8629a80aa9ebf163c7aec5b31eb73a241814f599e8a1bca7abc1a509093d5612d85449ea7066c7934f519cee190a7a7c5cb0ac616ca7a6c06b00d213c27a5c06700ca3d260db81769e8f1b147a2c7150b6513c624584f09e870e142a24f418732104279fc5a50bcd0dee035837b0d3d3cf603680c30155199625e86ed0cc90bbe16582ee9e77127427d42eb84720bfc310867d05d501ee0598359007e01ea79cc03b06563cde76780609e6b066406f815a882b10540ae4f3381ca056a798c18b052e043a797c3d7024d3cb606c8f2b8322056a794c0b5007e0d7c03d4f2782b6057c073841a9ddf031c7774edf894a3b7a792c5cd08e13c8e0ca8f1e9e43129c2c04f1f818e071278ec0a503893c6e2d385de9e33031c0e280a504d11976034823f0596197278bc5330bbd3c561cc840c9ca702947294f1386e61a7a788c0c51cb53c3e01a80609e1b169422b85e29e1700d41af80611d3601e2777c1931ddd3c2600180609e0f068408f4f058a72177a3c0c5010f013b960cf824d1dc93c0e29684fe9d43093c7504ed380b23b4a75cceb907253c061268e249dff00e40304efd83460bd277dc2cb030e0552701c1a31c053be618583289def0934134401380260caa773c3871dcd380e12d8e029deb125c2804ee78bba3b9a775c10f1dd603ca779c35f00f13bc670585f09ddf04f40e24eed83c607e2775c62d0c493ba61e581149d7b1a7c75e4ee784b61522752c1111d4a055a292c6210da61492772c2a705e93afe75f82f49dc7177417b4ecd886e391a763c1550c7e089a761c2f705ea169475fc25b0bbd3ae623981cc9d6f0c2c1954eaf8b4a177a754c0d7023d3a7e34485ca9cff142436d4e758d4a0e3a0dec1bd0ca2181c0304e6d80ee184431480f29c8f172c71bc68906051cce0c4869e8e5f169422b85de8e5b1cb40904693825e1a4a396c5ad056d0af6024807e856b0ad42bc82bc8cbf197c33d82ea8c3b016c30e45eb80ce17aa395c0651cd91ca62de8e748e4f0ddc766422380d2088a392c0bb071d1c8e1b98ea88e4301ac75b471f84863b1a38bc0cf1d3d0be62de82f88e1f05fc75c470b86e23afa384c0651d851c0e2e18e7e8dfb16f472346fb8b7a38da030c05100c113be2df84ee89e316fc27844ed8b7e13b2275c5bf09d510362e0840c82ab019c0aa407b80ca01ea112c0690449055e033815682b3019c0ac432b80ae0caa03bc06500ed0ce603583388653015c194432f80ae0cba196c0570659080e02a8202822b014c08a411180a60442089c0530225043e029810e866f01ac19b407980ca01e21e1c58707850f062c383c0877f161c1df422780d2089a19dc06b067517462de85d0859f170c16744118b821042207c5c1081d0b562e182d485a7170c16942d18b860b422dcc5830b710ef62c383bc8ba716f42e945d78b7a175a258c585096112b62c284ac895f161425746f58e2e1c22375c7170dd51afe38b86be8cd71c5c33546e18e2e1b8236dc7270e15191639386448c531c3c314469f8e3e3aba2f4c71f0bd11a2e38f869e8d131a2c34446778d1619da325c68b0c951b6636d86d88d931b6c36446b98db61ae2324c6db0c911bbe38186f48ddb1c0c37646e38e061b8a2fac7330be91b9e39986ee8cff1ccc37343a18cfe0e8237cc67f0df91ab633f86ac8da71b4c37d42778df209da368c6f90da1) (ReplayFast.packedGroup 6 0x1c4c741504b8a063092824c7130b65411e0d98870a08b167c2f15043836e2d2a820c191039540fe61885091841001611c80049e5f0684797465d830e19727f8c0bb1fe10bbe11f82ee8e4f02ec393500d80aa40327f6c1891fd93f061bf8fc09de702d47794fb9849a3ee27e1c1971f853c2e05a8f0a844708fc1114723817e1c8a390c3770e411c5e0988716a0430dbc810503d833a318a710c5031c41407e17286fa9be310b47c54709815e1c226c2c4c3203d10560ce8414993309446f84c919932324410b8d849933084c10a8c98a0770e2c23e45fd8bfa378a81cc1df041140de125820e8c331864000800d1e6d40d60ef820ca0671a7c0068328a06315fc15d502f870a095427b854488db0e1c0d185dd08d93f9e0eb8fe6971f11747c24929884e24a25c0d02f171e142c2848b80971f40bc60f850d171d40be28185070a0a2e0a494c435086624a2443c5990b1e1654617481d910e10ac40e502d91a2236c18f88d2a05707840fc5029874a1072813c19d1ee1409605a83750e5538fe2158e3ea04712840194e458b1639142e85021861a0d4c19b4e1983ce386278dc2fb1e360bd22a1c4a3068213ea156c07300b20acc1568e430b020c5c01945418a8202a42a146eb8a2e174c39b866b0dd60a6c2b884bca03f15d42bd8e43203b092c105501b86160dc41af803f1e521cac30881091cce0ca280cc50d0959405e2138399077940562fc85b8a0273e7c24046878612120436c8686a02315dc2bf82bea01704a4805500f831a0f2c088500d80d2075c2f6500b813e02440e24ff98af60f1a7dfc5a907b93d5e21d8f568e631cc47414cb1814202441364c6b99620d6463543ef884e0fba0edc4f7045507660ed81d90be93ce62d985f50e21349634c8e671c1639ac004811098db122c28284ae8fd31e140db87e898cb125425a4c63882e37a21bdc37b0c051ff624484ac8ff734940978d728fcf162c2e847e1868613ea3e4c2df1c791f0618883368eaf06147df47558eaa31bc630816718d91d563aa8c6502d631f23aac16d02ca318a3a7c7c11e7216ec050809100b6100426e84d70e9e1d5c136875504ca363a3e0cf39013e024409481cd0b7602841f584dd09ae09b43e48ff90f82359a3e4c05b00b21f243f087e70216080468e47c9813e024409481cd00b601643fe87fb0372042c3e48d1c8ffb016c02c8d5b1a36042c3fe5009885a11fa6ecc0591bb1401e2128728a00b0c842f650038a12340a800c39707793ce62d082c31fe9201e13283088f970c2c79c47c18f8209943e547c98f92080440347558eaa1d2a3fec7fd04021f126ecccf11bb231cc02c8fff825631e26ecc05919e23222680c021002e0402678cd01025e04c46784d019a0204b468d4115840618cc08a4d7b825e35ea6e7cdcf097237627fec3011ff71a2439d4ff98f9206e43e047fb8ff606e43f0475584021d523a6c2d90e993fde02c8d27194204bc6ba4d83842e08546c14ff580b6016413c82ba9fe7085c6d64ff18c121a64194800700c138d60c281871c6938ce71983029fdf025c04a85dd0a951906067816b02ad18562d385e0800b0b2c00281550006003c30a40058c82395c33086130446001403b4fed8816056230ac2350c293fae1d68fe9862e16027f3c23d04053f960c581149fc73d6c2dc4fe18d6a1a127efc3e51fbd2e8e1c284f3062e0d224aac955084e10ac4a14955974610d44aa4fdf8b1e27ba363c6ef0d8d3f7609082be9fb7016c10580290155387e21585c104e6054c70f4fd98a623f5e2d185de9fab16342d94fd187463e1e2d685809f07122c2564f7f885a3e1a76bc4971dea3e0c27d4e7386860da2716c425087e1032710c511091a13aa6cac2e5060535de6c68d9d09d2368a6a1c4e91b2934c635e83d099ab10d40778f8a8cdb168c3364cd19a6233541a98cd09a630d5c1ac8d309a073e7c23f45738ae633de35c83bc99cb143c2e948159a0233dc0b38cc08f5701cc038850d0a0e1e8c77a87aa900b33ec0b38cb885f3160c17482f886cf01cc03683668fd7160c2da47d1891612ba3c3c07300de115420f4779866610321f7c399077d040e039806f020504f62ce8e2c8273170c7bf4103874a1082031c7eb0206018c0138099023e049c04d82f5027a0fbc09c82c50f0d17de260858087df0fbc3c3827300e601bc2fb867705a2054c76b88048bef01bc39d85f7100a054c6a145f780e601bc1d587790846205421d86fa827b009c04c811f024e0fbc3e84139827a04e42fb47eb8206018c0138099023e049c1f787d105b21faa3f1c6cd0bf6154a380c7010d991f1e36687bf8dc612b23d8ce730ba51de6039806f07561174211476f80e601c478147678f56140c3d845f780da01bc0a7c14f0bed040e3bc80270132047c0a0813f0276018c0818fd10ecd040e0318099004e049c08f8779028204fc09d83e302063f443b74779804e026408f8127027635dc3bc47818b223da20a7c14f1a0605ac672477980c61de43e3859104e6040c04d809900da0bd43f182d90f7e0a740a782d10eeb19c4334476f8b2209cc2c185c300e601c43ba876f0732109c16c829d0cd219c438386db1bba121c27387809a7b388439b45f78bee34f27e9c5ff05393f460a9806d00de34ec66d816d19ed3da614e85b30bff17fc38e4e9b887e103a6bbc07300de))) (q (ReplayFast.packedGroup 6 0x143c27e516d84ae082a87fd0ff084145ae1e58756a2d32bd416c8a9aa2cf160c83b516585be0c0a8abc2791f0d453619f83628e5b1cb415a50bf9f2210826f5cdeb217e2e927e9c58b1fa63a0a8a4c5ab22b616026c1d14922ad323e8a68c8f1b0636028b1cb1305be2b1a8b0c2bb22bf038c2c0515d812a024c17d43af8b5a0eba297c5010a5e08a28adc27f22b50a8e1518580a2a30f641ea85808a97025404b854a93e72834500843d13e545368a8914ca2b70a04019515984b2082a2ebc5d10bae164c57582df1689455e55682e9149945562218bd0a2a72bb428e8aeaa2a308641098c9294670b7c1728a32a29f0b7c167486785b2219a892cc9d1a1604c46b848a7a24a226c224888e9133229c21e8898a29b363c6c18c968c33015c30c514b953e0ba4520514985ca0b7c51d514794d22b246ee8b1481b7036c06e8580a267162c8995145832e11ba8a1c19505f545060eb865ca27f0b7c829508d885242325f5c58d17d544f628587eaa2770ec41a45139891613aa5e7c399072e2f3a89bc2e5060144d61cc8397162d42162c29084a21f443c38251338b2a165c538473b85ca1cec8415131812e11c26f5c399073a2e62363c6c71bd5408e24f9022a25f4384019512d889227a2895c0bf1d791cde39b85d49a6334c43884ded8a0a37b235fc39d0d7d44a609482c6a0db14145114fad8eda16e23e8c7d10b71277e28289de9bdb16cc3e8cded0fa11afe2ce810b087a1afc2074e818b2a0e742248e811c5d0096039802498331b847d64c11a0da304460c51278716404a508ca110a0614145094ed5887e3b52892c43f08862232891c48b09d944862df8e071f05447e246859b0a22447610084bc8d7f1afc1e8511b870611a288cc3851fd20d3a854c031076941ee1e0907b1f05429e85390a8a13b161484e4cf7863e33da88bc09708dd0eb61d68df6a22b0e1c23450978b4617827d2c3ad212d155e7d28556a227144c876511186620d8a887c6c1081d41c62219070a21b09942aa4c118a223042885c6db0e6a1742884c5bd0b7e30ca7c8c38306912e6e2df86da8bd317a4346832496d710ec2f14b5396d62d4c217842516a12d4e5a984291735125624a8f909d370e6474d510793be140c4f051058b22163453146eb8b2e1baa881cbf707322eba880c33d06c543fe1c1846ea1fb162c2c8858d152543ee04b84689d8b02a47624f4f8e3a3d3a87cc5130fcd43de512850713a943d6512850314511b1636285070a062742732c0531cc927ee4fe850313f543ce5118503144d43c6511850713a5174e7fe85d2a1df140c50450ed9f4e3a0a875c5170aa543a62218e44a1cf1b6c34183089443110c72046c58d8a28824e7c431085e24c2362c50b139d1afe35f86c4942328842848a1092a710c42128952a1cb0e742064bcd887e2f32871c2e50ba943862d584a18942160286fc0c500fd2f66224843f17b1437686e8bf70856258286ec4250862255a86ac57b0aee435286dc9b51366376c4d850d99b3e085c65250d7922a109448b50d5840e133a869c44917a5434674285b2a19f16a42c050cd8a0a236a865c505136d2df65be8935085e25825bec43708622df2843c2e51bc2421c38884771bca1bea864d0c9085e10c44964afba1962bec21b8916a19710bc218890ea1932ddc21b895896ff43245bf843712c543262178431126d431e1d2804b078d43165cf842916ad24ee8628425085624ea862cb9b086224e22fcc5f90b65430e287825d0ab53eae2828fab1f0538a62138e2899ef3e0c372ccf70dc943061cc90bf872e2f424a7c435129d38a618f8e28a12b42542d94fbb884e10cc5b6434b9f760d2a3efc50d063e1f7a4a7c427085a253a85ec51d0b26174285dc31f1ef52dae2138433085a2daa850d0a10dc942e622185d0a16f10b447850b5891216346f750b3836e0c22858c5ab05753e262218f888fbf161c3ef50af8b3e177a856c04901093fa618a8fe8a14f14148534fbb8152025c7dd50ab891a147427550a9942214344e750a78a0e272a7ddc2691f7524ae49590a7124a10bc49d50a7886210dc5a9492b886610b421a892aa14b251421b8b5c95ef2bdc21b8910a14706dc72350a18d720f0a84fc14b1f093eee1c2855a9c6f14747dd473b9c6e1cea84ec5bf0916141484dce07095d426612d855aa12f16942c050958e261b0c6ed5093836e06c445450918b52133a44ecddb1139423e21e8d02a11b16542248728a08f411c48c4bcd88862f32845c1b721130b647ad508785ca3d6a2dac58f0b694216284907689e31bbc2784e9d9d3a16ca278c50509e1420e2cb82e50ba5420618b834ea0ff16fc246858d1e7141f61e0907b8d721b9283cc5a3099d3d662c68f591c413d1e2c58f4720cd41568388737a0aa1cda0b1c19902c541de36d90758e2616e27f5cfeb069d41ce24485090f8d41c62c985170ba141be8378bbe968f2d1c28b8b40a0df145c5db506d8a261474607506b8a2614745dc5069836e25d2833c3991c5941967008580875f0ebc2c04e2987323d0471483bca0c710fc398506181823af282fc0ef0b6d417605281cc8daf1b5c2dc505b8a222ef27c4c5d51f12402282cc6b90e363a0a82bc5130df93f867f08df09eb73d6c6f050558e2a3a0a829c5171f75414612a855aa09f06440554e6380a6398a826c5bd0db6) (q (ReplayFast.packedGroup 6 0x22e44b48bb515d2465c5fe4fff8a1a275266dc50d1065205666d8814951b2a3459f82d915d1360e6c18a4705d22a926c1c2e505be28da68ac97f1302266417489c092ff25fc4cb82d91355219e423886710ed211e4238852993f360c7ff44bf891212fa56ac5c10b862b523fdc7fb193d344e7d48d1286b3485c68a83591995485e1af835319913c5e22c8f1699f302bc67c47d986a61f6290ac3cb17b91a1e2188686a4271a5c692921180220ca2423c84710912c86125826894d329a456482d916292b3e5678a7305b22c8239dc1b10e752d5e21a843716ad47be16f91eea24f06dc71f50cf8746433a809c2c11ee5395621791268fb7170c2df87da9c4f16fc8094cfb87161202401c39901de0efa3f7cde11c4e37723ebc5c10b861f5a3f6c8030fde10943f64803885210bc4014cf39ae204bc6914cdf825a342a402c80519e5054666f8d3502d633ea0a6c14d02a23952907c16b19c1483604d809905f5108e1d58422a41716fc28384370db512862d184a0957b2af4481842d11fd2af62188435157910862108cef08352c2e5858431122148264a2842d12c1481e218842d12794816902842b084e23fa902c901086a2aea568d20515a210c448052058856109448150d7a1ae10c42158b2288a70cf4229841a9deb10bc21b890297eb01c40398ef492a7254c4ae842b17e9480e2df92018a061faa757c45d1d5d47fe21886daa3fb0c7c7c14ecf882e37fa1d0cecf045900561d08014a3f717bc346512181763aaa457c5052241229e2318f16822312440884899914e226445751f98b560afa8fbc49d09f944762cd911ca3eb12748f9c53709f947c616c91ef8b8637e28f6c4231e6a0f728f5c2f3024147a618a8413069d409e210902708353dee7bd9048a3cf011c0425195870e46528f2c5a508ca178a8f1c2e90b2246b42ff8e82a35b08048d64c7b80a2014c02b8c7a9adb02ec05b8d6ca3c3014405c82350119477e21f87e6a3bb163c21e8e12a3b705b401e80b100ed4756174918784e60b3a3bcc39d0ef134ee24e918699b7475469d8cdaa3b3156481740dd81b2037420e51d78a563cea8eac16d19b533660b6816519b10c6619f8318a3a7060405f8622a3a315042a283870bc5473e2cd8201234918066ee82d90c013fee7fd8d9499eb161c21a86da99c732ec67a816719f9336e671816519b534ee0b58d3a9f973f2c11451cd9f96386a8e5c4c30b01472618883770655471e198841aa34709cc1684cef833a056a63bc1a1024931c66778c7718e12d9e4418b670216296a8bdc1e704a208227fec0df22f52cde82982651ff9258e4b18b3710ee06cc4914963a346258c0d888aea34706e40db882aa1d70e042944ef180a6015414f4111853e04440298ef0a0ff0d0c210505988aa1072826c0d702453e4612c820e9d2b067c0924e21886a1faa3ecc36f07210f0e21a80ef0785197e21a88d08ba30e5c82c83be89df16143ec85650ac6426a25dc58b0b7a1faa204c58d0a3a17421bcc57b083a108418b8f9082230a6c14f818b02210d561c18346866f0d1420d42c988561b6a0eec5130b16160c2468e830dfa391487687130e32063c132826104ce1bc437685fb09de388427684bb097a43ac1bc80570622080431181dd0d4641fc826840906aa0cda0eec2c903ba197c74a50778b0610dc83b46758cea103a69ed1a31d05165e2cb8d3d0df547160c8815b00423cf28e1c30d008a17c2116c37706220ca20f7c22d045207bc27d4ee9831a3ba2677c131025e33ba8e0cd6f1ad60f2c68c51bf892e13f28dec52d09f92dae16b8b6aa37717cc10151b98f8a0fb43a54d7b9a460f2c6de4d2b885e1b6a1cfc0cd073e0f42653cd2b1af6329a8dbcdc5236b12e46de51b3866213ea8d8c4f7069140ee217903aa35f054c74c51ad84e60a6a0dec0b70379434621690d0a357016c02c857d0aea0aea8d4cc93097232828d3c76d0b65469613982d90535468e38986b320013fe67fc84b4a2733f2c1154fc9884a3f22177c18705dd3cde0958f36a247141489c494f8a0a448a49dc94f12753e0e2828f82a03716f48c54aef8b7a2bba7d7c0311f5d400e029901a9fe316148014e5d80a6397271ac17d1c690bae0c082ea9a4b014c6924f3782fe45ca387c12f1fe2382c387801100063cda3abc0670ead1f562c287d4a34310a4357519f8362465a29fc5a30a7e17822abc5570b6546761328df8a337116c24251998bba12127ccc5df0bc6096c7cc4f618a663d828cbc42b073203bc1df86471c7d46561278fb6a32711542425191836e10c423f4b93972630c42858b909727140c2838b928a8f025404b8546a31f13f464c84cea31b01bc0398420a2d3045c15d515585b20c02002c0b3000931de098812b18ed13362668580908f0b7c423505d812a41725eccbd922aa2fda7ffd169169d2fae6cb82151939221e4438bea99e309e47c9445188a23e12639ccf119123ffc6394aef8b8616fc577518b8b82170c56d5189874e0f1a8c3c52b09f946162b48e2ea2df08748b7497f85ca0b7c4bf518385be0b428c0c42d09013e1e1d58f86a2f302a48bc517f8492093c27e517d849208a28bdc199024145e604b82689de700fc77951778332037c08f5175862a0ed28b9c0cd022145c618a8346875f0aec15b819f02410eb68ab83af075944c60499130a2df) (ReplayFast.packedGroup 6 0x32ec25c805501be32d403384cd030e18842f982931fce080c65e81d3244a32e47d98cbe9bf7037c65a81871a4a32ec02a8067099a032c017802d045632f40eb82cb1bf6089c2748cc918c2498c0468e57042e056465f840522f20d3a6fdc067099a39bc931861a9a4b48bc6924d85805a082a692c02d041113366928233005a082469284cd199e091c73144cd9a4a08cc01684c70415132e26584cc9a4b32ec1218cc3047a32f40168e1a8e3f177c2ba84fa88d7060c235401184fe435487040038316014c0cc812f0006001c30186070bde18b40878011198e0dc4385923d096e4882003c19900c1000e0c58007000600e40878cb90c6a3f3434e84b70e16331a37cc375048e39aa260ccc3031632cc0c08eee855b0dfc25c832a83d301cc1c184c1199e1be465b8cc7198a044c63081e9096e12e465d8fcd04963b2c6c28cb9009a3f3c81b820b197a00b476491e9055a32ca0f4c30b06e2015c0cc87cb065604a4097869d198232cc1eb81e918ee3ff465d82a7196a0914661806723a51be66638371198a066408980c718c23b2c2418cbb09721f2c09481cc8983331c662824f0ab213046fd8cb689831564630837103321be425b87cb025204bc659805907ae3a8c63b801b005e038c26091488df300ec185837100ae06648178ee7197a330c0348181047e39ac30d86071d5604a40978cb324a63a8c65d80cb201919ee0cc8cc906b20dbc1c742efa44a32fa0d0cd250651066605d8c608227331c6658113197601540bd80a7014a0dc438f8cb3033e06640d08193198632d46668cb70486019c23c80bf1cd6023434f8e670cf61a94235838f0a9a1be46679223096e15242e68cc506b240bc10082ee8df3332c63081131976015438f8cb3032632dc05f8371033232d4033817b033e330c1218e6b0c0e399c37c84b91f3b0184003832a8e3f332c1b88113197605ec38f8cb7017e49241e58ccd034606746618cb51f3a090c14b80671cba04bc630524999961c7c65b8371017e48d63878c608e3f332c1b88113197606440cb819518c232d46668cc301760f2c38f41db83b6332290dc0b918c1398e9148cc284833ecc65e4113822631841208cb3014a1be46678cc124aa0aa481c4241814a497c1498c6102261be40978ccf196e49540c881971f8a3e7466684b7198e3ba41e5837d0c6a1a74196411382f6029463081131f8a3f3c1078cb924aa32f41499235199e01a41208cb319820a947318ccb196e492405d81911f3a3972089cc61096e131c6678cc706fe044c6598193196e02dc90d4113898e333c663837f24be044c66681a3032e496a92fcc610126029410481df197208641348cbea4b7398c65b4113998e0f2c25b817b0526044a92accb90432497c65f4113822618d434e925a8df3495437c8cb6a4ab04a4052812f196633049328cbb0552083c92a820909920f547215265a4c604bc6598cc7016e05ec028819f1986091c0cc8cb500ce39ac73392612447488c19552618972331a37cd263032606440cb8195196632d46668cc30df232ec930871f0796331a931c37f198d1be60978cb700a61be4930c0bb1995496e1e5832c8df306546618247032e33342e78381032232d4033817b014a0234311867b0df2496c29384b7041e3f3c14982ef85de32f292dc0a50a9a37ec65f85511995398e63080b7198605ec05280511cc60a4c81c917b041e32e465e84c7198e333c1bf923d0c0e3bfa731cc61016e330c92d8cb9043232fc92f8ccf1cc6331a92fc0931d41398e0bd824706fe398c1e58ccd033a32d47ce80671cb9398e6928e6300d249760068cbd065e12dc7e7525b98c202dc0528fc5198e12dc2638ccf06fe486a92cc293041147a627e91e8a4af067c09344158252043c0bf8147196d07a66c28371049602ec0f49257056700ec66241e980ae180c30385ef065612dc7e7820b041e32f40f482af05661604661923d031e061c66684151969495e05d837100ae092c03081291ffa32d40339253096e131c1958ccf1cce49541578cc3048e061c7355255841200b4091525384963f34107923519710c361b7830d0671494625b924f9996094465e8069049632fc12c8ccf00a608cc05480a501820dd42a886230c361be431d85230a4e13a42e685cf199233342388405082e32d47ce811585960562007c18b00a60a5c0058e6b1cf2195400782028017002400581149d630f2425b8cc700ae3ac2926c55120c1457e070915ea49749246654ec99996492466380c7196e3184097817f00d2014466580ad012e024c38783cb1dfe0f2466686030c16181c34f86ad247a09046618ccf1dce17742a68ec908dd49261b88cc6a48f04a4097811f196511ae1b9846aa48b330472c8cb8a48712dc2ac8548a483060411c869ea47f056c65a523d80d208fc735523b8282330291cc217197548de10b8cbea46b0854919ccc1055232ea918ccc1055232ca916c1a102413f1e10c8c608def489465d81df01821bdc73386d306fe015c91684b71f9e3f1465e82571f8e330c0c58cb3041a48be1548cc0a45b488c3854663848208943318522a4570e0c8f4411982320ae2914c2a51981489e1498cbd1f1e32d2912c21718c1488e1858cc4a4433f3c65e521f98c23f1490ec2191971486e3e58cc49ddf3bbc65b45f7898a17da90ccf610ab52b562df8ad4a42f)))) (q (q (ReplayFast.packedGroup 6 0x39c65d8013198d074e08480e71976331c08a8cb300a6133425c81d3198e039c65d84b90a1e002c6668159196a00bc0108027022601a403587a7197a33241c18417069e02ac89884f920f104260848cbf03d3039c111410981ce32ec66381151966014c266824f0492333c65e84b900d239447f340e781ce04241288cbd00d213341258cbf2436045465982571986062c75892508213002c66680e704a232f412c8ccf00d213341258cbf24360454659805304ae330c0c586230d4607a434f864d0c4219f405480cb005a044c0848cb705fe089c0c583c908d211c423985cd0382042c17641e982b232d46638405082e1c84664410981ce094465e8069099a092c65f921b022a32cc02982571986062c31186a304b2333c054800b199a056465a8cc702120f2424182031bfe332420287208213039c1258cbf2436045465982571986062c1288cbd00d21334065802d044d039e0738cc7022a32cc065802d1b0a12dc19686991c1608241498fe51cc5039e665800b199a056465a8cc7022a32cc266802d0792039c0848c61025e32dc241820319920bac39340e798c2045465983c919963b2426680cb005a039c30e818b198600b40f44211870e17747e1420387063b3a073c00b199a056465a802f022601ac0008cc900c20e0c20b83470c1611a41a886ad08e60e3a005c02d001632ec101825724b2002c65d820304ae0454659818d198e0f2c0ac8cb501ce039426680cb005a3ba431a869d1d9239e4034806b001a32f4664832f096e386410884f905621602175c4b70415080e6618cc70196045465982031dd218d434e8e61001632ec0c683cb00a613347648e79247a4972101c00b19760a4c08a8cb3031a10ec0ac8cb501ce00b410682091f7e4942005c1151966002c14b82eb1985002e6638203199e12e408a8cb3031a0f2c26680cb1d92002c73c42eba44a32fc6638203199e12e4175843b02b232d408a8cb3099a032c089829319823e3c17e8cbd215e01a4764818d079644a434b42eb998e045465980cb0492093465e8cc3052e102c7744203a44a32fc08a8cb3031a331c1e584cd0196044c1278ec903b639e4149833a83b700b4034806b03b632f20acc2eb0406333c0ac8cbb022a32cc0c28067198e13340658021004e044c1278ec90a5202ac0638c61196e332c097837122d6397466682930c6514a61018ccf022a32cc0c28067198e014c266836d070a0e1c3118cc9199a1a7418883cb06510bae65f81590445080e0ac8cbb05de080c0ac8cbb022a32cc1268cc3052e3b2417542039d92080a19dc29705ea330a101c1151966056465d82eb052e330c101866085d7331c1bf811519660614266806700a6188c34e86210be6056465d84b90025080e663837f02b232ec25c8115196606140338053099a0a4c76481d38c42188c2f9869d0027004c1014159805a05640e9921b203a32fa0e9c159249600b419d825104ae092c65e8cc3197e074c175433b9b0a0566016815904ae07a6914820882b33b2425b8cc30986131c0ac8cc7199e0dfc08a8cb3030a019c02984cd0196188c73c869d0796333419d8cbf1996318476081e919910cee08a8cb3096e330c2638ccf09860564663837f030a133403380cb1cf20f2419d802d05d608a465e42eb998e04546598067030a032c2668e790796333472e812900a60b2c1758ed9196d0cee0c2924e82b3331c667837f022a32cc0c2806700a61334065802f005a044c149833b197e486c104917b0c36188431180a9197a18ec369869d0596056420284fd069e332418884e91fda0cbc2948ccd07923c92330c11305e918ce14b8ee31985102e3198fe68677092c0169258844f39e40e9c2930419045608a81d3199e093c65f82590447489465d41d383a6045406f8cb500ce13341118cbf0496089c6638cbb00aa0dfc764861a844f037c65a8115044632fc1268cc3049232f4165824b1976075c0e980a9099a032c0178e6f0c76089c0ac84e109d210141a78cc88447489465d802d01c2038c66082a9041a13248e541d3822a02a406f8cb50042009c0be8187196e330c7dc825718c248e465f4115822a330c6928cbb244a33047728cbe822b349465d805501be32d403384cd019600b40c381d31d923bbc72b811506da0e1c1c28623198e333466486a308163fb418882cb1bf60cea08aceef1cae074c76480df196a061c6928cbb019600bc016924b21d6088c66490d50456196465e84050229088e0e990eb198e3b2406f8cb500ce13340c38d251976015407080e32496188c35186210cc200b4188900d045632f40eb8222a01b015408984e1067610148a0858109ea40328a0c5d907b611c2875c1d31d92037c65a8067099a061c6928cbb00aa00bc071924b0c461a8c7778e57019600b466690eb1992102c7f682cb197a08ac270833b0622331a875ccb521aa10741a750d580aa138427b900da28232f27cec37119953bbe76480df196a061c6928cbb00aa019c266924b0119074e0e98ec98332332a6fdc4e1045632f20e9cccf01be32d40c38d251976015403384cd24c639ac73381d307923f0466341d381be32d403384cd030e349465d805524c6188436981d3199a49842e784cd21d613846fd41d3a4c6331c6928cbb0972015406f8cb500ce13340c38e6b0c0e399c0e98c7702523e7463041d39a4a) (q (ReplayFast.packedGroup 6 0xe941a19027078d022e24b810901ce39cc0f08049011514f62638f9088b3168c22c853d0bbd0d5e6578357195916a66688d2e8a87007401681008a53095c77e4527812a3c72291c0c3010513e62e186da899b168c2f144c99d7e178a260c19f1f41105604780990395102e357856b09590f6613c8cf1225d0f561d983b11bed0cee29685a50bc10cbe5198a42864f14344fb42fd97b2306a117c031045208bc12a854285df0d0c78142ed85da0bbc64382151ab10bbe10c821319050bb66a68c81042e3522175c02d003607e2159c5c30fd50ac629685e085530b640d88f5a854716cc1328e9085430c7c80c42598ad637ba128c279058203ec148424f84f20b047b7424183623b3211bc1b11fc5089e2b38563086a3372099c5b9026618dc38d4223886a03bc66e4203944e282c1c589d283d301cc1c18fb483b734a468681d3825a32920ccc19d2235062e2bb857f057105668ac84fc82370294105411585d209cc0858fd282270e5c18f8433077904360d1846e82130d0c280408b80fe025470a822a80a7482421a8431175d00e62be8575056d003e05e82268017211c43382e505d22152004c0bf1e25001e2a08549070a1402001c009000632ec11b8245197e333c2ac826a8007000c65b8009011631840078cc3047232fc665810d000d000e00180c7197e002411c8cc3046e32ec7e392448013492c0048cbb0016003e00180950226042466040098016014c6598003015a31840288217197e031c65b812f02fe002434f860303d100260298cb30006031c65b817f18c204bc0348067244e0022005c0531966000c0568c6100a2330c0c5800f197e031c65b812f001632ec14b811a8017003c65f800b1986001e6308e4b197200e400180531966031c65b812f1996062c056805122f632f491e8607000d003e6309239001e002e6618115001632ea09bc4830405002e09b8067196a002c089815a826f0a4c0298cb30316000c056809518c201447358e671cc2056409b8cbf198a086465c8fc5198e12dc0fe415980a632cc0018c610016044c7d18cb70d2648fa09bc00318c2031c15141158526014c6598cc30316000c0568c6100a2045408dc0090d3e39743018f088013000c0298cb3015a3184004810f1c1633143048eaa822b014c659800318c204bc65b80c7246d014e00180ad18c201440058113026e0f2408d80c7196e014c2f7924b022a491c0e98cc119760a9c6618cc70302090c819411582b232ec08a924b00a6000c08d80c7196e02b46308051042a32e466082a719860604121869f00d209020acd22f022b056408a8cba82b3331c02985ef0006046c0638cb7199604dc1e480ad18c2002c1b88fc1045a0cb46678cc9096e476465e823d0c32060c0ac411580a617bc001811b026e0f246308115096e331c925832c80a7000c08d813718c2014c65d81150b520f547218e872466014e3528c61042a32e466080030236031c65b8ccb026e02b404b800b02260f5c2dd8053198e3334259837108f20e3c3918cc506a2153433d84df062e12741a4411b98c232fc91c800b0226046c917811e823704dc08d8cbf001f000c04a800f18c104de005811324760482012c13f0241000e09b8223198e331463081371982486c012823304b2333c1288cbd04ae330c10c8cb9199615441ba806900a2044c1858199206a000c1548cb71966051c0c5869f0d4a3ae20cccc6100a2002c08984b709861c2c0298e6703b632ca012cccb026e31840898cc706e2066425b84c70992130c667823b0aa2086465c8cc10dee396481c82a90a4e148c66182a1196613842e78581031633343938cc90706104c0124199a43e04de65f9179198e093c6308ccb03320dc41588cc91d82399c3548137197a0acc2a68fa9072104de1588cc9198e332c8bc811305d632ec12581371fb50bae1278c61047a1c9c6608ef709810ace0898cb11cbd0ac68bc811300e63b2c65d8c61198208541448cb88547043465b424f9d42333c12792611975093e25b8113049645e47ed42499c86082a113c23b1cd507f61b88eb683b7066412b825104b2330c65e8ccf031601a437c40039982076c65f80031995076e0e980b70526076c0f4c2b300c1076e17f800b0226180c33c8ee1247d074e0979230822b045481b41599e5e333208ac0c7196e332c086ccc100070a4c15482a51966000c6614109854a0bd2073c4970969014e0a08121023e0f541ec82a28027060c7de400fa0724872005ccc71f3a3b240098cc7022a32cc665800b246a32da005c00f0016333401081e9197e009c8bc8fb6801f004c0738cbb198e045465984cd1d92014c66784b9001e042466140538026039c65d811519661334065825b04aa330c65e818b052e3b42009cec9198e045465983c901ce32ec0058ccd02b232d40658021004e004c0bf818b021a32dc6618483042231841018ccf199212e418880531996085c3858cbf0d323edc70581c7082a3302029c483012a4102009c0e71976014c661801302130934177401380260a4c02986611985004e0298cc30792002c6668021004e04240e98ccf03b60e1c10885dd1c06004c92180c880a7331c08a8cb30792039c65d8053099a032c14b810903a6333c0ed861b1cba004c19380e7197604546598053019607f42f6805d18c1004e08a8cb3099a014c73586551cce) (ReplayFast.packedGroup 6 0x384148810f19da02c409480f5033e3a542f68ec281eb04a479a8d4502d600f4067806718b637040c3811f0c7a395c314861301ea05546d38005059608fc6d8876911ce392c6cf8ca503ae0a5414c80af1d8e17c403c849307360c6c219857282ab04a479a8d4500ce3ecc64c8e0f04aa36c46cf82331bae02cc02a808d070217b46ea411f9e6a35146e081871df605546d38e791c1e09542f285e107b631da058c16b007a033c07986250c7201ec6d88fb303b6369c0cf8efb1b8101ee01e80b300f5010603b8f351a8a3434020816502d635e467681930186072c08f83e9024d010603b80b102520102058c11f02463c1c0cf819323ca12146e08d791d62258a020cd0d00ee3cd46a280410522043c676803d0161076e7d98da71df63e6c6e040419a1a01dc79a8d45019e0a0c13d8d89008203cc3128639194a08646d8917d1b4e3bec6e0819f1f3502c603d80af194901ee067816b1cd901de03d8db100ee02c476e8d890432329203dc07700da02c473882911ee63b6c2bc80171f62370468a85e1232a178a03bc0b11a1a33b403d82911ee609f47958d4502d601dc6d888cb119a233c16c8fb11b8101ee6868ced007a02c469480cd00ee36c40638b211b3e076c03d8dc11e6218bc72780f302d6351479582eb09b209aa03dc195049a349417a82790b4e0aea03bcced03b6082430880b11a1a01dc0b58d450322076c0af80b3007a34a40668ca500c2180c316807b082e37548078dcc80f7374c03d8dc8841333b43038d2f194901de0598d0d007a34a406680770c2218a40ed80f28163343469480cd1af204ac1048ced007a05b40588e6c841332940878d890412031410c8db08413043c148827d0af23dcc6bc8ca5016e05246868d290256020c1b1820902ca3514799819b207a37042f1800a8413343465280370c4d043e024807f018635e46868ca5026200dc0628db1015a043c6948f351a8a033c0b2817d0c9e0bfc0e9cdc1042e0abc6cf410f9a1a329401b81d3019a0af404a8093015a030c0308d790c0605fc38b862d021e3514149815b005a082417a8f1c8c4f32946868d2903b603343134f1d9b3e3cc46e0472d80d208d473547278e5a1c9a789c433063e42841504f0f942a14344e94f09a0da285233ec39d02a619f2777c21906113ba628587049dcb169c22a85e29dc70d0c79d4e2f8b2610fc7174ee18366465a768c1531cf53b3e2c2850909f13b3671991ce8eeb39ec3ba91ce915f16144574ecb833a057a66ec3990b863372764c5090d5d19be16c866f1cf53b06523850d147d3afe16f8e889c0710fc7014e9f870a0d1a39cc1b106051b2e36586c90cee1ce474f42fb85f6093484c4eb984ca25e2744c3031d123a0a75bc57d0af604740744eb591f610ac5514675886a054c1cc82578cea468a0c5c18b04ae332a758ce791d693aae7ca8ec29cf339e449182e911d13a8621890a29d3f46148c14e9b95c210c44854e87885e10dc4af4e85986a09945a74e7b85b2468a73cc2df05b223e272fc45d171e16942f18e611cbd39ce0db91649cdf15f41244b0b961610d421689169cc712d407383789cc30eac22e8b8f1e6a3dda481c1b90362240a72cce59116a14144614e5f8336132272cc5090a0622ca728c87b0a122202121c243047e363271fcc17208625e270ccba30835380e16f87309bf7066c7994d839e6a3e12546cd83151937be2968eae9b0b15e42bf91389adb038492b4a738b22162c5394c0797b2301a656c50d1959200e21388028b2b165485c477988521de225fc58d097d352603491e09a6310c47a44005830e00123e0c3770f810c361a9830c89830dc477c42af855e1302012c193004902e605c8d6c9a5f02bc7874d25849a450a443c5b1110d229e2d288a699f700ac7d745d78fce175a2dac5870b6915ce2c3857299ef0a048b04cf38a0a33da672c50520f5333e2c18f4e910f162c4434ccd884e3a6a13fc27f21c101f603e836a8333105c0cc423184aa13dc1184ccb8aee40c2664c257041d331e217831f1ef51b5e36b8e4085ab1a7c16a4687836e1a1a662c42f19f5330e16c8cba8bd3161413290e68923122424885e89983166c8d64cbf9d0a378a32bc3970b1e10b42d990d10e261c4438d86b30d7a1b647c5900107a20e7c23e804302fe04ac07980bf0c52195a318c631011932f60dc9008997709cc09e4cb98b0e337265bcd310b6532d62158153221d32ce7d385b2995f06c48b24cad886642ea111c5870445320e07791a698c31a2489b4c4189124472617c43501de1862602c1b11bc63a248b24a439ff6407a433c3a5218e3bb242ac6df0d6612bc2e48f8a908f30140a9897a8e5b1cb4616851d18611cb6289851718551c9e6178c350a2230ca391ccf319391c86396811e8e1f14144dd46f98306060439846f79e4e107a369c5371e751b1e2d382b723d60aea351c343204e0ecc08080471ce51a7e0348e7a853f0804085829e84930ae415d825704911a5e6ad8d1d025e324a349c15303620b6471f8f51234519f619986c709d519ee0a991a2875b09e41d6467998823a7a330c43111a519562e182730e0d193622e863b87563daa319c37107211886243856519ca13f230ec1090af641fa23bc2df09763a0c398871d08ee1a248b245d585be175230cc3970b1e469a2f9c3710e1d17b61eb8c768b9f))) (q (q (ReplayFast.packedGroup 6 0x68628185111965047e2e091a0809f013c1fc87968147122433e408185ca3e22027c1cd058a0684027808107da1dda040c7910b220f4474e404f83421e441628081039a378438e868907fa1e7485981cf0f22378438986b30f3a37c4216900100861c6c36c87110d7a1c642fd8397079216442c381290146027c39e87831962047c8688e13073e0f3c0dd81ad0616013c234829720761dfc70a8770852f140c2aa85110a2a11c2027c05b009e314464d8d9303b23e5c890411f80b210ec8e08479023e34820d0c2c5010207343c882e10f221644094802100b20ff40a3879d085a06dc7ad81a1052e085c63a42e184ca1e0a162c081039a008417082c506b5021e043806086b700840a3835b0f221e14050809100b609b41008d5907a306dc3ae435b902609943c842e18102008417082c5101d0b862c380210f22135c65884d30f0a204c40484350a1209941fe81470f3a1fa433c830881030f4439f835b039a020439f85910a9a0b843a1473f8102073439f874d0a9a166c170c791086a013c1fe8de10f3a1c4c38d871d036e434432286d90d120c0c1848f4b09020b8c170837320c11d361e887b48e7f0f443c284d90ef63f543898489039a166c2c383ed0eee0e5c32a876a81030ff43ce8587039a0204200835b0e7e1d0e26a877c8e7f1e446f0871d0d121c6c36c8713036e482c8c88d951eb610ec16b873f09aa3a34406473f89aa20421adc4d5101d05165b58f5a810310cc2c381cd0252008416283fd07da05140a3879d06b602022fec2d71d190d6e2cd84330402068426c85fc83431e446f0871b0db2016c02c8f5b21a23a742408d171aba0b8c170837d01820f2c0d040818f3a005c04883510102028c04f805b00b21ffc3f487850402345c61e8d5d19c233f41e58d0302d6358c1ad8d3708d2105c6af45fd8f2206dc3f4877b0bb7143466344418bfa11020e6c3fd0399110621a900087a30b1401041cd82521e443ce81cf0bb60f2420083f90f9e1f0c6f1858f085a0e5c0e687130e221c6c35986bd0db2400402184410f8a0f448c8839f035a3baa220c79d1bc61c74344871b0db2163c22084450eca10b43c8873f0252016c02c81b701da3a742408303018208e472e8c75042e345a0e6c5db0f3a00846f886b90e36378c0e645db825246e20e6c2c50f9d00862ed8021039a1d441f885db004207343a883e10e9e176c0e6875b0f3a1d4c2c787910e9a1d0a0e6c0210f2207341fe879d07f20fb43f9858f0ee61d360db8c12839b00843a783f90fed00862ed874f00421d6c1fe81cc8e9712243df41cd8e9e1e743c880210bb61d6c0e68059039e1fa41f6814906061ffc0758fe0839b016c02c82d7056a1f3c16c87dc8043176c3c8805b00b20734402802105ae0ad43a6874a80431e7404f805b00420f943a98de31ebe1c4c38e86b30d121d0c21a815b06023e2c0b28c7f042e34fa402c1cd0ebb0ff43ce41cd8f22176c02c842d039a20140d281b70eba0fb40a4877701d618623aec05900b60ad416b91ab1996455c7fa87530b4e1cdc3ae4805839a11cc7fa8589182507362398c11039a0fb44028c12983f0b641814c138f22016c0e78d5b1912085c74e41cd982211cc3c885db013e024402d8059039a1d2c68d8d5b1912378414b871d0d12085c1834c1198221e442ed81b70eee0fb43a14c11872e10b46f187130d660efc07583c908e60edc3a7809f0122016420181cb02911f1640290d08bb704a42ed900b1a0237622edc129013e02440e2874f0f22028c04f805b00b23fdc1f083f10f3a06e468d87c50ffe042c1e587cf194e0ad47fa85db08dd1f1602c879d0372346c7fb805b0d2e30443e282b51fea0b5c2c48f5c8f8b20142d9871b0db21f143b283cb1c81304614b8f5a970709940858d1e96f709946d44b21885613e23a7c3fb0e9d12463f0857b1ed5123e247849094e7016c02c82c704f247e2493c3fd058d239e2c29072900b163c2c887c48ef310c43f5476984a63612399c2f323c917fe16c91ad0bfe3f52379c6f3224505460a888048c9f13a46d7464180de413a0a8c15102da059466b463d861607f48fd83248343484c00681a08c5f0364631462b80ce3992314c413070645c2009c4790025189e0a98e808c4b307c5ef8bf90ef22e0a309c3331c5117c61328a268b5b16142c38bb28b53163c53944939bbe0f1a238c30b00ae0dfc73443dba2da456430a431b84f23ab218ac39d16110b2e2c0829987660ec40194295952e2d2c16c8af0847f0c54678423d99a216a4669835f1a6508962f084708413249449a8927125216d20edc3750aa20e4a0ebc0a7068d074e2de85c315e905560eb823d0449047e6dc83cb1b6d043e66f8c9c81eb304460940f39d0e24cc2188b7a81670e148d840b180ce1cca009c36f017e004c73a408d9d6239e4486407ba1a6303203bcde11bce420a020d0a5086a10cc49a403d86ea4932002cd0d00ee3cd46a280cf008209e47b9810f19da00f40b5800501e61894314862b0c721844046807b1b623c048ed8d78811b05ac06780671b82061c77d86411b4e10147d98c991c1e09546d88d9f056e029405482331bae185405980550b5a023423883811ba9001679a8d4502d604a40028d7902623292002cf351a8a064c29381c5194a383c0638da71b6200140e9404180ee3cd46a28d0d0082) (ReplayFast.packedGroup 6 0x290e2c18a431c4116562898594915322a42188824893f24142188adc8633127c1d883189113222421a882480ef144c03b4a79885629e25adc39d089232d25acc02f06912d5e66f843716d92d462df8058841324a4104843714ab10ac5a8495b94aa10b421a895a94ab2ea4218893e925f2ef45ab892e927324e44a08433126124e621a843716b108262e3892912720822499c93316b5257e52a843711e5250e4af894308622eb24afc42d086a257a1decbcf07792b7e7868f550e5d10e65418b3308722b7a5adcb5b086e250a03dcbcd00f533666718cd9241e34da680cfbb16aa10a45ce47df8fbe1faa634cd0118d1295e53787ea8fbf159c2c8858d220a1f7c52b4ced94c22c2c8aa8abc8fbf1f7c5434a6f8b1a29ba634cc6912792ef65ab893e92e325c467a8bbc94a733b4218843714a5340e66b8947086624da66bc435086e2d7a57bcaf7086a10cc4874a6199ae298421888ec9a0310d4219892c99fb16a43f54cfb931a14144c84cf78e1e26da678d0cd11bd33b6475842f11e12e9e4e7895c93bf277c4ed4a51974e294421b88ec974f10d421988ea8fff481c3ff8ba694df163c2c88a6e99a315d46684ce587521d72670c45519c1211e4238af299c337ec2f14cdf92a210a44964b6d88562db2499c435086624ca66bc435216d334e06b922c99a315ec22a8e1905c1046617981189997163c2c689ec998f14e41a340db81b60402659c58d1433286450d4aa98b8616fc554453585e214d430a4cb18a16273250cc50314312dc6855843b238d0ef680b83bd08662dc2652c5b108052d0624c8b4099371e4424241599f9e05625b5c75d09320eb25a0c49b129d11be880846e95ff025c05381ca954f2b5458d8b4115fe2c3c5538b6b164d31fe70e80da8f0b169c1798784925f10cc4974c758a1a34aa635c031003e07e2634c43716a9203e2e1880e80f701ec5f94c67a0520e0c631c3a5204d316e3ad8580927310a449c4c518126445a61ec28b0575308e1e2858098270e942c04c11929e0f1a1d9c3b107660d24795841e8ed7007c3b54b6b8b1e069a4a7c0ff129d2b8e22189ea94e7482c08f8938948703bc113494f81f200ca111c3970445189e215862691cf10d4213895085030a048b4481385be1bf2408c5bd0b7e308a407c5bf15c5203606b82ba901333dc1d74805993247d23ffd207086a25623fbd083218644da3f9d09f0e05087e1cc821e8df70d1427d4597863a401209ec10b04e60ba42cb813c8cd30ba46f28e770fe61bea2cbc6690b2e19c43f9c43b0f9e468a3f4c43f200d1f76521866f08761f3e0a590288f8b054c21587c48c43087431047c58e0a39dc38147c3887a387a3dfc1b9211106be15881af0bbd1afe0a986be8f6b47442f046dd8dba1b9c4a747af8b461df42c047a981fa404a3d2d11906c51e7604a8dfc832b17940ca8f1a8f2f064c0924791812e029c0e2446388c602aa04fc09f18d60d4c1af8c688f0b116c2f1453f85e214fa3c1c2d9037238cc65d477f884a4772249c0c50105005e00b84928c83005c32042cb802e0b2a1eac01707a907a600b81e88efb005c81143d9802e0f623bdc01724311dde00b91488eeb005c7b24773802e3d821d6c01707591dc600b915a8ed7005c67d4765802e3eda3afc0171e791d7600b8df68157005c0554033802e00ca3adc0171bbd1d4e0db88068ea309943a7c1b106111d362518fa48e8f10f465f474388aa3daa177c45520b244ec20f41ef8a5a0d0c17787e103de15d439fc25305611cf635882730be91bbe2968e8d0bbe15dc2ba85a7083a3e3c8de435b8a5a1154170835b1d1a15dc2d391bd1f1e4162375c2a71d2910e61398e7b05b21e0471a830301a205a40ab863908711b96219831f0bb615942b386e520311af665690488d7703ac7b94679885a1faa2b9c1530ee913c60f091bc89db15e42be827b0562386c8de44ab803e1962207c49d231d0cd60a988031eda468a166c2d91d410b1616c919c843f19542559016839b16443f541af835e094c0f784ed239906be78182c52379069e245833307320c7c2148613022615cc35b82cd09e105e61cc842701de3394190815307de465c35b86b10d7606bc0d386ef0d8239dc3258411081e05e419a843b0e56087c0e64571805a42a2276c57722e218a478244cd8a7608a2203c31f11cd0f4673b8ee8879f011c1e3439f810a0124073433786863d4c20f4299802e0a6419b803286b711542bd8575083613cc17043578b020c8e00b8ede8387070c8c9417581de05d2170c4550bbd0b162518354852f14dc7eb41cd8b4613342ef82d70a1e0b3c2b884ec8377035c09040a1a2be048204fc35718cd0246185832280b7158c2b691a680b30e5c65c404f887a32d2011c2010dd500861cc8222802f00842dd87b5004216ec027801714e60b5c3c881bb1fc5005e02c804f0142027c048805b002e008c13481f90376071417641bb83761e440d8875e80b313643d280210b760284048826d03761e4402c87af04ca07341468c71052e0c1c34287151faa1ed214bc791004216ec3d7826500b20284048826d0376013c0e6828d18e20b1c13c805b05ae0afc3da85890f22073e1328e9c839b00842dd84df0f5e039c01085bb0f6a1e4413281a10f5106ee0278746835b15fc1e34015880e00520d0c58d0341013e01082c1009d)) (q (ReplayFast.packedGroup 6 0x12ac6ee4145836e05148c844ab89ca420a110c4350441127e2838a7288e310dc214891488cb1724104407780ee0ff4005407780ee164402f85b30e2619c4232849f157a39ec844847102d210b446c449f8b2216cc38985bf0fd6480c23884ab093e06dc84484d9134d127e4f4849f134112ae46688d5093f0e5c21c4471933a234c84589d888cb16442d987130ce21c442df830f0a0a07341dccabd04e639ec84483b902d2234a21cc5910b061fbc2738654862b040c3f6430f861e4334501908b13450c3e2df81cd093e16fc2c182d914063a8446d430797e610ac4ac42a9994632a42748c948443109c48a405f80160ff402f41aba26a0c520b8cb4102df462467283c680bf017c03b84d916161644110407787f2002a02fc5bf0b22002c2c185b30e260fe458590cb0db501161d290bf205100564a4842b1795002e0058991001620fc0058015008a0b644d24045846e237a00ac9bb0017002c416800b002a16e438e8689008a232c3a88992808b002c00a84d919f616fc8b385b90e26160c4658bbd160e08dc905842b130626241b583a51ef234547268f7120b100564c0800b8b7e16c416385830b2216cc38e87150d1212ac005826b1062210428188170d5e0994184816902e205bc6a08ce91a1239347b8400b801612ac2c885b30e3a1a2438c85fb0dda16c4163805f0a0601dc1358265223e155400a851509a6011203bc05f0a06002c2c885b30e321bb43898077223e134c4678c7f161d01de1f885030b2216cc38c86ed0e2616fc2c1911f119e134c8ff8b3080bf017c25588e10552269a02fc4ab0b2216fc48f886f1a662ccc1f88c5a808b1e9c64b8dad1b56017c238401585c606ac183400b895616442d987150b7e160c21c800b008a005472c88890d5d00562c885b30e3a1a2438886670e3217ec18780150a0601dc132874f0aaa25a4287872f12950c3e2c885bf12322c3459d8435240100564b282a915c9002e2c885b30e2616fc2828045001620d467a8816801701142c885b3087212ac38e8689061e0054901826500160c2418081a505b2464c90240158a0a16fc0e6801504e6269a187c0450b220c3c90188cf086a26ba187c0450b2216cc389843909561acc588891f19aa0f9458e404587e210e200ac5910b661c4c36f8f830b0616fc2458707061e31b402286f11e9a1c4433383b9158a330c00a4439895616442d987130dbe1c542df858308723964232863d18da22a4357463d839a357440c843110b911962df8779103510e62d882c7095607242df863d0872338c26f84b7191235e46ba8d7300ba07f418586950d1e0c941a88464887316442d9871d0d1216fc28284391206099467681cc9207250c0e644398b2216cc38986df18da141438e86890b7e0edc21c82651aba240c18444398b2216cc38e86890e2619c40e68d5d0872242231ec5b1058e12ac0e485910b661c6c36c87190dda2de459d8b2f19c6246488f8cc5086212046448d751ae6017431e4b798b2216fc2828b7916161faa5bcc4ab0b2216cc38c86ed0b7e14143898d6d223e141437885bf0b061b6c57d90d702060e948a68f79175a253c813833116f212844dc4d6d966634cc48f44ab89b212aa6b1c1b71071357e0d989b4853f09cc14f44ab895626dc41d88db0552268a6a2c5770bc534de10b8da8895716442df85051a8a37847d58ded0e261c743788689039a34dc6af8d6306d60d8c19891230a1e156c12e8e53018a3bdc0058f1f00fe12ac2f24d63a05a33d483b89c29abf357455e4d3787e216fc2828d450b2237b40e68de10e261bc46ae8ad11ab23de463180ff0662448c2878d369abb378438e86890e22199c2c882d9234a084c1804d599dea266a6a2c5050b2216fc2d98713119e351467a89ae8957464c2554d458b2216cc38985bf0a0a233c378858322ce482c21589b31ef2318c07f83312246143c4d68d3786d6437c2ad4d259a4a39ea699c43122cd34ae16f8e3698ff03bc21a805b19e92e0663f810090df140c4de4221a40626f200acde10e22199c38986710b22160c1398e7b0fde088432a8ef101aa00523bcc77910dd11968648b810399118e23284629a53141c4c14b41896a0d9c5a047678ece12d45a0cb411ff134960b29088929720944a5891919862412671cce32126411c5974d218afe2eb20edc0c103b517fe2c685fe84b3158c12c4d1b870647a22f9c0b70be5077628181dc8efb15e43be45ad8b0616b2155c2ab1ad90536033814c8817161420542278aba089a01ec23b007902d605a900284b3171412c40bd817a4902004c1830011345e03591c299e710cc6794ce3923220940dc895898cf318c1a480a71ee2319a670cad516a6459a483c90722cd1df62bf8ce120b117d62d1877c80170c241808ce3001510e6218842b086e10e21dcc58309163eac1dc85f498b72c44710891e8efb1df462d4bab975610c44a04d0d976a10d44b44adb921a10ac56d4ce38362023252fc42b0fd52546212843112a123be52f8435084e23ba52fca5f085623b266fc8f3085629da65ac91908562c925e7c8cd0856267a5e6c90508562b4a5dec8cb0862262a5d6c27b18212e9e16f905692ef2f0c67a897696f3448c28989c0960f261467a88ca862b0c545834b6d88aa3e648c949078b86158c2b685bf120e2b0c6418860939f273c5d3843716f1) (ReplayFast.packedGroup 6 0x246458680ef10e1089e5678919161a2c94438822720bd32ee57481b71929316e0d888d897872f0c4204acf937a1cee28489b68cd743c488488430e76265433588e28e7728ec4858acf0e7530a60dc81b112c10d665738ab70a1a0d6209ec13d13e119ae0d883030cde1a0c342815319ea19ac4f18cbb07be1f745e84c21827a253239cc6890e7130762e48b84953b3b048ea8aa50a1a2a725d9c9a910861e0c4f8461d843a052c30e4b858fd614342db88d1046e20ca3d8cc5b1a2606e44b0451d8b5a002c784910918422e145d98c1d151630a4662851d0866166c3d84241970a22dc6148b3d12ce33142de82409a833ffc28685b7226e260a2dbc50d13590c9e87e85b30b6e1c4c25d86b3064e2fe2694c3231825344e43a8c5b1241344603d8ed51a1f14344e4473594561cd42c28a148e6b327c55081d3143a1b6c39a9053144d342621d850f092133ee18f907d054116de5fe85b7176933b667687ea99d333a44ed4ced8a1228a2674cbc301de236a672c04706d51c5e17e87168447308461288b717662f844b38503044533660d888e286b3242c4328aad04822ada11ec359013e04b411e4441811a28c41978441193d331659e8a8b05ca30a2655c49d1932132c27e4adb811a10ac6558b2d15b60b6453e4cab99560b941748eb499573a9c5224ca3929623ca64dcaf112f22a5c4638bc5066a300a64bc8b717662fec5738967233e2cf254dc909158a03bc43148c997e223240858a9a9543289c2848a14915b22b4414474b8d9a1d2c5504c958a1228225cec5ed024a064c2424b79973a2de238bcd0f1afe351c38b8caa98ff121c5de4bc38a1220ea57ac669153928be51782e905ca2a72517ca2f05be28fa574c50911c12b3e8a98af4954322bc61544a3978641ac837422f894608bc5744a33812a025c2a4432f959e0cbc1748a3315412f0e5e3905b17852d862de910a864f0fbc7c5832716c12fe64ed850d13852d765d78bc507162d72534cbc50a262f223c5c08d086a28c2274c78b174a10ac4a24221844213a2518ca6922960b7c1728a30976316f43d5c5c313551e563d5879484ab140412a84fa92cb2fe45d8905f12c931de62a87ea98b706cc0d88b34983f142c2848b84980f025403f48ad915a06dc43a48b59ca2142c28688b497972f2c49a4bef8016210a5e5cab714b62dcc3498b02977b161484d452f8a5e13ea5d6c02f08412eae1a28c628ceb19d45d94ad98b82170c56c4b9d8a1220ec4d189db13ee280c77088da96f3210447089a713c2282477089fc967717042e18ad295af17042e18ad6966730542218bee963730c484e8c2494e729cc3f54b159d2e2ff2584c229000d2c1e4a28ba5158e2d7433e8b9888430d142104af9978a231c4bc8c03232e2bc240ec81d086a109c4104ae986821402572d0ff083900864b788bf177600845ff4a738ffe37b410f4a558b862ba2509ca130a1614244e54a13942614344e84991932230a24e3c979178a300c57888c71dc2305a17ecbd905fa301c21e8bf0821f043c691499192ce2fec57387c515150aa61548d768eab03cc3f5415182a21d521acc3591a263442295c52b081d05460a8821519b125fe7fe82b4929340ac69d4943a2f614f48df46bf97f611245f0464fa1ba210c4ff89951352282c4f886bf11c5001e00384fc84ab095411444ff89fa13fc03983228553193c10b82a88c9f36943278db2927b00bc00f81009207161c72a48e79336271c46889c3232e20ca379c6f318d9000e01b8035000522266c58d431b21217605b81c0906b2e640858a668fdb3a5463b85e28f1710d421389568ceb259c5738a8b0cea2fea3c4c0ef09123c4a3bcc3630ea30d3c32c8c9a893f127c52a89248cf3234c21b89c28c7b18f421b842911ad18f6468842b138d11c62388af90856243a28acab3086e2412170c7850b4e115417086f7070a0d24177802f02b5141e2d382e089d324442158b0889cf248c21a8b1489cb1bc488891228957239c5ce842b1279070e3c284590a7e070c055430f8b1a163c58d405f8b4e178a005c05f1322002c1fe830e887328fc21b88e887730994876430f861e017c00583f914c10c3e02f800b061e0ee40b883510b7e16e48b3871b0e3a140c36c8689130a26043c4878b1316232c0db919123020c241818373031e030412f8ebc8773017c2df8cfb22cd0c3e02f8a5300be16fc6949166835b06b4148405f80160ff402f421f975610b421a895c80bf017c10f8a070b2216cc38e8689061e26920b8c36701fa05c2187c2d9060606dc46f421f80be26ea0a2c5b30e261c5436f840a81ab05a473d40778d66087a02fc00b00ee0fa4005807707c603542c8805f0b661c7434487130b7e10e40a2850319ea19e446c414591c2269c1dc8a0881ab164402f85b30e3a1a243888de50e2619c403b83c90b7e002c094830f07c60fa421c814512fe3d6c06a88d9141a26842558cf481ab16442d987110cce1c4c2df8679036e03520a2c5910b661c4433383c90252169426881451342473c50241458b2216cc38d86d90e22199c38985bf0cf2051406ac0d5119910e646989d9133a0ee60db8c1e81ab19c416c8e7b211205f4338859104e639ec21c829d01aa0e64752430f80be01dc2df859100160fa41f183b90fd6141418743b98b2216cc38986710e2216fc1dc87fe8957))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa43ac92110ea03bc5894335932a26a447189e3137e210c4ff82d9066918fe580863f15691d2e2c2874a8ad715ac5584b9f9cc612d40378774955f14b455782b0972b2a9456e81b7120925be575896f17fe3b445484b8f95ce0b645454b07977612345834aa38b82170c5514b898a0213ec29d8e0e970b319c7f48c6296872d0c4df4b3b8b4e0ae491685e2957703ac3c448fd91d60b6447e4ab18b82170c2b68b3b156233ec55d48bf89fe331c2804407910622fc203888a96df0eac22e8b8f204e3dc40cd8ba31e7d2d9658f8f8b16252d66614894d12c2423c4ab4b43932a2ecc50543b38b863a821adc35b05df464c22a879107660bbc20d8b591e552ca659489e2834f2b6459488f712de24d44b3894d1216255c2cd81a6965303bc3c4478391ee2534485878312c12c9e2418f98964b06c4592469392ce2cf45458bfb0d262b9a592c8f7129a330c485467d8a2219f258ec57720b12c3e2e185bf15d9080e8788a230406389c505461f8c3e38142f04adf981630545d7910319e5115e56f8f0d08ae029c7614b0d924221d45568b2b16263b8459a4b0b95c20b645424abd957a391a3f1c2030fc52b4e1148e1b014a02a429d82250bcd24fe72389a905b226523c4c9bf1352210c4ca88e30d2627fa38fc92110ea2d1458187891625179600f8575127e14e438f84fd03ae179229cc01f003a14ec29c8229068e1402432c15f033606742f141d79c36094c17a803103ad214643282d910a12afe4d4866f13292af666c8842955f3bf42ef492998e233fc643812d1a3123fe1b5804700fe0d8c04b9080893f160c3f585b3127224a43898715093d23b631e91668fdf23b447f87ef122125964678965119929ce419850b1081132605384c8927f17641aa84fa922b16cc38986b30dbe37b47c68be51712044c5db48fba14e24ac53985650b1e16345de8bdc8c9323ec489891d121e244448c81a71229159e2c1870d0fd6192435c85670b1a24fa54dd20d00712a3e44387eb150e34447224a879ffe285a37dc4ff00e20c8c37d803294f314b442f855b0aea45f48de4a779756253a53ad14d094e3e1a33fc67f0e09133619180331fd213ec266850094c306e462d4a599fd20d8a4fbc1031a5124264b68909216a34024b6c4ef1676459a484d0c5084e10cc5b748f58e22379448487111bca23d421a896d11e125de4ee891c8b8f24243888de50e26171c4ee8977227e23c23c0c7810b7127768888f5892f7122425e496d974e44fc16f87c9125e25ac68486fc927f24ec1df893f173e2c3c560912717511aee2c186df0db615ac2e185bf101e12bc56181f10d76016a4a5c919086a2c32484c94b086a25ec4b989091a5625b24a5cbc70946204c56248f5933a277489f89e491e3233421a899c91df2ba4284815313f91e063c087438e8610d421589d68f7f16e42d88583142608243c0c715146e1aba3b6cee50f0a115428382f11e861bda113c781044d0cde20690e507322e520aaca7911e901de005858302aa1db419b87bf0b922b3c30e8a870b661c4c338807711a7263444dce7b1c4627da03bc50913c227f403b89928f7f002c3b683370f7e481447782211bc2422438986711cf605a43a147bf950e1faa3b6ca130fbe234c63441558b8a171c1fe82270eda1e0206ac00b01aa193449d8a3702a918764d18509134d05560aa8a870fd62b3c5928a030c3a26320aad167159e2c944d140d5801629bc06a85830b661c4c38886c30cce055449d86db159e2c9450189a30c3a23cc53b91af14d9187684481b711b50556338800b0b0610140aa86db159e2c944d1898d056739ec30e8ddc82ab002c2708abd1616055453040d59c2a28da00aca6f002a1efc65d80d5196905568448e7b02d2055200aca6f0b661c443338713151e005486b8a590fd61704551401594de29042c18ad1056610c459080151136330c53a42b38566109446b42b3802a23c4661882281ab16cc388866719461c4c33880d513460acc5e181b12112263206acbcd19be252c06a908894b329bc2c185c3210a292c5948b43163a09cc1ce84891e7129063f58a378b82170c4cf49659196330c46a41af8a5a16946f781ae9203170c3ef48818fbe14344cd485f8a5a06ba08fca6f0b661c4c38a885f0b0622045578bf9023e2aea440c6bd11fa2ac482f885690bf1acc2d8846514de160c42f81ab1102122432a8a4511d22904401884891032c9c58788731006246a42fc5c30fbe2e1428682d91305089e1138a131346170c6349166844f002c19b822710be28dc55f890515a6164482f4227844e12ac2e19167178622047ef896491032f0c67488db131a1a4c4fb47819426234c3c085c30ac615b44ce86bd11fa320c42b4781a10a331231fca591102330c5b241558b22422413987ef05b239ec8d2878102fa03440ab863f02a9234e57b8a510b721644389867111a6240447f8437155d240621a86bd11f9234e2c890891cf605a446986bd11a11d0e469842711ad0cde22a8743066e35123b6c9011fbe344c2e1856d0b662b1454d876c9a272404662cfdf0fd5240600590850b82170c2b1856d133a38544808c8310b51efe5e18acf1346280c3df898c9977268c2e19166951f2f0c5678509192a06e45474b258a1232ec547c9a72112264a543c58d0b222a1c2b1858d0b2242145474227844e) (q (ReplayFast.packedGroup 6 0x1dc264800507f224ac30089bf076718641d989788c3309941de892b0766089a300ca6f125609ac30c86bd0eaa333c2e186890c022aaa35ec92b0fd6170c4cc868784ca312230cca6f0bca16cc38e8689137a1806504861911c11796658850b1306266c2ff89ac80ef001403b83fd0bca1a1c30081ef00163c2458783f90b5a0b32300c687000a0ff41fc85ad0c02195e0058f09161e0b364ca89a911c626fc1668a0a8c03001403b83fd0bca1a1c1fc873d0e8a1d1c14486ef08760664296877902a2238c2968a6f11b2156c12e8601043a46f42ba82b1049a2aba300c92b0b661c6c36c847f0fde180432b89128c0316cc38e8689060223f435e8b950c0223ca3bcc4930ab51d1e106917b03d646f22fed191036e10ec2fe83028e8b14b439fc79d1c4a156a39ec52d1e0613ec2ba873e8d0f13642f2463f82a2238a2f2c4df000a0ff42f2800b21e62c3c33a817113c6014c31f467580162c3c8798b7d07f2278c31fc5870db61ba433a86450c7d19d60058a4d168a2d2c88f8b488c8b002c58790f3127e38fc0db8b0b233918fe75c822687670ef41c58bc5052a2bc460b858707650e2e1de8265141606dc343830916ba0e2c341858709f22ada30cc1b7039e0c0c4c982d9134d179614480e680ef001403b85e509920d5400583f90b5a06ae33a89e3218206ac5958921149a2d1458f8aad166a166c24487c28357002c0d543558a5a156c8bc8e5308d23a341268f1a83af14b442f8575237a13ec0eb8e8d07060d542348031014a08a22f2c4d900ed162600582a289e32bb46008573185501de03b82a289930ff400244119426088631e87ea80ef29bc002807707f208844aa8ad708222b3c52b441195ae25542d987eb0e261874338841111de39ec4c9441191362a22110c5830b661c4c2088aa304422b3c36d44118b661c4c33884110e862902208c61d0a12234a151c1ab137d089e4a2890b11ee161c8f841ab932a28744d488e30ae627fa0d3c1f1001629bc24b8b89066216cc38986c321b629bc2d987130d86069c4fe8a091bb627ba0d3ca6f0b661c4c33886b30d86104453781cf054606dc27889d91316268469283ee809f2b645958b1312422c7c5568b350356161c0274195925616cc3898671146e1fac0ca8227141226f40db88e0832b24ac28589ad1306266c4e289c311a2349430c4077851201da0bacba514ce2eec2b98ac680ef00140738077096a15d424c8363069e1964264407787fa039c00590dd21e62b544df8a2707f2278c2c385cb127e19dc4b780630a221f8a031d069182900160318077058e0a4400281751ef2100a0bac45509b20bac2428b6d1e562c72002c00509bd052e0058b42800b0b1c1488063000a05bc201406f86863b5a002c06300ee1154002819523250016163829100c601dc1ea8455092e3dac2c0858907e2464c0d290590296001455f89be800b069400285b30e2619140378a731066205c21b817722ce0d7c62b406f8b661c44333871312ca1914037843502e901be0d38b1114ca2b142ff8bb880c701bc036808f0132018c0e282c718e620543a24533960e2f02278c989040227e2208c8d911aa376c46b43bd93a6142c513435d96ee2f4c6048bf315ba0d744ac430792a20c1a1aec153073a0ccc208422793de27f43a38a0880ef0b1c148807708060b1c8c48227066a05bc1758161077a0d8c1ae8533069d0ef600581c9215a26fc5f788150f050cd6296833506bb0dac738855a866b217c53c857509e1089e0b784de80ef0b1c148807718d64624113819189b20642113c077058e0a446359189005e048c00f8031045e133426c83350b120b1c2328005044e2e3c53987ea844f16e438886670e261acc2328589058e31cc0d282270bca2b5c31f83bd06ba1faa2f2c465039e06ac6418964844f27840d3c1cf135d01de03b83f1032213643bc800b13c6210c59481a712e9064600589e321e6161c4284077858e0a441f88077092e12940fc804903220dac53c41918e7a0dac113407787e20b1c1488077032207e41758049076a16041b585e483230b1c14883f10eba3b5c19882c7173a06441ca8577164e31cc242881d08760cd453785b30e261b0c206883683232e74074815f0322466a03bc1e103ea46f403b873c88a30a442c081f118fd066e786845103363aaa37dc5370df5070e3c381c29767127429b907890eb168c5b6885189d22c3c38686b910ea2c3c274885097572f2c4414ba9874a3de408184a1129d2e6664a8a02971f17042e1885a96cb40fc282904a95f32f0421a897491172f4408588a4906b20d444541198b4e04624b0c77906d614b445bcf110ab51a4e34988b690032b6402986af12c21c3233acbfb17c219d421e8c0a8ff3200402c87f88d6b16b455086af0d6a278c5058df113e1258635a86c915f22d944a2894d1be225825b2cb6519ba2f446f88bf696cb2e645d291af175d2be65638acd1be22b8233dc97915e20a5454b867b180519d659e8b8f0ce9231e5a58979118e06c457c4b258b5a2a8456c84e9138e325c0108b0198321aba43ac87516c923165a4897515da30045e0919f11891cfe30f873f155d06563c881948e7b2a842d68ad909d2325c4288a4d168a2ab4589913510ea2d942cd84890e79214649f8abd0e0a21443338b24956b0fc45a141958a4e15140ca4ab1803a) (ReplayFast.packedGroup 6 0x26fa0e7c58716ba313a019c0f701f600ca0d5c6dd18d9066e57f8dfe829b0c0c47181b7141505060f18f2081db050436d4005800a397c07684d50b1203b400285a5155e0cec296824d0ab5052e556890b1d422b82088c59104e63da2078c5a50756117475785e304b615141c291ec81db00140768111029603c40058b0f16ca0a544bc8b4b184a16147508c1707be0a540cd83e91935044608889bf03560d44088814b000a03b40788b65161e073c17a83e10b5a014c17786db0b961a0c37f864b04ca089c16283d10f9a2a2c53381b7060a22bc84e8f810aaa0b6c16e8321063a07cc1c4838d204a053469841cf800a3c341ef819b07d20b5c2d684e9157906ae00280ed029603c408881ab12422d2459e8b03086e22bc18f83e1162506ae0a58111183e001407680f1161e06ac5be82f508b616b435782ef0dc20b1452d8a8b23fa299a0d5cc1f0e5e0f7c0cd850f0a6e01042d68ad50db61bfc886414b89a603b20a0c58713c504460768005001603c624e8537100a4242076c0ed001626fc00280ed08ae002c1f081aa81db10a407680f1052a30b454b8af1169638fc76640f181da001407880ed137e10a40768265000a04445be845b0716089a088c3bd01e3193415140ed81da264c2c8814a81db10a400285a501da0eac22e83e10c9a24ac26485c3133209ac34382c702820f72076c429146e00141e483e101da262c4c78981119606dc2c681ce81db160c2c88de10e261c4438e86b30d86199c34482d9133226cc4da89af13721e4c467827302a63b841cc83ef04023d0438380f101da0c4c08842d984ca0c2418082d9134206dc46644c98bca459a22dc3e1000910a61f2800487a32a1459a8baf0b0e0b1217ac90b15c23a6c5788ae7155a06dc2f442ef858a2a520d3cc0b12ce2a2c5fd8153034e2cf2129c25312ae10a449a4253886e10ac5b9417999e61ecc4ff81791351075e2c18700800b001426a825305de001417a84d31542075a17ac2f500150ece51b916684a70bbc00283fd04a6002c87989e30b0e21d2177c3f105de002c00282f58a6e168c24e8805099d094e14b845b0a6e425c17a825323ed0a7e5c98bbb178a14442994283850628ec47b8a5b14f6054c309428399e62adc49a8b8b160615cc5b9406397262d245e08b91182a30c4031890281bb002c5c9804101ba2c3c0ba8deb0b0e0654141848d053e29c451d88f7152e296c33e8a7a853f0a7c13983b285072e2c1418c2c8767080424686650dea1444339867a853f2bac578867f223d0a0e5a283d112dd05d60ba8b12834f06dc33740dd81ba29c42cc8a9081bb166c2ce8be8800b0374002857f0766069c14f8283229a463469084618b5a195a1d9c29f034e002c5be8b0f01ba429c50a874b13a60c7c4f182ef87f22d0a14fc0050efa0a0e2c481a781ba001427684de81bb0014141808b0009035633a82c6811715f425a405b95aa24ec2d987130d661fac027c9fb07de441a00ac5c30b7e016c561400581ba0054027808b0b5a035400281ef0cad0016027808b000a03ac14f80dd002a03540d382cd9e1e075e2d68076834f002c0f7800b12561d1c2968a6f03221f7c4808c5d188a316425c805b158106465fc85b30e261acc7c589eb195a271206ac08b009e037400280eb01aa014c35a85c313510356045804f01ba0a7c00280eb01aa0642045c04f002a037414f800509b2022a09cc00b161e278c2c382cc811703ac0d38139011626fc0d5c05313c6238c2c38644827303ac0d38053077a06ac59a8b1f155a2c4c2c381391be106ae07581a700a60eca0d3c00b01160646537892b0322069c3f585c300b62a7a0d3c26b0fd6170c34389a6832329bc2f2814b8b661c4433382ee809f037400280fd1686001406e8015009e136407e800b14de07bc29686ef0876156c12e814b03222bec3f585c31331064653785b30e221c743338689061206ac53081b7102d052e2e4814b0b6e2cbc6718cbf1631052e2d9871d0d120c041848ce30a1a343c0db88fc809f137c07e814b020629dc0fa80e6802b037400a804f0322069a0cac00b152a2d2427889748323136400a404f802a037414f800501fa013c147836b1e22156c7c88c8e809f03ac0eb84c8802b037400280eb002a013c2d6819101aa2a8440041918b5a24ec509856b14ae2002027c01501ba0014075819101ee0654230800b21e6013a230cbf5045e1d740734195802a037400280eb032a0ef4027c801009e161c0ba4195802a03745378194866b039c0054191802a0374201401581ba001407e8191002a2ad20c8c00501fa03ac19a84c881bb0014300819107e20ff422a80dd08c20d6a0c8c19109bd18061fe8191000a0fc449e84df12c206441f880050a86137c0758a79099106461fe819082eb05d44a242ef937a269c50d91cf1325064600282ef051e2d04073819108aa0374230cce502010bbe002846101d60bbc264c00b0f1111860028335851e039a14fc28b000906ae41c8a0513d2262c14f89a0834f0d540d540779352170c166406f9816259c0db8b3c800b001403b8291099201bc1fc85ad09be069c32b41ab8b5a002c0d541a785d614b419a86ef08c2049c39f814882e329bc51b841080df13642648077052200143008171034e0a8c0378a27137e43cc029826b04ca089c6238644834f002c03781a68c03))) (q (q (ReplayFast.packedGroup 6 0x3e400280850b4e09e40518b8503c63f64336876b05e605e41038e0907e211a20f1c031000a169c042853502f2082c1e28e42831715641514179800a09e42d3803101f20a2c1d740a381fe03e44fb885e810b00c414780850806062c0f180050146131c28340a38062001405182790b4e02140f1817918ca28440c5893d1c02132c84b82d7029905e649e849d0d4641920aec403000a0574018414d8b5a1e0427482d881470214201800504f2169c0f180a3193247d40188085127a0b847008581092a121c0bc40a3800a078c01880850a86169c13c814d23ea100c49e82e11c021254051414d8452386c0a641e3800a00c4042854307b6062e0028031010a100c0aec5a704f21e140dd8c3c829b0afc05281ba810b001401880ff01f2169c13c83c50b020fc4042849d094212542fa806d00e60d940818214810b137c00283f104f2169c01883c50b0203fc07c877502060212064c02700560ed204fc5ad12561b6c4f186830daa053416b805f0876464465e882880e30a7c5e0403180e2078c2bd809f0192100c1d284d523e6134c01881f1000a09e40ae82d7142208fc86e82c5142905761d48615098e103a064c09f000a1e1401881f103c615ec03880c918d60bac0ae83f1076a04242838ee508aa464c287853105ae1bdc0d2833103162c3c11e8af90de6088a11eca110b5a0b620c5ca111fc62aa40c5894b0fa226ea0c5ca1122cd057601880c905d631ac04f81e300e200141f883b523ea0b82064c4d3013f078c0ae840307520e941d3803100e200140c5823d0192027a11fca1107660c1c3e88952847b001403881e30af600c40ae84030752169c13c84fd0a760d2a0c5c16f010b1f5c1b38795062a02120aec15d006200142d3827905d6062c7728e490641062e018815d03c60bac63583f1076905760f18031000a169c2bd8785014207d4144857b04f220240c5820a806300142d381e302ba100c1d280710af600c48f982ef04f2135410a87a5082641e210ac21516fa28544218585080d0856508831282bb00c422c80050a7e1e1403881e30af647cc17783f109aa028c199823f06c5028e17081790f7e325c24588c48063078c17780710062100c06480a282a318548ac840e81930e942bd80050b4e09e417a87a506c6346c2ef40a383c600c420183a9074a0e9c00282ef0af601c41aa809f869a429c2d3809f142a210c50589d30192017c2ef82d70a1e028a064cea30852020c11e40a38b0a2df456a814b01922c7c4908b4516062d240518b2a81933a845ac409f95aa429c4764085a2ce1ee2018c1e305de0c3c22d800500e2078c2d3857b0f0a028429a82791e2e0bbc1ad815d07e245c48de8ad5072a027c1da80310056007c042409f800a1e140f1835b02ba169c78b91710af601c48de8ad50a6a02841ca8279005a009c00d8085841602ac04282bf05ae027c12e8f2302a1027e853855b0192143c0d2809f0a66325c10a88c4813f027c7f189b709122a9a22dc1e305de137a1aac4fd0a7222fa0f7c1ef06a9115e00285a71c864564209434982b6029c1a4409d885211a4134809d0ef5101e4df8c2904050d2e7e2832185120eba0f1c00504f2169c2c0832103c6390c1e885e1098645b2190c005078e100c3c2832104f2169c2c0830f093a14fc7c9845906670d8c1b587510ebe464a187c0050f0a169c13c836306ce0dac26f85351e2e02ac3af80c523260a5488c855a83c70f1c2018321000a09e42d38581090e334419980050b4e0c3c0f183c7080609e42c08cd1064231ac2538a79080d0c3e1e38403000a09e42d3858119a20c84243830f0667127426a8179a14e2b5423285ad0f7e325c6f588c51086381c256902d02f2278a187c005078e100c13c85a70b023344190840710be3874207830f0a4646643bc430f800a09e41e384030b4e16041908cd1080e217c70e840f05ae1e140908ad50696219422b85df0ab6120c12e815182a2210c11e833282a3405418781510c91115e1e380050b4e09e420183210b02334420382d710be429c1a584870a1e177424281a5013e325c6f588c50a66085667988e6813f429c7f189b7061e2a9c2d987130e321b7c37684af097a085404f89ac880f11942d68a130f7e231c56c8c970e3e101c36d822711c61a0c3a74429812643ea209c0051ee60a9430a440f8b4e0afc75185e287a3132c8ac43aba2b20e2e8b685e08643001413c85a70b02126c24a83db06420f1c2014321800a09e42d38581092e125419084d90ed90cce0a888d08643001413c85a70b02126424b849500e212cc7fc8f7309b21d441b183330642026c19dc09d0a890cce23286c504d62b542f085df0dd6120c8b388c5044e22244948c91114a0ccc441432186c6136425987850b4e0c8400d804d0242148c8cc82be8643119424b86c50f0a057c56a84950b4e1dd404280e9054e1ed429391670c7d0c162ad84de80e301c400285a70c3d0a5e14b84130da501c600282db00e20e9420187850a0e115427b86f680e3001416d80710b4e2b4c0168031060a0ed2189c63d07650c1600285a705ea14dc20742f589be0fc41aa407180e200142d382ef03c20f5456942ef8af612d216dc5a7239a3f2c29d861485b3288c4df8a270b7e4672162d09d0faa2d24341814c854703243b942958a5a156a126ca2313e22d444f142278be2) (ReplayFast.packedGroup 6 0x1ffc8b3408599ee33c47f181b7140e1414501407da14e23ec2b18915101d01c60028021058209e42d380190a6a00547e282bb027600c4014886705d601b401282b70232056c70781ef0dde3c0c85682950c5209740388f0f1256001401082c10b4e09e440a89671216170c228407185ae205480a89191222243c372891680db11540128484802b00142d38021003200a48098279058201b407e80eb006204ec15d82491f9e0e542bd91bd00e20dac78883050a1e005478480530499005603e801512b6087c3ff8fd509ca1c4a03ec5c91f5a277a038d0a71256093400ac01522cd01b622a8143090900a60108019006200a41fe80050b4e09e4160853518d60bac08c809d0bbe14b40a083f9076900a6002827900420b042d3901300e200a202dc58f196d00c626c8018805304ec15d401980420fb4014800500420b0404285a700b601b400c80310b5a070c0f8807d193237cc26184c7009247cc2ef861506d6284421d82af125605240d282030d761b54389847f0b6615942b1858f177a2f4a03ec085000a09e401082c1023201b4175815b0b4e016c00c8031038607c415b82f1013e47d403e857b20f2143c2ee841f0662026c50880a3161e03b458d86ff044e1552051ca110d761c4c2d985650ac6163c5de89ea80fb1604776841d231a0de422f807d0155026e10f86f30ffd00c607e8f78803301b400c800500b60084263828f0582169c30a85df055e0524241819a80330064014c28f00d90066036805b000a09e4018809b00520064064849503f1026e02d800504f2008416085a7056e0a040188bb315aa01b41788e0f04d604640af80850b5a31ac50883b507fa1ebc2fb893b0092177c22887050e1a0dac21d84290cb21b0436c862503960d7481d8815055224c2042c4d300b501b6002802104f2016c128901301fa03dc269809b010a081c37d8a111932070c07585a70986131c16585810bbe346c03687db072a028c1b4892a81471fe465c87eb0b1e1fd2042c00500420b0480982790109027e702829705b5026e0108005202603f404d8c9900b6134c26184c723e6027c30a409b800a09e401082c100b6404c042c13b2161016e02d83ed0041016e02d84de80e3404c07e85a700e20abc2f091590ae2390a038c2c104f20c6c124857122d9016e02d800504f2008416081190b4e01c472481f51f8a07dc18d9159013602a408b85e70eba1dd411283b10b0101c6002802100b6404c12880f7096a018e0f587750136082a02dc0050b4e09e401082c1057604ec26f800500c609e42d3802105820a0480981f503ee016c3b6811902b612cc165841500da20543b14063800a09e42d3802105820a04809803103ea07dc02d8ad504d60adc1788e0f096616041fe83b51fd20d8c36280710a1e3384154806280e31b1449d8ad5010a01c451385870fc502163628ccb093d016e5fa84cc80630fe4010c02109aa00c40028e61010a016c051802101e232648fa811c8147016c04280a281e3008426a8031000a3984018802100b603c404280a3023b24ec508817881470084051803081e3127429b90908147397c3978f0d0a6e027e16b8a110299016e2698021806200142d3802100b6027c0f881df1f8a39248ac809b014a14d47868f3f08ba057c0f1827916d60eb408e8ebb1d6d027e002805b004200c42d3809f0a6a082c2a18e431ee60a941e9805e813f027c02d80210062028c075854322da45647868f3f08ba24ec5bc815d146e159a051c005004200c42d384571ee60a941e985e2813f001402d80210b4e027c2a183aa813f0bbc22b405b804200c400285a704f23f441d181eb07a20e2a010c09f010a150c49e805b000a008401885a701462e042538019008e455c0a881c90e66169c0c583d30bbd028e26c802080b700140188021013e169c13c874d0ede0ac42968def05ae1cbc2ef843b00b60a5412e80a280b709e47e884a5129d008604f828f035e00c4078809f035e021401883e501d624ec56a805b21e6271c4628021044e14442aa80ed0dfd016e49d83b31966016a0d7c005013e00c413c80e707c20f940d78f870d462dba0d7c93b16f205e61d9815d82ba26fa051c0a3161a05760ae89fe8147405441888cf0dae26d204fc031000a397c05188a70a6a1ccc2d38279013e05e47f5836282f31dbc14a80ab018a0daa04fc08502f200c40028e5f014606bc1f28ad5214e073c4e98adf013e26fa0e7d0a719c105e626c80a282bb26a44f181791085028e05181f1010a0014018827902ba073c1f281e31f0e19340f28a7483c72de4592893b12d9073e051815d05d607c40428005006209e40e78f8708ba103c75782f31746056c21141cf942624241f28b2482bb028c00280310b4e09e414482b705760bc41eb811d22a2177c5b584970675028e05184de82a30f9401840a38062001472f8f7304f2057425a857b0146126c1b3877500fa054417882a708c63dda0aec0050062397c0428279096a028c24b849b000a00c41f28e5f12761b14135827902a2338416b82d9044e073a051c5a71d6e04740af82f3057d02161f08031800a021429a80310146150c0ae84d504150576051815c82f3467c47140a3800a021429a80310b4e09e407c80a3051629643638b3b05e60abc1f881791fb22ea404e4179800a09e42d3828b078a0922051c03101fe)) (q (ReplayFast.packedGroup 6 0x3a0c68a87130e6219c421d807d14a218f43f988f080fb005468a8e830e220f8c31e807d0cd210e44168237119501f64cd8437119901de5ab851518d219a44af407180da12ec1e48d150b1616f474186fd0e621c4c38e83810ce21a240388c1d0b6e14346a081291336260c12f826302221d5c38140719426002c4d1898d00df3a0c38886670e2619c437e8731070215342c584e123c609cc8ea829b03f6198a036c06d16fe0f7c681406d9356170c543804d8fd600b62c88996804300b4036804d004209f404d80151e1e048c06a404d80da0134016802104e200540378b7d07ea01c2037c015193e3c3c89981d300e20fd403b858515162b9c59e81a700de1f7203bc5cb0e52052c33b843b17b21f3c1684071993e0bdc78781d3058e314c1ac809f132a04f4421406d81160082026c015005a28aa018ce830e261acc2e48bf900e217442b789c507820c7c4f5402d802a00842be8335009a15fc138802d006201b400582f704fa09ec74184bb0e261c4438e878b14a22bdc63484650dbe199c34484211c2244dc01982130cf212c41dd8d0480db340c2d487ab0fd500c600a85a91a2a2a1c01885c90b8a002c2d986fd0e26143c33884fd043a2a741678e8907fa22045ca404d87f200b619a8015005a013403684d500ed01b6010800b002a0cd4016804d0af214ac010827b002a0cd401682c705ee09f4091820d1a2a342c62a8d231b2e36f46dd806d010a33ac03e836102e60eec49240858926323a03ec2c705ee345462a87de80db16a45438c1d0dfa1cc425c9214805b008414282c703590086010806d005a01f404d8015005a01b402081d305ee327c26c826b044e0ef46258df9137d01f603e80d7002a037400a82c705ee035c64f8d231192028c07384d1168619ac4df402d80da005419a808500da00b404e83fd1255027619a801509be34545d885a90fd616a42d9871d0d122a1c37e850f0ab609746a08301136d00b6036802d004101c62d985d10e261b7c4f582a1138900b60168015015201c203ec2c7052101b601080f900f90086010806d013a0324269809a8193005409180c901bb3c3c06ac5ad05ee0b1c64f82411b76348c5b3831f1069032600a84d101450276036809d01d6008425b80150b5202a407d800b09c2134c06480d50b921e2c5288af7041216cc37e87310e261c7421d83810ce21a2414c830103a209944788663230d035600a80eb09a603242de84d5142633f2064cd03150e16a42c185b30e261acc36d85c30ada0efc56440a9802a002c07384d5009b0b1c17b8a1304d6013425d878b12662dec57b404d85ee16a4681804d18ed01b604e8021002a03f4091806d09a602a451589a91e1e074c17b82c7193e348c6298b67019210dc4ca86690e0903264148c2111ed028e17b82c704d6028a054c0a909aa0082054c021013a01b41d280fd058e09ac0058cab191d028e1138c9f1b51027e129809f12ce255c47b894d126a1614174908c813f44cc80d809f0b0a1c1433380a314e22d6c53d40a384e60ba43e2888b0539027e80d899115162fec35f855f05d2054c12b406d8042027403680fd01d600543c484d50b52406c208406d80da0276010801505220b1c03e84d30136021601880850f1624ac6818a5115ee1cc47ab8f5a810b16a45d887ea809b2a341978a31088216d418f85bd0b862ae2018c4d5142500a64cd850b134d008601080150b5e00a4026803100ee021404dc3fd0599021600a85a905ee479c0758d1517620a2c6dd8ceb010a1fac4978a5115ee0d842ff899a810b17240c840778a8601c610682c705ee34545f58d8680a724bc681893303ba24e2018c01505ee039c0058c9f09b200c2026c0ff18260c8c5c2402185220b1c0388021009a0ff4230404d852201c401085ad058e013478783fd00ed013600a829100e2008426f82f7058e16a468a83fd1256013424987790a1e1bf454387eb1886313410c8c3a809b0a440388015058e00841fe892b17621f7c00a8291005201c401085a9058e0bdc68a83fd1256014c54385af05221bf42878147009a0c8c1ab84fb0832053c8164053950e2fe469e89eb13d2176c4e24021852201c401080e7001643c409c403184d6150411387271b6900a604d808500a600c407580150b5e137c04e802901f6100a04dc03101fa026c0058aba8137005407f85af0135027623382f7001643c464f82fd18be2002029c085006200542d783f109be027407d80290016147402989e280530c8c014409d81d600542d7893d1c021604243809d0d2613a46f5817519f62eaa04ec465023e0c9a04dc32318450216018806d01ce136406e406d81fe1dd425a403182c2005480d85af05220bdc010846700da026c042807116a611840188323009a148c3bc850f151e327c38b409b81ce1622036c021052200542d7806d010a01c42308029064613d43bc804c810b05c431e873480db008426c806c80fb0a44038c3f9058d01b614880e701a9014e6f58283032900c62c091750a0100a62c083b50ae23fa42974021924e0a4200cc8410a0620fa00ac02107da006426a8005004200640148031002a0bac2d38279058214d47e282bb00da0adc16b886700e216b40f8807d00a62c3c78486cd0dc6285484e8f8d185501f60f8807d06d60d8c7388331060a143c042809b0de6087c277409b901e) (ReplayFast.packedGroup 6 0x211c73d405380e216c4002901b009e047400584e10b0a2a643e988f9147a29f4284826502a610ac2e5805303ae0c241808f810fd613bc33b8247036a06041ba856903e60b52027c11d0b6200145278591028501362d88005023a16cc3898671009e002c0a3849d02120874038813d0b9e451c4cb89c10566243421a804c80e305140058147093a0474254808d00e218745e784ba811b0514741871d0d121c4c08e811f02920234340815482972b6c3404143969a248c596850914bd02362d88005023a023416f8142829316145228a4b145a23a42848b20823f047408f41478b62047425484de823b13540a385b1000a43f42d9871d0d121c64376854d0016138408e89971382283450f88e50f761ef41008c41036e12fc7ad830906fe0b8c12382630a4904760a385b1000a43f42d9871d0d121c446f2814502921fdc0a28147029216c400290fd0b661c6c36c87130d861acc027811d1316232c4c4836307c206dc1988fc9130d05262d8800521fa16cc3888de5136a26e44d98d151c5d051e2d8800521fa16cc3888667028e265c68a8a1f198226aa0a3c5b1000a43f42d9871d0d12051c68a87311eae0c0a0a3c5b1000a43f42d987110cce260468a89b9198226620a2c04f1c2a002a09cc3f10271050e80d8a39147a28d4284858b14bd050621d8490827b17142e48cec8277477c04c8e2c82730d0c1d283e11ec641fc0ce846e823f12ec2848992823b232c4c5898513120fbc66681651ef901c674187130ce20be48b791d4809f16c42548005004207c408e8071009e13bc5bf8a5315f6421c4e4404f8952013a08ec071004207c4088c50d09de10bc21b88d881e318848ea40a394ee3de2038c02103e201c450984ef07e203c2038c111004207c412c800b0b620054027805f14ba24dc0e68cd7085642d45ba8b8d218e252202fc02109760a3c0918f790c79013e2d880151ffe3a0c389867100e100862d88033009e027457e892d00422ddc0db8015170e3afc559403185ae017a010c033009e027457e892d0b6200545c380211d061c74344803118d21ea443d81b122ca1452018c09d0066013c2d88015170e008457e84bb01462d541ef803081470274019804f0b6200545c38021125a3a0c38986b307ca2d8c7c58c2f01d6404c43d409d8066013c04e843711b50276019804f0b62005404e80a309762f8c2c780f70fd5027601085b1002a028c0278033136e2a1c018c58b009e00cc46d89eb1346301404e87a9202603ac01840218b6200cc02787a30041028e1f285b1002a028c027803311b6280c50b81b71d7e268a07bc5bd14a903d68f18aa4814700cc4db804f8b62005407b88d113aa0474051804f0f5203dc25d89ad13363afc0d880f480a7160c341868500a61b6a051c139125616c400a811f0976028a08fc5b1002a00cc543811f1d061c74344813901ee16dc4cd8e731a1d04e607b811d023e16c400a812316be340c55c85c30b6a290c5b483e91109048e07884ba823f03dc468411d81ee16c400a8033150e16dc741871d0d1200cc4cd8a1302330b7c74790c30df9045e287855a81ef013c088811701ee10bc3d48437104616c400a8b7f15f635645308ebe822f143402781110b62005407b87a90976258c27781c9199e459c3448c371dde03f2088c3f101ef16c400a80f10a1a12ec07b831f1592251c2e1907680df12743bb404f82220464037811f0b2216cc389871d0ce21a242d88005023a0b9408b830302d2013a08fc5b1000a23ac52e8a5314a23a0c1fa871d145e1ce4425406f8b620054088806f023b1fc42d8802080df12ec74187130ce200cc0374119822228fc0548b051d0604643888af715ea11c208cc5b7097504460888437022f16c43b18020822314342d884bb000a013207ec4bb138103ee10e914e81ef160c0a285650ac61f1a07ac817086e20ca078c6790866197a076cc130f49037605f846a81ab061431540c982f611a2054c5b10029028e50689d50dca2792037c07100dd027e2c184bb23161b6a04eccdb1075021604289d48137142c4d640998a1e46ca045c57b1cdd001e1028006810b142c514407d8a162722036c4750aa5014e2b18f44809f260c4ea8703133500ce26983350b62005402780330969013e26c80e700da16c400a8053096a15ec2ba807d011602140458a1900323a0c38d86d90e22379438986b307ca013c04c843b1c8a42f482a80f5168e46444b940999b060f72027d107009e27ec07780991e8e477c21f8cbd09c62d1a04cd0ef12b9022e74184bb0e8623d44d78435123e25dc48d408580da039c26c805300fa16c400c8a19220e021421d80e7096a15ec24c840306c60dac3a88453090a107429391c4810b3a0c3888de5217a41545f68c2f12e501f62d8801515de43d42dc89070e261c4427389711bca171a029c5b1002a014c362890680c745e42ad403389361264160901304a203dc0198063153501de8bf8e8a80db2d0403680e709b21d9c25d83f101e635644e78ba715f501b66328b410b62005407390f715de01b41ef8b7f22cd01b619a87a91ff203fc07c85b1002a12d413c85750eea018c04c920d1fb90086010833500d901c650990a70a1a266c4c191d523c6087469d89cc80df3a0c388858b0b7a01dc3f58a13214e268c4c682e900dd01364d585c3009901b600a807100da)))) (q (q (ReplayFast.packedGroup 6 0x356a009cc9319ce00d43488c9319ce004c01ac35f0c221c22009cd8f19260d7c01f80651cce323c10c80131a0e012c01a8d9b1a0e04a404883b7020100d668380510196035c06c8d1d1a7e061401e8d9b06160dc4195809109820c942cc848f12f621543744013801a356c0968d1d1b360c2c2608325079212a41758024801f009468e400d992604c4683800d014a00241478269191d00360988d070252069434b800d01ae048439080d700120f84080804b1dee323a006c279001a339c0d2806b0262341c34b812922ee413469f83c902b6059c6cd8d9906160ca434a860f1de6367a006c57d0af206940988d070d2e04a40238279209a0f8406d400981260024009803b001a339c64980c51b1e003c6d080131ab6367c0568079006a363203cc051030611e41b98069046a352406e865304ca070201ac009012a00d201dc12904f2075a009c093012a025c3af8ce7001b003c6d08d9b001a049a007c0091b3e02b403c808f1ab6030c6cc8c930142064401d86030c0a182431c860f0ca602cc69f800f1de606f40df8ce708e603142148d8f080a0bfc0ab8d9701a202d2007c013001e339a059cd99011e028464981910c061a2c0048d9f012603946f4903d0165004e6cc808f0142324c0c886030d16356c0048d9f0126059c0098d3f1b3a03946f484052041030e0c0817f1b2e02d61558d1c802705b400940a1811e01e4004857d0af2024c09480a10d2d023e6cc8097012a024c3af8ce71926367c1af8cf9018634fc0498095012e1d7c6738d9f06be01946498051011e1d946c78079001215f42bc8129014234740c2803d1b4608446cb82391b3e00242bc80930afa04a40508d1d016a366a061c093012a025c3af8ce71b3e0d7c64980790e121834345848308520664059c405016501e66cf83c91b3201e464991210c0602f62f784c11b3502ce8108d9c80f30f5c0948ed90d2d00d60f68228802707ac6834009817a339c6cd80091926004c0598d991ab6367c1b8843b015a311418580351a5e04a476c4035806a1814305860f0d1e1ab403c8325072205e41c740b3817a02cc673401399ce324c6cf80130c223ca46cc40bd8012003e061806b1b32030c6ad80c51b1e324c6cf8d9b06e2015c0568097012a00ec3e58061096e180c30586070d161ab4007854d0aa2368c77385451b2e13840c0923d061a363427b8d9c801f367c2f784c10792030c6ad80c51b1e0dc402b80ad0fb20e4c6ce8473033234fc033817d017a003c3968d971b4607bc6c6406b9ab6079464940098012366c006c093012a025c6cf8da108f2356c3af8ce700d6024c04a80971b3e11e46ad875f19ce324c01a8051018e363c1b980ad0e12184430b8e670d5a0e44130872b088a0032004cda10012339c093cc931b3e0dcc05680b3071e1a9c3078708816701ac6cf40b182c63472035c35f1b31004e0d28d9f0126399c3038d2f02521a5c0988d0703760f24006c4c11b3100266cd80571b42367c06280c31b1e356c0048d9d00d600346d1823b0aa20372006cd9d0622030c6ad80c51b1e324c02b8d9f1b42143c6cc803b033a0d4c35486a70026086434886a1046a0c940d5830c8013030c6ad8183018a363c02b8d9f06e602b4004838f0726076c1a8854d1b4602cc6c6872d0162399c00640b3816640bc2628fe881630c2c6cc400d9b3e03146c781db1b460dcc056838f06a22e8c1c9854d0186356c0c18c93012e024c194870b07920f2c25b8d1d205e28cc6c685cd1a921b44226840522e20d1c2c0802f0b4e049a004c0c31ab6324c02b8d9f06e602b435486a51cce07e400480010162003409486971a7e0ca41e48ffc83f303146c7823b046a368c6c68231191d000602886a90d4a181c004800100c107be27b8769245617dc7f741eb82ce18bc69f41e582521a5c09883d719a6341a0f1c3d71a39075e6ad8c930d2e04c47548d0680db1724289806d21f107463ae8032839f17245b88408827b168416183eb080204f2074c7910a4e190476980e8813310fc833809916c107360d984310901072e2819112838738e44db4003800601820d7c12f224106b602b806b06ee39aa0b8c53d02e1069e50181b7136d062e0f082291f66414203dc18b00f62f8a0acc509160104ee38987110d86379409d40079f9e001c0ac419d86de0d4c392419b8c1e3ca20cac62d0bde0f2c1be9211201d064601d8061224202dc6b0418b80f62c520bdc83104ca21020bcc4311fe105d64708265119d05ce0af89b082e338ac29490ae82d3080446e415f84ca27ba0aeccc91f2238aa084c5770211056e6cd837d1b41055612d91be82a32d845154145836e460208dc2790b4204f408d82790289022e2ba808a8137026c4de414f8b7a17045fe414d90de26ea026c1df0099052e2c28c7482930b7c21f802d02a61b2a0a3cdf11c622882027c04f13b210d446c413d84f204f40a2c29105d60ebc7248fc50572050e05281208237046c07c83c51c860eba09ec5430237046c8b6880d075d046e15c82b7023606ea08fc5c30b7e218208ec88f084a2232084c57b0afe2022046c97f083901c61d28ae480a72ccc619404f885a1982026d1591f9a156a016c153199900162d8800500e2013c016804c809f16c40028071023a161480d804f00a616442d987130e3a19c4344808d0a12052c36d408d95e6) (q (ReplayFast.packedGroup 6 0x136c00a84d707d6028a05fc9b5017e030e26d8014817f00542dd801509ae00544d085c3016a167c1f580a30fda0fdc0b8804f13b2161c05e80bf191e07c400082011506056453f40bf9156303c5408b8317a902f613580b589ba0052059c0b3102e358c41840b394c2357c46740b18b0a39fa057c50d0dbe10cc18f840a815b09940e540ab98921aba054c58f0b661c6c36c87111bca3dd4874907108861be4290851f225611f2051c2c3023502861d88bac813b109c78a40618b1a018204ac315009d02461358da8811f19c407d40898aba174a043c75b1821020e630871c80f3145c876406d986a0b7c5a5403187f20fdc0188842806f0d4404e403187f200c401b88630b860f8444b8079104e01b42dc8d330e26396445a86c30b9e46bc451406d87f200c401b8863104e01e421885c307c2225c2c787590b661fac38986c3235e228c01981f501460062018c4d907f201b41f0889100f2020c1f888710b721c6c36c88a9104a338c8c88f751fc610ec01888b8810701b403c83e107f2002c2dc84d90e221c6c38e8891109a21c44128de50db21a2487185fd117101b61fb801500da01e41f083f9023e16e43888de5107e1414699881f1056206c2ea881880db01e42dc871b0db20fdc1fc806d010600840f88259002a20ac442850d1a65020e1f883e107ee0fe41b18343002a21dc44c9191105501b603c85b907c20fe42e6806d06c604e4198808310b221ac701888c81071c446f287130d86376c42d85d510d901b603c85b907c20fe42de87111bca1c4c0a5887910d2175442b403787f20fc441c83f7002a00da02dcad122cd00de01b83f9108900de1fc858b010616cc3888de500b600dc036859520e2134c45d406d87c20fe443c889509a62774449403780b6162c2d987111bca020c1fc84d300da125c87490710a1e21f43f08037113d01b62e683f107c20fe443c88930272226482a405b8b9a020c1f883e107f2021c284805b10f201b444a8139023a12ea036c58b0b661c446f287190bf601b4901405b810e14242c585b30e22379404183f90b2a41c402d8103074a022443f88bb00163de418c827f129d02262e6813907f221a423b885680b7162c2d987111bca43a428d850f20e2165404385090e261b0c2de83f9000a0a4c02d88a1113e0fe479d83311bb634cc41040878b1616cc3888de50e261b0c2e6808307c20fe443d889121d21654838850f116622c479d813906622272041c42f0a1612ea03cc3f107f220e203ac26523dd016e3bf8e99087a0e741c4838d01aa016a035c289021101862c9859917e1012e24c84b4807f34dc64e403d935228ac16f89be80772d3c60d81b712f900de2c79111212900d61008000804f005461a40258a1215340548a170b1616cc38e86890e7638e4747861c80370ab425c91bb0d35004e65482171b65003e8d48ca8801b43bc5034009a2ba0afa001cc9f1ae100060018d9b0002367401a8d07001a367c6498037017600fa001c3c90006356c00780350012009409f802701c60384074400f806a341c6498d1d019a00046ce8d9b06ee000c6ad800d1b3201e40078da10792120c6cf80031ab6065c0008d9d06ee003489080bb0c06182c3e5868b0d5a0c3481087d90a22101488a8da2801f010c77c86990d3a382c305808722e5000e6cc80011b3a000c6cf8479001a003a001cda11b3600046ce80351a0e004c00183c907ae08b400d8d1c802736640008d9d001a11cc6cf800f8076324a001cd99000236746cd831106ee00346cf80bf06a6324c89087cb0c06182c30384b70bde1a2c3569021067218cc202854d0a22119c6d185d9070e03240094001806a341c0018d5b0002339c0b6803c8003366c0018d5b1b3e00d46838d99001a012c69f8067019e05f40b280610002003c0398009046602ac0d18d97048e090c6d184f7156208aa030c37100ae02fc02186308097012c000c0611b3e0dc40018d5b017e0d446d08479071e0004649400f80c2367c1b880031ab602fc1a880351a0e00341c1833d1b42003c0c18479037e0e3c0b286a51a7e0654058401b9c1a3cda007cd99001a194430380828007367c6cd800d1b32324c890860b0d5a180c2f786070176014403a800319ce00240fe800f1a3a009409f806b0326049400d8d3f00ce02240c481871b42365c1c181e905e23f0a044c37100e60024735823301560e146d18519047618cc6c7835104dd003e1b88075001e00346cc8c932242180c316860701760144004900f1b42120c0cc81e91a7e08cc03381851cd5003e01a8d070196033400740759b32003403a8603010744846494075879202f46cc4003810601d464980af19260f246cc80351a0e00346cd80030c0617bc3168ef90112056c8b981e2810700d468380831a7e05ac01e408380d6347409b8da1006a341c0668d99001a367c6cd837100f3403c1e586350d3a3be2035c0df0049018600480828097105c765403f8742018201ecd9f1b3200347858c9280774484759819c8003060c05f800d0d521aac00086070ca634bc77f885d19ce097c6c08e711b1d00d66cf8c931b32002401a800d2242066c30240359cb6339a009c311035a47243e083390466146420284e11b4611b48e8400d9b3e00346ad8129001207140068d5b032634740098c93025a39f468340139b32004c094800d1e32) (ReplayFast.packedGroup 6 0x1c54254800b013e011c4d58a8713ca054c8888f40808f0204270858b0086267482f83fd105d010e2dc871d0d121c446f287130ce2054c4098ebf0f923a3c8c182d30a1e0e0411d81a9036a097413a855b0f5a1a7a018c5b90e3a1a2438989a1136a00c400a804f141a3b3c4098e8f21862822018c3f9136a26840598ebf002a2832015ca13013d007e00a8405084e027a00ece891eae1cc200dc0e1060100460a0808080171614764400982d2232a002c04f00070fdc00483f10022001400183e1002a002c00a83e100120d9c2698b410b5e07d40fb80870eb6005c1b18317050d00461fc83f1000600241f0864e80170374183807b11e629fc5368a47036e32fa001c5cf06c60cf41f88f7907f200241f0800b205200548a2800280173cb400a80038016000a004c00906d60fc47bc83e1002a39347b8807080130024008836300360d3c00e80628023006c004801106d60d8c1a78097057a12d447f8ff88023006c1fb801d00120fc404085c107f20f84508836300e60d3c0538ec509be00c40348015038e02cc008894f1252089c033805b1d7e03a200dc01b23120dac00e88b6803746241b58e7d00620fc41fc83e1003e012c146801508ce393400d8069194d007e1d3801f005e00ac1fb83d909bd0076004801d00860dac26a80150a96396a021c01d00120dac00a85471cb5007600483c70aee15ec2bf80ec801300241b1836b00860f1c023801d01f213fa00ec3c71cfa0fc41fc84f300ee0a3c059828b0039010e1e283f906d60d9c1f080430092005c0ef806a80870dac2bd8077075205841fc84e106d600241f881c9016600541f0836706c60d04072829100620edc1a88467010201bc0288c6f191a31f46458c850086015c18580cf03aa0322028c46700a202e410c89291ade35ac69c8d65054e0df40ea865d1ad101be6a58d531aaa355c6408d511a6a353411a830b017617aa00ecd4f191208646b3400980de0f1c1d4836306ce0dac1a080e507f20f84004822902860342004c577003a079c03f8093001101be1b1836706d60d041fc80471cfa03c41f8806f1f9e3c444a781e101660bb2078c36b008e0d8c1b3834101ca0fe41f085770eb6079c023807f1c9a00260348015001103a604085c121ae2b3c8b340e58afe0f3c3b84069837601a409040e184ca274206cc2df08ee1bf42a79014810303841fb80151402235c07280e107f6262404083fb07d6100406c408193ae27d40db808107d6279a072c0e101ca135c073c3f7027903664d78b2310da036458b40e181c227fa072c0e109b627fa070c5b90e3a1a2400a8a0111ae267c4d98caf1ce620dc1fe89f481bf2c24603836a818f0dcc06340dd81ba0a4c002800b0b22160c06f8b19002a2cfc07089af0b660e5c38987110ce237945528a8d01e21952070c0dd0526001400a8b3f01be2c645528a8d022a1cdc43883f5165d037e06f80dd0526001407084d51671038606e8293000a005407a8b3e81bf0a4c00280dd123200542c883e1135e10d459f85bd159e1faa06ec293000a037400a8a1681bb0b9406e825d01be045c37e40df81ba0a4c00281c28107020c2d940dd85ca16442fc40c58d5a031206dc2df1c8d0366077814681ab111c06340c18472030406340d19c36326480840cd934e140c4d240bd8b820b22054c20105120002001c2c7017a000a04fc5b9013e1c4a032c065015103260328e16818f019475e40c580ca188a033ca2904ca2702030cbe11fc62c62029c01505ed00d6624803480831ee402980ff01f201043ba83a7018d014e0b78ff880830fc400a806100820f8417e4041851e0fc400a83e100c210ec20d80c5068a014c88484d9067e0ef4020833107f2319450e8727091a13ac37380670e09031607c80ff0eba2d045cf4061802a136414780e71682319487880410e4e00541f08a1d00c203140a840c78eba12d2062c0310252019a034c3a9078d019e1f884d9017a0724113826b187d010602083f116f901960329075002a1e3c338879300ce01a416987bc8187140c5cd40658f261d843db806700d200543de806507fe030c3cf40658ec21d240d887b700ce0194062879f07e60f9c3cc879b086a03bc1cb83bf0c8e05da062c761002a1ef4033806901873d2c3218e7705a61e3a01bc03703e2044400a88db1406285c4db81a70b163a740e180c31ce6268a061c6850e2a3f5426a8a0e80070bdc00140bf89fa3a7c28040bd8f6222b205acbe315960b7c58c40a3974210ac4a0401b93e63b5489689f4802b00541fd80150802006a01acc471bf1006e00a85bb002a135c00d80a3002a167c1f587ed02ba000463c8217017a347a00dc0bf0146030c00a80b507ee013c062859f07d61fb463d815d0002031c064801b021600d40ff8105020e07ec3d38bdd17ce0e341c4861b1cd6399c19685971b8d006e00a83eb130e005405a83f701920fac4c689930b0e00540ae80010b3e1fb4284801b1be204ac09680cd18723e7a00dc509072e161c00a815d00021adc35886b30dc617ec36a80cd034a06e409787fb1872328418e83cd03b2006c2aa82131f1a292200dc2450035033600a847f08760f2c8228ca1019735d47918ff2819300540ae83eb130a042c01a8b96818f0054051815d0002031c100883c818f028c41640c5802a028c0ae90d9016a09ac6d840a3802a))) (q (q (ReplayFast.packedGroup 6 0x10ec24281a5242e112405a8060802300642a6800306a216e400a800b09b200445da880b12d228340188b3e8023003400c8009003e005426c8003009e0d442dc871b0db21c446f280170016007400882d7049e02d401284430baa46444824025801602d459c87e500c9007600c84d90b721c74344800b12b2268400e8b2e803f00640018351002a003400584d9003e280c005800309b2013c2dc871b0db2338c23f8f7d00c6329200fc00b176a25a445c805d141900660068015002e006424b803300b607d406f4019802e16c426f4009803e005c00a90fd001200644c78083137100660048019002e136450d82651371002600c8033001a250c0548009003213644c982651301002600f8fd50e3a1a2400c803303e2005c7498025005600bc00489810e9e0ff4416402f9faa1c743448017132600244c08753131500ae26c8018803f005400f8996804b08047488fd4803f005400c803303e2007c1008fd50e32196c10d84d900cd007e00b8a1e80370fc4634401789a6005c00cc00b01ba263200bc27909a6135400b800d093a16ac0058015142616e4389858301ee1b6c0058019182631a200cc00b16ae00aa00bc4d5000600540068017093a16ac2c085b90e223794269800b045e006c2878a1700321f9a00dc49d09fa3b8c2b883b501c6034200cc01908e6134c00a800b001a005c50b801b17be1124028401b8dfa063c1a885b90e3217ec00580250f4227ac2aa85530896099c11c804a8033134c00a800b002e16e43888de5001a127400c87e10a1e285c3f38ae314050066001804f002a003400b849d0b5616041ca85b90e261b0c269800b010215c403d840d0662095200bc00d093a433c7c3808109a60054005814f0b5616041ca80170032162c26a83e5009e2e643f54019802a134c0058bb5084e1354613802522cd005e006849d010200542dc813b0b721c7434484d30016135459f8c270ea625a2006c01b0b721c743448713002a00642c18017000613640278aef0db6003487a814d019a036473988e0802f006c01981f500b616e438980150032160c1478aef003e1b1436d8095002e013a00fc4d90035006600d801909b200542698067144a28a40d08a1e8033006c26c85bd0b16010c00c86c5044100660218081003613641358e830e3a1a2400a804509a60dac1b1800300923b7403f8331008e024c04b8069003e0f941a7844907fa00bc49e81730032207c0908928808f441c4d784bb014602b44aa4043803600cc00d84d9002a0f9426983f100d6011c1fe836707aa3a0c38e86890e22379438986f10b7a006425d804319ea01bc0e78bb88033053400c9107185e057c3a7406f977e230c6178bec80d71b1409140439d061c4c2de806b19ea010c13280ad00f225aa035c9af09460ee2034ce830e261b0c722809d0945011e00d84d9002a011a022c0330035010e48e891f03ba246a00dc0150016006c021896919e212ec00183f12191010e00d801500060084635806900860112034c00b1022000c8538d3316ae12ec1f88c0c8087006c001802105d633bc00d8003004231ac17590a70b721c4c02183491ec5010e2c18042803b002c034401b802a002c00e8a111346285c00d8cf6803b01ac005881122ce3434005801d086a276a00ec00b12320074482406b809e002c4089167001633c450b85b90e3a1a240058cf7134601a67398a0280bb16e438d86d90c6e1c4c359843100161b5c0d9880301de0f0c66a81cd026a04cc1df837300ba06341cd8325089e1b3c3464063887618ec040405b83ee00ca02bc3f9009d012e062838e80631c74344871b0db206dc8c8814506060c241b9818f018100b60db8f74803716e438e8689023100462dc87111bca1bf471e90630a1e0042005c02d0b0600545d88057001611cc2dc87130e361c740a586d90d1200c400d8003009e02c436d804b15d100c60058473005a00542548acf138200c400284ba80af00b400a84a9134e18744cc89ab04ca162c741855709761c74344880708f6002a016c4a90a9a002c2dc84730e361c7436c8689002a00dc01688cd0f1a26644d5899b036e162c00183090606267411c826305ce051406a90d0805b002c23980150b721c446f2802d119e239475f85d501660fb446a402d801611cc2548037002a16e438e86890e361b6438986c30a9a160c21884f900961c3c4e08031000626bc01680519c2a0202025c4311ce606dc3dd89d506120c0c001825f04c60b744f28145018e11fa018c9b50b722ec44d6814b0e25006e4cd89d505be006a005c00b0061011e46788e5119a237c5d388e080170fc40054043817a0202005c00b119e005400585b90e22379446688e51d7e3d5c3e4400b8016010c00a8047086a27944ce801d85be0072023c0151762010c2dc87130952160c36d850d0a0a011c5438e151449011e2dc871d0d12011c50881191349011e0238e151335011e2dc871d0d121c446f288130f923a3c287843b04ba12442ad8a12808716e438a87130b0626bc21a8999015e13e44d68e150e1d002e00a84a90102406c025842b008e002c67b80fc801710ac00a85b90e2a1c4c2c1800b017a14144d280431449012e00a85b90e3a1a244678743013e2ba4466811911c9011e0408047135e012c2c5905f07fa20c2025c0151381011e040842b002a406c2dc87130d86) (ReplayFast.packedGroup 6 0x6c4f68005002a002408580eb15260fdc7bf8a62801f00340008007181e001459882650121003626b80028003000c1f5800b096e083c0068053000200148db400d80061004006800b096e001400a8053001e15240538387024a35ec6e1400f89ba000a006c00b001a014c00184dd096e001400a85490a820db41c284e11b8236fc6de8311065236ec34a86a10619003625b800f0006002c1078001000a100474a85ed209a37146e180090019003e001800b096e083c00080110802005c6968dd71ba2003c2f98012802f000c200800100aa00140038015048a12e48db8d27021a003c6e38dcd0706004c05b81af1b9605fc1bd40118006002c25b820f0002001400380151b9e13740088401001e004c23c8dcd0972375a009c005236e032c25c8d7d1e46004a005c0530006137400184d70036002a006c005000e00548da801c8017001400a80070016370c00b80a520ba003400e80190002092c0bd8da8803b22ac460844313d9006e1f58002803308044298849166e213a00bc401000500464f68a6b17ae008c5ed400d80e6001600184d70006001407384db0005002608787972249001e1fd8002800b005468a40038006010400440038006015c00483f1000e161403185bd005a001403b400380060022005c0a51c750026018800b000a0034004803f0b0e019400a80270b7a006c6fc400d80220014018800d135e005400f82650032007403a8e8f0a1e15842d68683011e46fa006c0050062161c0108017002a0032010c02d004a00542c38005001600c402f8cf50d0600a401582d704ca1d3c035824f00420164021402185ae093c00a800500620b7c02c80208057001400a805f00e10096002800b0062005402f8cf50d060094014c04d0d010096077806b002a0b04135805d007a00d2008c0150056004401280290b0e002c0188513000a030c37f805d0aa900460148587000a00c4017800d801a01d4008402f801600a40158587000a030c34180330a26016c403874f005e00ea019c00501861bfc018910c8053002c015801f00c200764d78005006200640258265011201d2005c00b005a007400a802900be13642d68031000a00dc06d81b1005f0ff4035400b805a0054018804f00160124019802f0b0e1b6c3418015005201a400e400b802a00a4019804f001600c42c3803923ae1274023806d005d00e60278031001600b40338045005e00e426c80068073164c2de85870d9a1b8c38286c109121ff45de81f300a201bc83387e9199a034c68b82e505be09da005c02d006e00c400280630b7a13642d6870d0d721b6c34180070066005401c8079005e01ec089800a80f7007465783e900d501e601e8ea080ef1b6c341801d005e01a6739803680c7005401440318062018c26c8056806300540348031000e1414015800b006e0074014803d0c4e0142034c02d0062001c282802b00a2005401483e500d100c626c803080d300cc00e802f029200da018c0770061006e034801a80ef00b400a802900ee019c01e8b3680ef1424269800680df0e642de806f1be901ce6b88c9d0e4604c47548d0a80e301746fc406f8b821c3436484870aca0262036c5bd0e0a1b0404c90670b260cc48eb8066808f0d0c040404187ee0102002c04707e20012023c037086a00ca002c005008d001e0038a148083001c020406b800e210a034c00700d9009e0038026807b001c01e403b800e00ea033c0071439019600385f080c7001c1de4061800e29a202fc00703a50176003822680b7001c7424057800e3c3a026c007193d012e00391628093001c8844047800e2df2022c0070f65010e0038acc807f001c5a54039800e274a01bc00711c500ce00389e28063001c513402f800e282a016c007137d00ae0038a228053001c5154025800e2d3a010c00717e1007e0038bc8803b001c4d4401b800e2bc200cc007158d005e00389208023001c485400d800e25f2005c00713e100265e280078012006400880150b721c7434480070582002c042809b00523a3c8b28175036205ea005c011002a006c1f885b90e2a160c0158d0317621aba003c00d002a002c00b80090032125c008802103ea001c00d8b09003a09ac1f8839f0b721c7434487150b060ad400f8f35004a00ac0338d03015500ae008805e804b021404d80291d1e459416f874102e9007e0048015002e003400c800b092e001c008802103ea2fd41d6801b1612007415a800104d616c41f880d703a200fc0508465013e021404d82df005100760528f6702a9006e00c8011004216e438a80150b0609ac00d801d00ce2dfc35782891891007600d8019002216e438e86890e26160c2de801d0db62bec02b80b3100d007607984ba8037006400a8017001a002c5fa80090022008424b83ad110e16e438d86d90e2237942e480850136006c4f788e1005a282200dc5c90b8a005c658913d00fa41c44e2400b8022007400d8019002a002c00885b90e26160c07b8a130db5006e008800b00350066008801909b2007600580371395006600b80110042003402684d918d600242dc87111bca1c4c00a800b0b62160c144818b01ee006c36d8a87003213f405f850f07ca0ff437e85d702120b5c21d808c803300e4045819f05f500462dc87130d86003400c801107fa38541f2800b000613642558081002a16c41b18331066e)) (q (ReplayFast.packedGroup 1 0x14c00184dd00061004007801b001a00040058005000e0024008904d1a45001e0028007002a007443988bd1b860994628826d1b510046001800d0002) (ReplayFast.packedGroup 0 0x185bb0006136c001800d01ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25354 : (runProg 6 (evenMask 217) (s25354,get4 s25354 0) p25354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h64 h84 h90 h94 h100 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s25354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z926 20),(R (R Z5291 u22 22) u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5833,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3341⟩,⟨⟨(R Z295 u78 78),Z4856,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1277 121),Z5489,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6779 u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3614⟩,⟨⟨(R Z488 u78 78),(R (R Z4971 u78 78) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5605 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7072 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3829⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1997 7),Z5739,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7491 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4743 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,(R (R Z5307 u22 22) u86 86),Z1041,Z1041⟩,⟨(R (R Z2346 u110 110) u125 125),Z5858,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R u71 Z328 71),Z4879,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R (R Z5512 u93 93) u96 96),Z1369,Z1369⟩,⟨(R u121 Z2548 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨Z541,(R (R Z4989 u78 78) u96 96),Z541,Z541⟩,⟨Z1732,(R Z5624 u96 96),Z1732,Z1732⟩,⟨Z2843,(R Z7243 u104 104),Z2843,Z2843⟩,Z3868⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2105,Z5764,Z2105,Z2105⟩,⟨(R u121 Z3048 121),(R Z7594 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4229 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4781 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),(R Z5433 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2406,Z6307,Z2406,Z2406⟩,Z3447⟩,⟨⟨(R u7 Z344 7),Z4897,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1423 90),(R Z5546 u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u116 Z2640 116),(R Z6891 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3733⟩,⟨⟨(R u108 Z582 108),(R Z5017 u78 78),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1903,(R Z5643 u96 96),Z1903,Z1903⟩,⟨Z2872,(R Z7343 u28 28),Z2872,Z2872⟩,(R Z3918 u93 93)⟩,⟨⟨Z783,(R (R (R Z5246 u22 22) u86 86) u96 96),Z783,Z783⟩,⟨Z2161,Z5784,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7736 u28 28) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4822 u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z1189 20),Z5466,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2443,(R Z6713 u68 68),Z2443,Z2443⟩,Z3524⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4934 u22 22) u78 78) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,(R Z5570 u93 93),Z1558,Z1558⟩,⟨Z2719,Z6933,Z2719,Z2719⟩,Z3778⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5040 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1942,Z5717,Z1942,Z1942⟩,⟨(R u57 Z2937 57),(R Z7418 u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R (R Z4055 u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z843 65),(R (R Z5274 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5805,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R (R Z3259 u125 125) u128 128),(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z5295 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2306,Z5839,Z2306,Z2306⟩,Z3355⟩,⟨⟨(R u7 Z315 7),Z4862,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5496,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u57 Z2509 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨Z500,(R (R Z4976 u78 78) u93 93),Z500,Z500⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5609 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2783 62),(R Z7118 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3837⟩,⟨⟨(R u7 Z720 7),(R (R Z5214 u22 22) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2038,Z5743,Z2038,Z2038⟩,⟨Z3018,(R (R Z7526 u28 28) u104 104),Z3018,Z3018⟩,(R (R Z4193 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4749 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5311 u22 22) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u62 Z2356 62),Z5862,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3415⟩,⟨⟨(R u71 Z332 71),Z4883,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R (R Z5517 u93 93) u96 96),Z1375,Z1375⟩,⟨Z2560,(R (R Z6847 u28 28) u68 68),Z2560,Z2560⟩,Z3691⟩,⟨⟨Z546,(R Z5004 u78 78),Z546,Z546⟩,⟨(R Z1787 u36 36),(R Z5629 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2851,(R (R Z7252 u28 28) u104 104),Z2851,Z2851⟩,Z3876⟩,⟨⟨Z761,(R (R (R Z5233 u22 22) u86 86) u93 93),Z761,Z761⟩,⟨(R u121 Z2119 121),Z5769,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z7688 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4238 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4800 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5438 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2413,(R Z6495 u28 28),Z2413,Z2413⟩,Z3456⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4903,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1458,(R Z5550 u93 93),Z1458,Z1458⟩,⟨(R u116 Z2648 116),Z6895,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3739⟩,⟨⟨(R Z593 u68 68),(R Z5022 u78 78),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1920,(R Z5648 u96 96),Z1920,Z1920⟩,⟨Z2876,Z7398,Z2876,Z2876⟩,(R (R Z3983 u22 22) u86 86)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5261 u22 22) u86 86),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2189,Z5788,Z2189,Z2189⟩,⟨(R u62 Z3191 62),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4827 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5472,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2449,(R Z6725 u68 68),Z2449,Z2449⟩,Z3574⟩,⟨⟨Z436,(R (R Z4953 u78 78) u96 96),Z436,Z436⟩,⟨Z1566,(R Z5576 u93 93),Z1566,Z1566⟩,⟨Z2735,(R Z6982 u28 28),Z2735,Z2735⟩,Z3786⟩,⟨⟨Z656,(R Z5046 u78 78),Z656,Z656⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5724,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7435,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4065 u78 78) u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z5278 u22 22) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z2275 108),Z5809,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3317,(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4706,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R (R Z5299 u22 22) u86 86),Z969,Z969⟩,⟨Z2320,Z5846,Z2320,Z2320⟩,Z3375⟩,⟨⟨(R u71 Z319 71),Z4870,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5501,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u57 Z2522 57),(R Z6800 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3635⟩,⟨⟨Z515,(R (R Z4981 u78 78) u96 96),Z515,Z515⟩,⟨(R u1 Z1672 1),(R Z5614 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,(R Z7146 u98 98),Z2826,Z2826⟩,Z3858⟩,⟨⟨(R u71 Z733 71),(R (R Z5218 u22 22) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z2053 u36 36),Z5748,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3022 57),Z7582,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4202 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4771 u22 22) u86 86) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u93 93),(R Z5421 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u62 Z2364 62),Z5869,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3425⟩,⟨⟨(R u7 Z336 7),Z4889,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1385,(R Z5534 u93 93),Z1385,Z1385⟩,⟨(R Z2586 u52 52),(R (R Z6869 u68 68) u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3707⟩,⟨⟨Z557,(R Z5008 u78 78),Z557,Z557⟩,⟨Z1871,(R Z5633 u96 96),Z1871,Z1871⟩,⟨Z2856,(R (R Z7267 u98 98) u104 104),Z2856,Z2856⟩,Z3880⟩,⟨⟨Z770,(R (R (R Z5238 u22 22) u86 86) u96 96),Z770,Z770⟩,⟨(R u121 Z2126 121),Z5776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R (R Z7692 u28 28) u104 104),Z3071,Z3071⟩,(R (R Z4244 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4811,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),Z5454,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2428,Z6523,Z2428,Z2428⟩,Z3471⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4926 u22 22) u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R Z5559 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2693 116),(R Z6909 u98 98),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3754⟩,⟨⟨Z605,(R Z5030 u78 78),Z605,Z605⟩,⟨Z1924,Z5709,Z1924,Z1924⟩,⟨Z2888,(R Z7403 u98 98),Z2888,Z2888⟩,Z4010⟩,⟨⟨Z811,(R (R Z5265 u22 22) u86 86),Z811,Z811⟩,⟨(R Z2212 u44 44),Z5794,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3232 u64 64),(R (R Z7753 u28 28) u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4832 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z5479,Z1235,Z1235⟩,⟨Z2453,(R Z6737 u68 68),Z2453,Z2453⟩,Z3591⟩,⟨⟨Z458,(R Z4959 u78 78),Z458,Z458⟩,⟨Z1597,(R Z5584 u93 93),Z1597,Z1597⟩,⟨Z2744,(R Z7043 u28 28),Z2744,Z2744⟩,Z3803⟩,⟨⟨Z667,(R Z5050 u78 78),Z667,Z667⟩,⟨(R u7 Z1984 7),Z5729,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z7444 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4078 u78 78)⟩,⟨⟨Z864,(R (R Z5283 u22 22) u86 86),Z864,Z864⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5816,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3323,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4737 u78 78) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z982 20),(R (R Z5303 u22 22) u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2339,Z5851,Z2339,Z2339⟩,Z3382⟩,⟨⟨(R u71 Z324 71),Z4875,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,Z5507,Z1359,Z1359⟩,⟨(R u121 Z2541 121),(R Z6833 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨Z525,(R (R Z4985 u78 78) u96 96),Z525,Z525⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5619 u96 96),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2832,Z7191,Z2832,Z2832⟩,Z3862⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2089 57),Z5759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R (R Z7589 u28 28) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4215 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4777 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),(R Z5428 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2370,(R (R Z5991 u28 28) u68 68),Z2370,Z2370⟩,Z3441⟩,⟨⟨(R u7 Z340 7),Z4893,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R Z5541 u93 93),Z1390,Z1390⟩,⟨Z2632,Z6887,Z2632,Z2632⟩,Z3713⟩,⟨⟨Z575,(R Z5013 u78 78),Z575,Z575⟩,⟨Z1894,(R Z5638 u96 96),Z1894,Z1894⟩,⟨Z2865,Z7296,Z2865,Z2865⟩,Z3885⟩,⟨⟨Z777,(R (R (R Z5242 u22 22) u86 86) u96 96),Z777,Z777⟩,⟨Z2141,Z5780,Z2141,Z2141⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7724 u104 104),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R Z4248 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4817 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z5461,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2435,(R (R Z6543 u28 28) u99 99),Z2435,Z2435⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4930 u22 22) u78 78) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z5564 u93 93),Z1554,Z1554⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6919,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3762⟩,⟨⟨Z625,(R Z5036 u78 78),Z625,Z625⟩,⟨Z1931,Z5713,Z1931,Z1931⟩,⟨(R u116 Z2911 116),Z7412,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4040⟩,⟨⟨(R u1 Z825 1),(R (R Z5270 u22 22) u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z2225 108),Z5800,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3254,(R Z7767 u28 28),Z3254,Z3254⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨Z269,Z4850,Z269,Z269⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5485,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2463,(R (R Z6754 u28 28) u68 68),Z2463,Z2463⟩,Z3606⟩,⟨⟨(R u90 Z476 90),(R Z4965 u78 78),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5600 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2764,Z7059,Z2764,Z2764⟩,Z3823⟩,⟨⟨(R Z677 u30 30),(R Z5054 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u7 Z1992 7),Z5734,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4092 u78 78)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5287 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5825,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3333,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4624,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5292 u22 22) u86 86),Z943,Z943⟩,⟨(R u108 Z2291 108),Z5835,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3351⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4857,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5491,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2487 108),(R Z6780 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3615⟩,⟨⟨Z493,(R (R Z4972 u78 78) u93 93),Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5606 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2774 62),Z7073,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3830⟩,⟨⟨(R u7 Z714 7),(R (R Z5211 u22 22) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2018 71),Z5740,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4110 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4744 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1044 u22 22),(R (R Z5308 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2347 u125 125),Z5859,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3390⟩,⟨⟨(R u71 Z329 71),Z4880,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,(R (R Z5513 u93 93) u96 96),Z1370,Z1370⟩,⟨(R u121 Z2550 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩,⟨⟨Z543,(R (R Z4990 u78 78) u96 96),Z543,Z543⟩,⟨(R Z1734 u36 36),(R Z5625 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2848,(R Z7248 u28 28),Z2848,Z2848⟩,Z3873⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z2112 121),Z5765,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3055 121),(R Z7596 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4232 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4782 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R Z5434 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2407,Z6367,Z2407,Z2407⟩,Z3451⟩,⟨⟨(R u71 Z362 71),Z4898,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1424 90),(R Z5547 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u116 Z2643 116),Z6892,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3735⟩,⟨⟨(R u108 Z585 108),(R Z5018 u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1905,(R Z5644 u96 96),Z1905,Z1905⟩,⟨Z2873,(R Z7353 u28 28),Z2873,Z2873⟩,(R Z3974 u78 78)⟩,⟨⟨Z802,(R (R Z5258 u22 22) u86 86),Z802,Z802⟩,⟨(R Z2162 u44 44),Z5785,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7738 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4330⟩⟩,⟨⟨⟨Z194,(R Z4823 u93 93),Z194,Z194⟩,⟨(R u20 Z1199 20),Z5468,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2444,(R Z6715 u68 68),Z2444,Z2444⟩,Z3525⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4935 u22 22) u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1559,(R Z5573 u93 93),Z1559,Z1559⟩,⟨Z2722,(R Z6936 u28 28),Z2722,Z2722⟩,Z3780⟩,⟨⟨(R Z651 u93 93),(R Z5041 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z5719,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2938 57),Z7420,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4056 u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z845 65),(R (R Z5275 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z2272 108),Z5806,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3260 u125 125) u128 128),(R Z4440 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R Z5296 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2310,Z5841,Z2310,Z2310⟩,Z3359⟩,⟨⟨(R u7 Z316 7),Z4866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5497,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u57 Z2512 57),(R (R Z6785 u68 68) u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨Z503,(R (R Z4977 u78 78) u93 93),Z503,Z503⟩,⟨(R u1 Z1663 1),(R Z5610 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2786 62),(R Z7128 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3839⟩,⟨⟨(R u7 Z722 7),(R (R Z5215 u22 22) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨(R u57 Z3019 57),Z7567,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4195 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4750 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R (R Z5312 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u62 Z2358 62),Z5864,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3417⟩,⟨⟨(R u71 Z333 71),Z4884,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R (R Z5518 u93 93) u96 96),Z1379,Z1379⟩,⟨Z2566,(R Z6853 u68 68),Z2566,Z2566⟩,Z3692⟩,⟨⟨Z547,(R Z5005 u78 78),Z547,Z547⟩,⟨(R Z1788 u36 36),(R Z5630 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2852,(R Z7254 u28 28),Z2852,Z2852⟩,Z3877⟩,⟨⟨Z764,(R (R (R Z5234 u22 22) u86 86) u93 93),Z764,Z764⟩,⟨(R u121 Z2121 121),Z5770,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R (R Z7689 u28 28) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4240 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4802,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5440 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2418,Z6497,Z2418,Z2418⟩,Z3458⟩,⟨⟨Z387,(R (R (R Z4922 u22 22) u78 78) u86 86),Z387,Z387⟩,⟨Z1461,(R Z5553 u93 93),Z1461,Z1461⟩,⟨Z2652,(R Z6896 u104 104),Z2652,Z2652⟩,Z3741⟩,⟨⟨Z599,(R Z5023 u78 78),Z599,Z599⟩,⟨Z1921,(R Z5650 u96 96),Z1921,Z1921⟩,⟨Z2877,Z7399,Z2877,Z2877⟩,Z3990⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5262 u22 22) u86 86),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2207,Z5789,Z2207,Z2207⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7748 u28 28) u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4829 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5474,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2450,(R (R Z6726 u68 68) u104 104),Z2450,Z2450⟩,Z3575⟩,⟨⟨Z440,(R Z4955 u78 78),Z440,Z440⟩,⟨Z1574,(R Z5579 u93 93),Z1574,Z1574⟩,⟨Z2740,(R Z6992 u28 28),Z2740,Z2740⟩,Z3787⟩,⟨⟨Z657,(R Z5047 u78 78),Z657,Z657⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z5725,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2942 57),(R Z7437 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4066 u78 78) u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z5279 u22 22) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5810,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3318,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z971 20),(R (R Z5300 u22 22) u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2332,Z5847,Z2332,Z2332⟩,Z3376⟩,⟨⟨(R u71 Z320 71),Z4871,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨(R u57 Z2524 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3642⟩,⟨⟨Z518,(R (R Z4982 u78 78) u96 96),Z518,Z518⟩,⟨(R u1 Z1678 1),(R Z5615 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2827,(R (R Z7147 u98 98) u104 104),Z2827,Z2827⟩,Z3859⟩,⟨⟨(R u71 Z736 71),(R (R Z5219 u22 22) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z2055 u36 36),Z5750,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3029 57),Z7585,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4203 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4773 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5422 u93 93),Z1129,Z1129⟩,⟨(R u62 Z2365 62),Z5871,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),Z4890,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,(R Z5536 u93 93),Z1387,Z1387⟩,⟨(R u116 Z2590 116),Z6884,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3708⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5009 u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1879,(R Z5635 u96 96),Z1879,Z1879⟩,⟨Z2859,(R Z7278 u104 104),Z2859,Z2859⟩,Z3881⟩,⟨⟨Z771,(R (R (R Z5239 u22 22) u86 86) u96 96),Z771,Z771⟩,⟨(R u121 Z2128 121),Z5777,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7696 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4245 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4812,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),Z5457,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2429,(R Z6533 u28 28),Z2429,Z2429⟩,Z3472⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4927 u22 22) u78 78) u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1471 u30 30),(R Z5560 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6911,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3756⟩,⟨⟨Z609,(R Z5032 u78 78),Z609,Z609⟩,⟨Z1925,Z5710,Z1925,Z1925⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7404 u99 99),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4014⟩,⟨⟨(R u1 Z814 1),(R (R Z5266 u22 22) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z2216 108),Z5796,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R Z3233 u64 64),(R (R Z7754 u28 28) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4365⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4833 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5480,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R (R Z6738 u28 28) u68 68),Z2454,Z2454⟩,Z3593⟩,⟨⟨(R Z461 u26 26),(R Z4960 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1598,(R Z5585 u93 93),Z1598,Z1598⟩,⟨Z2757,Z7054,Z2757,Z2757⟩,Z3805⟩,⟨⟨Z670,(R Z5051 u78 78),Z670,Z670⟩,⟨(R u7 Z1986 7),Z5730,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),(R (R Z7445 u28 28) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4082 u78 78)⟩,⟨⟨(R u20 Z868 20),(R (R Z5284 u22 22) u86 86),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u108 Z2280 108),Z5817,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3326,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4738 u78 78) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5304 u22 22) u86 86),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5852,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R u71 Z325 71),Z4876,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),Z5508,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),(R Z6836 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨Z529,(R (R Z4986 u78 78) u96 96),Z529,Z529⟩,⟨Z1717,(R Z5620 u96 96),Z1717,Z1717⟩,⟨Z2834,(R Z7192 u28 28),Z2834,Z2834⟩,Z3863⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2091 57),Z5761,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R (R Z7590 u28 28) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4219 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4778 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R Z5429 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2401,(R Z5995 u68 68),Z2401,Z2401⟩,Z3443⟩,⟨⟨(R u7 Z341 7),Z4894,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R Z5543 u93 93),Z1391,Z1391⟩,⟨(R Z2634 u52 52),Z6888,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3715⟩,⟨⟨(R u108 Z576 108),(R Z5014 u78 78),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1897,(R Z5640 u96 96),Z1897,Z1897⟩,⟨Z2866,(R Z7297 u28 28),Z2866,Z2866⟩,Z3886⟩,⟨⟨Z778,(R (R (R Z5243 u22 22) u86 86) u96 96),Z778,Z778⟩,⟨Z2154,Z5781,Z2154,Z2154⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z7733 u28 28) u98 98),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R (R Z4249 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4818 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),Z5462,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2437,(R (R Z6551 u28 28) u104 104),Z2437,Z2437⟩,Z3512⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4931 u22 22) u78 78) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,(R Z5565 u93 93),Z1555,Z1555⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6922 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3763⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5037 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1934,Z5714,Z1934,Z1934⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7413 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z4042⟩,⟨⟨(R u1 Z827 1),(R (R Z5271 u22 22) u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2234,Z5801,Z2234,Z2234⟩,Z3256,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4853,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5486,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2469,(R (R Z6757 u68 68) u99 99),Z2469,Z2469⟩,Z3610⟩,⟨⟨(R u90 Z480 90),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5601 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7068,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3824⟩,⟨⟨Z705,(R Z5055 u78 78),Z705,Z705⟩,⟨(R u7 Z1993 7),Z5735,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7450 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4098 u78 78)⟩,⟨⟨(R u20 Z919 20),(R (R Z5288 u22 22) u86 86),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5826,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3335,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,(R (R Z5293 u22 22) u86 86),Z954,Z954⟩,⟨Z2295,Z5836,Z2295,Z2295⟩,Z3352⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4858,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5492,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6781 u68 68),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3616⟩,⟨⟨Z496,(R (R Z4973 u78 78) u93 93),Z496,Z496⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5607 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 Z2777 62),Z7086,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R (R Z5212 u22 22) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7516,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4745 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R (R Z5309 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u62 Z2351 62),Z5860,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3412⟩,⟨⟨(R u71 Z330 71),Z4881,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R (R Z5515 u93 93) u96 96),Z1372,Z1372⟩,⟨(R u121 Z2551 121),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩,⟨⟨Z544,(R Z5002 u78 78),Z544,Z544⟩,⟨(R Z1735 u36 36),(R Z5626 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2849,(R (R Z7249 u28 28) u98 98),Z2849,Z2849⟩,Z3874⟩,⟨⟨Z758,(R (R (R Z5231 u22 22) u86 86) u93 93),Z758,Z758⟩,⟨(R u121 Z2115 121),Z5766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3056 121),(R Z7633 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4234 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4783 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R Z5435 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2408,(R Z6411 u28 28),Z2408,Z2408⟩,Z3452⟩,⟨⟨(R u71 Z363 71),Z4899,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1436 90),(R Z5548 u93 93),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u116 Z2644 116),(R Z6893 u98 98),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3737⟩,⟨⟨(R u108 Z588 108),(R Z5019 u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1914,(R Z5645 u96 96),Z1914,Z1914⟩,⟨Z2874,(R (R Z7357 u28 28) u104 104),Z2874,Z2874⟩,(R Z3976 u78 78)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5259 u22 22) u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u108 Z2166 108),Z5786,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z3181 62),(R Z7740 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4824 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1200 20),Z5470,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2446,(R Z6716 u68 68),Z2446,Z2446⟩,Z3559⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4936 u22 22) u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R Z5574 u93 93),Z1560,Z1560⟩,⟨Z2723,Z6937,Z2723,Z2723⟩,Z3782⟩,⟨⟨Z653,(R Z5044 u78 78),Z653,Z653⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5722,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u57 Z2939 57),Z7423,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4062 u78 78)⟩,⟨⟨(R u65 Z847 65),(R (R Z5276 u22 22) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5807,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R (R Z3261 u125 125) u128 128),(R Z4445 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R (R Z5297 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2316,Z5842,Z2316,Z2316⟩,Z3372⟩,⟨⟨(R u7 Z317 7),Z4868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1328 90),Z5498,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2518 57),(R (R Z6786 u68 68) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨Z512,(R (R Z4978 u78 78) u93 93),Z512,Z512⟩,⟨(R u1 Z1666 1),(R Z5611 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2789 62),(R (R Z7132 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3840⟩,⟨⟨(R u7 Z723 7),(R (R Z5216 u22 22) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2050,Z5746,Z2050,Z2050⟩,⟨(R u57 Z3020 57),(R Z7568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4197 u22 22) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4769 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5418 u93 93) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u62 Z2360 62),Z5866,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3422⟩,⟨⟨Z334,Z4887,Z334,Z334⟩,⟨Z1381,(R (R Z5519 u93 93) u96 96),Z1381,Z1381⟩,⟨(R Z2581 u52 52),(R (R Z6857 u68 68) u98 98),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3696⟩,⟨⟨Z548,(R Z5006 u78 78),Z548,Z548⟩,⟨(R Z1790 u36 36),(R Z5631 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2853,(R Z7256 u28 28),Z2853,Z2853⟩,Z3878⟩,⟨⟨Z768,(R (R (R Z5236 u22 22) u86 86) u96 96),Z768,Z768⟩,⟨(R u121 Z2123 121),Z5771,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R (R Z7690 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4241 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4807,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u71 Z1163 71),(R Z5441 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2425,Z6499,Z2425,Z2425⟩,Z3469⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4923 u22 22) u78 78) u86 86) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,(R Z5557 u93 93),Z1464,Z1464⟩,⟨Z2657,Z6898,Z2657,Z2657⟩,Z3742⟩,⟨⟨Z602,(R Z5027 u78 78),Z602,Z602⟩,⟨Z1922,(R Z5651 u96 96),Z1922,Z1922⟩,⟨Z2878,Z7400,Z2878,Z2878⟩,(R Z3994 u93 93)⟩,⟨⟨(R Z809 u96 96),(R (R Z5263 u22 22) u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2209,Z5790,Z2209,Z2209⟩,⟨Z3211,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3211,Z3211⟩,Z4361⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4830 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5475,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2451,(R Z6732 u68 68),Z2451,Z2451⟩,Z3579⟩,⟨⟨Z447,(R Z4956 u78 78),Z447,Z447⟩,⟨Z1578,(R Z5582 u93 93),Z1578,Z1578⟩,⟨Z2741,(R (R Z6996 u28 28) u104 104),Z2741,Z2741⟩,Z3789⟩,⟨⟨Z663,(R Z5048 u78 78),Z663,Z663⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R u57 Z2943 57),(R Z7439 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5280 u22 22) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5811,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3319,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R (R Z5301 u22 22) u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2334,Z5848,Z2334,Z2334⟩,Z3378⟩,⟨⟨(R u71 Z321 71),Z4872,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1352,Z5504,Z1352,Z1352⟩,⟨(R u121 Z2535 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨Z519,(R (R Z4983 u78 78) u96 96),Z519,Z519⟩,⟨(R u65 Z1703 65),(R Z5616 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2829,(R Z7158 u104 104),Z2829,Z2829⟩,Z3860⟩,⟨⟨(R u71 Z739 71),(R (R Z5220 u22 22) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2083,Z5755,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z7587,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4212 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4774 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R Z5423 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2367 62),Z5872,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3430⟩,⟨⟨(R u7 Z338 7),Z4891,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5539 u93 93),Z1388,Z1388⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6885,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3710⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5010 u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1885,(R Z5636 u96 96),Z1885,Z1885⟩,⟨Z2860,Z7293,Z2860,Z2860⟩,Z3882⟩,⟨⟨Z772,(R (R (R Z5240 u22 22) u86 86) u96 96),Z772,Z772⟩,⟨Z2131,Z5778,Z2131,Z2131⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7704,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4246 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4813 u93 93) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z5458,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2430,(R Z6535 u28 28),Z2430,Z2430⟩,Z3501⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4928 u22 22) u78 78) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1472 u30 30),(R Z5562 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6912 u104 104),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3759⟩,⟨⟨Z620,(R Z5033 u78 78),Z620,Z620⟩,⟨Z1926,Z5711,Z1926,Z1926⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7406 u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4030⟩,⟨⟨(R u1 Z817 1),(R (R Z5267 u22 22) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z2219 108),Z5797,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3234 u64 64),(R (R Z7760 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4372 u93 93) u96 96)⟩⟩,⟨⟨⟨Z247,(R Z4836 u96 96),Z247,Z247⟩,⟨(R u57 Z1253 57),Z5481,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2456,(R Z6749 u68 68),Z2456,Z2456⟩,Z3595⟩,⟨⟨(R Z465 u26 26),(R Z4963 u78 78),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5586 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2758,Z7055,Z2758,Z2758⟩,Z3806⟩,⟨⟨(R Z675 u30 30),(R Z5052 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u7 Z1987 7),Z5731,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R (R Z7446 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4084 u78 78)⟩,⟨⟨(R u90 Z899 90),(R (R Z5285 u22 22) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z2281 108),Z5819,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3327,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4741 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5305 u22 22) u86 86),Z1023,Z1023⟩,⟨(R (R Z2344 u110 110) u125 125),Z5855,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R u71 Z326 71),Z4877,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R Z5510 u93 93) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2544 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩,⟨⟨Z535,(R (R Z4987 u78 78) u96 96),Z535,Z535⟩,⟨Z1720,(R Z5622 u96 96),Z1720,Z1720⟩,⟨Z2836,(R Z7217 u28 28),Z2836,Z2836⟩,Z3864⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2095 57),Z5762,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z7591 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4226 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4779 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R Z5430 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2402,Z6299,Z2402,Z2402⟩,Z3445⟩,⟨⟨(R u7 Z342 7),Z4895,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,(R Z5544 u93 93),Z1392,Z1392⟩,⟨(R Z2635 u52 52),Z6889,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨Z578,(R Z5015 u78 78),Z578,Z578⟩,⟨Z1899,(R Z5641 u96 96),Z1899,Z1899⟩,⟨Z2868,Z7298,Z2868,Z2868⟩,(R Z3899 u78 78)⟩,⟨⟨Z779,(R (R (R Z5244 u22 22) u86 86) u96 96),Z779,Z779⟩,⟨(R Z2157 u44 44),Z5782,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7734 u28 28) u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4251 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4819 u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1182,Z5463,Z1182,Z1182⟩,⟨Z2439,(R Z6567 u28 28),Z2439,Z2439⟩,Z3519⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4932 u22 22) u78 78) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1556,(R Z5566 u93 93),Z1556,Z1556⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6923,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3775⟩,⟨⟨(R Z647 u78 78),(R Z5038 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1936,Z5715,Z1936,Z1936⟩,⟨(R u57 Z2933 57),(R Z7416 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4046⟩,⟨⟨(R u1 Z828 1),(R (R Z5272 u22 22) u86 86),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2241 u99 99),Z5802,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3257,(R Z4414 u93 93)⟩⟩,⟨⟨⟨Z286,Z4854,Z286,Z286⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5487,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6764 u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3611⟩,⟨⟨(R u90 Z482 90),(R (R Z4968 u78 78) u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1604 u96 96),(R Z5602 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7069,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3825⟩,⟨⟨(R u7 Z707 7),(R Z5056 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1995 7),Z5736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7452 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4102 u78 78)⟩,⟨⟨(R u20 Z921 20),(R (R Z5289 u22 22) u86 86),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5827,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3337,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4654,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R (R Z5294 u22 22) u86 86),Z958,Z958⟩,⟨Z2302,Z5837,Z2302,Z2302⟩,Z3353⟩,⟨⟨(R u7 Z304 7),Z4860,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1322 90),Z5494,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2507,(R Z6782 u68 68),Z2507,Z2507⟩,Z3618⟩,⟨⟨Z499,(R (R Z4975 u78 78) u93 93),Z499,Z499⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5608 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2780 62),(R Z7097 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),(R (R Z5213 u22 22) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2023 71),Z5742,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7522 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4748 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R (R Z5310 u22 22) u86 86),Z1049,Z1049⟩,⟨(R u62 Z2354 62),Z5861,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3413⟩,⟨⟨(R u71 Z331 71),Z4882,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R (R Z5516 u93 93) u96 96),Z1373,Z1373⟩,⟨Z2556,(R (R Z6845 u28 28) u68 68),Z2556,Z2556⟩,Z3690⟩,⟨⟨Z545,(R Z5003 u78 78),Z545,Z545⟩,⟨Z1779,(R Z5627 u96 96),Z1779,Z1779⟩,⟨Z2850,(R (R Z7250 u28 28) u99 99),Z2850,Z2850⟩,Z3875⟩,⟨⟨Z759,(R (R (R Z5232 u22 22) u86 86) u93 93),Z759,Z759⟩,⟨(R u121 Z2117 121),Z5768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),(R (R Z7647 u28 28) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4235 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4799 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5437 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2409,(R Z6493 u28 28),Z2409,Z2409⟩,Z3454⟩,⟨⟨(R u71 Z368 71),Z4901,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5549 u93 93),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u116 Z2646 116),(R Z6894 u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3738⟩,⟨⟨(R u108 Z591 108),(R Z5020 u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1919,(R Z5647 u96 96),Z1919,Z1919⟩,⟨Z2875,Z7367,Z2875,Z2875⟩,(R (R Z3982 u22 22) u86 86)⟩,⟨⟨(R Z806 u78 78),(R (R Z5260 u22 22) u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5787,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u62 Z3182 62),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4825 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1201 20),Z5471,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2448,(R (R Z6723 u68 68) u98 98),Z2448,Z2448⟩,Z3572⟩,⟨⟨(R u65 Z431 65),(R (R Z4952 u78 78) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,(R Z5575 u93 93),Z1563,Z1563⟩,⟨Z2726,(R Z6961 u28 28),Z2726,Z2726⟩,Z3784⟩,⟨⟨Z654,(R Z5045 u78 78),Z654,Z654⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5723,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7434 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4064 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5277 u22 22) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z2274 108),Z5808,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3263 u125 125),(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4702,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R Z5298 u22 22) u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2318,Z5844,Z2318,Z2318⟩,Z3373⟩,⟨⟨(R u71 Z318 71),Z4869,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5500,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u57 Z2521 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3633⟩,⟨⟨Z514,(R (R Z4980 u78 78) u96 96),Z514,Z514⟩,⟨(R u1 Z1668 1),(R Z5612 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2825,Z7142,Z2825,Z2825⟩,Z3854⟩,⟨⟨(R u7 Z725 7),(R (R Z5217 u22 22) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2052 u36 36),Z5747,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3021 57),(R Z7578 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4199 u22 22) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4770 u22 22) u86 86) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5420 u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u62 Z2362 62),Z5868,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3424⟩,⟨⟨(R u7 Z335 7),Z4888,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R Z5532 u93 93),Z1384,Z1384⟩,⟨(R Z2582 u52 52),(R (R (R Z6858 u68 68) u98 98) u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3706⟩,⟨⟨Z551,(R Z5007 u78 78),Z551,Z551⟩,⟨Z1791,(R Z5632 u96 96),Z1791,Z1791⟩,⟨Z2855,(R Z7266 u98 98),Z2855,Z2855⟩,Z3879⟩,⟨⟨Z769,(R (R (R Z5237 u22 22) u86 86) u96 96),Z769,Z769⟩,⟨(R u121 Z2125 121),Z5772,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3069,(R Z7691 u28 28),Z3069,Z3069⟩,(R (R Z4242 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,Z4810,Z88,Z88⟩,⟨(R u71 Z1165 71),(R Z5442 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2427,(R Z6513 u104 104),Z2427,Z2427⟩,Z3470⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4924 u22 22) u78 78) u86 86) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R Z5558 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2665 u99 99),Z6900,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3750⟩,⟨⟨Z603,(R Z5029 u78 78),Z603,Z603⟩,⟨Z1923,(R Z5652 u96 96),Z1923,Z1923⟩,⟨Z2882,(R Z7401 u28 28),Z2882,Z2882⟩,(R Z3998 u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5264 u22 22) u86 86),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z2210 u44 44),Z5793,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3231,(R (R Z7751 u28 28) u99 99),Z3231,Z3231⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4831 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5476,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2452,(R Z6733 u68 68),Z2452,Z2452⟩,Z3589⟩,⟨⟨Z453,(R Z4958 u78 78),Z453,Z453⟩,⟨Z1579,(R Z5583 u93 93),Z1579,Z1579⟩,⟨Z2743,Z7042,Z2743,Z2743⟩,Z3801⟩,⟨⟨Z665,(R Z5049 u78 78),Z665,Z665⟩,⟨(R u7 Z1981 7),Z5727,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z7441,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4072 u78 78) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z5282 u22 22) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z2278 108),Z5812,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3322,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4734 u22 22) u78 78) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R (R Z5302 u22 22) u86 86),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2336,Z5850,Z2336,Z2336⟩,Z3380⟩,⟨⟨(R u71 Z322 71),Z4873,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z5506,Z1358,Z1358⟩,⟨(R u121 Z2538 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩,⟨⟨Z522,(R (R Z4984 u78 78) u96 96),Z522,Z522⟩,⟨(R u65 Z1704 65),(R Z5617 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2830,Z7189,Z2830,Z2830⟩,Z3861⟩,⟨⟨(R u71 Z740 71),(R (R Z5221 u22 22) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 Z2086 57),Z5756,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z7588 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4214 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4776 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R Z5425 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2368 62),(R Z5971 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3437⟩,⟨⟨(R u7 Z339 7),Z4892,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5540 u93 93),Z1389,Z1389⟩,⟨Z2613,Z6886,Z2613,Z2613⟩,Z3712⟩,⟨⟨Z573,(R Z5011 u78 78),Z573,Z573⟩,⟨Z1893,(R Z5637 u96 96),Z1893,Z1893⟩,⟨Z2862,Z7294,Z2862,Z2862⟩,Z3883⟩,⟨⟨Z774,(R (R (R Z5241 u22 22) u86 86) u96 96),Z774,Z774⟩,⟨Z2136,Z5779,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7713 u99 99) u104 104),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4247 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4815 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5459,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2433,(R (R Z6539 u28 28) u98 98),Z2433,Z2433⟩,Z3503⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4929 u22 22) u78 78) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z5563 u93 93),Z1553,Z1553⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6918,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3760⟩,⟨⟨Z621,(R Z5034 u78 78),Z621,Z621⟩,⟨Z1928,Z5712,Z1928,Z1928⟩,⟨(R (R Z2904 u52 52) u64 64),Z7408,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4038⟩,⟨⟨(R u1 Z823 1),(R (R Z5269 u22 22) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z2222 108),Z5799,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3235 u64 64),(R (R Z7762 u28 28) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4837 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1256 u26 26),Z5482,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2458,(R Z6753 u68 68),Z2458,Z2458⟩,Z3596⟩,⟨⟨(R u90 Z469 90),(R Z4964 u78 78),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5598 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2761,(R Z7058 u28 28),Z2761,Z2761⟩,Z3821⟩,⟨⟨(R Z676 u30 30),(R Z5053 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7447 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4086 u78 78)⟩,⟨⟨(R u90 Z910 90),(R (R Z5286 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5821,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3328,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4742 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5306 u22 22) u86 86),Z1038,Z1038⟩,⟨(R (R Z2345 u110 110) u125 125),Z5857,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u71 Z327 71),Z4878,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R (R Z5511 u93 93) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨Z540,(R (R Z4988 u78 78) u96 96),Z540,Z540⟩,⟨Z1729,(R Z5623 u96 96),Z1729,Z1729⟩,⟨Z2842,(R Z7238 u28 28),Z2842,Z2842⟩,Z3866⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2099 57),Z5763,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3045 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4227 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4780 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R Z5432 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2404,Z6305,Z2404,Z2404⟩,Z3446⟩,⟨⟨(R u7 Z343 7),Z4896,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R Z5545 u93 93),Z1393,Z1393⟩,⟨(R Z2637 u52 52),Z6890,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3719⟩,⟨⟨(R u108 Z579 108),(R Z5016 u78 78),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1902,(R Z5642 u96 96),Z1902,Z1902⟩,⟨Z2869,(R Z7322 u28 28),Z2869,Z2869⟩,Z3915⟩,⟨⟨Z780,(R (R (R Z5245 u22 22) u86 86) u96 96),Z780,Z780⟩,⟨(R Z2159 u44 44),Z5783,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4820 u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1187 20),Z5465,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2441,Z6589,Z2441,Z2441⟩,Z3522⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4933 u22 22) u78 78) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1557,(R Z5569 u93 93),Z1557,Z1557⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6932,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3776⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5039 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1937,Z5716,Z1937,Z1937⟩,⟨(R u57 Z2936 57),Z7417,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4054 u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z840 65),(R (R Z5273 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z2269 108),Z5804,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3258 u125 125) u128 128),(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z4855,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),Z5488,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z6769 u28 28) u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3613⟩,⟨⟨(R u90 Z486 90),(R (R Z4969 u78 78) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1614,(R Z5603 u96 96),Z1614,Z1614⟩,⟨(R (R Z2769 u118 118) u125 125),Z7071,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3827⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5208 u22 22) u86 86) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1996 7),Z5737,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7458,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4106 u78 78)⟩,⟨⟨(R u20 Z922 20),(R (R Z5290 u22 22) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 Z2287 108),Z5830,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3339,Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25354 ok25354)
