import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s20670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8633913990591875072044) (lf 90117) (lf 90117)) (node (lf 33538393350187) (lf 128657491050586) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311441649815) (lf 1071961172301447230) (lf 119311441649815) (lf 119311441649815)) (lf 3457357)) (node (node (lf 9961593105863934033926) (lf 8043699249423435006004) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 855784546461073558) (lf 7969669054559328321544) (lf 855784546461073558) (lf 855784546461073558)) (lf 7181492323) (lf 6346382606463792283672)) (node (node (lf 84122774184073) (lf 918836583665827898) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747289221) (lf 7969759128750899150860) (lf 117111747289221) (lf 117111747289221)) (lf 129207851638955) (lf 8634112137980363456536)) (node (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 1044926379994693668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 892989) (lf 7822194198753371848744))) (node (node (node (lf 1597603) (lf 112161729380396) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 8781623065464292442182) (lf 53332287332377) (lf 53332287332377)) (lf 3277151)) (node (node (lf 46731190542357) (lf 8634040095779488186420) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 7305658325498614562824) (lf 102816351084699) (lf 102816351084699)) (lf 107598678058756990325784612) (lf 774702705234247704)) (node (node (lf 10537361555) (lf 102262098362426) (lf 10537361555) (lf 10537361555)) (node (lf 127008023044291) (lf 720657309608706068) (lf 127008023044291) (lf 127008023044291)) (lf 1957999) (lf 8486276978811053899804)) (node (node (lf 88859811120685952352403462) (lf 126457528238156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 972886377069330468) (lf 53331750395977) (lf 53331750395977)) (lf 3260687) (lf 100066832859176))) (node (node (node (lf 581639) (lf 94565516967980) (lf 581639) (lf 581639)) (node (lf 11879678120) (lf 1071944680097038368) (lf 11879678120) (lf 11879678120)) (lf 122060489179290) (lf 3391851)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341815) (lf 8560172030501967134728) (lf 4228341815) (lf 4228341815)) (lf 131407277777063) (lf 918817891968155672)) (node (node (lf 85837127663781805736230924) (lf 981901273039798344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933703852101) (lf 8191102048734865047574) (lf 48933703852101) (lf 48933703852101)) (lf 811091) (lf 85768350007324)) (node (node (lf 7046766631) (lf 1053958868151566420) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 8560081977201117233194) (lf 14430134467) (lf 14430134467)) (lf 3260711) (lf 954855486422417448))) (node (node (node (lf 614411) (lf 837768491569725492) (lf 614411) (lf 614411)) (node (lf 3557187605) (lf 127551604064336) (lf 3557187605) (lf 3557187605)) (lf 12913153249393756520526) (lf 3187075)) (node (node (lf 118209782145171) (lf 954863183003811894) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 7010429357724455305228) (lf 13624729795) (lf 13624729795)) (lf 62129454243913) (lf 8412670144302153367576)) (node (node (lf 1827007) (lf 128649974775880) (lf 1827007) (lf 1827007)) (node (lf 120410282221763) (lf 999887084515000352) (lf 120410282221763) (lf 120410282221763)) (lf 2023655) (lf 8412679153700431380508)) (node (node (lf 127554691580040) (lf 1035945568885276758) (lf 127554691580040) (lf 127554691580040)) (node (lf 118761551708356) (lf 8560262124484747264048) (lf 118761551708356) (lf 118761551708356)) (lf 3440961) (lf 6862999537914772619308)))) (node (node (node (node (lf 155659) (lf 954857684640268332) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 15301640288) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061571222) (lf 8781695118660283990078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391829)) (node (node (lf 5435957257) (lf 918833287546896436) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 7231844327605877866504) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15369789603) (lf 8412417942723020161048)) (node (node (lf 88520954912905) (lf 7822338323837052616762) (lf 88520954912905) (lf 88520954912905)) (node (lf 954875284410613892) (lf 855760900383555596) (lf 954875284410613892) (lf 954875284410613892)) (lf 129207784521898) (lf 128653061865496)) (node (node (lf 55528894275619) (lf 119860458373196) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713499443340) (lf 972874282441244708) (lf 112713499443340) (lf 112713499443340)) (lf 3187075) (lf 8412490009113151242280))) (node (node (node (lf 4630585349) (lf 8412670155297269645356) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 666609718516678668) (lf 4228243499) (lf 4228243499)) (node (lf 14564384981) (lf 1044957166320730192) (lf 14564384981) (lf 14564384981)) (lf 3408225)) (node (node (lf 117108257235091) (lf 8634058110177997701172) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816283967642) (lf 792708306576998408) (lf 102816283967642) (lf 102816283967642)) (lf 15571132642) (lf 94568200896536)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (node (lf 15436792007) (lf 882786896194338836) (lf 15436792007) (lf 15436792007)) (lf 16040935654) (lf 8043591149838238384156)) (node (node (lf 127005875298467) (lf 8043744303011894837332) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901283135817486237712) (lf 1044953867785797668) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277079) (lf 954855485617012776))) (node (node (node (lf 79791760605864921497911300) (lf 125355869110316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959873587) (lf 855777395541000234) (lf 3959873587) (lf 3959873587)) (lf 6241869909) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 837769591081353270) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516129) (lf 909801896888844296) (lf 516129) (lf 516129)) (lf 131407143297191) (lf 1026904284635660312)) (node (node (lf 87971467575436) (lf 1053958868151468104) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166948361) (lf 8781505945485701529622) (lf 48933166948361) (lf 48933166948361)) (lf 2023635) (lf 8043699236229295472668)) (node (node (lf 7046766629) (lf 1026937270790029396) (lf 7046766629) (lf 7046766629)) (node (lf 8043744303020015894674) (lf 8781505956480817807402) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3309867) (lf 8043744278822639026216))) (node (node (node (lf 95118293049477) (lf 102266661453876) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025196665124454420) (lf 1044957167193227358) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 53332690051161) (lf 3416479)) (node (node (lf 18143619768341) (lf 8634040096878999814198) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235375299) (lf 666609716033650700) (lf 15235375299) (lf 15235375299)) (lf 62129453998121) (lf 116558433779736)) (node (node (lf 53328528777241) (lf 1053968763756265544) (lf 53328528777241) (lf 53328528777241)) (node (lf 119860459299010) (lf 7969786161343779700768) (lf 119860459299010) (lf 119860459299010)) (lf 16577781943) (lf 85769423945756)) (node (node (lf 90067113590792198824411146) (lf 125358687682646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 882809985938522174) (lf 1761367) (lf 1761367)) (lf 3178821) (lf 7896017206044386557996)))) (node (node (node (node (lf 548883) (lf 1035922479140896812) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 128650377511008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777753) (lf 972885277557784644) (lf 1777753) (lf 1777753)) (lf 3539285)) (node (node (lf 10134659219) (lf 954862083492184116) (lf 10134659219) (lf 10134659219)) (node (lf 450585) (lf 8191075019440519381000) (lf 450585) (lf 450585)) (lf 15772442819) (lf 6715371531134182948888)) (node (node (lf 720660063086346376) (lf 8412670162993851039802) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 882782498147827724) (lf 1630279) (lf 1630279)) (lf 7315742797) (lf 6862945485923151052828)) (node (node (lf 88253503491431971867082756) (lf 112157703012428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758922892) (lf 104458973855780) (lf 13758922892) (lf 13758922892)) (lf 3178761) (lf 810740296735686696))) (node (node (node (lf 10000343173) (lf 963864885774172204) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 720657312494387220) (lf 7449600047) (lf 7449600047)) (lf 119311374647448) (lf 3391845)) (node (node (lf 99516339658901) (lf 1035926877187604532) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124061) (lf 855758701360300040) (lf 4094124061) (lf 4094124061)) (lf 1892455) (lf 8043591147639215128600)) (node (node (lf 981886983818403986) (lf 981896874993221704) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729259987013) (lf 7010483406417541988374) (lf 57729259987013) (lf 57729259987013)) (lf 13577312605488510992464) (lf 810733702350274588)) (node (node (lf 126456052375714) (lf 117661971955796) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107619411) (lf 7969849215037097885734) (lf 6107619411) (lf 6107619411)) (lf 3440925) (lf 1053934678895558696))) (node (node (node (lf 92369178402948) (lf 1053936878321745964) (lf 92369178402948) (lf 92369178402948)) (node (lf 12148170899) (lf 891820486613844036) (lf 12148170899) (lf 12148170899)) (lf 6510321741) (lf 3457393)) (node (node (lf 10256777027746147745798) (lf 100062001168438) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1441185969645944864) (lf 8560262102494514708488) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 8781695141208057757862) (lf 7822338305145354944536)) (node (node (lf 1319063) (lf 117654187327560) (lf 1319063) (lf 1319063)) (node (lf 57729796874249) (lf 8191237156723686408214) (lf 57729796874249) (lf 57729796874249)) (lf 1728691) (lf 112160655638556)) (node (node (lf 7046766601) (lf 126458065109076) (lf 7046766601) (lf 7046766601)) (node (lf 102762974726248130400632900) (lf 8191210149419573297200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3522861) (lf 119858042454056))) (node (node (node (lf 94568470126724) (lf 981883680853655604) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482900) (lf 630578719991365640) (lf 1482900) (lf 1482900)) (lf 53332287299617) (lf 3539325)) (node (node (lf 1677910025) (lf 100063075106870) (lf 1677910025) (lf 1677910025)) (node (lf 55530505183301) (lf 8781316788803793485836) (lf 55530505183301) (lf 55530505183301)) (lf 15638241449) (lf 1026904284635856920)) (node (node (lf 10805813401) (lf 15704342600) (lf 10805813401) (lf 10805813401)) (node (lf 128657491845314) (lf 7969849211738563002400) (lf 128657491845314) (lf 128657491845314)) (lf 1908953) (lf 1026906484464451612)) (node (node (lf 129205167038635) (lf 14362214486) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106488855) (lf 8781532989073698357310) (lf 48934106488855) (lf 48934106488855)) (lf 3260743) (lf 8633886968994110799916)))) (node (node (node (node (lf 1335429) (lf 918828888426643500) (lf 1335429) (lf 1335429)) (node (lf 96768634470540) (lf 1053967664647323748) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332287348809) (lf 8781695121958818873412) (lf 53332287348809) (lf 53332287348809)) (lf 3342681)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 972852292208590856) (lf 34638576050203) (lf 34638576050203)) (lf 59930430971941) (lf 8412471985918548705304)) (node (node (lf 972865490711134344) (lf 963872581281824826) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 98531217785703672605851654) (lf 5903633724897170210836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584194605) (lf 92369446043676)) (node (node (lf 88858040197222780681601030) (lf 1026932872743518284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 107757508788260) (lf 7449731147) (lf 7449731147)) (lf 3293449) (lf 819747495990444072))) (node (node (node (lf 13221666949) (lf 119858310889516) (lf 13221666949) (lf 13221666949)) (node (lf 7583703081) (lf 891800695404544032) (lf 7583703081) (lf 7583703081)) (lf 104576584816600607743361050) (lf 3539301)) (node (node (lf 117110136316053) (lf 8634103146174271488052) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 7305793433487435923464) (lf 4094074925) (lf 4094074925)) (lf 108203214782563847118798886) (lf 98966247473176)) (node (node (lf 15944730714125) (lf 1053954470104891464) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453641) (lf 8560009908611962896406) (lf 44535120453641) (lf 44535120453641)) (lf 1007735) (lf 7822257242551085383708)) (node (node (lf 22542605918217) (lf 8634058127770183745620) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 882796791798988838) (lf 14698586323) (lf 14698586323)) (lf 3244321) (lf 8412634124301227360296))) (node (node (node (lf 11275534473) (lf 7822239241346715402292) (lf 11275534473) (lf 11275534473)) (node (lf 12550824099) (lf 1044943973456347206) (lf 12550824099) (lf 12550824099)) (lf 6241755165) (lf 3391859)) (node (node (lf 100615582834835) (lf 12214403126) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 666609713080860684) (lf 13356277955) (lf 13356277955)) (lf 1908841) (lf 112160387203096)) (node (node (lf 1564827) (lf 14362001480) (lf 1564827) (lf 1564827)) (node (lf 99135754527527676485861384) (lf 999881586957221910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 958517) (lf 8412670146501176623132)) (node (node (lf 128104984289417) (lf 981902372954128470) (lf 128104984289417) (lf 128104984289417)) (node (lf 102762974726248130400518164) (lf 8560172052492199690288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522875) (lf 125355600674856))) (node (node (node (lf 139275) (lf 1053941275965325364) (lf 139275) (lf 139275)) (node (lf 3691307031) (lf 7010438362724686807048) (lf 3691307031) (lf 3691307031)) (lf 12986944727638820388896) (lf 12214255627)) (node (node (lf 1677893641) (lf 1035927977370370102) (lf 1677893641) (lf 1677893641)) (node (lf 117111747289283) (lf 7231817308207136849932) (lf 117111747289283) (lf 117111747289283)) (lf 109412288176133265261609034) (lf 10201333784)) (node (node (lf 2885984291) (lf 8412670172889455689804) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 882793493264105504) (lf 42336231399437) (lf 42336231399437)) (lf 1007675) (lf 128653330300956)) (node (node (lf 1053944578930204834) (lf 14630518874) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311441748167) (lf 8781541996272953114686) (lf 119311441748167) (lf 119311441748167)) (lf 3457353) (lf 100067101294636))))) (node (node (node (node (node (lf 155653) (lf 837764096207568940) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 14630649946) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976533143) (lf 8191327250706466537534) (lf 122609976533143) (lf 122609976533143)) (lf 3490125)) (node (node (lf 2214731789) (lf 918833286473154612) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161190) (lf 8191029983444245594120) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15504023779) (lf 6641530511643681980440)) (node (node (lf 119307280507029) (lf 981886979388538938) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907840311429) (lf 8560054939110678544396) (lf 125907840311429) (lf 125907840311429)) (lf 130857656139978) (lf 1035911484695953432)) (node (node (lf 12013887651) (lf 117661435084876) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114897932) (lf 972870983906312228) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 761917) (lf 7895981175048344272936))) (node (node (node (lf 106663500726404) (lf 7896161321232462676012) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719399) (lf 15435956326) (lf 3288719399) (lf 3288719399)) (node (lf 48933972287513) (lf 8781695123058330501190) (lf 48933972287513) (lf 48933972287513)) (lf 3318163)) (node (node (lf 46732801155093) (lf 963869283820683316) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454634) (lf 747672310303211528) (lf 104466155454634) (lf 104466155454634)) (lf 107598678076771388835266596) (lf 8412490000317058220056)) (node (node (lf 12550643867) (lf 12483035194) (lf 12550643867) (lf 12550643867)) (node (lf 14362927298) (lf 8560009907512451268628) (lf 14362927298) (lf 14362927298)) (lf 62129856929895) (lf 8633850931400998748188)) (node (node (lf 100616656707747) (lf 1053954470507790412) (lf 100616656707747) (lf 100616656707747)) (node (lf 62127843418185) (lf 118753162035236) (lf 62127843418185) (lf 62127843418185)) (lf 3293455) (lf 837761896110571560))) (node (node (node (lf 1122313) (lf 11543511084) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 96765278027812) (lf 1466419) (lf 1466419)) (lf 120410617757850) (lf 3441003)) (node (node (lf 6641530511650192507012) (lf 1053941276368257076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819325111) (lf 891787498379329544) (lf 12819325111) (lf 12819325111)) (lf 135805324288199) (lf 954846689523990552)) (node (node (lf 86322065875085) (lf 116554675683400) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 7231979443291280621590) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 1026906483658915868)) (node (node (lf 3288670245) (lf 116555749523540) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 7231979454286396899370) (lf 14430134419) (lf 14430134419)) (lf 3309863) (lf 8412670153098246389800))) (node (node (node (lf 1155085) (lf 7822257255745224917044) (lf 1155085) (lf 1155085)) (node (lf 4094074917) (lf 130849736343632) (lf 4094074917) (lf 4094074917)) (lf 1576312652513853518) (lf 3219847)) (node (node (lf 14429905047) (lf 8412670160794827784246) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 7231790286609372577804) (lf 14161600707) (lf 14161600707)) (lf 62129454227529) (lf 8486457120597125791768)) (node (node (lf 999903581619568790) (lf 7516979272) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 129206375243971) (lf 1044923081459793952) (lf 129206375243971) (lf 129206375243971)) (lf 2023639) (lf 981870487116922908)) (node (node (lf 127555161366664) (lf 1053959967663194198) (lf 127555161366664) (lf 127555161366664)) (node (lf 118761551708308) (lf 8781623053369664536624) (lf 118761551708308) (lf 118761551708308)) (lf 3506497) (lf 810742495758942252)))) (node (node (node (node (lf 286731) (lf 963864884029227052) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 1053968763756265568) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076770979996205891734) (lf 891820483728162884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424597)) (node (node (lf 5436088337) (lf 112162266251316) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 7305631303900850290696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772475619) (lf 702645112269930520)) (node (node (lf 119307817394325) (lf 112162668904506) (lf 119307817394325) (lf 119307817394325)) (node (lf 1026932878448541828) (lf 7969849200743446724620) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1071985919098699946) (lf 10201464856)) (node (node (lf 55528357437477) (lf 1026932871938179148) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713499443340) (lf 999895880608120868) (lf 112713499443340) (lf 112713499443340)) (lf 3318163) (lf 8633850937998068514856))) (node (node (node (lf 1409392645) (lf 8486457131592242069548) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 666609718919331852) (lf 7449468971) (lf 7449468971)) (node (lf 119311441764505) (lf 8781650096957661364312) (lf 119311441764505) (lf 119311441764505)) (lf 3490145)) (node (node (lf 117108525670547) (lf 981883682330198068) (lf 117108525670547) (lf 117108525670547)) (node (lf 855786745484361882) (lf 7969786148149640167432) (lf 855786745484361882) (lf 855786745484361882)) (lf 127558718603460) (lf 6715425574329711493144)) (node (node (lf 120409073885339) (lf 128655343566906) (lf 120409073885339) (lf 120409073885339)) (node (lf 126458200121538) (lf 8191237155624174780436) (lf 126458200121538) (lf 126458200121538)) (lf 1958122) (lf 810733701276532764)) (node (node (lf 100066833784994) (lf 963886874932985940) (lf 100066833784994) (lf 100066833784994)) (node (lf 1728595) (lf 1071975465952673828) (lf 1728595) (lf 1728595)) (lf 3293463) (lf 963862685005971496))) (node (node (node (lf 79791760605869319544422404) (lf 8634112148975479734316) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282405043) (lf 96765278289968) (lf 12282405043) (lf 12282405043)) (lf 6241869901) (lf 3375473)) (node (node (lf 7822230220957683957892) (lf 918834384642572342) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499761) (lf 972852292208951304) (lf 499761) (lf 499761)) (lf 135805189808295) (lf 1035911484024619032)) (node (node (lf 86321998758028) (lf 116555749425224) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259970569) (lf 7305793441184017317910) (lf 57729259970569) (lf 57729259970569)) (lf 2023603) (lf 918820092333621276)) (node (node (lf 57727112224777) (lf 125358553464916) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 7231979457584931782704) (lf 1744981) (lf 1744981)) (lf 3391789) (lf 963862685677174824))) (node (node (node (lf 112710479093893) (lf 918833285130944564) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482930) (lf 5460866824533992112136) (lf 1482930) (lf 1482930)) (lf 53332690018385) (lf 3441021)) (node (node (lf 1677910037) (lf 117659958689846) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 7969660049559096819724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15638257893) (lf 963853889584152600)) (node (node (lf 6509830173) (lf 126451354222664) (lf 6509830173) (lf 6509830173)) (node (lf 128656552321218) (lf 8191147090228696973344) (lf 128656552321218) (lf 128656552321218)) (lf 16577650871) (lf 10469769244)) (node (node (lf 90068884478223274941366282) (lf 1035945569556414550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775721043) (lf 7969876249829001691198) (lf 52232775721043) (lf 52232775721043)) (lf 3162439) (lf 8043591158634331406380)))) (node (node (node (node (lf 548899) (lf 94565516771372) (lf 548899) (lf 548899)) (node (lf 90673421238057828838834188) (lf 15704342624) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332287348821) (lf 999906875724660804) (lf 53332287348821) (lf 53332287348821)) (lf 3359063)) (node (node (lf 10403094675) (lf 8412670159695316156468) (lf 10403094675) (lf 10403094675)) (node (lf 434217) (lf 8560009900915381501960) (lf 434217) (lf 434217)) (lf 15772442787) (lf 6862945483724127797272)) (node (node (lf 7969714099905612644488) (lf 8486457139288823463994) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 56630687899719) (lf 7969876222341210996748) (lf 56630687899719) (lf 56630687899719)) (lf 7315742765) (lf 8043537106642709839900)) (node (node (lf 1368103) (lf 13690994764) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 972881979022753828) (lf 5436465227) (lf 5436465227)) (lf 3211529) (lf 810740298346299432))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 81372115501076) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3424613)) (node (node (lf 117108525703317) (lf 98963563479092) (lf 117108525703317) (lf 117108525703317)) (node (lf 499765) (lf 7969849198544423469064) (lf 499765) (lf 499765)) (lf 57731273252903) (lf 810731502253277208)) (node (node (lf 1286173) (lf 112156629106760) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 7231844335302459260950) (lf 40136939708425) (lf 40136939708425)) (lf 13577312605488510992432) (lf 98966515908636)) (node (node (lf 1384489) (lf 981901273442500692) (lf 1384489) (lf 1384489)) (node (lf 5839151171) (lf 8191210143922015158310) (lf 5839151171) (lf 5839151171)) (lf 3473693) (lf 92366493515816))) (node (node (node (lf 10201669764) (lf 128654404042796) (lf 10201669764) (lf 10201669764)) (node (lf 12550856883) (lf 107760394567748) (lf 12550856883) (lf 12550856883)) (lf 6510321693) (lf 3482023)) (node (node (lf 84023517546404981246148614) (lf 1026920777310076982) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 5534689831825006821388) (lf 1597507) (lf 1597507)) (lf 9076843046387410583718) (lf 918817893310365720)) (node (node (lf 1564833) (lf 1026938369496236104) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 8560172038198548529174) (lf 57730333745161) (lf 57730333745161)) (lf 135255098540210) (lf 7896161312436369653788)) (node (node (lf 97318121824393) (lf 1053958868554301524) (lf 97318121824393) (lf 97318121824393)) (node (lf 102762974726248130400632852) (lf 8781505959779352690736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3424565) (lf 1035920280117837864))) (node (node (node (lf 112160656171140) (lf 98962489540660) (lf 112160656171140) (lf 112160656171140)) (node (lf 1499191) (lf 5534689829625983565832) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 48929945346057) (lf 12214599734) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042054213) (lf 7231799293808627335180) (lf 55531042054213) (lf 55531042054213)) (lf 128108541542568) (lf 1035911484024815640)) (node (node (lf 10805805208) (lf 917576) (lf 10805805208) (lf 10805805208)) (node (lf 1679437) (lf 8191210140623480274976) (lf 1679437) (lf 1679437)) (lf 16510681304) (lf 125354795368476)) (node (node (lf 129205167022243) (lf 1035947767908532314) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232641372183) (lf 891817185193279550) (lf 52232641372183) (lf 52232641372183)) (lf 3293511) (lf 810742498443296812)))) (node (node (node (node (lf 1597573) (lf 8412634126500250615852) (lf 1597573) (lf 1597573)) (node (lf 11812577450) (lf 128658162139236) (lf 11812577450) (lf 11812577450)) (node (lf 53332287348761) (lf 972886377069412422) (lf 53332287348761) (lf 53332287348761)) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 8043744285419708792884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 999873890375467016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 57731139018789) (lf 92369177608216)) (node (node (lf 972865490711117960) (lf 117660227125306) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 98531217821732469624815622) (lf 7010438369321756573716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315693645) (lf 6641602571436743295004)) (node (node (lf 88859811084653856798556166) (lf 125358016593996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 972885277557686308) (lf 6375989319) (lf 6375989319)) (lf 3178765) (lf 7822239234749645635624))) (node (node (node (lf 73735) (lf 1026915279752134700) (lf 73735) (lf 73735)) (node (lf 11879678120) (lf 87969185267744) (lf 11879678120) (lf 11879678120)) (lf 122610245066907) (lf 3359079)) (node (node (lf 99516339626117) (lf 1026919678603984948) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 7453367386077380771848) (lf 4094074909) (lf 4094074909)) (lf 108203214755541699262988326) (lf 819738701508034584)) (node (node (lf 18143888187405) (lf 112157702848584) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745223) (lf 1044917583901655062) (lf 57730333745223) (lf 57730333745223)) (lf 1007715) (lf 7896044218846057807900)) (node (node (lf 3288670247) (lf 119860995244116) (lf 3288670247) (lf 3288670247)) (node (lf 14295916739) (lf 7969876236634862157862) (lf 14295916739) (lf 14295916739)) (lf 3195173) (lf 112161460944936))) (node (node (node (lf 106507) (lf 819754094670823476) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 118755510911056) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 3506547)) (node (node (lf 12282175639) (lf 7822338321638029361206) (lf 12282175639) (lf 12282175639)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 62129454243941) (lf 7896161310237346398232)) (node (node (lf 1826971) (lf 1026940568519524424) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 7231844337501482516506) (lf 1663051) (lf 1663051)) (lf 7986798679) (lf 8486457122796149047324)) (node (node (lf 96768366002312) (lf 981902374027870294) (lf 96768366002312) (lf 96768366002312)) (node (lf 119311307530437) (lf 7969885249331675054128) (lf 119311307530437) (lf 119311307530437)) (lf 3350935) (lf 126455112319016))) (node (node (node (lf 385041) (lf 98963563282484) (lf 385041) (lf 385041)) (node (lf 7986405415) (lf 7231799291609604079624) (lf 7986405415) (lf 7986405415)) (lf 1859683) (lf 116553870278663)) (node (node (lf 2214797321) (lf 126456051843126) (lf 2214797321) (lf 2214797321)) (node (lf 125907840311491) (lf 7231844329804901122060) (lf 125907840311491) (lf 125907840311491)) (lf 109412288176133265261609002) (lf 8634103130781108699160)) (node (node (lf 2886000675) (lf 8486457149184428113996) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 8191237162221244547104) (lf 44535388872717) (lf 44535388872717)) (lf 1007725) (lf 6641602578033813061672)) (node (node (lf 128655344099490) (lf 1026940569324912730) (lf 128655344099490) (lf 128655344099490)) (node (lf 122610110881991) (lf 972881979022901310) (lf 122610110881991) (lf 122610110881991)) (lf 3490121) (lf 837764093523214380))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (node (lf 33538124898341) (lf 1053967664244621408) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061571270) (lf 8781623061066245931070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244369)) (node (node (lf 2214731785) (lf 8486421107193269551156) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220161174) (lf 8559964864919107715080) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15772459235) (lf 7822122132363240767512)) (node (node (lf 88520954929289) (lf 1035930175722291258) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377182341) (lf 8560081960708442816524) (lf 125908377182341) (lf 125908377182341)) (lf 130857656139946) (lf 126454038577176)) (node (node (lf 15235113123) (lf 981896875395989580) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 1044928579017981988) (lf 112713566560397) (lf 112713566560397)) (lf 14020074998952721350716) (lf 8043555127638289121320))) (node (node (node (lf 1409359877) (lf 8043735273822407524396) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 15704391786) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 999917870841004112) (lf 53332287234073) (lf 53332287234073)) (lf 3342687)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454618) (lf 7969741112153366380552) (lf 104466155454618) (lf 104466155454618)) (lf 107598678076773038304034852) (lf 8633850929201975492632)) (node (node (lf 14698127515) (lf 125356808634426) (lf 14698127515) (lf 14698127515)) (node (lf 15436669122) (lf 882786895388770324) (lf 15436669122) (lf 15436669122)) (lf 62129856929839) (lf 810733699665920028)) (node (node (lf 127004935774371) (lf 128656551526476) (lf 127004935774371) (lf 127004935774371)) (node (lf 62128917192781) (lf 122052099571748) (lf 62128917192781) (lf 62128917192781)) (lf 3162391) (lf 102265856147496))) (node (node (node (lf 79790579942186610048679940) (lf 8634103141776224976940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691421747) (lf 118755510911012) (lf 3691421747) (lf 3691421747)) (lf 999919527894007962) (lf 3457387)) (node (node (lf 7822122132367603810436) (lf 128654940913716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819316918) (lf 7969885227341442498568) (lf 12819316918) (lf 12819316918)) (lf 128108608413863) (lf 963853888912949272)) (node (node (lf 88521223348365) (lf 1026937269984591944) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120437257) (lf 7969849206241004863510) (lf 44535120437257) (lf 44535120437257)) (lf 111830139851395718072385586) (lf 10469572636)) (node (node (lf 26940786647049) (lf 14227865684) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569923) (lf 855777393057972266) (lf 14698569923) (lf 14698569923)) (lf 3326247) (lf 954855487496159272))) (node (node (node (lf 42334217805837) (lf 837768493180338228) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074901) (lf 130850138996816) (lf 4094074901) (lf 4094074901)) (lf 14967070935) (lf 3375485)) (node (node (lf 963870386017198226) (lf 116560447045686) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15235342531) (lf 7305577262904345001996) (lf 15235342531) (lf 15235342531)) (lf 62129454227497) (lf 8634031073187070640152)) (node (node (lf 1318945) (lf 786504) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 7010510433512864399392) (lf 129207314784459) (lf 129207314784459)) (lf 2023607) (lf 1026906483659112476)) (node (node (lf 1400875) (lf 117655261151318) (lf 1400875) (lf 1400875)) (node (lf 117112082825364) (lf 7305793463174249873470) (lf 117112082825364) (lf 117112082825364)) (lf 3522881) (lf 7527082324569524437036)))) (node (node (node (node (lf 548875) (lf 94564443029548) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 126451354222688) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 7969885260326791331908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473749)) (node (node (lf 1543675923) (lf 7896161325630509187124) (lf 1543675923) (lf 1543675923)) (node (lf 450613) (lf 720650712538939400) (lf 450613) (lf 450613)) (lf 15504007363) (lf 85772107743256)) (node (node (lf 119307280490633) (lf 8043735281518988918842) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026937276495052932) (lf 8191210129628363997196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584194667) (lf 6346436651858344083484)) (node (node (lf 55528894308389) (lf 1035940071327137868) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758972044) (lf 1044931877552914468) (lf 13758972044) (lf 13758972044)) (lf 3482023) (lf 774711502401011752))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 855760903269236748) (lf 4228243495) (lf 4228243495)) (lf 14564384921) (lf 3514795)) (node (node (lf 117110136283283) (lf 119858847760436) (lf 117110136283283) (lf 117110136283283)) (node (lf 499771) (lf 7231979435594699227144) (lf 499771) (lf 499771)) (lf 15369781444) (lf 810731500642664472)) (node (node (lf 14698373275) (lf 12483166266) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453701) (lf 8560172037099036901396) (lf 44535120453701) (lf 44535120453701)) (lf 1958118) (lf 8412526031313100505116)) (node (node (lf 126455112851618) (lf 8412679184486756958292) (lf 126455112851618) (lf 126455112851618)) (node (lf 5839167571) (lf 7969786164642314584102) (lf 5839167571) (lf 5839167571)) (lf 3326231) (lf 92365419773992))) (node (node (node (lf 79791760605869320014209030) (lf 1035922479812231212) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550840499) (lf 972874284790382640) (lf 12550840499) (lf 12550840499)) (lf 6241869853) (lf 3408241)) (node (node (lf 7822230220957885309060) (lf 954863182198407222) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499745) (lf 999873890375827464) (lf 499745) (lf 499745)) (lf 9076870068535266394310) (lf 83570400493592)) (node (node (lf 87971467526284) (lf 14227767368) (lf 87971467526284) (lf 87971467526284)) (node (lf 57730333810761) (lf 7453367393773962166294) (lf 57730333810761) (lf 57730333810761)) (lf 1859795) (lf 8633995046589074866204)) (node (node (lf 3288670217) (lf 8634112170965712289876) (lf 3288670217) (lf 3288670217)) (node (lf 46734814781461) (lf 855780691592855600) (lf 46734814781461) (lf 46734814781461)) (lf 3440941) (lf 117659019165736))) (node (node (node (lf 112711552835717) (lf 954862082686779444) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148162708) (lf 7231754255613330292744) (lf 12148162708) (lf 12148162708)) (lf 53332690018337) (lf 3473789)) (node (node (lf 18143619768329) (lf 981884780768084022) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 128108608659625) (lf 117657945423896)) (node (node (lf 6509830169) (lf 15435874376) (lf 6509830169) (lf 6509830169)) (node (lf 128657491853515) (lf 7231979448788838760480) (lf 128657491853515) (lf 128657491853515)) (lf 2023657) (lf 8486529180390187106332)) (node (node (lf 102815948431523) (lf 126458199326806) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232775721031) (lf 8191237178713918963774) (lf 52232775721031) (lf 52232775721031)) (lf 3211591) (lf 810742497369554988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543314476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 917600) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106603593) (lf 1044942872669454404) (lf 48934106603593) (lf 48934106603593)) (lf 3408215)) (node (node (lf 12013707411) (lf 8486457135990288580660) (lf 12013707411) (lf 12013707411)) (node (lf 434201) (lf 891787497707962376) (lf 434201) (lf 434201)) (lf 8634112179769926238370) (lf 756688305114120216)) (node (node (lf 972865490711134356) (lf 954865383100809274) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56630687883331) (lf 8191237151226128269324) (lf 56630687883331) (lf 56630687883331)) (lf 7584194661) (lf 756690505747988508)) (node (node (lf 56628003282983) (lf 8486529206778466173004) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465223) (lf 999903577189629988) (lf 5436465223) (lf 5436465223)) (lf 3227913) (lf 8412526037910170271784))) (node (node (node (lf 10000375941) (lf 981879283209945132) (lf 10000375941) (lf 10000375941)) (node (lf 3288703017) (lf 87969184907296) (lf 3288703017) (lf 3288703017)) (lf 104576584825608357357961290) (lf 3457381)) (node (node (lf 99516071190661) (lf 12080382004) (lf 99516071190661) (lf 99516071190661)) (node (lf 499757) (lf 8191210127429340741640) (lf 499757) (lf 499757)) (lf 61029808136231) (lf 8412526029114077249560)) (node (node (lf 18143888236565) (lf 1026932871938015304) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852103) (lf 7969714098252183502870) (lf 48933703852103) (lf 48933703852103)) (lf 13577312605488510795824) (lf 819740898920677404)) (node (node (lf 26940786663461) (lf 8412697198885266473044) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839151123) (lf 8781505954281794551846) (lf 5839151123) (lf 5839151123)) (lf 3490077) (lf 11274879016))) (node (node (node (lf 11275411588) (lf 11543642156) (lf 11275411588) (lf 11275411588)) (node (lf 12282388643) (lf 972885279906660420) (lf 12282388643) (lf 12282388643)) (lf 6241820749) (lf 3506545)) (node (node (lf 10256777044238889312262) (lf 1035927976699035702) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4765294659) (lf 5682263784414951669772) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266164902) (lf 8486421091800106762264)) (node (node (lf 1826977) (lf 1035945568885194824) (lf 1826977) (lf 1826977)) (node (lf 99135754527527676485877828) (lf 891795194960723990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 958565) (lf 8043735265026314502172)) (node (node (lf 128104984289447) (lf 128657088397396) (lf 128104984289447) (lf 128104984289447)) (node (lf 102762974708232082422267924) (lf 882802289357127728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522869) (lf 92366493712424))) (node (node (node (lf 112161729912964) (lf 1026919677798449204) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228309031) (lf 5903624711100845686792) (lf 4228309031) (lf 4228309031)) (lf 12986944728738600517664) (lf 11274616843)) (node (node (lf 5972893719) (lf 1026920778115612726) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 7453160222693544607756) (lf 55531042086981) (lf 55531042086981)) (lf 1925227) (lf 1053925882802733080)) (node (node (lf 1335331) (lf 8043735291414593568844) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 8781505950983259668512) (lf 44535388921925) (lf 44535388921925)) (lf 1007723) (lf 126454307012636)) (node (node (lf 102266125508770) (lf 1053962166686449754) (lf 102266125508770) (lf 102266125508770)) (node (lf 103367511432038939215151174) (lf 7969885257028256448574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3342663) (lf 98967589650476)))) (node (node (node (node (lf 1335443) (lf 8633995055385167888428) (lf 1335443) (lf 1335443)) (node (lf 11611226252) (lf 15301738596) (lf 11611226252) (lf 11611226252)) (node (lf 48934106505241) (lf 1044943972181082182) (lf 48934106505241) (lf 48934106505241)) (lf 3391835)) (node (node (lf 1220629) (lf 963869282746941492) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1044909887320260616) (lf 105015911276715) (lf 105015911276715)) (lf 107598678076773038304280644) (lf 6641602569237720039448)) (node (node (lf 1269787) (lf 981886979791339578) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 7231817312605183361044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315693613) (lf 6862963500321660567580)) (node (node (lf 88859811120682653817520134) (lf 8634112166567665778764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 1044942872669356068) (lf 7449731143) (lf 7449731143)) (lf 3162383) (lf 7896026211044618059816))) (node (node (node (lf 188423) (lf 1035922479141093420) (lf 188423) (lf 188423)) (node (lf 1450156) (lf 999887086058979360) (lf 1450156) (lf 1450156)) (lf 122060489244874) (lf 3408231)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 882780299124572168) (lf 4094009373) (lf 4094009373)) (lf 128108608643271) (lf 100065759117336)) (node (node (lf 85837127663781805736280084) (lf 13690830920) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 7010510428015306260502) (lf 48933166964745) (lf 48933166964745)) (lf 1007699) (lf 102265050841116)) (node (node (lf 26940786663433) (lf 1026937269984690260) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 891803991053746214) (lf 14295916691) (lf 14295916691)) (lf 3162407) (lf 7896161319033439420456))) (node (node (node (lf 221195) (lf 8412535051706494795828) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 122053643190352) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 3252619)) (node (node (lf 14429659287) (lf 8412634131997808754742) (lf 14429659287) (lf 14429659287)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 57731273498697) (lf 8043735262827291246616)) (node (node (lf 1564823) (lf 14630469704) (lf 1564823) (lf 1564823)) (node (lf 58829979623499) (lf 792721498568949792) (lf 58829979623499) (lf 58829979623499)) (lf 7986798647) (lf 954848890426392604)) (node (node (lf 127555161366694) (lf 119861129461846) (lf 127555161366694) (lf 127555161366694)) (node (lf 117112149942421) (lf 972874282441506864) (lf 117112149942421) (lf 117112149942421)) (lf 3375425) (lf 1053934679298490408))) (node (node (node (lf 385035) (lf 12080185396) (lf 385035) (lf 385035)) (node (lf 34638307581975) (lf 7305586267904576503816) (lf 34638307581975) (lf 34638307581975)) (lf 6913040483) (lf 116553870278667)) (node (node (lf 5972959257) (lf 128655075131446) (lf 5972959257) (lf 5972959257)) (node (lf 125908377182403) (lf 972854491231846412) (lf 125908377182403) (lf 125908377182403)) (lf 109412288167125515646877738) (lf 1026904285441196056)) (node (node (lf 11476983971) (lf 8634031101774372962380) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162573) (lf 8560172043696106668064) (lf 59928820162573) (lf 59928820162573)) (lf 1007709) (lf 6715389554328785485864)) (node (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 122610110881943) (lf 999903577189777470) (lf 122610110881943) (lf 122610110881943)) (lf 3195211) (lf 8412553061706957799468))))) (node (node (node (node (node (lf 548869) (lf 918828887084433452) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 125351842578528) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191327264458147414166) (lf 8781650082664010203198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375445)) (node (node (lf 3288473609) (lf 8633995059783214399540) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 7010483398720960593928) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15369789635) (lf 8043483061248158040088)) (node (node (lf 119307280507017) (lf 12482838586) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026937276964839618) (lf 7231979437793722482700) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857655943338) (lf 1053925883205468184)) (node (node (lf 1017911383730471075) (lf 8412697194487219961932) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 13758972100) (lf 96762392346660) (lf 13758972100) (lf 13758972100)) (lf 3162371) (lf 774711501327269928))) (node (node (node (lf 2483101701) (lf 954857685445673004) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 882780302010253320) (lf 3154468903) (lf 3154468903)) (node (lf 12691792317210438467608) (lf 1044953867785797712) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3375457)) (node (node (lf 99516071190675) (lf 981883681256456244) (lf 99516071190675) (lf 99516071190675)) (node (lf 104466155389082) (lf 7231916385199915925512) (lf 104466155389082) (lf 104466155389082)) (lf 127558718603460) (lf 774702706307989528)) (node (node (lf 102814874558611) (lf 1035930176393625658) (lf 102814874558611) (lf 102814874558611)) (node (lf 126458200121538) (lf 1044916484390027284) (lf 126458200121538) (lf 126458200121538)) (lf 16040935654) (lf 7822230220953321111580)) (node (node (lf 127005875314855) (lf 13691125836) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192777) (lf 999917870841004068) (lf 62128917192777) (lf 62128917192777)) (lf 3227927) (lf 918826688061177896))) (node (node (node (lf 79791760533807327459983364) (lf 1026915280557473836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959857203) (lf 91267720151078) (lf 3959857203) (lf 3959857203)) (lf 6510321755) (lf 3539307)) (node (node (lf 7822230220957885309074) (lf 12080513076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516145) (lf 8560181037701221892104) (lf 516145) (lf 516145)) (lf 127008828350631) (lf 83569326751768)) (node (node (lf 87971467575444) (lf 1035944469373550664) (lf 87971467575444) (lf 87971467575444)) (node (lf 57730333745221) (lf 8191210135125922136086) (lf 57730333745221) (lf 57730333745221)) (lf 2023651) (lf 7822338307344378200092)) (node (node (lf 2751766537) (lf 8634103163766457532500) (lf 2751766537) (lf 2751766537)) (node (lf 14698569875) (lf 7969849217236121141290) (lf 14698569875) (lf 14698569875)) (lf 3244331) (lf 116559507521576))) (node (node (node (lf 80999653353768227677749252) (lf 837768494254080052) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557072917) (lf 999917872384557144) (lf 3557072917) (lf 3557072917)) (lf 14967062742) (lf 3391869)) (node (node (lf 1253401) (lf 963870382258569270) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 7453151215494289850380) (lf 14161633475) (lf 14161633475)) (lf 57731139051561) (lf 954846691403137048)) (node (node (lf 2214830105) (lf 15301640264) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768067) (lf 7010555469509138186272) (lf 129207314768067) (lf 129207314768067)) (lf 16577781975) (lf 1035913683048071196)) (node (node (lf 58827831877675) (lf 14362083414) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761551593620) (lf 7453367415764194721854) (lf 118761551593620) (lf 118761551593620)) (lf 3547567) (lf 7822230229749414133804)))) (node (node (node (node (lf 286739) (lf 1026915279751938092) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 15435874400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798001593970114710) (lf 8560181070686570725444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490133)) (node (node (lf 1812127763) (lf 8043735278220454035508) (lf 1812127763) (lf 1812127763)) (node (lf 450601) (lf 7969714090555602108424) (lf 450601) (lf 450601)) (lf 15504007331) (lf 6641584554839210524696)) (node (node (lf 119307817394313) (lf 954865382027067450) (lf 119307817394313) (lf 119307817394313)) (node (lf 1026937276964839556) (lf 8781505939988143390732) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315742821) (lf 6715371533333206204444)) (node (node (lf 55528894341157) (lf 1053954470105055308) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713499443340) (lf 882809985133166628) (lf 112713499443340) (lf 112713499443340)) (lf 3383707) (lf 94569274638376))) (node (node (node (lf 9463472261) (lf 8634040091381441675308) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 76974068989964) (lf 7449468967) (lf 7449468967)) (lf 14564368537) (lf 3375461)) (node (node (lf 86321931657349) (lf 1026919677798645812) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094124077) (lf 7305766411889671651336) (lf 4094124077) (lf 4094124077)) (lf 15571132612) (lf 7896017195049270280216)) (node (node (lf 120409073868947) (lf 954875276826345544) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933166964805) (lf 999880487445594132) (lf 48933166964805) (lf 48933166964805)) (lf 62129856716849) (lf 8486313007608072929308)) (node (node (lf 126456052383911) (lf 8634040113371674230868) (lf 126456052383911) (lf 126456052383911)) (node (lf 6107603027) (lf 8560081975002093977638) (lf 6107603027) (lf 6107603027)) (lf 3391773) (lf 1026913080728682536))) (node (node (node (lf 92919001325701) (lf 126455380754476) (lf 92919001325701) (lf 92919001325701)) (node (lf 12148170915) (lf 999895882152001584) (lf 12148170915) (lf 12148170915)) (lf 6510321749) (lf 3441009)) (node (node (lf 10256632912558071889926) (lf 981884780365283382) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 401441) (lf 1044909887320621064) (lf 401441) (lf 401441)) (lf 9076870068535266394278) (lf 10201137176)) (node (node (lf 1319067) (lf 981902372551442504) (lf 1319067) (lf 1319067)) (node (lf 48933703852041) (lf 882787995705966614) (lf 48933703852041) (lf 48933703852041)) (lf 1859763) (lf 918820093407363100)) (node (node (lf 7046832169) (lf 1035944470044786772) (lf 7046832169) (lf 7046832169)) (node (lf 48933972254741) (lf 7969849220534656024624) (lf 48933972254741) (lf 48933972254741)) (lf 3457325) (lf 981877085260431400))) (node (node (node (lf 112711552966797) (lf 963869282075738164) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148162708) (lf 7453115184498247565320) (lf 12148162708) (lf 12148162708)) (lf 53332689952801) (lf 3506557)) (node (node (lf 2214797335) (lf 119858981978166) (lf 2214797335) (lf 2214797335)) (node (lf 46734412161093) (lf 8559955859918876213260) (lf 46734412161093) (lf 46734412161093)) (lf 15638257833) (lf 119856968712216)) (node (node (lf 10625756950164750401552) (lf 128650377510984) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1053962173263995074) (lf 855771895499833376) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2023641) (lf 8634103132980131954716)) (node (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775720983) (lf 8560172060188781084734) (lf 52232775720983) (lf 52232775720983)) (lf 3227975) (lf 8412526040109193527340)))) (node (node (node (node (lf 1204357) (lf 7822338316140471222316) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603545) (lf 8560262135479863541828) (lf 48934106603545) (lf 48934106603545)) (lf 3490135)) (node (node (lf 14161191059) (lf 954862084565925940) (lf 14161191059) (lf 14161191059)) (node (lf 335897) (lf 74772159692808) (lf 335897) (lf 335897)) (lf 1876069) (lf 756688306724732952)) (node (node (lf 972861642219094152) (lf 116560715481146) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 98530627489893313900199942) (lf 8560172032700990390284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584194637) (lf 756690506821730332)) (node (node (lf 56628540203047) (lf 8634103159368411021388) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 1071961172301299748) (lf 6376005711) (lf 6376005711)) (lf 3260681) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 8412697176895033917484) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 891800695001890848) (lf 7583703085) (lf 7583703085)) (lf 104576584825608357357961242) (lf 3506533)) (node (node (lf 117108257235077) (lf 8486529193584326639668) (lf 117108257235077) (lf 117108257235077)) (node (lf 499741) (lf 8781505937789120135176) (lf 499741) (lf 499741)) (lf 108203214782563847118798918) (lf 810731503327019032)) (node (node (lf 18143888236557) (lf 1035940071326974024) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874311) (lf 8191075027137100775446) (lf 57729796874311) (lf 57729796874311)) (lf 13577312604388730732592) (lf 100066027552796)) (node (node (lf 2751782949) (lf 8486484175180238897236) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 7305793449980110340134) (lf 14430150867) (lf 14430150867)) (lf 3522845) (lf 7822338313941447966760))) (node (node (node (lf 92369178402948) (lf 7527091336166825705524) (lf 92369178402948) (lf 92369178402948)) (node (lf 12282388627) (lf 108859906195526) (lf 12282388627) (lf 12282388627)) (lf 6241820701) (lf 3359091)) (node (node (lf 10256777044238822162438) (lf 100063074910262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033746499) (lf 5903624713299868942348) (lf 5033746499) (lf 5033746499)) (lf 9076870067985174806694) (lf 918817894384107544)) (node (node (lf 1269911) (lf 1053959967663112264) (lf 1269911) (lf 1269911)) (node (lf 99135754527523827993837576) (lf 909809593470238742) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 958549) (lf 954848889352650780)) (node (node (lf 128104447402121) (lf 14227996756) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762974726246480931749908) (lf 7969876242132420296752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3359035) (lf 11275075624))) (node (node (node (lf 918828892453707908) (lf 1035926877187407924) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228309015) (lf 5903633718300100444168) (lf 4228309015) (lf 4228309015)) (lf 12986944728738600452128) (lf 12080021515)) (node (node (lf 2214797333) (lf 125356540198966) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 675616915288408076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61030076604459) (lf 83570400690200)) (node (node (lf 2617548835) (lf 954875277631717452) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 7305793446681575456800) (lf 44535388921869) (lf 44535388921869)) (lf 1007707) (lf 1053928082228723740)) (node (node (lf 128654404575394) (lf 119854284406874) (lf 128654404575394) (lf 128654404575394)) (node (lf 103367511432038939215151126) (lf 8191246185913173721150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408201) (lf 819749697698054188)))) (node (node (node (node (lf 1597587) (lf 918828889500385324) (lf 1597587) (lf 1597587)) (node (lf 11812577420) (lf 1053968764158951526) (lf 11812577420) (lf 11812577420)) (node (lf 53332287332425) (lf 8560262136579375169606) (lf 53332287332425) (lf 53332287332425)) (lf 3490139)) (node (node (lf 29139004497941) (lf 8412679166894570913844) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 7231871349203642138632) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076773038304280612) (lf 7822194189957278826520)) (node (node (lf 50031738724379) (lf 119859250413626) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 7231844334202947633172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315497005) (lf 7822194192156302082076)) (node (node (lf 88859811120685952419553286) (lf 1035940071998275660) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 108857020432420) (lf 7449862223) (lf 7449862223)) (lf 3244303) (lf 819747497601056808))) (node (node (node (lf 319495) (lf 1053936877919010860) (lf 319495) (lf 319495)) (node (lf 1450152) (lf 1044923082332766240) (lf 1450152) (lf 1450152)) (lf 122060489244826) (lf 3359083)) (node (node (lf 117110136348821) (lf 1035926877858742324) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 7969876220142187741192) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 102264782405656)) (node (node (lf 85837127663780156267462668) (lf 963886874261880904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 7969741119849947774998) (lf 57729259986953) (lf 57729259986953)) (lf 1007667) (lf 954848888547246108)) (node (node (lf 2751782921) (lf 1035944469373648980) (lf 2751782921) (lf 2751782921)) (node (lf 14698602707) (lf 972868784883367974) (lf 14698602707) (lf 14698602707)) (lf 3227943) (lf 8043735271623384268840))) (node (node (node (lf 352267) (lf 100067638165556) (lf 352267) (lf 352267)) (node (lf 3557187621) (lf 122054045843536) (lf 3557187621) (lf 3557187621)) (lf 53332690001999) (lf 3449251)) (node (node (lf 118209782161559) (lf 112162400469046) (lf 118209782161559) (lf 118209782161559)) (node (lf 15235326147) (lf 6493920523659648335884) (lf 15235326147) (lf 15235326147)) (lf 57731273498665) (lf 954846690329395224)) (node (node (lf 1826967) (lf 126450683084872) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 972865486348124192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986667575) (lf 116558702215196)) (node (node (lf 1044931881915957384) (lf 1026938369496318038) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311307415701) (lf 8191327243009885143088) (lf 119311307415701) (lf 119311307415701)) (lf 3408193) (lf 11275206696))) (node (node (node (lf 647215) (lf 7822338320538517733428) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 675614716265152520) (lf 105015642742935) (lf 105015642742935)) (lf 7181475939) (lf 6198808653873847435288)) (node (node (lf 5972893705) (lf 12214730806) (lf 5972893705) (lf 5972893705)) (node (lf 125908377247941) (lf 1044912086343516172) (lf 125908377247941) (lf 125908377247941)) (lf 131407411765419) (lf 125354526933016)) (node (node (lf 12013854883) (lf 954875278705459276) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 792724797103849508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 893021) (lf 774711499716657192)) (node (node (lf 26941055131685) (lf 126458467762266) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804250415303) (lf 1044939574134571070) (lf 135804250415303) (lf 135804250415303)) (lf 3293515) (lf 8486340038001930223660))))))
set_option maxRecDepth 524288 in
private def p20670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ea675c0b104d903361df843e818f033400b80c68b5f16bc3144ce98a9a129a673c3b907c133962aa866a99c70b841924ce18c5a190a187c06f043d0c1e183801b061d337e335858d0a6d33762a784ac99b7183c3364cd9888e11d266bc3b907c533562eb8631093a15041e84cd387720f92668c56b081d333e2b5828489f719ac32284fa999b15342544ccb876e0f8a664c3650885331e17f84ac998b15ac06f8284998707c41544cc186ca10f265fc62908e532f6095843e997712240114cb98c160f4a65bc0bd07c932d62448487004532ce24284ac8b3711242cd4cb1817e09ba657c1f10a0932b624284a88c3b02fc13845b388fe13ea2cdc3af087103a630085b2810700dc039405b80ce1874024402b805600f4041805b01d216942cd405b8276016a655c48b0a0532a630e8046994f00bc0394ca584ee033a64fc033193d328e1f780d6990f124c6434ca185ca0b8c2a94c9f83b2015264ec24b04d5326e24284a69933094c1544c8f818a033404a826a98bb0b5418b4c5b802e014a2dcc2d9064505be2dc816e987709e464b4c3180420c2a617c3f301ad17962f2858482f705ec2d48c968c2f185c2a2472185b20c32339c2df05ba154a338c04518fa325a337c109191519a6336862b08e5199e301866c851303b464b42818502152c1444663991e019a2d1c03f0b45020601f80808b1301042c441e980be07a232fc22d0e41195e26c8c5c89fb0d3c62d404980760122022c03b0089012e01d804a808f00ec023404d8076013227dc57509f913e62ba84fa894715d427c44358aee10d2250c55509410c6e2aa84a2833300fc0cc41eb80be07aa18cc0410635019e020831880b7016c033435f80c20d7a18bc041062d0c7e020831e863b010418e419d807e06720d0c03f0341066e01f819a833f00fc0cf40d7807a035a068c03d01a1034e01e80d281ab00f406a4653874a30c2134c55904d10f562ab83d487b3155c1ec43d78aae0f5a1e9c55707a50a6e2bc829a887315dc21c46498aee30ea1e8c55707a118ce15a8c2e894b1554252449d8aaa127224fc555093d18b632f86328bcf19a433345cb8cd2172a2d7c6690b5d17962f385e48bb3179c2ec45d58bce17522e8c5e70ba116de2f385b68c5718b4315461f8c5a187a30bc62d0c2d183e316860e8c0718b430145fb8c5a17ea2dac62d0b69191632986448c03194c30045f98ca617e231ac6530c6918fe33986568c7719cc31f46258ce618ea2edc5db0c4918662ed86188c43192431045bb8cc616ea2c2c6710b0919b633785848ccf199c2c246658cca1612335c66d0b09196e33585848a8b196c2a246578cae15120bdc03f02f5325e04780cf807a033a21bc577086d32561708322992700cc2064c8d805e014a643c4910045173e32985ce98ff111c623459984f21662074c08d01d2033a30ec5eb0b21020630e808082f7089c0bd45fd8cc617f2390c05d011e09f4642459f8a4625c22cac0810b3e16540244659807603b406845a38b46066a311c6690cb215122e1c03b0372009c02245998076166431185c30332003c0028c7e8b3300ec2cc85ab19191876390819e8b93188c2e445f58bb617d20f4c29903d110de22383b108ba10da145c15905151826334861c8baf19a4304458f8b1e175a32ec10500ad16fe32e85be8b7316e42cac65d0b29321601e8081190e035a641c6730bad31162a28585188a195a63dc49f0e5f151463d862e8e4332142df45bd805e01c22c5c7210e5e063c3b645898b7a170c2c4858b0b2217cc6414c918b3e0202641cc83009117be32e85ee991f170c31185f2924f079c4934c5980623162646c0450006033a645c03100a1322664380808b43168404045a78cba169a643c5a7190b19742cf45a18b42130c0674c83800e0c62330c14518ed169633085a4990300f4013808501da167602280810b3a16422f5c6610bd516a62d486490b8131fe067804518fb1694330859098f719cc32b4c798b16170a320c6690c81168e2e180810b16168a0bdc17b03311676330859c98ef00d403846518a6616362c68650830305fc0c0855298eb037c143411f823e04f21fac55b06260fd2636c24b04d917762c2847718da199a2c7c58f0bb931c61db842918e131ce0588c6e98e302fc1f14c6f849a09b2636c6690c5131ae1db842b01660f8a610c41906263082634c5b10c17197c30546078c0e186e339861a8c270fd430385e98ce6184a2e9c2a5054e09640fb45878cbe174a17bc2ff070d005617b80150bd219842c34c6786ca0e1a632c557082a0eb41e84c63802e007c1844b13962608345eb4c6185c20da262fc2e106e1317662e8acb066e2b1262ecc5b159e0cec5614c5b869a0cd45634c598212014a261c6490b5112f625e84c30aa5315e126826a98ab1454629c555094a31462c286330cbe19aa627c56308cd31362b08572881b043c0294407881a15242034c4b85b20c92624c44b0aee0d742888435188f161430d8c458ce61992318c6690c61083e2bb844b0a3e083c621c5850b9e194c3364c418aa215240d38286987f15dc225835d087130f62648c369877111c21b43bd87760ef40114c398a3208dc29b42498af2092416082ad053530de0be81b0986b111c2bb845d076210d2619c419074230b2618c51708a20dfa617c2370a32083a616c31306a9) (ReplayFast.packedGroup 6 0x382e30783d89c1304740664e07878e04bc21f4cdb99b60f62702c57508fe143c701cc51093d1d662ba847f0a1e1d62700cc3513dd37fe0b581670de137f605580229b670acc6d9486185660ab44304cb7860232da6fdc6430c5a34e265fc609197d37e600f801b019137b646388b5118221f43cb850d0a4634ac6f68df29bef0ab44324df585261f626f9c3a709d214c26f8c3c1004537be1ec83d104ce0f322d9c50f0b6537b631d864a9bd7158c2024de98c1e18da6dcc2b31b71379e17684a69bcb0bcc4b84de3874e25226f0c47d09b614546814ddf89e212ba6eec3a70441376e320864d0a61376616182849baf36fc3bc89d51ade27ba6eac5610999374e14987de9ba30a4c14687a09b9f08b42c44dcd814a028c34646c588421b126e5cda5082a227227ec3c30aa50d4e1a984fc8c0f0ebc2cd860707a1372614987dc9b8f09142ae45e5856617941684dc58a46274225bc313096d370e2868da89b830bcc6324dbf944a0e9c4b84d6f882602940b58d6f19d936f620f841312ad36ee15b87309b730adc39948f5851a23d2474c28d11d104fe01e813e9b6f10442b94db582d60882670cce1093d36ce15b87249b630e9c43e4daf85660adc3934dad8aaa13ea6d5c4e3045104f60b5813c9b530e9c66f49ad935a10644a24da7883226ba6d2c41f082621ba6d1c16d0d0535860b584790b5e04f2362c41f08261b1227dc5750a1e11fc27d48c38aea231245cc8c31172143445d48c38a2a143c46140478112011a2c4c1bf0b1103a628f80e8959310ac5644c4b8a1e312a08fc2b1023d34ee19f8d609a23112468842298a1e34ea0dcc027037107a611481e89b43043c02c4cf98a1e33e2695c50d1a5533be26d8cee99db113c6764d9f805e01526cec36d06d600841738cbd03f1366e095843f0aa20aa26ccc3a508e5365e0c782129b2b04ac6c34c43988608426c9c2530505364628a849c8a53021c00244ff8aa20a1a0cdc4ff0a510016002819a833305dc0db81988e730ab439c4c4b85ea33e2568cad11896145c28a899698972b4450c851b13452b4628685110a1e266232bc33906a1167e2cf896c86a70d4c32b44fd86a62b3c27e8ad086a7312c1a94d8f85ea0bcc3d34d8d92da0bc44d04d8b8a2a1294327853280ff01fc0cc85c1098603526c4c177045a06626c3c3b9087d047e226811e9b0b154c3398d83891e008a25fc4bf064936060be81f69a9312441b185029a87006c16d8d43049635226bfc1f1043535f60c081ac9af700dc0384d798066014a6bbc01b064535d628d849c9ae70acc1228c44845f12d41174d7188920ebc1e84d6f8bae35b631484788b3305dc2cc4221844211e26b5c3f301a10d461a88345069630721a8cc0b06a2303a6b4c4a7151b15341f24a8b95122a341968a8a94ff0cb453f4d61866e35826b3c483094d35960f3824898970cf419c833f184d2b262b58c4a94e3004418f4599836a16621bccac906f229c2687c4491a1d2dde5bb833916f105be0b785c286a70d4c1a78351183d0d4e60d83531839358e2f885ef0986324400480d09ac30cc455e4d5f88fe143c24f4d5d890612a26adc54d0a8e102a6acc4830959135623e849c89a313542a384d09aaf0d942814d5584fa08b409f4d5380de0e4202dc18f0a3a1292009c44f08e90016009800500b517ae2c885eb062d2c6628a8d2094ef0eb41e84a7581ea29da539c0ef14e516a653b80eb14e903e607d80f901e22c6206bc1a10b52035a66eccdd04d5354624184d28c4f34cc65f46178ab6185c1fa45e98bd2189a6a7c1d900b1168e00c81aa808f165c2f88339062e001c023450189fe140426645998446168a2c4c0f10b31066e2c4819a9a9b0b5419783169a9705dc117c22f033535261f080c880af00cc02b4d4785b60da26a2c08f01ad350e1e082e90aa5350601c830a8eb319ac32284a28dc33504370868901461d62370c09f014a1b826a0c6b50e5a02844494d3f8a3e0dfa69ec3b70ad6154a69dc2f31a7311fc24e4d3781be15ac69ac3bf087a338c2074d338a2a113c20f84e319ab0bcc66a43cd8a820f3418d4d318c9a14da697c365071d34b633586010705199e12880ad04dd194e22886670ca534ae2918481094534a607d80ff08f1349e01b80768c9f18b4327455d8aba12046224d25874614c257bc47d0aaa3112579cd2515ee0dd45794d2586ee0de45a74b47968e09e45d94d23874e342a690c22108e9347e2a28d1d8c1e0f4268dc35d186902e605c82709a33153c1354d17813a052a68ac47f093d344e26c84a89a231084687c3af07a534361dc84429a1719ac2c685308ca319443354d038cd618d424e42af8af20abc6814cb99972196a684ccdb07a1341e31885e70a76127a682c17d0359033e63e80ce8f8700dc03a47b78f861edc17887a89897037c1db83e11896102a681c51303ce1994641829a8307060c0c285529a03154c0c282a899ff18243148474837306e40bb819099fb02d413840f381e60352677c51519dd33ee1df8cbc99f311fc18d4cf786ee0dd45714ca999520c5a67ac4c903610886315866c811b02340478ad483d708840bc81ff03d533ce0d68c898032015215ec3fb065104fe64480d481d3116415e8065070603a409f4cf1856621a239cc2b70e712cfe13b8b3e99df11f424f4ced875a104c1e94c7b88fa)) (q (ReplayFast.packedGroup 6 0x26244ae8de50aea0ae41d089dd1a5a1064031822102ca048c0a444738ab211cc70a8dfd057220546f28419106537f62bb82ff05da19ac3008dfd08ba0ec420c8c49127938564b88de5083227ba239c2ff0ab211cc15c8853104220541ae8de5074238fa239c57705fe0bb4335866d0c0218ac2398e711bfb385417f8de5130511ce17f89a51bca16d423948e991d20d346fe89891a2e277450183a50de61bbc20d8a010aea156441c82b91c4537f62ac8dfd08220f841f383b7016639cc73a82b91066106c3544e7588220f841db83ab1cea1bb421289589ceb117420d8c490db139ce4f7841b0e1137f66fe82b910a621544108d17074a0d7471fccbf106537f62bb85590cda18ac6fe85770ab239c47398e3f1a2e08841d289f09ce7345c4c14e718aee199430d845d186a10dc690835d023a05940a3816d01661b626feca25134a345c1d2847393de117423948e991d237f41c74e3f9a2e3674059816d0dd937f60358dfc9c2b0d74329837f074225ca65fc45d197e30d240ec81d0a22144c286881e9c13109471145b5874a16d26fecdfd198d34fe2ac8a13108627e42ba82b90a26382417682ff069a264c4b2866b06ba180469f83a31429382650988430a260ae42ba89f911d2156450a82f7069a264c335835d0c8a34ac6ac8a0e91db0a344764dfd8a9a12242438dfd07c9379618282fd076e39dc2148ccb015637942b1802304b2154a6f2c4830649375e2b2842f0ae536761f383e50ae233a26cdc50d0a26210268bc3b708520f8262fc32309a523a6474815b146705842e9496f83fe14ca474cd9506da1c8e17f8e71094e15c473a83e0868f07941a346f3885e1c8a2f0c2950de5173611b85cd0bc218cc10a81e500c60a8c0a682bf02ca0b423bcc5771401161e2ac865b0cd6161c2e782690426018c68b4611885a0dbe2778c4c827b05940a340e998be284c074813d13aa0dbc0958cfb087e15441528153028e0b0c04e88e919da184450d85d51c290dbe074813d142627541b78de514350dbe09e8a1912dd0aee26c8572827b04f416d836b06de04f40748303142637ac4ea844f05760bb42ac896f1c0e032c3bc89711b7e029420f8a3319b525be22789711402107c6c2438589e215ca1b7c13d05b60dbc1c2896e9b0b15dc71f496f85b60dc21b7c36f1b3a366a2dac3a112dd04f66f58d85142639cc07489d51ab21de4052844f057615640b5828d11fa04f46eb8d37018e05cc518413d889e196c336860b0b6a33b409e8e0913dd39e611b85349ce73614700cd9b070a36726c2c0e9142636146f5cdeb1449364e12985651b2536164dc8559056635646b0ca251402214c51085770bce19344b88dbf09c230e262fc2b910a526e622784471371268e1d3805b10a3193c61c45b1804609646c2453f831e314a074cc5f0772284c0748a191b2a0aec21f811d0a7e317c6ca877881d3317c6ca83b9087e0474509885105da0bfc4d288530ef236fc2d880e890a3317c1dc83e108220f9404e8d95087e284c15d811d0ef236fc6b0481d903a268c28f88509bd714644294c5f9ce6317c5098e79140228646f5855906b6380273cca1906b628041db85591c03111c1598e009ce739cc17f82db06dd207628b8519103939ce5098e73140139de1db8dea9ce739cc73a8a2510a6146415c857718be15641ad86650c3630d46f589ee9ceb15342564e73888e280250cca190a3214544224e018aee19b430f8e009433286428e88509ce30ba41b8472381660f9a29fc4530ab2214c50d818f0b6214fc09e45b1813a027c66b842f0e110aee15d82b90e4514fe2d885b70b0e161429f8268827b114c09e4d6188a635824c3c451088e261a737c055023139b614688f29bd710a46f545438b0e150c1344d939b260a8a735c569091e154a734c2b50fd9399e15a8e229ccb22b422388b49cc707dc1544e619cc21cac22688a69cc3111c2298728869b0d34223845113110d364c9844b13f10d1e15f82a686770d341a3833b1815397e2a782a29cb70ee472d4e5d891212a272dc3e119ae396616d8d408ea31d444c984590ed51d4622884530ea1395e2ac89cb1c6220b272ac2530aca154a412c825088e209a3abce55088e11343ab4e559366114c3aa4e539a3a34e2114c2f30452347668e86369ca30adc15a871a9c87115c7214c478566311a727c2f505e624e2726c47b094d392e224844f13e9392628d82f51a11391e20f82f307a1391604e82689c87112422787629c8304740f282a89c7f0ebc6844e3d80de0872709c1a71c2538c615c8e309c7709846224e39856a19b271bc449089e229a71ac44908aa113c4c24e338892113c4fc4e31831e3812717c0a10d7138b61f98aec9c4f15d47134e2b83ca16ca705ce0b0c6d38a60c6878e9c4f11541c04cbb895e12a41818cba9c4b0a543744e2382da08821c2c12b087e15342a882a5095a0e14710c1530291387e1298e1d8ad20a1a684c5571a11386e03182148f170a4c3c54e198ad6037c2044d939b02364a359c16b02ce1aca1c0c2f50a22155c336865b09f6180c3168381040e312a706c50f1c19385e28985110fc9385642988fd031e09141344e138ad2364a708ce110a3a146c40e4e11908a147c4cb4e0f831e312a706c5130a22206a3a3ce0d1c1e1d1c22887569c1f114c22c89769c1b115422784570e95) (q (ReplayFast.packedGroup 6 0x36de2278447111d358617c825a9abb0e9c704485d90ba0a4435a4d3f8c9e14da313c3a70c4d344e31685cc9a1b34fc7314837856a20da674c12b1a1930a6437818f10151c8e1598722984b0ad4690460786ba0bd46b886070c1a04743228e2b055127d61d889f497c7157c6224b599c1a38423f2c2b30fc9228673182a9003a00841e481828fe31554702437f9bd21292122c3a306fd048e36c8c3f0d9d03ae091824501d6315c44c46eb883221b236dc6db127e106c361412398ae091409188b4882f1bac4a884170d8d048e091812b048a315c45084eb0ae213c43f84b2f8aea144c71c45e98aae108473340138bd2004a4fac2b51bc926ce1ad838690f321e468848818782154a091c12309d613c412280eb18ae15c444088b48ca308dc328488191321fc61208527118a1fd443e88c71182107c11b852317c5048e1228c57116a315c12280eb1132048c70b8c5705da0914456844f048a1fc420f8e7711d236123f8c24510f9048e3f882450246222a375c41508461baa091c24d01d6048a36dc419084a1b6a3f8c37301d609143f8824d0247048c4404879813a09b23f8c8b5115a0dcc497889906e61fc44fa89b310f127d620f89f493670d741d78c2910f9263e3158654931304ac6894819806e052a3c5c3a11c1109163c5824502562282122c2b30f163574122455d85de3422122cd610ef21e2c40c855901d62cbc40e892f0bce1994326863b136637cc4c4881d075e091414688fa848b1564332863b0aba09144c7455d8cca18ec2ae898f91fe37b446f48819102263a4d9c0eb19d204744d949899312280c4ff8839074a148c73c49b38ef2207449785e70c9a26cc4ae8a0313fe309441c49b38ef22074336861f0bce19346df8dd3136626844108c2512792cbe6b0878b10322cbc07588e90ef2156470b82ed16b2257450189ff137620e41d3823709c2113c66f4b598ab2111c2f3864d16b20ebc6c2841f11b2371c4b64b5993a220b44eb8c2512992cbe6b0878b103223a470b82ed165e1de42ac80eb1b6e26ec2278b591c2936de2238dbf1b6e361270bcb2f16b2129a6dbc5651b6d36fe4e889d7129a13846df4e158aca129c72a82ed075636dc6844e01851a23ba6b0c78b103235742ac80eb11d226e46b04c2589c237223c5c2b30f1604ac5198c249be726044dd89d113ae37b61ae8d2a9ba7269c4d98a028f7f054c737478b8f1613ac27884d9103203ac47485750ab21efc22785e70c9a374c42a88150f1e37b44274dd38aea156422785e70c9a37246e94ded8a4637ca6e4c237187214cc1d3859e8f7f15643df8dbf905a15d42f3864d13a2275c2918d9b846e14ca3dfc44705261efa69fc019003a1f0a3c5c4f1048220642ac80eb0ae227546df8d3f1b361e2a6dfc853144a25c411b841f149934fe22784d91a7d366e28c8dc89a7f179c32688531b7e30e45124d138aa20f1c73180190f85192e312864a99d32204129898f9cc6263c25549758a46283a40cc819114213c414987d6903304ac4ba811d0ab203ac1598ce9103224bc336861f142627144c989b313f133a6159812b12ea15646748a131b36179c3268a1502562cbc421823716b2344c2918a0f1a5b13ac2544d138a32344c2994ce9825638cc07589c490ff1144227887e997f0bbc6324c2582563804220492f9c6a24ba4fac3af13ea309261fc3af06ba30a620f8c2585de0e841e8837f0c0218323f8ce171c7e1fc24fac35d118919261d7864893670ebc61f498f8032008418449758aee15d44fa492f925e11442238974925f25dc22589b2907f24bc22889428ef315d43bc4819907e14442898818907f263c28f883e96b312242438e1489db13b42544b2f803601ac1818d9494bb096415148a1895222062a784891cc51f0e0648e728d5b08dc66f46078892181a239c25b05450dae227844713750bde24384ac81d71ab417b82fd060a03ac1db85631a5a3852075c2f705fe20741b5830505fa11cc23388b5118e221c6278a5d0f8616d461283db07be2cbc70a801d091239540728b5901d61ae23e1c881114202cc2178c2907c604741d58e230c5211dc0b287c302990dae1dc812b06d6110a627c3a5074e21aa614c0b318271f0c0a547e5856a1f92566c2b50fd122a6240852309f122862bb857511511c8e15a87e28d5f386c1c842f79a7e0bda266c52b09990bde17b86ad849a32c217bc6f31a2e11cc45a82f70b6b16d4356841b10dd16d621284190d5d0bde2da84731a2e0bdc45a88870de6313c45083e5017a231c4628723074e304c1a580531599228626c8ce88b6b11cc68b82f7116a221c6278cbf118e16d461483a70e45221e456845d114916d644388a9114216d422e8c28997f13c427588c5115a222c1ae8dec8e472204435886f197e21c217bc72305ed39de15a87f49ceb0ad43bd4e73854a39c60a981469c7f147c4434e238c12179c15a87f10fca30fc3f5488188a2111c4404e1584b6008c0938e629bfb37f45fe847116e537f6236846b16dd096e12c825b004537ae1d38c38997f0e9465f4de588ba312265fc35d197d36561b8838e88e711cc69fcd95025628ca1b5c2ff05b60daa239c473189f119c68b830505fa119c1db8c4f08520f8c05580231a5b0964244855288e711cc474cdeb0a26143442a44739a7e156447482ed05fe0d342398a011072) (ReplayFast.packedGroup 6 0x31c42238c73134e077c38481230dd1077e638824d0bca077c42945e598e2111c2aa82b50f1625c44a6838186ba0e022c3cc73049a161a20dc447083633fc61a45878aaa0d1c2c387090d5227d43764587888e15540b6858708ba106c6908475056a18a442986091a35161e4f7883306ba0ad47138cb113610d1e223898310421b6422e83468adf083c0748a02868f05b420d8c24841f03ac00e8b5901d21de462b8347041e15545ac87790ade208442987f506ba0acc32982ed05ea345c416456f888e15545ac8779046e0ad42b789a5074a337c27189708adf111c2aa877916b20ad433586350ac615bc0c78e3119f2138c176893d1896345c134842d0b0d15be2aa877911160d743298e2705da345c44c420f8aaa083c4108853106617943fa420f888e155411b82b50b0a19942e8861b0c0e15bc46289ef031e10dc107828d023a079464c88fc8adf08dc2238555056a199430d835d186a194c71388a505da26c4379828d0dda05b42b746079116260c0c784370c660a3408e81e51932237a1a3c0e9003a315c1a68839068e22b22f2c3b108ba0acc62441df83be20b215dc3a50441077e2108606803b03ac0ef8a1d03be03ac09e801d01d21de462b85e518d626d421685631436212445e85590576148c50b82930ae613bc3ec42bb856a179c3268237057614ca2f2cc5703be03ac2efc6ff0bab0a5445e45d38aae212437f8b2f0c1e21e20efc0eb027a007407481df041715543bc8a0310aa289422382b5165e19ac30786350416231c0c78cf905da345c2dac9d707bb0bcc4b9420b849a31cc638870b10f2275a100c47f0a6608041058ce109f1077e2aa80eb027a0074074877903be31cc63583dd10a620e43fa882d088e0acc33586351b5620521eecc6b085a31cc2aa8563027a1de415a823707ba111c2c286650cd617442ea861b0c6a161c2da818f0c6608541468cef03ca018c2e9811d0c92166c22d8389144223f412980df18ea15cc262840687130d6c11b82b50aaa16142e8821500c619ac31a8cf905da0e222e9c2a90296090c72245b5918a36ac43e45879132275415d8e5687bb22b44dd844f068d077e2aa80eb027a03a43bc83dd088e315c0ef86a90fea0acc6ae881483bf315c07480eb027a00741ee84470aaa1de415a85e70b0a19ac32d864d0baa18d430581df024e161c13485b50e1236ac36745b5888e34442f480a31b61161e2b183b70852345c66580bd05f216c46e484db09c625b2134ce251131077e22381df013a0eac13483af1a220f4c20f86ce8757158c1db8d17017a35841d5426983be027444c8d0d031e090c13443dd8dde315c1e4c295115904f650c850d0a26143c423401d803a0474074877901d604f442489e913fa0ad421b84470c3e19b42ac8c57117906162718d8a827b06146398555003a0474074877907ba0ad41e48a0318fe04f21eec83310721fd42238c47086d0f2663982b50792113c2238e65137628040c780b30de615b423f82ed0aa2344c18d43c9856a15543bc86650c360f24456843711490f262aa8347086e27bc71884e312b10d1e2aa8a011c62138c4ae4185803a155408e80e90ef20d1c62b83c90566061422383dc830b1de4332861b051a04f411b81850adf179415f82951b261af21a3c83310721aa420d8447086e11740b68cfe830b05b437784370dd904f6501843713e1007607581851bda061400e80e901d631cc3bc88bd143a21244fe8559046e111c14688f704a615946c988a1057e02cc09e85e4830b03ac6f281848427113c41241858aaa007463980e90ef206141598213057e364c15282a70aa2090c0f28347031e161c2278447137615b6059855f885e0f8a1a3c5550ef21fe441988390762157c2238d7308fe214a109c34704a6159415488a103ca360405986f3085e08f4143814b028e0bb42b9810500c613640ed821305261e3a1a3c2b30ef20a342aa88ef11fe1fe42238237031e19ac2f285cf02ca08540318148830b1de473b88c5118e1fd44528e65046e2cbc2f3860f0bbe06140a5814700c60594621834705a1061604e80b319da226200ec0eb0ada0074129824d030915b60758de5003a09340ef809d04a6090c07487790ada0f2635c88a508360f220efc1df028d15b6159855507ba111c2c285d504d2063c14687f887bb0a5437743c98aaa221c73b88c70d7239940b68b1883bf054c2e9418592a6217200ece630552061400e8e550756158411e8d81003203a423383c918ae014c2da856d03be0dc21e4c01d0ade0eaa1b8c295051a0a4c348401d81d239cc7318021003a0f241ee8e63004203a41b883868b6b149c2da8887118a30ac32188c689f311fc27c4953852a1bfa321c523118103a6074846519f50eae6808e6281d304ac519812b1b7e15441dc87c318e60a9415481e5075603ac2208153028e052404e806301d223a43218df31396107c20989528c8704ac220809d11d20d6c2d986430c1638342278ced1b5a0acc5664e0d8b66191c2e888990566365c4164df38aea22f42ac89cb089e0f4c30782b30cd903a607488c48f8704ac6df85511cc600641e383b918ae1f0a6f6ca190a1a144c4234de58a1e28626e9c57518a234e2109c2b9031e016c1098dc78ba218e2621c2b5046e310a4c4c3b9131136fe0958a33197926d622784471369250622784471281)))) (q (q (ReplayFast.packedGroup 6 0x5dc0084c6b86b6140a634c4511b31312e044847898930ccc60a4b4184ee09d45a04c4798a235d2621c54f0a8e0a1a27cc4f903ca086a61fccaf03e2397a61ac4c903590e3e037838e89f3143c27c47579c861d5a615c2b31ca130962878d3896330b9c6a146638aaa2c622d0c03f1aa908be01e85a082df02140b74047807a358a008c4b50cc608ba001c0ed008e0ce426186590022000c6544be38aaa341a062c03918c603125c1c5d708aa32fa5b9c25104d90f4e22683af01420f4c634811e96d7196c30583d31a1209841768e4d18892da60708b4f864a102a27ec87909f9036606c82868ad315a40d38c5e9697121c17e84a6965f10340a647e58fca2f3c1678b70962712bc254848706112c062248d8495fb153c2a382849267068c0c3483f907e113c22a8932959b15a42694a7b84a60812440c56b11011f8615687e0925715e42ba892a923f15dc2bc891e94670bf41dd83e4908b21144e284551325253e1d6894e943305841524a01889e1f1a4fbc9f703fe083458049f795fa080c5c149f5889e11e24edc48705f6129a323c1290c8d26d616d802293130b9c1b44987817e0f942a8826c93070a1c0ae8282824304840a38151013525d622782ae88cb0a64349412588ca049421f49538ad224ee43c8552925f0b6445048f18f420b043d248ed979e2e4c0ff8bc68c4f0dac31344fd8ad613f2453cd19095122861278251004521e612a8257004521760b68451074211e242dc66704de214e1278022908b113c22889808dd73694375888c906f0ef401180ab07c50f0606f8e19080e0f04192483380de0e32407c0df0501203605882708fdf0e8c61647e5858e0b245b446bf85821afa36dc2950f2d1b1636286da8f871bbc22e86ec8f171e2c16382cf16e51e2e5e882c916d51de64e189e5082a258a350c1250885038e0718cd08ca70e844d346499ba21e5a31dc3a10c75191e1e3843e8c770bbc29fc41f18210ae615c853e8c3f0bcc6e9461b969e29ec19c8b4a880b102c0af84048c0f0b6419345e5875e0eb44ed45d38aea275225bc523096d173644c828d11c9061617981848b632c4c5cd459b846a2e222b7cdc70429080626d8523040113ee2278898887312346c143b182560a921d5c2f907c90e2604e82ed07cd08162b58c74840314742aa82010bce1994702864d0c7614cc0ff84f88403080432686310c82345410284f8870337ec27c40e9831e03a208ec2f505e624ea075c2f50871007600e80eb141200745098c57071204742b7801d0b0e0e04421834d1a2e0bb428785750aaa19ac31a864719f10e0642185550b0e15d4287892f0cd618d41d583b10702220c0c78cf908730bcc49943b1914e383c4c243ab92ee22440c78cf905e2250a1c0c57507010e2662b811d0ade00742c383890fda20d442083ab104e31ac14a86a08757143c2ba8555089219ac31a8dab10190e2662b801d0b0e04742b783ab11660e244e18c6b0b350e260c7838913ed0eae62b811d0ac615bc23f850f003a0ec41db84291a2e32dc1f182ed05f202ac1d581430b6216cc2b984d91a7218bc31d84a306b60e321d8c5870c4e143c2ba85550cd618d41d8818f112236ac43943b18aaa38142718964871311242aa85750a1e19ac31a8cf905e6258a08ec56f003a315c2c3811d0712094c28785750aaa27e44f3834d13260ec4332835d0c3610e21c4c01d18ae0e2208ec01d18ae047427d83888b370a5437b44fb8aca094c42188b5142a063c11b859b0b6613ec21780b30ae613bc2e6459b8aca13ec21786f30ae60bb426c8d8a89f70a5437c44398872390427d4587856639a21c4c8f3051a22d208ecc570ade11fc28785750aaa00741c4811d0486094c2c385e51cda174a1c4c01d1085047600e856f18ae181c2b288a1023a189c2aa8b2f0c3e27e44e2859b0a1e15d445a8a15031e0e22303c5550a1e0ad42ba85870c0e179459786650c3e18ec3298779023a19223bcc50f11420aa42b081e50b6613e2329c8ed114d19262cd83890c8f063c45a4643886215ca313c9f908922712303c8f1051a22ca2e6c2b50a1e17343168d1509ca138c3d645e59c6e112447645878b0e2242035c06b0299174e453885b113a39a444883af17c516ce4ba8a148adf04ac6df8551055207942b7825d13120074159850f02e228cc0a4844100c60d6c2d986470ba2365c4214587851a23822b7c01d0f8631cc45a441b883e189a105c5fb0c6d048e2148cca81d338a43fa401d81d603a43bc801d0246261c105841b13fa15bc5ac899b143622f42ac8967187e1e2c4e58c6b0dfd15be4fe8987049a31cc6388a1b0ba6272a20dc98716b20acc41b82b50fde206c4228c71105230fc407420b81d203ac00e8123041627f420d899b143627a445e83b108ba1564624441b81d603a400e812313fa31cc4cd8a1b13d21bfc1ae845d02da106a107c2b50fdd082e0758123056a21220efc42d0ae5048e2b7801d01d62d64107812301d2082c0ef443785e626020efcb5903be111c2aa8779068e199430d843710a6346c4194437888e15543bc866b0c6a199430d8a2506ba30d4452818f19f20bc44ac4347856639da0efcb590fca111c2aa87790cd618d4332861b11160d1c4c189a51042063c21b828d19f2047446f82ed04a6159437988a08247083c075801d16b203a43bc856f0b0e) (ReplayFast.packedGroup 6 0x1ee0ac8ad500ba0c5c535807b06562b6203dc22500f605ea02fc273035633e40d78add15b2017c115823b06560694535423b84ee2b82023c4c1168e08ea006c231073a00341f98aed02b62b54046805d045d0036023813f00be003456e831f09623412144c28915a9023e047805d04ee08ba03dc4d914d601ec115823115ba2b840be815302ba05640b08ad715a62b540468aed01da2b6401381cb008a19c42c882730b4a06c432c8d6b07d22b9408884c70b722b8c2558d2d06961b22195c15302c22b5c5a08aec834b069464440d386561324069432b87d2008419580d381a62b920e9c1d3035a015457780331ace00cc5718d2d15b2074c0e487af06862ba213fc07f15ae09fc0da419b838e2b620bdcaef03aa2b7a020c07f15ae03bc1cd84b1096a12cc5788aef00822b9c0ac8ad502f6066c56e439b82ee01fc56b80ef033a170426180d301a90c5e0e98cf0862b08fc56f419980fe067a082c27715a501fe082807f1b322bba082c1511b0a003c0a98ae1020a035e0e980d6820b116c5698da115d60fbc6d0800f02a632240d5871f0f99003e56d81991b062b6c08281b300fe2bbc259831515d6324c571833105aa0554576839b00ce17cc63c85f1098609e40ce800f185d0c565748adb062a06660cc8ae4858f0dbc1924105847e0b1c56f407f820a2b940a98ae100fe109c56f4105820a2b6c16bc1d703430b5c00d8054820b054c57081a102a62b840c98da1190201645758ae3020a2d84569828104fa1e641a08ae880ff068418b807f1b050e4e0e9823e858f054c6b6419982a62b840a8822d02aa053c5698aed15aa09f404682c70b5631e40cc8ad8858f351465183e915d635dc20641a183b2035e1638ade801700f413e800b192232142df800f0341002e004800b01ad0b5e2628324843312c429641b585922b820cfc2c915ad0106020832d1ac62b8a020ccf1193e33dc571808b05ae01041c98061033e019c2f685ef0bfa1814648835f075213d4292852b15e1067e1ad8c9f071633dc0ec84b100aa1e9c56c8019036e06b456d40f599e22b5a069c1611c5901fe0698adb1b4232045758ae3044606ec56c827901ea05dc0cc807f0b8a17d46a640d38466034c57883110982075c68281ad035e368456e801904aa2b6410c8aeb00a219740ff8ad303860fc43c1840702c23312069c31702a22b4c2138adf036a039c0698adb03ae0c5c0a88ad3084e2b7c0da80e701a62b6c0878aeb073a32045718d4d0be2130c06a82730b45034e112839d1ae612d413c819f0b82171426185f514e2034a213c1d9047d06d66bc8ae3062e2b640da8adb03ae01620dac1b5166a12d42f98c791a950c766a78ade862f360c1f98d848093022402443159b020c5c6c9831d062a0544569815515da11ac6c585ad01ea1864213431d9b020e546cb831c9b33072456c43179b020e546c983171b2f0fc46c14d938be2130c6c5c15502a605445768ae1029e2b4c0468277185d36160aa8aec9b0705445694d8186720cd41968a6b15d6324c57145a38b4601526b9c1b515b135b61638ae09ac7327c678c2cf15bd2d860db8ad8966b12d416a839d063d2b2e5658abf06723042565c32d06662b2a238c47108d62d82547c2ad19e124a649482c111f529d647b82c112490ffe1ff83f90aa51fe63fc82c110091afe35f86bc81ff03fc54780f1166903fe07f8a74999f19fc374471f8c8a333a38dc879199d1a7634e8d630e3e028c38d4d63813e02843f3469d8d3e1a04052869c9ac313241944b3381f603c45994d39828a00d406543a986ea0ea2640c03300a92d1e682821c96830e7c6404715856e34e234bcb41168d0a8e1548159054519fe6e68e2f0e65059e33f816d02ce1c5233fc69702d619fa2d4c8e50582245a07cc579120d03de07c80f70b512b0619c832d158135561a18c1a9a8710b423342bb88a20aea5b5c3ad16d51d662aa875886a3136419f83509a7f15942b94d3988a636d2696cad909362b8a68dc3bf08892a3617f8a8d198d34661e28b80842f085c0ac82a89a2b01cc10e4d139a6635b2397c72f093934460d881da9a1b1454683c47d1a0534062878dd28f871f0c37c44f9846613e267fc1e71abe371c3194c31835605fc1354baf8316357a1fdc3fb19292e7e1dc8b818886056c21e4a97952e0cf45cf4b7f803230c25adc3a30a6d2c7e1a28bd689fb13f40114b1d8a2a071c0e68afb9a7e129250cc15b143112de27084b695f30edc03ac56b01be102a017c02f00e9240e01c83e08c2729dc1d686129203037c08b42a783e2056c15341c183ce24041ae8902827704ec0e781c903822dfa09dc13b036e070c5d7413b971a06ec5c0413985e235d209ac13b027204d457d413b95f204ec5ad4137963a04dc58f4a8181de03ec07e8a8094e7060c0fa45a78b4e329207bc0f702ca03e45394cfb890634b267cc17d035533b60a881468d07099c07b813b0d05316e62d80e499c333843b581670df133860b6816b0d1913b624184ec99b332340ed409181220392668c0df023132fe22e8cd887530e4c1d44cb188a63482654c54f095132664508023014e09b263fc48d0642134a636c0bf18d919162a8854b081113e632284f88947376c2514529844614a2324c64905260a3c42f45958076165263ac39b1a9931ce2eb85f698e3122c6574011873a)) (q (ReplayFast.packedGroup 6 0x2f041038b8c801f08341018b84801b0ce4024400b85ca140a004cce30a050016260852c8007131c265855280030034535807f15ae00045768161036900060068a6b000a2ba401e800315ca000456d83970012039c0298ad9003600cc1928ae309620d0c01f8599038900260068a6b00fe2b5c005800915a5002e5748397001a29ac01e800315ca000456d800f02b22b84116827d001612c41948ce307d22b9c030813e801f000456d800d14d62b640bb8ad515d201fc56b846f072e000c5728279187606dc2d585ad18f2176c0ce84b10652338c1f48ae708661182002cae9000a0e5c07a400595d200f4002800f15ae0144570815d15a603bc0ac8ad500022b6c13c8c3b0b5631e456c8177036e0672005c00115b62ba401e803f045a000c572827d001602041f481b300ad00fe574803d00062b940008adb00c2017403e8ae715aa0b840ab815915a62b8400583e90645003e574803d00022b6c007815102a629ac5698dcf15c100f6044808b00890016258800514d6000c5728ae900022b6c192832919c6006c16c82e307d22b9c1c5805300c233dc07380dd15a61684570815902c22b542228aed086624c2002c4b100062b940008adb000a0c9467182d915ce2b8c0308029037e1652002c00115b608b40cb819515c200f4023805e8007000456d800315a60574570822d15d2054456b808b007e29ac19c8395000a12d410c8af0800b06fc002403f80022b6c01f8ae900062b4c0a88ad701160e540ab8ad500ba0574570822d192216fc2f7804d020e010402982730066316c57183e9065a3172026cae900062b4c0a88ad702be2bb42378aeb009a0cd41f686c701ba2542026caeb000603f4569400395d20e540008adb007e01e456b808b00060fcc576816102b62b8456a808d045a09f402e8c91045e16fc07380ed14d601060008adb00b22b640d98d88800701345708ae900f22b5c1ca808b000629ac0008adb15b206dc13c8040809b2ba403c8ad7072a022c001804c80f32ba41ca800115b6003c0a7815502a629ac56a8aed15c202241f9865e80a30034026c19914d500360008adb009a2b840ae8159007a2b4c56a800d098630ea006c04d15c200f40a98ad7010a000456d8597001901360268ad302a2067a026c0d700022b6c13e822d009a01e456b80850b1101360008adb0b5631e40df800115b609f46c48ad8808f31f4026403d82a6057456b80ed15a500362e18ad8800f060c0fd40018002001c56b807f02a201ec5354007800e00f407d8001801a16940008ae1033e05440828078808b2b5c03f8a6a800300342d28047000e05740ac804515a60234572800101a22bc40698cf4808b05740ac816115a602346b58aec801b001c2c88045001a29aa022c05115b2009c0224047808e29ac139805115b2009c02285910b4a017c047404582f60112047cae104e616940cf807982a2053c5698c9715a9017e0a9815d02b22b5c1448ad2808f001c006c07f062e2b5a003c00702a22b5c004c15d0369001e0288ad3000e2bc4006805f0011003602380670019011e03f8ad719120352006c5a3000e2bc456981a115ca00342588cf280132b4c0288a6b01ae01e4042800915d6066c07984c30b2e0694022400795a601440238007011e03c4535408f95a601fc0778ad6808f006402a8ad314d6023c5358ad302ca03b40048aeb0226011a047c0f100f32b5c0a98ae102aa2bb40a78ad500a201e40038af1073e08c40478087062901e656b815315c2053c0468ad500a228a4515817502fe05f456c8add05560a6434981710f461c4422982b7028216dc2c2820903d2169c2e3400994d6014404280ed00122bc40038ad9004e01142c885a5036a0564069808d01a100265358079034a03b4028805f010a072c0228009019d072e06b803b00a2021402f86710b3a2b54118815915c1066e57583ef01e9015e6bb805480a306cc0cd8ad302be05445768ad700ae072c0d781ab00322b64028810715d608ac0e4846d15e22bbc1cf8c81098a2b8c1128ae48397015c0cd827f15a5071618e8aee833707140cd8056838b06cc0d5801900aa015a0cdc19b096206cc0e284c1098a2bc4572800d00cf039c02c400d99022b8c139807f15ae2ba41ce82d501160cb4006806715c217c40ac8161098602346178aec838b06a457781d3039e2b7a0cdc1b319e5015e0cd8a6a800f06b42608aef186a2b94003805714d60cfc34a405795de015c6b38d2d0d31001e0d580db15a6001c1f980f595da05840aa81b515ad03560e98cf0800f06ac06d8ad315de09cc0d684b101aa16b426185f50b2e03d4535833f0096001c18c40f580fe074c07a404794d62b640138047038a2b840a9815d02b2058456b8ad3011a2bb404283ef008a31f406841c594d6011c0be8add02fe0afc0e28ad7029e2b541558464838b0afc0da404795b2072c0e28aef008e2b7a115c23b01b608ac0d7423b80a200640d6822b8982313207ec15101fa2b5a112c3ed18ea118c31085f081af03ec56b815100f703c45694079873a0e7c1cc8ae515da0fec5734001836600040a9807b15ad00f618b8a6a80032b8406b8ae1036629ac01e805d0002002403c8ad5029e2b5c07680450b221694652403d94d603c45358ae1036a2b5c01e81a5804e2b6201ec15515da0e7c11881b3007a16740bdc08915d1) (q (ReplayFast.packedGroup 6 0x18166bc81e08bfb055c67645f3855a0ad43fd41058a9a154408245f182b239c22f4c29510e5141e159887289f30bd4360446d82ae0a1221dc51d0a2a204a1f2c457089e1d021d8c29510d90a9e11082cf19bd0a862e786350a2a18cc24f81e508f614120f9c58d0a2a13e4299412f855a165207cc1f11cbe011a022c57712ba07cc1dc846d0aea25c407c83b11982332409782a7008a0a8464380350111011602283011a5d0ec62bb895d03e611b44b9857512e203e449e8965074a10ec1f2812b19d20ec41b3825b02aa03ca1f2c93d0aee25740f983b908da15d44b880f9054e1d1440a8065145e01dc693803507c910ee2bb895d03e617cc07c41f38aea25c42bb895d01f210ec242850706ca14240f98cb306060bec1e28023025e3322283c96512e624f41d2843b129a17c421084130d9e25641c2823f0f6a08e4525443b88da15dc4ae80f90bd2141c21d857712ba15d44b885e90a0e17d60ad8cc8854333241b285091aae0a842b0852c8a0f15d44b8857712ba0d9407c812d088110ee2a8843b054911b60b0846c853f141c14f8cc88a0f0d940208507091614b2236c57712ba03e423685f3825a361a236c57712ba15d44b885ef12ca25cc49e83a514be25342f485f10822104c236895914760efc2b18151081117c649e83a514b615d44b884850ae212a22f4c967129a25944b9893d060e0e942f445ef86ca056422045ed852a23122f5c57d08f2263c61c45e985ea294a2edc06f1a5d171e0a7814c8b8b0be41f0413f827e29b22e1c333177112de24084b68b832a1407d8b388b7f193c67742d581e203bc549401185aa00422dbc3ad03bd08be0f3822e8b5f0bcc23e8dc10b5b37a46c845ab8a460c722d3c44f0bd1169628d847d188d168e0778a888b43143429185308b3311f426d849c8b2f00e440c45958aaa3782150c553054229ca18bc317159e312460e459194e6142218bc657062e2b1a2c7c2ff1ad10e162168563070915be0878c8107cd159e28b8d248a8f221c45a4529962e2df40158b528a4b2c545a88b7b00562caa288c7e70fc6107c3f6450f8662355227fcc17183e0cb461344fd847208dc38643c7910213f21e2c3c7078a008a07ecaf301fa2bd41bd8b5689eb1ddc288874e89af15dc2258d0c8993145c1788244898f16cc50843a987521d3c229899081370f1c04d44c3926e25ec179899489670ce4294439d873a1cf2249c45d12b1062e2488493063d03a60748797031606343fa44ab81021a2c05286b688df066c413438d871a35ec1c3446b882a3194639835488cb137423e813883df07bc249893288c70d946554105820a135a207c51515ed0f4e0b4842107a5026609881570132007c192840e88c315546804445852a1a1a21ac3a50a6d0a261db805908560a2418f82d907c110ce43c8023092634f2071c32501c5109e4e9851112fd10761d3871488370bb465944178a2e14544cd440d8a1a144444443fb8cfe333c3af809f11310fce2a7854d01c2026a1f8c3251ab50fb66308989081501fe03f86dd014a1ac21d4c45108b21da21cfc75f08a627121cec2c10e6d0e6e227872a872f113c50a438192fa14344bf433f890a13c4254433d867a1bf42878706867b145428686fa86570cac3ca82950d310cae14b82930d6903361fe815701990c8e4b38a09084a1bfa003c54b0aa2001a18fc0a9016e008a18ec5191b350c662278e46862f0cdc560431586c23462155c42d12010a660808c8a851310ac57c427f8ace31fa13ec4f1114d09de2b58b188493155c68f423b8a1e394a118c4571add08062ba820081d30974074422f8a1e0e02116c2551cd508ae64a838c844b152427f406180c22b2c19e8335065e2af2030c061044a0d241a08ac2844b302c1a78ab880c3018460642198a8e153c0684209936610d20cbc233061d022e23e819709b637a40454203877215b20ffc5630ae507a6227841a83bf155c65c41d3992a0e1a0e5c2b70cb501860308c1a838b210c2238838836f159c20541b58aaa155c4a241a58a5a140a0d0c6c5082e250c36f841d1355044e1ef8112833f158c0ef40c980720f7c63180c8833b35f4143411f823e16bc65f419b902a107c4164199889e107c1798dee832f104c026419585922a2207fc34301fd047608e894b05e225fa0bdc4470832117433441778a1e187a0bac5751b85052626081ae828f0ad4156871c8283155c66d413f957a0ddc55d40fd95e62d3207ac0f501fa1ee2089c0391bf20c32082cca1064503fe1bd849b126903f63db80f505de1eba07acd8f0f6d003600683950bd503ce0a48035028d03b601d81bd0446167206bc65b0a76127204bc0971be1035665a84ac81a700d403940d199420c9a067c2c10492163c16840a3804207d2050c56f093d023e0f8821c811b036c1298dd881170bd46ba408986020f92042c01f0036030a040c0810142028c39840818eba027c44b407f80fa1d5404f888e80fb02840518728801f003c5828aff03fe2c0a03dc45d13e101e603c8b3701e22a4203cc0fb01de2a0a030cacb068a2b1202fc51509b611f4298864f0939017654080fe80b310ac66540578a1a22a2024c253009101461ad838e809b0eb417a845507a1012650c8cbc808f07c428440459a5e0be4011849303e601061b28508807f0304137403d80460ef41d5400f801e) (ReplayFast.packedGroup 6 0x147c4cc481f8a36147440f47a391ae248426d87a2924327fc22e89ec91af283c26d8a08919f232c35348cd8a020baa465c5190a3a1bf2029c053102f00c413840eb81d6250a39ac9bd05de262a36bc2f105e6205a30dc38b0de203f44c544c785e20bcc4bb422f940e131c4908841045e28422d1c61b0b450f4e46683d3119d0d4e0f184c503b50ac602288d711961cd446483530a2e0ac466f435391ae1b5c46540c5862e03141a941bf926e06fa48ec02900190d2648e895106920d3c5ea495195520d04553491d923a2aaa4a4c6fd05e61b9a062c3df018924465fd834517d5142e48883338a160ccc1a28bf292232fa4556833917c91bde6a381a4817f24444c34089817e0222369c6cd0d820e94363450b955e0cb455844cb87460e9c4c9400389160bac00184cb1ac20934539850a87430e8437b83a30da51b5e1d288d08b472a2c2d180ef14fe29f21d0c3a1074e1b5a4a2c3630eb524de49b8aa306922ee249bc34f06822a7a46ec52d0a09228e45188dc926b321c282493398b209c2498ca9917460ce45d0491d963e2f720dfcaa517760d145df41bb923a06ec0df8aaa923b2a940e68bac8b83170413c82751689170659f8bb085ab0b542e045c38b862472352c7070a321a92493c2190c0e129a48ec91d1545124e4ae849312c9247654f832d1541170e2e1834506722eda2e1c5c317790d0e2cf8972862f0d0c18b461b81e2247430d45a38b46186a48ec34506662d5201cc03904e1245e27084e3142d24461ef808985f20222487c52313d901ee03d8a1491ab153c17548d3924e2132414c8d509b6234a0f3c91103ce20a2486c5230ee901ee03d8a0282ef15540bb49099212255c4a4841312c124264848dbd082a278a484cda713810dfe179837f1b8100fe66e83df007d240e66e8763920609c23a5c5570cd618d4179849d0a82342222cc96d1446213c48489a08897114422584590ec51136226844b0e95228618a8878906712742a083d68d03020c10f426f8fce113c3f6426d9b3e327c10f425983da0c7a01fc03f04de28cc18288a083db09640f682a28113022413642b7856e0ad43404769874222223a4c0bd015632d2395cd53136a20ca359c9cd12fa11944a444ab8956020437345a1874e1682344c3a71315199e359872a8b3b086c10f8c3719b112266638489151903563b48748807f199c06a84ad0a9e00fa2cccdff0d110c9e19382e307c102262a88088853b14542cc4007853a001a1d5c3bb07550826223820881af155406b417b8aee05ea01dc03b0b3909de00f827681db021c07640a18a3a02823b2c1d11639128e28684a2801b0ce400640cf855a033a25bc55b096d1a26344816d0ec91cae6d1872a92130e8c61c49038072323a345c2ad0d15200615a82ad100104162a481048e431c840e948e383f60872454c1fb1c791b4617982f10da1229e53a851d0ff1228e17988da911f0bcc1788908910f284c22789d48edf272c2278a0887371dbc5024089849e02b404488a08427084c4438e4b03ce0e6a443c88703ce2434223890e910f26e44e04881856639d243fc2b3056a1f9a433c2b31145218e15986b6841f0acc107485b8566225a41ac2ad0566219a413c2b3115d209600e87988ec3277c229876090331bc422986888edf114c3b748139162113c44a480393aa245c6b2882c8ecf057408c475b914209aa22bc75b089e115c3b3475b937e114c3ad4769888e1d2a3aec7690eba114c4e14769889e115c3b447ff858a05cc0b1412d825a1ffc220855114311ffe09684428ffb0ad415687fe8d2b244447189c71aca20a232bc6570d2a262a3fdc2b7056a1c323f0c87f1122115444147b98b52115446f82c1121502ee3db826f0176025c20247b78aa210123d7c26b04e202ec45047a785660ad43f0442b8aea23f2187c30f043e01a45894351856a0acc3f9434386a234ec55c83431585016621583b70b8a0c7c02c47a393fa11744f44799855a0ad4401476b8a7a0f42393c457089e1daa213c2ad056a1ff2109c213104a112441a440d881a23121c0c3810a2e109a241c4831aa20b6462f412982521c9c2298890833b153c0ce479387861c723bbc47b1bcd1d5637b844f0dcd144e38385130d4d1ad635a898d08aa26fa3a7c57514411d062ba8a248c7728344e7863b133d1cfe26c8cac8913121c24480ac8e771f5422787c48e6f02b442d472985661e4a38fc579122d1c762b58b688e2b0c1465a4711895e0bec65d46fb85fe12ba36fc489063d1b16223844f136d1ad6227845112f51a6622e86988d630b6c18f4699856e32c234ac455137904961df81248d2700dc0a6468b856e1cea33fc3b90aa519c644584511169197e12b80228cbb0ef44a94659855a218a056c0c10159123e24783e307c20be418f448f87760ef418f830107cd11b6247854d091a0c7c1f142a584a611b41524147856e051a1cdc449089e247212bc90307c504a622b839a8127024c09840ad815a008a06cc25701b1026e094809a8caf114422789788577145c15d464f8aea286a1f2c3e50e7e0f9422989428297193c037814a8b8f241c16088d886f7060c0fc43798aaa340a09fc1e5008103f607e80f1027e0de41ba837b14dd052e2e3814a8c9f0f8c1f383bb0616193c01b85c68c9f165c18546219022063c43b461f80a6078230cc23f0435))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe13580a7849e09c408681f480ef1d1c1ce8a7500f216a42e3892912ba155417984d50c6e18b430783d70a7a072a025c4ef06de1844086830703c2233464a8c3d0a0500c65ba82cf17a5009e013804b0b2616ec0c881b902f22ed461b8bc8800709f403b8967049a09f40018077000a33f401880b5027a29d44958147058a09c4135809d014e15442a5824f12860dec0f38a090cb6161430585d90d2a27f420f8d0e80ef000c0028cfd049a00c405a807706de149c13e813d1256051c16285550cd6163407f85c7068609ac40a8b970aa2152c1bd857312e62f2426c896e81ff001467e824d006202d413e8003027a01dc0a3892b0aaa16142ec865b0c1618b4138826b013a152c2b984d901fe0bcc41940b58eae0c543ad407784fa02d44b3824d04fa000c05a8a1d14ea001403b813d1256051c162827104d604342a8854b049e04e41bd84d914120e9c0ef81e78aae29240f389c683bf342c0cdc855143506562498343180d02d613e8003027a051c49585550b0a176432d860b000a09340188077085a1044138826b013a029c05a810d049e250c09c84d901fe1d2c0ef8d0f129d03fe40188e480ef13bc138810d018100c613e824d060e000c5ac87471256051c162800504e209ac05a85510486152c03b837b01fe0dbc2b984d904a20b240188a1d14120e9c5c88bfb16122f14103819a806313644958555032a00c413a865b0cd611bc316858d0d66275c15785a112250b262938343102a2e5c5e48207161d09d60ca841f006324ac2aa866d0c06196c3168a15098e00c458384d517d211841bb899c832b2e4c5858bc7032a2faa128c5c714ea24a42aa8c51006903fe135824f04e2001408680ff03eb15c409cc1b103c103fe1388005021a13bc060c23d03c5000e002800304e209ac05a85510a96153c1284003800a0d2c248802100060dbc49040318992131c26a898c800700141a582c50006006c03b82c904fa093428f8005085a10440a3827104d6027408685510a9609d401880c10aae272a060c7470cb6182c42389670ee61074504403188ce0b1400d8077059209f428f83070e8e051c2aa866b0b1a00c406087a301fe2e52060c0c10aaa19b4315865b0c5a127408e8d8d09ae07d43a58139130107d62498c69127903fe233849b0f462fb2018c46704fa147c00d8077003e008416284ef03c608cc0fa8031126a142c2908973092614d42998b95161a03fc5f64003849a1d1c13e81470b8e29d4453855500060dbc4ae8929006a18dc31a860f0cd615e429e85a90632248a001c00500060d2e138826b014e02d442940318922325417185908007006c002842d04fa229c2e3824d060e051c138826b021a154413a803109de0c5c0f08c9500050b5618a8c98859315e4516873d1216019440242b183ea142213acb8106ce1d6a128c9450b21093605c8004818314ec2a0847d03be2742056c44f0d09025622986f880f3145428d89a6806329d4494895d006a247c3dc8030806b11f424e846505e6223c16088da806318d4672400997f62acc19c8bf4800b00c41388009191e00d4002826b049a093c4714009806209ac2a8824d049e09c400280c1015a00242e2803f80e6238a004c27104d6093c056824d00a60b14128817307be10a40728079012a0b845cf846700121f0c35f8bfd17da0d1455a400984e200fc1ef842904d609340b9825101ca01e404a82e1173e119c2b88008836b114c4c24195840e1b5a098c23d06a61412018c053006101e61628173026100c6135824f047a076c0d884ef03c50026162807901de0b5403d84e314e900160b9800504d609c42a8854b0a9e09340298031191e1d8c481801b006a087410f8009032a0174367817306de0c9404a419581220b1c20240c592222aca004c173018a0e4400441318b8e03bc3674009832a025409884ef097e0022098c131032b0b142e380ef0d821b0c36986c905ea2fa2098c2c502621afc1d08be917fe0d2c5584131858a0b5409880ef832a03ec0778a78832b2cc40788a86826329d4271811d16660652062c233072210c420082c502e6031461b81e109b20ac43a381b5058a142c2e18a7504ea0b245458b7705e2228a062c43108020ff40ab84ef0a02031468d86cf0e8a0a4446883d3119100c6002826b049a1544127827101821cdc46b854b00a60b14128854f02e604c43ff80e508ce01741b785730d7e1f0c2ce803103aa37f434b86ba8fff10141708321034904c61358251049a1544127827101821cdc46b8131085203943ff49778ac6101247cc4e309ba0a4447c495d9252137453a45a38aaa380a04ac2c50a16168c35f403188ce1f0c6014005812a09c4647803118ae09ac127854f00090ac635f895c836b06d414882b092c30a4446c495d8a161b3a282c23d1a2100160fa823d0a0a078c00281da92af2d9c5ba852f16dd1ede13880c104d6152c2a88429080a24bc68b409584e209ac12780ad0f6e09ac138809518ae093c0568951026202443ffc4670ffd1ede135854f0a96154462b87b705c216423dbc26b0a9610a43db495186ce2e7a4a1c3150045135e50489c513f2264c17a84d6926f066c41e47a38f4601ea490c1f511b9235e1b38b8086c70d8c28448558a46285a423c9c91a1e27ea40fc51d10a9206e2bc89248a3f147c28c85170a2a206a28fc81f108e) (ReplayFast.packedGroup 6 0x261c0108d491152028c16280770686009c1798bef1786027626e84e311a6287a03bc2c513b635244c38021115230245f8809d19d602ec03b838681772fc40518bc91a922fe40bc833106b60d842f9897104261d6204ec05305e6137447c86e280a725cc26d882905221b2a025c003130e00e40058d49004222a400489db001a171c53a85550b5224a409e892b05e6257460c84d5038202d462840098016000c01080391a9222a4051800d12560b1426c80530012022417d813d0062012c01c800b1a92000c01088a900120bec09e800d05ba0b64044805309b20b14014809d101a10c40d08c04805324ac1a181c1004e02d43a58411005102d6013844f0b66221a04ec56305b200842b880ba8013000c4c3805309b2002c01080391a9222a4051800d12560b1413e813d00620024025c427143a28244e5844f0cd6259c2c683a7033614c2004c009000601dc01c800b1a920084454805301460dcc16982c500962fc45e18be709ee0e641af85ff0b922e3c0f5823d1795012e02980090072002c6a48003004222a400680a300960b1400188a9101a0b246468130809735244c382c505e6009c03b880d009632341c54009832200e4006800b1a92014c16982c503660d8400483e902c6142c1a18ab717f22fc448e8c00801300e4162800308ce06544c3880d08620684004405389b2000c010800b00723524454800d04fa014c17680890069014e0018039001635242e3827d14ea136401088a9001a261c2d482f3006b16a453a8555125224ac3fc813d09aa18d402980350aaa19ac100880080a704f44958825045e113c3354035889e039a006c0390016000c246810900ee0b641c3400b801a002c09c400d801a02fc001400b800600e4006807705b2261c27784d9058a0b8c005827d04e2203404e8035016a01dc406805304e209f44c380ef12ce03144e584230dfd03be20882bd086210f42008967013a27f44e58d0f0c1a163450b86ff01de051407e861b133216844cb40b58006003416c898709b200e403b84ef001609f405a880d04e2027401a82c500a6008409980f10b3a238c0ea814502860d0c6008ab716ea03ec369414385b20b1402580c5037e009c179841f08462e3c556816f16d903c601a82c5086210040a1834318022adc5a480f10da5050e162804b004e0bcc5f48aad168603c41d040358b52171c35f8423108a00d205ac0030072003403b82d9130e13bc00582e3004207e42b88845000600e413e898709b202d4162898700622b44495827104d6203412181430372109c50e8a090b0a0e9c2ec8bfb083e1a520a1c2c5028e0b240a18442837306e45f88be917d62f9c5e183a1084a13dc21189c0816b211405a41c18f32200429187fc83730bcc44782f10dae0abc4be40b595a224ac3fc82b504a1003613e8003016a00340c8c26b02f3154446a4147858a0d0c0a38c0117e22f244a689671c9e0dd40e08806828f171c0a3400d80720ba4084800305b6261c00682c5101a014c0bc81a1086201842e38343180905e6092836c828f0b1441f85f3068625344b3875917e20bd449c400d80721244281800d0072124408481398006051c0108138801b0b6c1b382e705a6000c2b881470006261c16281b300c2171c0068029901a25dc0d0400d80c22fec5598bf517d600a400683e908ce124c601403594ea16a42e3892900f20bcc705803482c7000c0a3c80d00a504262778dd48073000c3d78039000614ac1728077034a02fe16c898706420dbc40684308037006c30f407785c21eba01fc66b0282342431a83cc807300fc03b800304fa0424293836f017e0e1c01c830d000601dc01f81090a4e13bc2b0838705be1332084c27d021200e4044830d0042007c16f872b056104261c787af01ff1244051836281cf248c16088f280ef09f401f800304d601dc05ac61d060d01de2a8854f00ed024e017810f029901de17587ae807f000c406852d00061ebc02982db09de0c5c4b086ce806315540f3400980c200244998146804f275c6e289d4802315dc4dd400980220cec0048c15066a303a008c01109fd000e62b80028023143c6088337181900261a0832f183900160a98766800709f40028003017209ac127854b04e207f41628cfd01ce09740d98011016a0b5407f803f0a4e024c2b9807700120d0c5cb8027156e04240ec8030801309ac13884d900ee093c162800902c607640fd821a82c701dc48f82c502c624241948333032205e423084150d15058e2a5855102c506464e5841f141105e62aa873908c227346f089d280130024084814783b21f92004c147001101de04e854b0486154453a85a90b8e0bcc03b8163814e051e4978ce3070d029e06e840a812709ac01f80a7000900fe0028cfd002209c4135824f05aa024c162803e81ff001467e80110eb609c4135824f05aa024c1628d49007e14b203bc91f14ea16a42e3892900ee155420f84150ef21a2c6f04077923e29d42d485c71252155423e83d90c1a18d414e807b13e2179430b403f86de042c0818d4302c50046002800304d6093c67e8011007d012e55b8bf1068a3002008c00519fa000c68a827104d615442a5854f01721d6c0258c37013a0b14183807701fe15cc296850306ce0b840088ca703b2087a008c1b300c2051c2338493172a2fdc5f68c0700222eca0a3c0dd07d9)) (q (ReplayFast.packedGroup 6 0x24dc02d80938dd622c203bc55514aa16c43a58d07105501360328109085a069c24b851f000615540268077023a046c26d81ef008a20fc39180eb0cd61634098823303c6024c0f64131886a24f203bc4110aaa0d1c0988077008a20fc0c3866b0cb618d4305862109b605e64a58def10f504c62088497060e09cc098810d005e0e4c0878107165a2c5c5ec8b9d041a14a2026c1a70822125c28f80030aaa13640eb8131023611f40f7883f008a1c8c2d1865b0c1601340c7889902f221aa026c80b101201344034131868e062c194813083171554022883f1a0e204415c88768263125c183855502622114683866b0e9618d444a805b10550426216810906bd061e2aa80450cd618d401f831b08fa251a084c4d900ca062c3a380031856104424b83070a3e15542778211021a16f40878107050208946218e5502b207b408481870b16135468386370af217ec1224211847a076a0f6c1ed008a07be12e843683db046c23e87470aaa19ac2d1863504ea09740c788208317024c2b881e0830f1294318864d0c6e17ec0c3884518a5061e2bc824508b1046e24b84c305ea0b0208bc3650719019608b821100ca045c05b811b04a610bc2b281ed04b20ef433983e082370934032811701aa046c2b281870042034a0c3c0b7063e0d8c0c18d148237062c08d83bb12a210bc37b83e0823702dc18f887903dd045e0c38497085e157c1dd83e70616013c08b81510235070614181c102c2361a0dac3b90bea3302032c065036a084605b842f0aca0abc24788790346036c14341b580ca061e21783e306c6123a06ac42f06dd019624b851f049a000c615842f0aca375c1b784d915920d3405b80a301aa0da41f0854d0aa20ef406881a3044a04040308555008a19ac2e78003030e076c40a81e5046606d4108886b00ca1c921b4c555092e0bb45bf830b08c219cc16f82531242247c4628d07036a212a06ac44b01a90d36217836f1bae136424b851f000630ac2aa8cd70abe0f9c2a6855107760bb45bf830b009e045c0ab8369034a398c495834d06eb11846298d07118a063c425436d88e22e921b3c0b306cd093612680b3092e0d9e217814a86bf08f40ee42eb86be0782126c2eb04990d8e0d1836181b60892175c42f091e068c175435f820e0a02126c0b3092e1bcc2b68b7f077a304c0a7824c86a7155463d434b8df2113c37441b5831e06d415c43458dde111c37c4095812a1a3215ec463118906d61c480ae81ab035415e81b4815f1554057434394021f5a1a0c8990e9621f219dc843089e20b215cc51d05710ce627d88b485bb095416e42a18a420a82096c2610c450076096801c866f1ecc17987c48667183c18c43319902045a071c16101c5098e13188be865f09540f7431781b61efa18ac49d09aa15044bd86b507a10c3669483588287050c011413981b604e414042eb8166036c2f8828085d30acc32c42e781b60a040a9811885cb0954171c1a3130501ae035802285a738dc6db8890815f196c2a185a280d702bc035412d86ca04b2158c2d315ed085e0f88d7f011e0ac4036825b042e11ca14fc06d043d03e628a851d0fe5011e1b2804701f2153414f42e18aee1f4216ec1a30409034e06988e285ab0b3423c42d384be168a164c48b12a50b06178894680731b4401c40cb809e032a06ac44b01a909f600f8792837b06f413e42bd888e1132158c49106c50abe1dd85c485371554397412f8af204ba145c4e30b5d09f61ca84b284f331642b7427591162304232887c84d7309426a8a2084bb0bd4178894c84a30c44203424f898e1cd20fbc1f709e909360578692848b241c48d890b0fde24b2117c567048a148463542138aa61b7c1f142078aea27ba0efc5d703bd01fe1598dba80fb0f646b8807d00fe1a1a0cec54d0339030e1db8ccb04ae021438e80c281270434049420182be361a0fdc87d118222944458c33116907e63a48d9c83ef143428b874c83eb0e0c1d18c4f10e507ae2bc87a483cf08dc3c241df8ed6179a0e5cd050c3107060ab828a837f06a406d8e1c8373144c28686a483431e1c227878081fb03f428b898a8337107c3a541958a3214543c441918e1a114c3c34015876a00520bcc2f50b4905be0b5869882c7138c3a540bf806a02fa0a3c90d0ee1022628c808882870f141b086a08273056471041378aaa1d2c2f386650c9a320c299829b122904d61d186888267057c21f4003993a000a098ca2714a60ce45284109826a04dc00040fd940e146c4c840fb87421b4a078cc771b2903be0ac8161087d039e393839e818b145428e884c817f281c28c883a805300a446740a39cb62e7a04ec1f70545022615a86508097115472440398d8613e436440358a3a14544204031984a1354380402991961454351400d966209e45b2400989c61374381400398ae000c00487ae801700bc5974009804200e4001800b1a92003445480a30012276c09e804b05da022416c82dd006a00c405d8343005201de271805389ba288a018c2c518122f240188a1d122e259a018c2c5006202744a6897300a6136c675896912be2414408824312e900d64948a75006a13742e3404b8072002c0018009001a012c03b40bb8336287203bc2c513b600846a488a9130e028c018813d125601dc2138a1d1412272c22789670bce0e9c20f864d0442066c167853480ef) (q (ReplayFast.packedGroup 6 0x4241b784ef01250046032802f002204e401a8047085a022c02980610a2a061c230818b0b2a065e0988a128317282c4b4874f0335061e28a844f016a283c14e86310c9a14cc0cb872680c310b4045806108c22892030c2dd0eba01bc08d88e280a710b469f82dd01be0752023c065005e004409c80350006014c28a80c503a6061c23080610b2a15dc2bc8045051627644f18047123101864af88b113c20eb420a8c650e961834307853b0a7201820c3c57d141e25944f3829d0c6e183c317847d0aaa0eb420a855b0c7e0f5413088b4818b14542aa844f02621654336865b0c1e18b40628541075a36442718954818b113c18c83d108262552029c02f0272014c51184dd12e5014e0018065002200bc09c8053018a288a0adc3ad0ab60922062c47d12e6231c4f883ad0ab6062c63240538afe15f4227896313ca28344598779075a156c23e84dd09aa056c14d4035800600d4216808b00a603140c38461141e16542bb89f90456284a062c44f08920314318864d03fa0cec31383bf0b5601d450941fd907a27cc18e83bf00ea02d2029c397142a288c40f85551a0e011407588c6806b000c01a8053030e074c28a855503fa341c022828b13cd07f64af88b113c220f40c7837e830f145400181310b2a07f404584e3082218840c341fd8a2a1554098865b0c1619ac31a859518a6364431085410631014e227805303a7136c271895e80a7145402940c58a2a0a742528813031e20f2029c44f0afa1c9c19d8627141e22d44f3801d031e0eb42ad8923048e0d4a01ac00300a615fc28e803501f210ec0628831083e11f426e83ad0ab629dc0c5c60d0c1e018631a818a80a7000c0e980610a7614f40228053093a18dc3078c65063227920e9c57d089e21044b189e5141a22cc3bc84dd075a156c26a818f06a6056e31b82610c1e0f5209cc565034e184407fc4ef01b20784027843918be134c16c81d280b7122c07f8c5e802300bc032805b13ae271409c815b04220e9c0f684610a2a155410580df085a274402f8d0713aa148400881fd1aad08460228595128d056e10882dd085a09f410a83a707ca25046a9872b1a6e056c2cb422b877e01d210ac9d10c4e017c1df8075004d08464a681ed04170e9c4e889b1053a10641058c2c83ab07f403a8551044a0f1c0ea829e80eb037c0fe807519c606920fec49107e104e600189d7138a07b409c889510da1f9c14e83a710a104e609c81ed89b6138c4a34139929a268c416405b80ca00bc4eb851509de18440d385650aaa016c09c894d09c607b431a866b0022174c0fac0470e3d04e607381a700de04e20f6c4971b2211ec0f084d3009e1c8202dc9d709de18440d3800311322534416805b09c607b203bc4ef06de069c03b41ed8c62193431c85d10a2a063c11b831d042a1484031822b09a1016e4a6882d09c6016a01fc03f0a7614f468e831a8317155424e84a10af6097c2a241318a7614f4022831909c616b2075c41f089e01fc26a853d066618da03fc5550282099c01f404d8aaa19b42d18cdf0c56097c1678477188a0fac110402f80ca013401740798c9612da026c1ef129a0bd449e402f892e0194183802f000601e402680eb00fe062c0f184db053a18c43268507059604c20f1c2b310ed062e03f8497060e03ac001818b085a078c0f682b3116907b61d3853e83c7000c6d7811b05d1062e2c18003028a05e4145816113cd05e60018161056622c20b0c583074e34cc20f862905a90516159889880ff125c18380eb000601fc42d88350236219c084c109056621ea08dc42d14f634fc0ea81d7043e24040a28cd08213014c2c1841514ee183431a837f09aa098a075c003034e0dbc277809301d601dc43040eb89c630541d383a30566220a049c1a7000620d403bce1f00e7041c0f0404d892e0194183802f00061554026884500ee10b4045846100e6046c62a866b0cb6165431a86010b1a182c24e80eb08f6150404983d704ce22c420f8876812704244e64073892e0c1c2aa809300e6341a049c63b12d501de24b830700ee046c0498c530116138c2088186823701142658a528127000c2aa866b0cb6165431a860b0126022c2718411128e37bc43b40938aaa196c305866b0b1a180431a859508c2127423d854101d6242408483d704ce024a084c97b045e251a075c49d0a8211ec1e88315128e08bc4e64077892e0c1c0308073808a294c3298a1480c3000c2aa866b0cb618d4305806109aa022c26e841102f101864b589eb18ca273a026c565092e0c1c308836f09de211420881a701b207f42aa827305d60784021804f021a043c08384391c3e3104269816101de0c442f8891f00e619ac29285f900f6124c2718356805f019402684970a3e000c2aa836f00c22114045802f023a07bc022872301d619ac40a858d046e04c2017c08b00062114017834700ed022e26c8d3e80ef09f424b83070a3e000c0c58d3f03aa075c155834919a234e403b808b144e0d3c529408b8aaa19ac6838c530c6a180449b805b041a22140fa88be80c30dbc01780df101e08140b08644805f125c28f80030aaa00bc08e811b09b607bc022883f0e4603ac335858d026208dc40588090116201a017c4970a3e000c1a38d3f092e0c1c00184d903160ca4030802f03b2211403b810914a60cd4528410989b215543358d070c6a) (ReplayFast.packedGroup 6 0xcf436686b70dce1d044a4807e8063012c01e81130022000c01880530126031408d844f0bd1031607981388127063c22781d480a715fc2b28011000610a41db8d170116030c176805301261354318864d018a04240b084510b422692062c18f08a203da029c257055e014c43c82e28063044c08e80110eaa000c03280c509b60044001803105e61ba208ec011000610a468b808b05da1c2c36780318afe00c4318864d00ca1be42d0870882270044001836f08520d2c0b1812501350316361844f0d8d0256372844f0de900f601e800302b500f601e80948143069c08e8157026615942a8898281370a540944095802210c41b7819b027d00f604a804b000600f40b08555030e145408483a7052a230c704403d8006026c01e816081370ee42b2801105ca000c24b836f19ce095c05082f91142125433f403d8006125c008856505ca00f414a809b118902ae0ab82008137114c2b2801105ca000c24b867110fa1ccc45284e300f202ac03281130bfa047201ec3b9031e114422980f7018a014c65b80ab02260be401e88790c8e057c04d411d834e01860308280812b0044001809508620dbc0c4813e812b0044025811d012a1b3c24b8011067a000c2aa84e302f201940ac829d05da050c673417989c6125c008833d0aaa0dbc0a1c4110df21c242ba8175026f0b3c6ee409580221b3c008856505ca000c09b80a100ca056414e82ed012a02ae66983b9196e02ac0a141598c5e189438484b70dd904de27786f908a2114c36c868d034e0ee465b861e823b004438540f7852a2222062c2950e61012e06280110006074c02581a50272061c08480f385e6138c032829d0c6e17ec315816108460e9c227830c80c70a5443d404b83a603142b280110006069c1b784ef091610442148acd04fe133c1ff840107f20b24290824304a60a0415f815902a6018c0ee80f302c6247c119823d018e03dc3028c8d072208740f28137023a00bc0738179075e012a08ec0c7095604745968b250932050209bc11b03aa1454271813683ab0a5444b41d3818a004400181d3034a0194374870b0a2a136c075c6cf0d721be417980ea834b10a41db827d0246095c2198c8704ee06920e9c0110006125c0d3836f09de122c2148acd04fe10041fc82c9050205640a980f3018e18140f08c8d072203ec01c8b7916522c443418b98818b0314008801b033700440018189030e00b40b0418f852a22ca0c5c295117d062637c802d0e15058e14a82d2818b000c09f80c502b7056c084815b00060584001801102b6058c2aa83c90aee061c28a8d5c830f0a54463415b800600440b187c30d9e1be400885550dde1bb4385857702b505e614a887082c70d141e4844702c30a5445a415b883214541d38668827f0044001826882730a5444c411b87621b0a062c0110036000c0da8065018a1b3c084c29510f9039e05e886a818b1374062846505e218dc2fd81fb052a1be461986ec818b1b6414a888a817b0a5436040a1817a114405086f8817b1b64050c2950ce1024e0508451012502862f088b08127221414a86d480cb1c1414a88c0803713bc0d3848b003615a2031c15d00c308940774053855e20dc18080bd07cd00b601682f30189014620a815a809b0eb420a8228806b13743a5402f8a2a058a008c065002200d4176802f0006013417987231aa636ca026c003028900d6008802f00ca000c01a804d085a022c08d805105e60184029859f00c6011428a85550cd607cc4b8406185e60bb40308063889e2592030c0450a2a1554335863500c233bc40a818f10f901862e785151022188411b86ae80a310b404582ed0006018402989c5004e174c28a855500c601443358d0b03e6378a028c051074e354c1f2405188fa058407380510945018e28a8555128e04fc691406185da2714049847d00c620b4030889880c70e9c1c8886d1012018c0c782370141024e0848138809b00d4008802f00ca000c049811b002a0bcc4b2802d92da00b44ac4015938a0bb41b9817913a20134022893f0cfa21b433d8014809b26c41d385550a2a07b40bc89d108fa156c03c817b0a2a22644dd89d503ea01320bcc94d027e11f4223845303da0e9c0bc8753135201bc1c78d2f06b626bc01384a282f301e40b0c4530ebe0dac2ed8886827f07b44a384570d8a0e9c037838f1a5e0d6c4e6802708fe128a08dc01107ba01944eb409380ca004401a85b50006024c1798965008a14542aa844f0cd618d44b68cef185200b626d844f008a14541d6855b005a21f2049c065005e004401a89c50b6a0bb40018093113204e40f6811a827307b428a882b128e22540c78237074e2f8c698409383da042409c893f111a024c4114139823621b4169807918ce231203cc0790b41046e416818f19de18c43268c39074e2532084c1ed0a2a20ac4a388950d8a063c1d38c390c9a18c42e5849f1abe18cc23d813f139900b623e82b0802b136c23e855b0a2a168c016818904be103c1d9801481ff0eb471d85b681270e9c030c18f0b7e30e201ac139005d00460018011006a0d1c6dc811b151d00d6008858300ca00bc0018035008e0514030829d0c6e183c04980ff18ca259207fc2b31139024e14e86370c1e000c0b0809305661baa049c58314ee0f64132886e80c3000c0bc81e2808f15940d380fe806b1604001885b10ce)))) (q (q (ReplayFast.packedGroup 6 0x1fc00e8053001e10b42b285730062136406f803d002a015a01ec01d00a6003c21685650ae6024c018c00909b21f7c06f80090f8e1ed400ac41f05e634cc0f483a70bee116c1288354801f014c0078009002a00c401e808f007a02040318515012a06340e1889d10e6372c1798dc1009a3354306860b118a193431a853301ae14846388df6807b1ca43e087cb0f5a1f5417984e31b821454306860b0c6a035a018c03d00c602b403f804b006102b601e80938526226201ec0090112024c3da87970fbe0bcc27182b30a2a04c401e40938826107c3d5408980121f1a016c1311a1100560298009005a0054044808f852622ca044c0810a2a02540c6889d10e60a2c45840818526224200ac497001213cc029802d00c615942b98411002a00c403fc293118d00c60188057852621f200ac00900a600b400a8293112d0056029814500a60024016894d00c6003c105801503dd00b601687c10fa61f2c3d6828b0fa900b63e387df005a0acc3cb40538aca003c00e842f092e0024020857309e611b40598053016e0ef472a848f01a60f84136865d05b632ac26082e680a706a41b0822c808310bc1f380db066100ae1798d33005500f6684854106f100c61798d33074e00ae2fb876506b1007664e80848023023c040400f993a00c402b801100121594139800f085a15cc00e807f0482068439d87d7089e1ea411b83a7170d007626c8009003a00ac01ac293116900ae00484d9003a014c1208555052600ac5c48a430a2200d415a887b0fe219ac04482a1118900d620f887f1b52225a015c239046a1fca00ec7d7007a22045f1864d0482007401580450f521e4462983cf015d00ae20f87c51bd61e0200ec03d148a2e2401a8c53046e0cda007c241001e15cc00e802b00820a4c1378873112208d46e58b8880830a4c375859b04dd00ae3eb802b089e1ea420c87bc803b1364120801d00a60254020804b85261baa00ec4d9007a012a007c241092e024c05f80950fae003c031829305a61f841378129116621cc448801d046a21940c28cff0a420af204ac09500c60a4c439889d06fe224204ac7ad0f821f2c3ea84e306fd024e20882410056014c031804100ff0a4c19c406389ca139c149887a80a70a4c07c40418526010415a823514860d02020c7e90fce0dfc3f1402b807a2204500855500961ed42718092801f125c279813b1a0a003c27284df09ce25aa007cb8d039a2a746cf8107021a043c57f800f16762c9c0158b62806b00d43bf4011806215940048497085e15cc27980410062125c2b2842f0ae60024279803f0482015c23380110fae0a4c2a388b30fda08dc5c540118062125c2b2842f0ae60024279803f08ce090402b8053088e018c2348b8b0022079c3e7406388ce09045c48ba700f608dc0e240538062125c2b2842f0ae60024279803f08ce090426c805700a6018c14985470021018e01e888105c2314c17683e107ce15441dd81bf063d0046008827906d9014e2338ba700f6124c1d38ba280830edc1168288807f10bc1dc8ce719ae08b43588b808073114c05640358aaa068402987808063018c018803500fe155424b8297005200e436686a70dce1d544a482b5083e00fa01cc49700521b3c2728239092e0e9c57d853700720bcc326869f0c62172c15a8baf093e18cc5f1809508f6079422380410db900d601880630069024e19b803f0f8900d600487d70d361ed401e8555084a00d43c6873b066e1f1415a803e806b10940b684e3074e00d42f585a70f8d00d61d381a11a261e02018c00900c60214018803500ff0a5c37c4035801200c4636824b0aca0a5c367849700520adc27386a9006a19346f5870a806b18c45f1849f088e114c23d867f0d0d00c63eb8c6d0f6a1a6c0b38173084a00d401884e30fbd00d62148b5e80631fec01e869b084a00c422980350e2d00c6212816717c61fc4314885d00fe11d43dd83a708b601ec01887dc810b0214047c29705261ae2042c00901031b6c34d407f99c211e201ac1730482059c51a8b5d006a114c27e40358aaa0aec3f88ddd006a1eec08b87b080c7327402bc00901d1014e179803e80971ed43e6837f0f8d00f628a851d0f1900d62aa86631bba124a008cb8b039a2a6a004c0090022000c01a818710c500d60048035007a012c0298057034e387c0ae8e1280af000c462804b04a616040088db90d72019426d8523059614cc32686310c8209ac02b8d2b05da07941ad838f0552222c095835d0791014e15980088097000c547403d806a00240088003007a094c66181f1003623740258db88037069c1b784ef0036122c1ff8acc8097049c6438069011d00f60018a8f001100d60048003068d00c61b28cc1088215242a881570bde0a12017c08507550026025803d006200bc00880030012014c01a80c5021100d603f818f03aa1d040c58421006a018a029c0030096002401e803108520edc04583e105da11842f64009807a012c018802f0022000c24b833d00a6019400484db01d61ba2004c6cd0dce1c1c004817680a710a40458d1705da1184384402f8022000c1b784110852014c040810909c604e401782f302ee065a040c00300fe1d0403185550cb618b4336860f000607540c7841105e606640a08b0111560494040407f892e0a5445c405380a61b3c37c86e9005e0bcc0984053892e) (q (ReplayFast.packedGroup 6 0xcc309401f89c201e2005c01f0016015c3da400b8016007c03f87de8017007c00a801f00161594020804b088e016c20884190ae613ac01e8ac90092226c14987c880b7012c020805b007b012c227801f0079016e22383a7003e09040058565085e012402d823717b9016e3c282930fd5012e02d8041003e33ec025851900c1012e1208061009613a427087da80970ad411b804b074e292c66f40618f1e0a4c3fa405b8082007c120800b0aca10bc2b984d909d62b24024846700b6146403084190f1e0a4c11c854717bd016e23383a70482016c20c8061187208dc15a858d00c619ac2ac8547149d018e2bb89dc80c31fa4149878280b70e9c1208029068e0a9c2bb8a4d046e20e2024c3b919ce095c17e887904250106004801f007f37d445e403385da1824104401f8016159400f838509e233ec6eb8573082200cc4b28927142a00fc4f38a0f062632b42708527016a308a01fc587138a279c50788b51086155c189855b075a138428c8a59008100ce005801f09e2375c67d83850066113c024803f1299012622789d6807f113c4e889b1195a138403c8886806700cc4b9800b003e13c46eb8033007e011439185650ae6104467d838512da253440a887d12b20eb428c855b008334243bb80fe807f155c2ac886c8067002c00f838509e233ec2b285731bae00cc01f8cad11d100fe01f83510822275c4f888c7144632b42ad8741144a120407f403f8aae156444b4033803e13c40058dd719f60e140198519007e1384427403f8a1a14641d3803f109e20b4474831319360bb4235403f995a20ba019c01f09e2002c6eb804b0016007c1c284f11bae33ec2b28573082200fc02083a71cba00cc27089d113da230411883ad0eea0124656874e80930884334855d02ca116c4d0864713b601aa020c7a718563334024403f88ce00fc2ab85590a8e22542708a68807f0e9c1a3803f09c200ca01fc9ff02f627b2019c3a714c20a9a00fc0091412002c0208611159200243b78009001601042168611159200fc10789671592022c0048a1d001200cc00f805a8067193c115803280b70e9c66f8137083e08dc23740418012002c0318a0900121dbc00489670aca00240208061143a002400f8009041e016c424406189de0dbc0d3807300c1016e1d3803f00b6206c4f48a1704a60c4c0688a5680b719ac2c68a1709c237aa020c009143a0024032803f041e15941d3804109de069c03e851f027a01dc02d407d93d205ec4fe4041803e0102032c41f13590106019820f0cd21e8c02040638012282400580d50012018c223845300ca256c101874280cb114c217807d0772339c032856d0c0e149c1cd87610eda051c610407d888e27f2031c00b085e00242b2896700c60ee412b80a3091e22840d181c080c700240318a1c80cb10bc0da80a280c70e9c0048063083227a2031c00b1bae136421780090052007c020c033041e1ab442440338aee27f2014c4670ab2151c533401f8a322122005c00b0021006e38a81f8801700742788cfb0016005c2548cb5095e00cc0604017802e007c07083c301c61c6a005c01b003a002c2b284f10c85002e2b284f10ae600a40fc830505fe032400580c0803b00242ef401b803633ec00e803982c21be200ec0110036007412984f11cba12a4242809c803b006c2788d3f02e6007421480c70072018c020833f02da06e2020cb230e7e23a201ccce1003613c469f801d085200e40638411185605cc2b28041019a34d422d84750c56019433683fb1461019651f873f004d010600d84f11a7e00742148411185605cc2b2833f004e010425440278a4e155c0138a408083247c01c866d04423484307845b013200e406383f3095e1c4417680fb00fa04e200ec01b09e234fc615801d008210c2031c69d0a3212aa020c4f1169600a42428041103a0bfc078858e803b13c469f801d086100e604d803880a71564333401d89e234fc2088029090a24ac020801d1cc2111c2298444803b33842338173003a15642a38a3c803b348400e807a8083153405580ef15f900a62788d3f0082129a00ec2bb1bba1bec073401b9856159400480290656020402981a7003a094c70f801b04a60b940ab8e62803b0024195836f08220204031859910360074214803f00c90076004881b06560dbc208808100c616640b980a108ce007451e8d20810322bc14a86f080a7002403180290b3230ac0b9808100a6021401f80c70dc228c4191806581121cb445d841d10e9014e129800900c616640b9856501a2023c032805280c7114c031872c80a70024029406594720114032831313d1023e2ac8a37116e227c189887481130a5437e8ddd0d91021621480c28103002404080298baa00a2040c0091036166461588bd0ab2018c029c32300a5018e14a881880a728746ee8966809b15643ca404b8aae156444c40418aca0c141ed82fd127500fe2ab8559112500762a387c30ee6027c3b98925141227f437f89e902d2047a007c2ed1a5d002664e801d001e113c0048093001e113c04440098aca012c2b98009001e021424b804d0082003c0048497052600fc730404d88a6111c026804181660102026c713007f00fc279404b8012003c042844f085e00f60498a00801f3274007403188261f1a007c00f003b002400ac0350fad003e2b2801d001e10b42b980530062) (ReplayFast.packedGroup 6 0x17606e8b4e80b7016c02e401b86aa006a032c3130035018e20c801a80c3107c00d404d887e013202ec4410099016e1b2804c800b000c002401d82fa007201fc019007d01660008e6c805f0e9c00d4021804200ba02bc8bd00061f62029c415003501465e582cf16d9013e00488f0807f00fc35c404989c6006a01dc3a3003500e6179801a803f1564531801f116900de5238a65096a295a01ac04901d900ae024803a803f006c627876880130a3c00d8009001f000447f400980020a4c0048051001d002600780010012007c20f88f2803f00044724009806a009c00088e5052613a400f80090002237a004c4e9036600041d1851705de00dc11c802b0012239c5c1864c806f0004216804e8057145c0158036806b009c14984e9000200d442c83a7083e007c42b80370a2e0bbc015c64d0caa00e431582cd13e9007e00f80010056014605c885e80570004479800111ca00ac47b401f8002007c244885e803f06cc000801f085a217c027c00504e1007e67d800111d60004472804f0626007a027c00111f5007e00088f300020e9c235841b003d00ae1d384e9083e00aa026c00111de013414787d0809b000c45680011c010126024804d0cee000c1478674809b0a34024404b89c2006a024c0010cf100661488018803f23fc47588f3003e23f2023c2d91a81005e67d8016808b086c03840438aaa0132020c3b7080900fe146800e806f08e401b403d8002192201cc55703bd00de28b843480670abc32f402f80b200ba00cc001052a0a5c00c885e801f003c000829510be003c14b80010033000c3d0400f80021af2002cc57001e001400c88f1176200dc5598039006608fc5e74039801e08fc3f240378032003c00282990b82019c34880b1001e001462b801911e200dc559866f05322dc42e0870f02d61e7a01bc00f000a315c00c88f1176208fc5e787e50067021c11181510b122d1200cc00f000a08fc0dd866f0fc9003e1628c570c91001600781ab0016006402a8004801f30c411f800f19f200dc476821b006500de00788f1035633e452e40338ef60a343be400f847e003c01b80390392070c5f082d717b6006c5ee832d190200ca01cccf91712073c5d4814917562e246cf821f13ee2e8c297828f0fed00de55581c31531003e02181c703a206bc5d484c5001e006a019c033157e071c5cd40339736070c1c98bd68017315c162400582ba054c002805d06e2002a014c00111c20a34147889100061f02013c02700520a3419c40298006009c1478342804f0004472844f11e5008e2938c3711b900760bf82a28037006c43e8001051a236200dc00111b2000c14787b4802f0edc21485631a2e0bf41928404801f24c454b834f066a2a52005c6ab051e1a3a004c4e916b5001e2aa8374800332740038cfb000208fc0058007002e003c2b28573085e0c3c0044017801e000400b800b001215c411f821f00d20c5a00bc00f001600040e580db050100260038cfb0012095400580010aca072c4c14009800e33ec00085650012001c00b819d09590026004800b000208fc340401781b6003a004c00b0002001c0078565002e006c17b8008803701b41c8401785f60c0c004400f80020042004c023035a0362003c001001200fa000c00f000e0e14005800f000e005c276856b09e2377c19f8e5d095232a42b982ed090e104421480c9061200dc4718001029a053c7394001807205cc6dc801d070210340fb80a50002006c6708b20803703ec1be801b01ed007601381730e8e00740148ce1147500a66708220804f05cc0298026803b1d1c07d801b09561d040a081d48037313c1d283a70179005e007800709da13c400b8710800f002c007801d085a184469f801b02e20b7406f8cd1022a013c0ec81d7012e086c102880f00ea001a00dc611159210b413e801b02aa0f0200dc0df19a2032c08a400f8016003c276801b0aca13c46ef833f1cba12a46eb857300522c4c01b808d11c500a6208847b05da1c4406c819300522854463874113ae27c44b98a23089e0c4c028855b0c26091c22d807b1c0e24b2014c02913ce256445289b113da081c4f7844f09c20e9c2ac82b30a1a243c685402980520eb40198a0f11821d3c510844f0566143468440338052155c2ad803d0c7a00cc270804512ca25c443e82b3089e14345b5403d875a155c2eb8a7707aa15f409683388067156c25c84bb0626167a014c9c513a2275400f894c801f002450e8029001e00244f4800912ce04d41838657007a209c07e898b137a093c20a83ad006500f60048967026a0c1c32b8419139622f44cd8417075a0acc177803394a61572014c00f0036002c21780290166052a014c009014627a450e802912ce106450440298052105c5048773007a27f2007c009143a00244f480091412002c020800900360d9c023806f12ce01941d38a1713961dbc270801f062600cc50d846b001e27f2020c00900822874004896714121dcc4f488bd13960e9c11840418aca0024005801b085e022c2478363065e060c10d8233143a00245048773117a0acc4b38a1b08a615640ba401b803a01242b284f11bbe01042548ca90ae6153406484310242006a024c049003a002c2b28ddf067e0b9404188e305860a92024c01d008315942788ddf0ae60bfc218403d8aee05ba019c45d075e156c1fa83130c2a))) (q (ReplayFast.packedGroup 5 0xfa40078001003e23ea002c3cb004e014c00088fb11ee00e400240218002004c475800f0566155c1e580170002067c2168385004e136400888f700c2145452d82a6803f019400a804b003b30741768219094d006e162801d036100660318010802f000c01f4013800600f2008c00300b222d2006c0070c0e0c9a005c00300021732002ca770c1a17e431a829d002200bc50440038002000c00487d70012000c0028007001601843e3400b8012000c00280190d3610b43ef8c57058a005c0178bfa800b002c00681510036008405c8009002e000c3ef823f0a5a255c4068271020600ec00980048037008c01080b9001a055c0048017000612c400d815f02a208fc014802b006216e41838025003e2ecc55a8bd117ee06f45fe4031802e0142015c56109d6120c6ac4029801a05440af8021004602e40ab82ed1ab2000c11f800901ea1e2c00f802580b60134295810480430084006c0230019004e3e580530051003602080430006005c01980090d3602e4013800d167a00c46378b1b1662002434d87a10f4a1f343e3827b08260eb45a2810f14f20094015801307ed00ae156845f006a0b4406785e3044e18ac625802a8063010c00680171662000c00480330d3602e4085800500621f32021c00900061f5a006c00d00830594001800900661a6c00d811101621f5c01dc00302d61c62006c00300121e8401d8003001200cc34d80170b82003408582708077000c00480330d3602e400b803b001a000c00480330d3602e401d81550d2e0fbc3de80610f9500ee3ce879f08261e6a019c00900060a443d04023800630c2010c0e501222dca00fc0030f9a000c22e87d68037000c40b8054802f315c0008003009d005653b8c7300230194025801a800f048c00b85630852010468b8047000e1edc0088429055e158c1638040800f0edc214801500860edc2b18007002a0354190831f016e15b40c1823f008a087a00ac3b70ada1edc2b18429002a008402e4015876e005c2b184291a2e011c0534007816e0edc2b687b7002e158c2148001002a15cc30884d91a2e0bb411e8033008e0c2c72c840b05be04040ed80230a0630ac09e80670ea2001c05d864f003e342c017803b131500ce11e8429076e1edc2b180150c2202a42b68021169e00cc080818103b5001e00388c3051a10aa033c51f18560ea43a0800711ea22ea00ac241085207fc05b8055076e158c214801501ba102200ac429002e0edc2798015008703740db401588b610a400b80090f6e0edc2b687df032a13cc68b8043185602dc000840305b212f408c825b02ca19840a981eb11e2005401785dd179a2c245c8820d0321) (q (ReplayFast.packedGroup 3 0x1c21780d511d6003447d800980ca006460d40058796009c002800900060a343cb8003000a0a3400b83cb0012231c007836f0c2213bc20888a5116a0eb400a80570072012400f8c1504760d1c5478307042e231200accfb001f000c002828d118e005c00488c10096003c02b838509e222940298065003a0052007c0010006001414688c71182012c01c851508fa0a74097805f0c6221a429085230c9a231461c85370fea0b2c6578c3f06f21244192801b006d0016001800110be000c01e8021075a003c15983cb0002014c00280270022007c67d88f6803f00e428a802c800b00841e5800f004e0014278802100a6) (ReplayFast.packedGroup 1 0xa000c0008011005e231c14688fe800b0014005801700260354217800d000e003c1468003114a0024460400f8026001400b80010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20670 : (runProg 6 (evenMask 217) (s20670,get4 s20670 0) p20670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h63 h64 h79 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have good : Claims4 f s20670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5231,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1078,(R (R Z5834 u63 63) u127 127),Z1078,Z1078⟩,⟨Z2224,(R Z7790 u104 104),Z2224,Z2224⟩,Z3675⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5365,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1388 u92 92),Z6760,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z2518 57),Z4734⟩,⟨⟨Z574,(R Z5521 u100 100),Z574,Z574⟩,⟨Z1756,Z6978,Z1756,Z1756⟩,Z2764,Z4894⟩,⟨⟨(R u65 Z853 65),(R (R Z5716 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,(R Z7499 u82 82),Z1949,Z1949⟩,(R u62 Z3192 62),Z5063⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5267 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,Z7829,Z2255,Z2255⟩,Z3754⟩,⟨⟨Z453,Z5386,Z453,Z453⟩,⟨Z1490,Z6811,Z1490,Z1490⟩,Z2584,(R Z4777 u112 112)⟩,⟨⟨(R u79 Z626 79),(R (R Z5569 u112 112) u120 120),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1805,(R Z7077 u104 104),Z1805,Z1805⟩,Z2825,Z4932⟩,⟨⟨Z943,(R (R Z5746 u63 63) u127 127),Z943,Z943⟩,⟨Z2041,(R Z7548 u82 82),Z2041,Z2041⟩,Z3386,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5295 u112 112) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),Z6345,(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,(R (R Z2345 u110 110) u125 125),Z3803⟩,⟨⟨Z486,(R (R Z5411 u63 63) u127 127),Z486,Z486⟩,⟨(R u32 Z1554 32),Z6861,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2646,(R Z4838 u100 100)⟩,⟨⟨Z678,(R Z5664 u100 100),Z678,Z678⟩,⟨Z1829,Z7224,Z1829,Z1829⟩,(R u57 Z2945 57),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u28 Z979 28),(R Z5770 u112 112),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2123 121),Z7641,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3503,(R Z5150 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5328 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1291 28),(R Z6683 u104 104),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2423 u15 15),Z3866⟩,⟨⟨Z535,(R Z5466 u112 112),Z535,Z535⟩,⟨(R u65 Z1698 65),Z6892,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2672,Z4862⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5689 u100 100) u112 112),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1902,(R Z7408 u82 82),Z1902,Z1902⟩,(R u124 (R u121 Z3046 121) 124),Z5023⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z5797 u112 112),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7728,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3616,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5248 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1083,(R (R (R Z5842 u63 63) u112 112) u127 127),Z1083,Z1083⟩,⟨Z2238,Z7796,Z2238,Z2238⟩,Z3708⟩,⟨⟨(R u7 Z341 7),(R Z5370 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1392 u92 92),Z6785,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2542 121),Z4745⟩,⟨⟨Z583,Z5532,Z583,Z583⟩,⟨(R Z1760 u100 100),(R Z7004 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨Z873,(R (R Z5731 u63 63) u127 127),Z873,Z873⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7518 u82 82),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3318,Z5067⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5271,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z6029,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u124 Z2271 124),(R Z7846 u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3759⟩,⟨⟨Z470,Z5393,Z470,Z470⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6834 u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z632,(R (R Z5580 u63 63) u127 127),Z632,Z632⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z7147 u104 104),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R (R (R Z2874 u87 87) u103 103) u120 120),Z4944⟩,⟨⟨Z958,Z5753,Z958,Z958⟩,⟨Z2053,(R Z7562 u82 82),Z2053,Z2053⟩,Z3427,(R Z5128 u100 100)⟩⟩,⟨⟨⟨Z164,(R (R Z5302 u63 63) u127 127),Z164,Z164⟩,⟨(R u57 Z1248 57),Z6457,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2354 62),Z3823⟩,⟨⟨Z490,(R Z5419 u100 100),Z490,Z490⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6869 u104 104),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2658,(R Z4843 u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5668 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1833,Z7264,Z1833,Z1833⟩,(R u121 Z2956 121),Z5004⟩,⟨⟨(R u28 Z985 28),(R Z5776 u120 120),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2131,Z7659,Z2131,Z2131⟩,Z3524,Z5157⟩⟩,⟨⟨⟨Z290,(R (R Z5339 u63 63) u127 127),Z290,Z290⟩,⟨Z1313,Z6701,Z1313,Z1313⟩,Z2455,Z3875⟩,⟨⟨Z547,Z5477,Z547,Z547⟩,⟨(R u65 Z1704 65),(R Z6896 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2685,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z771,(R Z5698 u100 100),Z771,Z771⟩,⟨(R (R Z1919 u69 69) u103 103),Z7440,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z3059 121),(R (R Z5039 u112 112) u120 120)⟩,⟨⟨Z1044,(R (R Z5806 u63 63) u127 127),Z1044,Z1044⟩,⟨Z2189,(R Z7771 u104 104),Z2189,Z2189⟩,Z3632,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5253 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,(R (R Z5847 u112 112) u120 120),Z1100,Z1100⟩,⟨Z2242,(R Z7808 u104 104),Z2242,Z2242⟩,Z3715⟩,⟨⟨(R u65 Z415 65),(R Z5375 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6790,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u121 Z2550 121),Z4753⟩,⟨⟨(R Z593 u92 92),Z5545,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1765,(R Z7011 u104 104),Z1765,Z1765⟩,(R u62 Z2780 62),Z4907⟩,⟨⟨Z885,(R (R Z5735 u112 112) u120 120),Z885,Z885⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z7534 u82 82) u104 104),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3351,(R Z5076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5282 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),Z6111,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2290 u100 100) u112 112),Z3776⟩,⟨⟨Z478,(R Z5398 u112 112),Z478,Z478⟩,⟨(R u62 Z1510 62),(R Z6851 u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2613,Z4791⟩,⟨⟨(R Z650 u69 69),(R Z5655 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1821,Z7193,Z1821,Z1821⟩,(R Z2899 u64 64),(R Z4949 u120 120)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5760 u63 63) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2095 57),Z7601,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3454,(R Z5134 u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z5307 u120 120),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u121 Z1271 121),Z6603,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 Z2362 62),Z3829⟩,⟨⟨(R Z515 u15 15),(R (R Z5447 u100 100) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6879,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2662,Z4849⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5673 u100 100) u112 112),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1837,Z7269,Z1837,Z1837⟩,(R u121 Z2963 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u28 Z990 28),(R (R Z5782 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2157,Z7702,Z2157,Z2157⟩,Z3534,(R (R Z5171 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5355 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z6726 u104 104),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,Z2472,Z3879⟩,⟨⟨(R u28 Z554 28),(R (R Z5491 u112 112) u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1724,Z6900,Z1724,Z1724⟩,(R u124 Z2707 124),(R Z4883 u112 112)⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7457,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u128 (R u124 Z3114 124) 128),(R Z5044 u120 120)⟩,⟨⟨Z1058,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1058,Z1058⟩,⟨Z2198,Z7775,Z2198,Z2198⟩,Z3647,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5261 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5857 u120 120),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2247,Z7817,Z2247,Z2247⟩,Z3732⟩,⟨⟨(R u65 Z431 65),(R (R Z5381 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z6802 u82 82),Z1461,Z1461⟩,Z2573,Z4762⟩,⟨⟨(R Z597 u92 92),(R Z5552 u112 112),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1788,Z7038,Z1788,Z1788⟩,(R u62 Z2787 62),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z938,(R Z5740 u120 120),Z938,Z938⟩,⟨(R u7 Z1993 7),(R (R Z7541 u82 82) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357,(R Z5090 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5291 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1200 32),Z6323,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2320,Z3783⟩,⟨⟨Z482,Z5404,Z482,Z482⟩,⟨(R u62 Z1518 62),Z6856,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2635,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z657,(R Z5659 u100 100),Z657,Z657⟩,⟨Z1825,Z7200,Z1825,Z1825⟩,(R u57 Z2938 57),Z4969⟩,⟨⟨Z973,Z5764,Z973,Z973⟩,⟨(R u121 Z2115 121),(R Z7607 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471,Z5142⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z5317,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1279 121),Z6647,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2368 62),Z3835⟩,⟨⟨Z522,(R (R (R Z5453 u63 63) u100 100) u127 127),Z522,Z522⟩,⟨(R u65 Z1689 65),(R Z6887 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2666,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1844,(R Z7284 u104 104),Z1844,Z1844⟩,(R u62 (R u57 Z2972 57) 62),Z5015⟩,⟨⟨Z1015,(R Z5789 u112 112),Z1015,Z1015⟩,⟨Z2162,Z7710,Z2162,Z2162⟩,Z3596,(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5359 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1349 28),Z6755,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2480 u64 64),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u28 Z560 28),(R Z5500 u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1743,Z6924,Z1743,Z1743⟩,Z2740,(R (R (R Z4888 u63 63) u112 112) u127 127)⟩,⟨⟨(R u1 Z817 1),Z5711,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R Z7463 u104 104),Z1931,Z1931⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R Z1074 u69 69),(R (R (R Z5822 u63 63) u112 112) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2217,Z7781,Z2217,Z2217⟩,Z3656,(R (R Z5221 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5232 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R (R (R Z5836 u63 63) u120 120) u127 127),Z1079,Z1079⟩,⟨Z2233,Z7791,Z2233,Z2233⟩,Z3677⟩,⟨⟨(R u7 Z336 7),(R Z5366 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u92 92),Z6761,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 Z2535 121),Z4735⟩,⟨⟨Z576,(R Z5524 u100 100),Z576,Z576⟩,⟨Z1757,Z6980,Z1757,Z1757⟩,(R (R Z2766 u118 118) u125 125),(R Z4895 u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z5724 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1950,(R Z7508 u82 82),Z1950,Z1950⟩,(R u62 Z3193 62),Z5064⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5268,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1135 7),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2257,Z7832,Z2257,Z2257⟩,Z3756⟩,⟨⟨Z456,(R Z5387 u120 120),Z456,Z456⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6813 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2585,Z4778⟩,⟨⟨(R u79 Z628 79),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z7080,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2826,Z4933⟩,⟨⟨Z945,(R Z5747 u120 120),Z945,Z945⟩,⟨Z2042,(R (R Z7557 u82 82) u104 104),Z2042,Z2042⟩,Z3388,(R Z5108 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5297 u63 63) u112 112) u127 127),Z141,Z141⟩,⟨Z1235,(R Z6359 u82 82),Z1235,Z1235⟩,(R (R Z2346 u110 110) u125 125),Z3805⟩,⟨⟨Z487,(R Z5412 u120 120),Z487,Z487⟩,⟨(R u79 Z1591 79),(R Z6864 u104 104),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2647,(R Z4839 u100 100)⟩,⟨⟨Z683,(R (R Z5665 u100 100) u112 112),Z683,Z683⟩,⟨Z1830,Z7257,Z1830,Z1830⟩,(R u57 Z2946 57),(R Z4996 u100 100)⟩,⟨⟨(R u28 Z981 28),(R (R Z5771 u112 112) u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2125 121),Z7652,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3505,Z5151⟩⟩,⟨⟨⟨Z247,Z5330,Z247,Z247⟩,⟨(R u28 Z1299 28),(R Z6685 u104 104),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R Z2426 u15 15) u63 63),Z3868⟩,⟨⟨(R u79 Z538 79),Z5467,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u65 Z1700 65),Z6893,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2678,Z4863⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1903,(R Z7409 u82 82),Z1903,Z1903⟩,(R u124 (R u121 Z3047 121) 124),(R Z5029 u112 112)⟩,⟨⟨(R (R Z1022 u82 82) u92 92),(R Z5798 u112 112),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7729,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3618,(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5249 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,(R Z5843 u112 112),Z1087,Z1087⟩,⟨Z2239,(R Z7798 u104 104),Z2239,Z2239⟩,Z3710⟩,⟨⟨(R u7 Z343 7),(R (R Z5372 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,Z6786,Z1393,Z1393⟩,(R u121 Z2544 121),(R Z4748 u120 120)⟩,⟨⟨Z585,(R (R Z5541 u63 63) u127 127),Z585,Z585⟩,⟨(R Z1761 u100 100),Z7005,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2771 u125 125),(R (R (R Z4902 u63 63) u120 120) u127 127)⟩,⟨⟨Z877,(R Z5732 u112 112),Z877,Z877⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7519 u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3326,Z5069⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5272,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z6031,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2272,Z7850,Z2272,Z2272⟩,Z3762⟩,⟨⟨Z473,(R Z5394 u120 120),Z473,Z473⟩,⟨(R Z1499 u125 125),Z6835,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2610 u82 82) u122 122),Z4784⟩,⟨⟨Z635,(R (R Z5583 u63 63) u127 127),Z635,Z635⟩,⟨(R (R Z1817 u67 67) u103 103),Z7149,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R Z4945 u112 112)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5754 u112 112),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2083,(R Z7563 u82 82),Z2083,Z2083⟩,Z3428,(R Z5129 u100 100)⟩⟩,⟨⟨⟨Z165,Z5303,Z165,Z165⟩,⟨(R u121 Z1265 121),(R Z6515 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 Z2356 62),Z3826⟩,⟨⟨Z491,(R Z5443 u100 100),Z491,Z491⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z6874 u104 104),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2659,(R Z4844 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5669 u100 100) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1834,Z7265,Z1834,Z1834⟩,(R u121 Z2957 121),(R Z5005 u112 112)⟩,⟨⟨Z986,(R (R Z5778 u63 63) u127 127),Z986,Z986⟩,⟨Z2136,Z7697,Z2136,Z2136⟩,Z3528,(R Z5158 u112 112)⟩⟩,⟨⟨⟨Z291,(R Z5352 u100 100),Z291,Z291⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z6713,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,Z2459,Z3876⟩,⟨⟨(R u28 Z549 28),(R (R Z5480 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1706,Z6897,Z1706,Z1706⟩,(R u124 Z2694 124),(R Z4869 u112 112)⟩,⟨⟨(R u32 Z774 32),(R (R Z5699 u100 100) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7441,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u121 Z3060 121),(R (R (R Z5041 u63 63) u112 112) u127 127)⟩,⟨⟨Z1046,(R Z5808 u120 120),Z1046,Z1046⟩,⟨Z2190,Z7772,Z2190,Z2190⟩,Z3642,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5255 u100 100) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1101,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1101,Z1101⟩,⟨Z2243,(R Z7809 u104 104),Z2243,Z2243⟩,Z3716⟩,⟨⟨(R u65 Z418 65),Z5376,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6791,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u121 Z2551 121),Z4754⟩,⟨⟨Z594,Z5546,Z594,Z594⟩,⟨Z1773,Z7012,Z1773,Z1773⟩,(R u62 Z2781 62),Z4913⟩,⟨⟨Z917,(R (R (R Z5737 u63 63) u112 112) u127 127),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z7535 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352,(R Z5081 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5284 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R Z6151 u104 104),Z1182,Z1182⟩,Z2310,Z3778⟩,⟨⟨Z479,(R (R Z5400 u112 112) u120 120),Z479,Z479⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6852,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,Z2623,(R Z4792 u112 112)⟩,⟨⟨Z652,(R (R Z5656 u100 100) u112 112),Z652,Z652⟩,⟨Z1822,Z7194,Z1822,Z1822⟩,(R Z2900 u64 64),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z970,(R Z5761 u112 112),Z970,Z970⟩,⟨(R u57 Z2097 57),Z7602,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3455,(R (R Z5135 u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5309 u63 63) u127 127),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1274 121),(R Z6611 u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2364 62),Z3830⟩,⟨⟨Z517,(R Z5448 u100 100),Z517,Z517⟩,⟨Z1659,Z6884,Z1659,Z1659⟩,Z2663,(R Z4852 u112 112)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5674 u100 100),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1838,Z7270,Z1838,Z1838⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5012⟩,⟨⟨Z1002,(R Z5783 u120 120),Z1002,Z1002⟩,⟨Z2159,Z7704,Z2159,Z2159⟩,Z3566,(R Z5173 u112 112)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5356 u100 100) u112 112),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1341,Z6731,Z1341,Z1341⟩,(R Z2475 u64 64),Z3881⟩,⟨⟨Z555,(R (R (R Z5493 u63 63) u112 112) u127 127),Z555,Z555⟩,⟨Z1726,Z6909,Z1726,Z1726⟩,(R (R Z2715 u100 100) u120 120),(R Z4884 u112 112)⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1924,Z7458,Z1924,Z1924⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1067,(R Z5818 u112 112),Z1067,Z1067⟩,⟨Z2207,(R Z7777 u104 104),Z2207,Z2207⟩,Z3649,(R Z5205 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5859 u63 63) u127 127),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2249,(R Z7823 u104 104),Z2249,Z2249⟩,Z3733⟩,⟨⟨Z436,Z5382,Z436,Z436⟩,⟨Z1469,(R Z6803 u82 82),Z1469,Z1469⟩,Z2576,(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R Z598 u92 92),(R (R Z5558 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1789,Z7044,Z1789,Z1789⟩,(R u62 Z2789 62),Z4921⟩,⟨⟨Z940,(R (R Z5742 u63 63) u127 127),Z940,Z940⟩,⟨(R u7 Z1995 7),(R Z7542 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3372,Z5092⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5292 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u87 87) u120 120),(R Z6331 u104 104),(R (R (R Z1231 u72 72) u87 87) u120 120),(R (R (R Z1231 u72 72) u87 87) u120 120)⟩,Z2334,Z3784⟩,⟨⟨Z483,(R Z5405 u120 120),Z483,Z483⟩,⟨(R u62 Z1519 62),Z6857,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2637,(R Z4806 u112 112)⟩,⟨⟨Z663,(R (R Z5660 u100 100) u120 120),Z663,Z663⟩,⟨Z1826,(R Z7213 u82 82),Z1826,Z1826⟩,(R u57 Z2942 57),Z4970⟩,⟨⟨(R u28 Z975 28),(R (R Z5767 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2117 121),Z7608,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3489,(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5320 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6675 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,Z3840⟩,⟨⟨(R u79 Z525 79),Z5454,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2667,Z4859⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5681 u100 100),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1871,Z7299,Z1871,Z1871⟩,(R u57 Z3032 57),Z5016⟩,⟨⟨(R (R Z1017 u82 82) u92 92),(R Z5793 u120 120),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z2164,Z7714,Z2164,Z2164⟩,Z3613,(R (R Z5186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5360 u100 100) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1350 28),Z6756,(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2507,(R Z4473 u100 100)⟩,⟨⟨(R u28 Z563 28),(R (R Z5502 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1744,Z6938,Z1744,Z1744⟩,Z2741,Z4890⟩,⟨⟨(R u1 Z823 1),Z5712,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z7465,Z1937,Z1937⟩,(R u62 Z3181 62),Z5057⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5825 u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2220,(R Z7787 u104 104),Z2220,Z2220⟩,Z3658,(R Z5223 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5234 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1081,(R Z5839 u112 112),Z1081,Z1081⟩,⟨Z2236,Z7793,Z2236,Z2236⟩,Z3691⟩,⟨⟨(R u7 Z339 7),Z5368,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1390 u92 92),Z6762,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u121 Z2538 121),Z4741⟩,⟨⟨Z577,(R Z5527 u100 100),Z577,Z577⟩,⟨Z1758,Z6990,Z1758,Z1758⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5725 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z7510 u82 82),Z1957,Z1957⟩,(R (R u62 Z3194 62) u64 64),Z5065⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5269,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,(R Z7843 u104 104),Z2260,Z2260⟩,Z3757⟩,⟨⟨Z459,(R (R Z5389 u63 63) u127 127),Z459,Z459⟩,⟨(R (R Z1496 u94 94) u125 125),Z6814,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2586,Z4780⟩,⟨⟨(R u79 Z629 79),(R (R Z5576 u63 63) u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7087 u82 82),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2829,(R Z4940 u100 100)⟩,⟨⟨Z947,(R (R Z5749 u63 63) u127 127),Z947,Z947⟩,⟨Z2044,(R (R Z7558 u82 82) u104 104),Z2044,Z2044⟩,Z3422,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,Z5299,Z162,Z162⟩,⟨(R u57 Z1239 57),(R Z6387 u82 82),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2347 u125 125),Z3806⟩,⟨⟨Z488,(R (R Z5414 u63 63) u127 127),Z488,Z488⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6865,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,Z2649,(R Z4840 u100 100)⟩,⟨⟨Z689,(R Z5666 u100 100),Z689,Z689⟩,⟨Z1831,Z7261,Z1831,Z1831⟩,(R u57 Z2948 57),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨Z982,(R (R (R Z5773 u63 63) u112 112) u127 127),Z982,Z982⟩,⟨(R u121 Z2126 121),(R Z7655 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3506,(R Z5154 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5333 u112 112),Z267,Z267⟩,⟨(R u28 Z1300 28),(R Z6687 u104 104),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u79 Z2440 79),Z3873⟩,⟨⟨(R Z543 u67 67),(R (R Z5472 u63 63) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1701 65),Z6894,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2679,Z4864⟩,⟨⟨Z758,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z758,Z758⟩,⟨Z1905,Z7414,Z1905,Z1905⟩,(R u124 (R u121 Z3048 121) 124),(R Z5036 u112 112)⟩,⟨⟨Z1023,(R (R Z5799 u112 112) u120 120),Z1023,Z1023⟩,⟨(R (R Z2187 u110 110) u122 122),Z7769,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3619,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5251 u100 100) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R (R Z5844 u112 112) u120 120),Z1088,Z1088⟩,⟨Z2240,Z7799,Z2240,Z2240⟩,Z3712⟩,⟨⟨(R u1 Z389 1),Z5373,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z6788 u104 104),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u121 Z2547 121),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z587,Z5543,Z587,Z587⟩,⟨(R Z1762 u100 100),Z7006,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u62 Z2774 62),Z4904⟩,⟨⟨Z879,(R Z5733 u112 112),Z879,Z879⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z7520 u82 82),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3335,(R Z5070 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5276 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z6067,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u124 Z2278 124),Z3763⟩,⟨⟨Z476,(R (R Z5396 u63 63) u127 127),Z476,Z476⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6848,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z4787 u100 100)⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1819,Z7150,Z1819,Z1819⟩,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z4946⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5755,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u57 Z2086 57),Z7584,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3430,(R (R Z5131 u100 100) u112 112)⟩⟩,⟨⟨⟨Z166,(R Z5304 u120 120),Z166,Z166⟩,⟨(R u121 Z1268 121),Z6519,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 Z2358 62),Z3827⟩,⟨⟨Z492,(R Z5444 u100 100),Z492,Z492⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z6875 u104 104),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2660,(R (R Z4846 u100 100) u120 120)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1835,Z7266,Z1835,Z1835⟩,(R u121 Z2961 121),Z5008⟩,⟨⟨(R u28 Z987 28),Z5779,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2145,(R Z7700 u104 104),Z2145,Z2145⟩,Z3530,(R (R Z5164 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,(R Z5353 u100 100),Z292,Z292⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6723,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2461,Z3877⟩,⟨⟨Z551,(R Z5481 u112 112),Z551,Z551⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,Z2696,(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1921 u69 69) u103 103),Z7453,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u128 (R u124 Z3102 124) 128),Z5042⟩,⟨⟨Z1054,(R (R Z5810 u63 63) u127 127),Z1054,Z1054⟩,⟨Z2194,Z7773,Z2194,Z2194⟩,Z3644,(R Z5201 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),Z1102,Z1102⟩,⟨Z2244,(R Z7810 u104 104),Z2244,Z2244⟩,Z3718⟩,⟨⟨(R u65 Z421 65),Z5377,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6799 u82 82),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2556,(R Z4756 u100 100)⟩,⟨⟨(R Z595 u92 92),(R Z5548 u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1779,Z7013,Z1779,Z1779⟩,(R u62 Z2783 62),(R Z4914 u112 112)⟩,⟨⟨Z924,Z5738,Z924,Z924⟩,⟨(R u7 Z1984 7),(R Z7536 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353,Z5082⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5285 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1193 32),(R Z6295 u82 82),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2316,Z3780⟩,⟨⟨Z480,(R (R (R Z5402 u63 63) u112 112) u127 127),Z480,Z480⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6853,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2632,Z4793⟩,⟨⟨Z653,(R Z5657 u100 100),Z653,Z653⟩,⟨Z1823,Z7198,Z1823,Z1823⟩,(R Z2902 u64 64),(R Z4954 u100 100)⟩,⟨⟨Z971,Z5762,Z971,Z971⟩,⟨(R u57 Z2099 57),Z7604,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3456,(R (R (R Z5137 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z5311 u63 63) u120 120) u127 127),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1276 121),Z6615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2365 62),Z3831⟩,⟨⟨(R Z518 u15 15),(R Z5449 u100 100),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u1 Z1663 1),Z6885,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2664,Z4854⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5675 u100 100),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1839,(R Z7273 u104 104),Z1839,Z1839⟩,(R u62 (R u57 Z2970 57) 62),Z5013⟩,⟨⟨Z1003,(R (R Z5785 u63 63) u127 127),Z1003,Z1003⟩,⟨Z2160,(R Z7707 u104 104),Z2160,Z2160⟩,Z3570,(R (R Z5175 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5357 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1346 28),Z6733,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2477 u64 64),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u28 Z556 28),(R Z5496 u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1729,Z6911,Z1729,Z1729⟩,Z2719,(R Z4885 u112 112)⟩,⟨⟨Z811,Z5709,Z811,Z811⟩,⟨Z1925,Z7460,Z1925,Z1925⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5819 u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2210,Z7778,Z2210,Z2210⟩,Z3651,(R (R Z5207 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5264,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z5861 u63 63) u120 120) u127 127),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2251,(R Z7825 u104 104),Z2251,Z2251⟩,Z3735⟩,⟨⟨Z440,(R Z5383 u112 112),Z440,Z440⟩,⟨Z1484,(R Z6804 u82 82),Z1484,Z1484⟩,Z2581,Z4768⟩,⟨⟨Z599,(R Z5559 u112 112),Z599,Z599⟩,⟨Z1790,Z7060,Z1790,Z1790⟩,(R u62 Z2790 62),Z4923⟩,⟨⟨Z941,Z5743,Z941,Z941⟩,⟨(R u7 Z1996 7),(R Z7544 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382,Z5093⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5293 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),Z6337,(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120)⟩,(R (R Z2342 u110 110) u125 125),Z3786⟩,⟨⟨Z484,(R (R Z5407 u63 63) u127 127),Z484,Z484⟩,⟨(R u62 Z1520 62),(R Z6858 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2642,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z675,(R (R (R Z5662 u63 63) u100 100) u127 127),Z675,Z675⟩,⟨Z1827,Z7218,Z1827,Z1827⟩,(R u57 Z2943 57),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z976,(R Z5768 u112 112),Z976,Z976⟩,⟨(R u121 Z2119 121),(R Z7613 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498,Z5148⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5321,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,(R Z6677 u104 104),Z1288,Z1288⟩,Z2402,Z3854⟩,⟨⟨(R u79 Z526 79),Z5458,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2669,Z4860⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1879,(R Z7400 u82 82),Z1879,Z1879⟩,(R u57 Z3033 57),(R Z5018 u120 120)⟩,⟨⟨(R (R Z1018 u82 82) u92 92),(R (R Z5795 u63 63) u127 127),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z2171,(R Z7723 u104 104),Z2171,Z2171⟩,Z3614,(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1358,Z6757,Z1358,Z1358⟩,(R u57 Z2509 57),(R Z4475 u100 100)⟩,⟨⟨(R u28 Z565 28),(R (R Z5505 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1746,(R Z6955 u82 82),Z1746,Z1746⟩,Z2744,(R Z4891 u120 120)⟩,⟨⟨(R u65 Z849 65),Z5713,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1940,Z7466,Z1940,Z1940⟩,(R u62 Z3182 62),Z5058⟩,⟨⟨Z1076,(R (R Z5827 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2222,(R Z7788 u104 104),Z2222,Z2222⟩,Z3663,Z5229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5247 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R (R Z5840 u112 112) u120 120),Z1082,Z1082⟩,⟨Z2237,Z7795,Z2237,Z2237⟩,Z3707⟩,⟨⟨(R u7 Z340 7),Z5369,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1391 u92 92),Z6784,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u121 Z2541 121),Z4743⟩,⟨⟨Z581,(R (R (R Z5531 u63 63) u100 100) u127 127),Z581,Z581⟩,⟨(R Z1759 u100 100),Z7001,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2769 u118 118) u125 125),(R Z4898 u120 120)⟩,⟨⟨(R Z859 u82 82),Z5726,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z7517 u82 82) u104 104),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3317,(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5270 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z5999,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2267 u60 60),(R Z7844 u104 104),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3758⟩,⟨⟨Z469,(R Z5390 u112 112),Z469,Z469⟩,⟨(R (R Z1497 u94 94) u125 125),Z6831,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2607 u118 118) u122 122),(R Z4781 u120 120)⟩,⟨⟨Z631,(R Z5578 u120 120),Z631,Z631⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7093 u82 82),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R (R (R Z2872 u103 103) u120 120) u127 127),Z4942⟩,⟨⟨Z952,(R (R (R Z5751 u63 63) u120 120) u127 127),Z952,Z952⟩,⟨Z2047,(R Z7561 u82 82),Z2047,Z2047⟩,Z3425,(R Z5127 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5300 u120 120),Z163,Z163⟩,⟨(R u57 Z1242 57),(R Z6431 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 Z2351 62),Z3809⟩,⟨⟨Z489,(R (R (R Z5416 u63 63) u120 120) u127 127),Z489,Z489⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6867,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2655,(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5667 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1832,Z7262,Z1832,Z1832⟩,(R u121 Z2955 121),Z5002⟩,⟨⟨(R u28 Z984 28),Z5775,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2128 121),Z7656,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3521,(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5337 u120 120),Z268,Z268⟩,⟨(R u28 Z1302 28),Z6689,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R Z2448 u103 103) u112 112) u127 127),Z3874⟩,⟨⟨Z546,(R Z5474 u112 112),Z546,Z546⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2682,(R Z4865 u120 120)⟩,⟨⟨(R u32 Z770 32),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1914,Z7435,Z1914,Z1914⟩,(R u121 Z3058 121),(R Z5037 u112 112)⟩,⟨⟨Z1032,(R (R (R Z5801 u63 63) u112 112) u127 127),Z1032,Z1032⟩,⟨(R (R Z2188 u110 110) u122 122),Z7770,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3620,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5252 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1098,Z1098⟩,⟨Z2241,Z7801,Z2241,Z2241⟩,Z3713⟩,⟨⟨(R u1 Z398 1),Z5374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6789,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u121 Z2548 121),Z4752⟩,⟨⟨Z590,(R Z5544 u112 112),Z590,Z590⟩,⟨(R Z1764 u100 100),Z7008,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 Z2777 62),Z4906⟩,⟨⟨Z882,(R Z5734 u112 112),Z882,Z882⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7531 u82 82),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3341,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5281,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),(R Z6083 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u124 Z2284 124),Z3775⟩,⟨⟨Z477,(R Z5397 u112 112),Z477,Z477⟩,⟨(R u62 Z1509 62),Z6849,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z4790⟩,⟨⟨Z644,(R Z5653 u100 100),Z644,Z644⟩,⟨Z1820,(R Z7164 u104 104),Z1820,Z1820⟩,Z2888,Z4947⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5757,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u57 Z2089 57),Z7586,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3452,(R Z5132 u100 100)⟩⟩,⟨⟨⟨Z181,(R (R Z5306 u63 63) u127 127),Z181,Z181⟩,⟨(R u121 Z1270 121),Z6521,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 Z2360 62),Z3828⟩,⟨⟨(R Z514 u15 15),(R Z5446 u100 100),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6876 u104 104),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2661,(R (R (R Z4848 u63 63) u100 100) u127 127)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5672 u100 100),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1836,(R Z7267 u104 104),Z1836,Z1836⟩,(R u121 Z2962 121),(R Z5009 u120 120)⟩,⟨⟨(R u28 Z988 28),(R Z5780 u120 120),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2151,Z7701,Z2151,Z2151⟩,Z3531,(R Z5169 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z5354 u100 100),Z293,Z293⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z6725,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,Z2463,Z3878⟩,⟨⟨(R u28 Z552 28),(R (R Z5487 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1723,Z6899,Z1723,Z1723⟩,(R u124 Z2701 124),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R Z780 u15 15),(R (R Z5702 u100 100) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1922 u69 69),(R Z7456 u104 104),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u128 (R u124 Z3103 124) 128),Z5043⟩,⟨⟨Z1056,(R (R Z5813 u63 63) u127 127),Z1056,Z1056⟩,⟨Z2196,Z7774,Z2196,Z2196⟩,Z3645,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5258,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5856 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2246,Z7813,Z2246,Z2246⟩,Z3722⟩,⟨⟨(R u65 Z422 65),(R Z5379 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z6801 u82 82) u104 104),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2560,(R Z4761 u112 112)⟩,⟨⟨(R Z596 u92 92),(R (R Z5550 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1787,Z7014,Z1787,Z1787⟩,(R u62 Z2786 62),(R Z4918 u120 120)⟩,⟨⟨Z935,Z5739,Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z7538 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355,(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5286,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1197 32),Z6321,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2318,Z3782⟩,⟨⟨Z481,Z5403,Z481,Z481⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6855,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2634,(R Z4796 u120 120)⟩,⟨⟨Z654,(R Z5658 u100 100),Z654,Z654⟩,⟨Z1824,Z7199,Z1824,Z1824⟩,(R Z2904 u64 64),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u28 Z972 28),Z5763,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2112 121),Z7605,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3458,Z5138⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5316,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u121 Z1277 121),(R Z6635 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2367 62),Z3833⟩,⟨⟨(R Z519 u15 15),(R (R Z5451 u100 100) u120 120),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u1 Z1672 1),Z6886,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2665,(R Z4856 u120 120)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5676 u100 100),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1842,(R Z7278 u104 104),Z1842,Z1842⟩,(R u62 (R u57 Z2971 57) 62),(R Z5014 u112 112)⟩,⟨⟨Z1006,(R (R (R Z5787 u63 63) u120 120) u127 127),Z1006,Z1006⟩,⟨Z2161,Z7708,Z2161,Z2161⟩,Z3589,(R (R (R Z5177 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5358 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1347 28),Z6749,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2478 u64 64),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u28 Z558 28),(R (R Z5498 u63 63) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1734,(R Z6912 u104 104),Z1734,Z1734⟩,Z2735,(R (R Z4886 u112 112) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5710 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z7461,Z1928,Z1928⟩,(R u62 (R u57 Z3130 57) 62),(R Z5051 u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5820 u112 112) u120 120),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2212,Z7779,Z2212,Z2212⟩,Z3653,(R Z5219 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5265 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5863 u120 120),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2253,Z7828,Z2253,Z2253⟩,Z3739⟩,⟨⟨Z452,Z5384,Z452,Z452⟩,⟨Z1487,Z6810,Z1487,Z1487⟩,Z2582,Z4774⟩,⟨⟨Z609,(R (R Z5565 u63 63) u127 127),Z609,Z609⟩,⟨Z1791,Z7074,Z1791,Z1791⟩,(R u62 Z2792 62),Z4927⟩,⟨⟨Z942,(R Z5744 u120 120),Z942,Z942⟩,⟨(R u7 Z1997 7),(R (R Z7547 u82 82) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3385,(R Z5095 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5294 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120),Z6341,(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120)⟩,(R (R Z2344 u110 110) u125 125),Z3801⟩,⟨⟨Z485,(R Z5409 u120 120),Z485,Z485⟩,⟨Z1553,Z6859,Z1553,Z1553⟩,Z2645,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z677,(R Z5663 u100 100),Z677,Z677⟩,⟨Z1828,Z7223,Z1828,Z1828⟩,(R u57 Z2944 57),(R Z4992 u100 100)⟩,⟨⟨(R u28 Z978 28),(R Z5769 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2121 121),(R Z7623 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3501,Z5149⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5326 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1290 28),(R Z6679 u104 104),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2406,Z3861⟩,⟨⟨Z529,(R (R Z5463 u63 63) u127 127),Z529,Z529⟩,⟨(R u65 Z1695 65),Z6890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2670,(R Z4861 u112 112)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5688 u100 100) u112 112),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1894,(R Z7407 u82 82),Z1894,Z1894⟩,(R u57 Z3034 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z1019 u82 82),(R Z5796 u112 112),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z2177,Z7727,Z2177,Z2177⟩,Z3615,(R (R (R Z5191 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5363,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,(R Z6759 u104 104),Z1384,Z1384⟩,(R u57 Z2512 57),Z4733⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1755,(R Z6957 u82 82),Z1755,Z1755⟩,Z2761,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z5714 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,(R Z7490 u82 82),Z1945,Z1945⟩,(R u62 Z3191 62),(R Z5061 u100 100)⟩,⟨⟨Z1077,(R (R Z5831 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2223,(R Z7789 u104 104),Z2223,Z2223⟩,Z3668,Z5230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20670 ok20670)
