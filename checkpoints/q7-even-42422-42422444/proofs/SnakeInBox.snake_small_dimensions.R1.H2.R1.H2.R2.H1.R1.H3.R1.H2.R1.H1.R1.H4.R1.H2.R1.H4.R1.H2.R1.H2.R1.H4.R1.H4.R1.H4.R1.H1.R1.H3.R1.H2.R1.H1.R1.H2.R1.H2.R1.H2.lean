import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s28942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 126456052433063) (lf 819754091852234792) (lf 126456052433063) (lf 126456052433063)) (node (lf 125907840311429) (lf 9371972933313251541088) (lf 125907840311429) (lf 125907840311429)) (lf 16711999689)) (node (node (lf 647185) (lf 116558702215196) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 7896107278036934131756) (lf 1450033) (lf 1450033)) (node (lf 114362968260804) (lf 5682272796012252938260) (lf 114362968260804) (lf 114362968260804)) (lf 8121147447)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 1008906379606097974) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 7969714100451206758426) (lf 117112149942421) (lf 117112149942421)) (lf 3211543)) (node (node (lf 12819095703) (lf 128657893703776) (lf 12819095703) (lf 12819095703)) (node (lf 96114251522628260181950494) (lf 954873079682203720) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105784551419033653416149022) (lf 7453313359374526644262) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244363))) (node (node (node (lf 1335443) (lf 85771236016156) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 1026926274868150312) (lf 129204361732267) (lf 129204361732267)) (node (lf 126458200129730) (lf 1144042956669190250) (lf 126458200129730) (lf 126458200129730)) (lf 130857656139978)) (node (node (lf 927837191354318986) (lf 13690830888) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 9371954890327439704108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 7674584206371291693076) (lf 16040714443) (lf 16040714443)) (lf 1693419988264353848)) (node (node (lf 50031738740763) (lf 125357211287616) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 8633977048683239768122) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270019068054) (lf 828747000140202010) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277089)) (node (node (lf 1008911880453079196) (lf 139654620758136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588483047582) (lf 8634112164368642523208) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709555343520) (lf 7010591507102250238000) (lf 123709555343520) (lf 123709555343520)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 13221601413) (lf 13221601413)) (node (lf 11879686315) (lf 1008923970718318632) (lf 11879686315) (lf 11879686315)) (node (lf 14564335817) (lf 666609716973174796) (lf 14564335817) (lf 14564335817)) (lf 140203773485287)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 9371810779537410097204) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 7231952420594004721684) (lf 114912724066449) (lf 114912724066449)) (lf 991345)) (node (node (lf 18143888236557) (lf 116561923440716) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8265042170506912530496) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 6494019616045590200356) (lf 136903762043093) (lf 136903762043093)) (lf 3178801)) (node (node (lf 15235113123) (lf 819740901605031964) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 1117004865827897420) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 8781505964177399201848) (lf 1876069) (lf 1876069)) (lf 3457381))) (node (node (node (lf 1400971) (lf 1053959969877868630) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 6715425585324827770924) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478226456714) (lf 7453223273088327909388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 12080513076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9372062981116543303732) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 6272586621870053474326) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 1302559) (lf 119861129461846) (lf 1302559) (lf 1302559)) (node (lf 1581229) (lf 9150566950839874437184) (lf 1581229) (lf 1581229)) (node (lf 1558297154224275482) (lf 7674728330355460833316) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473723)) (node (node (lf 8412526040113556504708) (lf 8486511165991677591580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1117009263874408532) (lf 55531042054213) (lf 55531042054213)) (lf 16040911075) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 12886040640) (lf 155659) (lf 155659)) (node (lf 31339370061863) (lf 98963563118632) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 1053965465624068192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15436906696)) (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 9150503889449974857772) (lf 35737416605737) (lf 35737416605737)) (node (lf 114362968211596) (lf 6789095454835348815892) (lf 114362968211596) (lf 114362968211596)) (lf 17114800375)) (node (node (lf 1252047979033116695) (lf 123157785346106) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 7010591510958326464662) (lf 1144014369366868022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972894631594852500) (lf 6789140494130157486106) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326231)) (node (node (lf 10625612834976808796176) (lf 126459138850916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372703) (lf 963880278936961096) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658223678075989245982) (lf 8781478932684030279718) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457357))) (node (node (node (lf 1089541) (lf 100059182333963) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1144019866924613672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 5682263784414951669772) (lf 5436416069) (lf 5436416069)) (lf 1071985919098699946)) (node (node (lf 3288473613) (lf 15033172008) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1116987273641852972) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 6494001592850987663380) (lf 62127843418185) (lf 62127843418185)) (lf 2089087)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023593) (lf 9150503897146556252218) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 6125057710773940551712) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 1335331) (lf 1008892084880736284) (lf 1335331) (lf 1335331)) (node (lf 35738356228129) (lf 1053952271484534856) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 7969822198936891752496) (lf 7181475939) (lf 7181475939)) (lf 3359067))) (node (node (node (lf 882795696851353733) (lf 100064887177270) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11611234445) (lf 1035951066443415592) (lf 11611234445) (lf 11611234445)) (node (lf 99740291179273090748661770) (lf 6125012663782550487052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452463)) (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112869908) (lf 9371846808334429126708) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8265082710607389065360) (lf 828743701605318676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 925761)) (node (node (lf 1279038238836817932) (lf 126457528238156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325099) (lf 900825486107148352) (lf 12819325099) (lf 12819325099)) (node (lf 123709622493385) (lf 6789194542823244169252) (lf 123709622493385) (lf 123709622493385)) (lf 3375413)) (node (node (lf 29140078370853) (lf 8043645193033766928412) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 963886876006727764) (lf 1614019) (lf 1614019)) (node (lf 1603336999258325028) (lf 7674755362948341383224) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383))) (node (node (node (lf 80999653353768227677749252) (lf 1026943869671735392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 8264952087519248678956) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 7453250294686092181516) (lf 44535388921925) (lf 44535388921925)) (lf 1666396739890462770)) (node (node (lf 10182981046450943836164) (lf 105565330604086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 864791191529979958) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 738672808569372694) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 6375612447) (lf 128657222615126) (lf 6375612447) (lf 6375612447)) (node (lf 1417373) (lf 1008911877164236864) (lf 1417373) (lf 1417373)) (node (lf 14698561690) (lf 936838888755429412) (lf 14698561690) (lf 14698561690)) (lf 3244351)) (node (node (lf 56628540153895) (lf 9371972895929856196636) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115943860034904068) (lf 9371927891819419615318) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040911015) (lf 3375481)))) (node (node (node (node (lf 9518817198302440800260) (lf 14630871130) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 3825541157) (lf 100063074762792) (lf 3825541157) (lf 3825541157)) (node (lf 13893181635) (lf 9372063005305799114848) (lf 13893181635) (lf 13893181635)) (lf 61030076604459)) (node (node (lf 1433745) (lf 136349911810076) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 954857686519414828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449747535) (lf 6789122476433113088020) (lf 7449747535) (lf 7449747535)) (lf 17114783975)) (node (node (lf 118209782210711) (lf 136351925076026) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 864793390553235514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 7969741122048971030554) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 123705863954589) (lf 15435956326) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551866551) (lf 981894677446475848) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 7969930279830390702118) (lf 53332689952801) (lf 53332689952801)) (lf 3244369))) (node (node (node (lf 565253) (lf 9329049640) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 109958679560232) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 6272559594774731063308) (lf 14027399365) (lf 14027399365)) (lf 69826572574823)) (node (node (lf 663569) (lf 917544) (lf 663569) (lf 663569)) (node (lf 12148170915) (lf 7084387492795500675124) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 7674593213570546450452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114775790)) (node (node (lf 120409073868947) (lf 119860189937736) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 9371954898024021098554) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 6789149504627947126816) (lf 53332287332425) (lf 53332287332425)) (lf 3162411)) (node (node (lf 11208532131) (lf 8633850931400998748188) (lf 11208532131) (lf 11208532131)) (node (lf 12953575601) (lf 1144024264971518024) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 7674728336952530599984) (lf 15369789635) (lf 15369789635)) (lf 3244383))) (node (node (node (lf 1188989886728896516) (lf 1144019866924613643) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11611185293) (lf 125351842578472) (lf 11611185293) (lf 11611185293)) (node (lf 129206509478091) (lf 7969687071156861091852) (lf 129206509478091) (lf 129206509478091)) (lf 1144045712696787118)) (node (node (lf 10403094675) (lf 112162266251316) (lf 10403094675) (lf 10403094675)) (node (lf 12416622771) (lf 981883682330198068) (lf 12416622771) (lf 12416622771)) (node (lf 1728595) (lf 7969876226739257507860) (lf 1728595) (lf 1728595)) (lf 3252619)) (node (node (lf 86322065875085) (lf 119860995244116) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 7896161332227578953792) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843240136) (lf 7674638258362913259556) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3506485)) (node (node (lf 55528357404677) (lf 8265042150715703230492) (lf 55528357404677) (lf 55528357404677)) (node (lf 1663171) (lf 9371954912317672259668) (lf 1663171) (lf 1663171)) (node (lf 125909316706469) (lf 7969876249829001691198) (lf 125909316706469) (lf 125909316706469)) (lf 3457387))) (node (node (node (lf 112711552835717) (lf 1117021359777448042) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 819749697698054188) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920104516) (lf 7231952416195958210572) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1859795)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 9150485880549023481910) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 7231916392896497319958) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 4228112407) (lf 123159932829786) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956091) (lf 1035933474928508992) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 6789194543922755797030) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 10847144912193109426215) (lf 864785690750451752) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 125907840311491) (lf 1026938370301657174) (lf 125907840311491) (lf 125907840311491)) (lf 16040911075) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 15436177510) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 1144016568389681192) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503909059) (lf 1117019159479058534) (lf 15503909059) (lf 15503909059)) (lf 131407411962059)) (node (node (lf 1695883) (lf 12214255656) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 8412724198492798189612) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 6493992585651732906004) (lf 14027448523) (lf 14027448523)) (lf 16577781943)) (node (node (lf 117659959279767) (lf 116561118134336) (lf 117659959279767) (lf 117659959279767)) (node (lf 31339772813353) (lf 7896107285733515526202) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384919) (lf 7231916395095520575514) (lf 14564384919) (lf 14564384919)) (lf 3522845)) (node (node (lf 123708011454621) (lf 136355146301546) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084410014100092207262) (lf 1008916275210747976) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709622460577) (lf 8781478934883053535274) (lf 123709622460577) (lf 123709622460577)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 94567329038380) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1026937269984591912) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712329) (lf 7231790286609372577804) (lf 1712329) (lf 1712329)) (lf 110620845065368920025317422)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 8043645206227906461748) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 7453250299084138692628) (lf 114912858317001) (lf 114912858317001)) (lf 1040505)) (node (node (lf 8043618171440365453450) (lf 128656283091016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136351858475188) (lf 1144016568390123578) (lf 136351858475188) (lf 136351858475188)) (node (lf 12691792317210438565960) (lf 6494001601647080685604) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3375405)) (node (node (lf 11476983971) (lf 7822230220953321111580) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 1008918474234003532) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7969930285327948841008) (lf 15504007331) (lf 15504007331)) (lf 3514795))) (node (node (node (lf 352267) (lf 1117004867103031372) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1144042956669141032) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 7969714092754625363980) (lf 129207314800843) (lf 129207314800843)) (lf 7584210993)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (node (lf 12416622741) (lf 1026919678603984948) (lf 12416622741) (lf 12416622741)) (node (lf 5839151171) (lf 8781623037976501747732) (lf 5839151171) (lf 5839151171)) (lf 3178761)) (node (node (lf 10805813397) (lf 128657088397396) (lf 10805813397) (lf 10805813397)) (node (lf 1532085) (lf 9371900858127027437632) (lf 1532085) (lf 1532085)) (node (lf 1117015867454570696) (lf 7674674287159932289060) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277113)) (node (node (lf 810742502000967812) (lf 9150539909450900865052) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235375299) (lf 1035944470044786772) (lf 15235375299) (lf 15235375299)) (node (lf 1612353545167495266) (lf 8781623067663315697738) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3285391))) (node (node (node (lf 7527046280383705464964) (lf 98966515908636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 864785693971841068) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 8781478918390379118604) (lf 114912724082885) (lf 114912724082885)) (lf 2023543)) (node (node (lf 954862087519248530) (lf 126456051843126) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669479) (lf 8634040096878999814198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 8781623039076013375510) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326223)) (node (node (lf 10805829783) (lf 136354072559706) (lf 10805829783) (lf 10805829783)) (node (lf 96111964126363120197550110) (lf 9372062987713613070400) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451415) (lf 7969786164642314584102) (lf 69825364451415) (lf 69825364451415)) (lf 3408201)) (node (node (lf 127005875364007) (lf 1053936877918584872) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 1144034160576168026) (lf 112713432342661) (lf 112713432342661)) (lf 16040911015) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 864790088797028392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377182341) (lf 8634112177562782056544) (lf 125908377182341) (lf 125908377182341)) (lf 16711983305)) (node (node (lf 253963) (lf 117658213859356) (lf 253963) (lf 253963)) (node (lf 26941189365801) (lf 8265042159511796252716) (lf 26941189365801) (lf 26941189365801)) (node (lf 936861435992506508) (lf 6051207677487115059220) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798679)) (node (node (lf 1252030385236402194) (lf 109963645616186) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 135802505322663) (lf 1026920778115612726) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 6125057707475405668378) (lf 119311307415701) (lf 119311307415701)) (lf 3227927)) (node (node (lf 1318945) (lf 15033303136) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 9150539933640156676168) (lf 106115691405495) (lf 106115691405495)) (node (lf 105785658228184424664186910) (lf 7674674288259443916838) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3342667))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 1053947873035026472) (lf 129204227498147) (lf 129204227498147)) (node (lf 126458200178888) (lf 9372063010803357253738) (lf 126458200178888) (lf 126458200178888)) (lf 130857656139946)) (node (node (lf 1187857) (lf 14227767336) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 8634103141776224976940) (lf 105564995960976) (lf 105564995960976)) (node (lf 1958095) (lf 7969732111551181389844) (lf 1958095) (lf 1958095)) (lf 16712130745)) (node (node (lf 85231410240267290920763402) (lf 126456722931776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737953542185) (lf 900822187572265018) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 7969849208440028119066) (lf 1777753) (lf 1777753)) (lf 3326241)) (node (node (lf 8265006124671624773776) (lf 774704900767809564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371806279240076607646) (lf 1035937872975020104) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709555343520) (lf 7231952435987167510576) (lf 123709555343520) (lf 123709555343520)) (lf 3178841))) (node (node (node (lf 11074183301) (lf 98963563118603) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1144031961552699432) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (lf 140203773485263)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579237) (lf 7896107282434980642868) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 7453313349478921994260) (lf 123709085556881) (lf 123709085556881)) (lf 991329)) (node (node (lf 15944730714125) (lf 117661435084876) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 8412616123096857378880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622509769) (lf 6789167521225479897124) (lf 123709622509769) (lf 123709622509769)) (lf 3244337)) (node (node (lf 8338730055520019054755) (lf 837755300114546716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 1144026463994773580) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848542276) (lf 7453367412465659838520) (lf 195719848542276) (lf 195719848542276)) (lf 3506533))) (node (node (node (lf 1663115) (lf 119856096477274) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 6862999537914772619308) (lf 7449468971) (lf 7449468971)) (node (lf 8634058123378647646346) (lf 6789149493632830849036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 811091)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8264979114614571089974) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 693636812295585814) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (node (lf 1581213) (lf 9371927879724791709760) (lf 1581213) (lf 1581213)) (node (lf 1558295504352788506) (lf 882795693226885156) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 1026919682631049348) (lf 8634085118581622439964) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 55531042086981) (lf 1144030862041284692) (lf 55531042086981) (lf 55531042086981)) (lf 1892579) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 13691347020) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 1144013269854748712) (lf 3288670247) (lf 3288670247)) (node (lf 8412670170696942895236) (lf 9371999954911015813216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16644882632)) (node (node (lf 9961593105864873607178) (lf 126454307012636) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 62125695672361) (lf 7896161321232462676012) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 7969687075554907602964) (lf 1695823) (lf 1695823)) (lf 16712130791)) (node (node (lf 10256777044239291965458) (lf 125356808634426) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653869361651925158) (lf 7379562422871689527354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 738675007592628250) (lf 117112082825364) (lf 117112082825364)) (lf 3162395)) (node (node (lf 10625756950164884652048) (lf 15301738596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200686117047) (lf 9150548940839411433544) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 7969849215037097885734) (lf 1843297) (lf 1843297)) (lf 3490125))) (node (node (node (lf 106501) (lf 125353654517800) (lf 106501) (lf 106501)) (node (lf 8633913991695816810634) (lf 954873077803057192) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5973286981) (lf 5903624713299868942348) (lf 5973286981) (lf 5973286981)) (lf 1957999)) (node (node (lf 5435957261) (lf 15301640232) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1144008871808729132) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 6789149498030877360148) (lf 62128917192781) (lf 62128917192781)) (lf 8523604031)) (node (node (lf 120407060603027) (lf 112163608428616) (lf 120407060603027) (lf 120407060603027)) (node (lf 11511056563710617616424) (lf 954865383100809274) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332287348809) (lf 6493992592248802672672) (lf 53332287348809) (lf 53332287348809)) (lf 3260711)) (node (node (lf 2617548835) (lf 1053928081825529884) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 9150639012831959007304) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 8781478938181588418608) (lf 7181492323) (lf 7181492323)) (lf 3440987))) (node (node (node (lf 4899282961) (lf 900822189384204346) (lf 4899282961) (lf 4899282961)) (node (lf 11879686309) (lf 1053965465221333032) (lf 11879686309) (lf 11879686309)) (node (lf 99740291233317385855918090) (lf 6272586616372495335436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1144045712696983758)) (node (node (lf 1812111379) (lf 100067638165556) (lf 1812111379) (lf 1812111379)) (node (lf 11363446580124630417428) (lf 9150503893848021368884) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 941365585509941392) (lf 7969849205141493235732) (lf 941365585509941392) (lf 941365585509941392)) (lf 794689)) (node (node (lf 88521223397525) (lf 13691125836) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325083) (lf 9150485886046581620800) (lf 12819325083) (lf 12819325083)) (node (lf 136904298930389) (lf 7010555471708161441828) (lf 136904298930389) (lf 136904298930389)) (lf 3391797)) (node (node (lf 55528357437477) (lf 864776897878818844) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 9371909876321398472788) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 936849883871707192) (lf 195719848296484) (lf 195719848296484)) (lf 3359083))) (node (node (node (lf 81000833945388945089052676) (lf 123154631360608) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 810742498443296812) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 6789194529629104635916) (lf 44535388921869) (lf 44535388921869)) (lf 2023651)) (node (node (lf 10182981059645083369476) (lf 109963377180726) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 7896107283534492270646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569923) (lf 6789149499130388987926) (lf 14698569923) (lf 14698569923)) (lf 3260685)) (node (node (lf 2080595991) (lf 14362214486) (lf 2080595991) (lf 2080595991)) (node (lf 864793395117523100) (lf 9150593972437638709312) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 14698496154) (lf 972867685774458916) (lf 14698496154) (lf 14698496154)) (lf 3277119)) (node (node (lf 56628540203047) (lf 1144000075715706908) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342723) (lf 8412724221582542372950) (lf 112713432342723) (lf 112713432342723)) (lf 2023655) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 864793387331960872) (lf 3825606697) (lf 3825606697)) (node (lf 14430052547) (lf 1053967664647323748) (lf 14430052547) (lf 14430052547)) (lf 1630363545429098570)) (node (node (lf 1695889) (lf 139648446742556) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 9371900847131911159852) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6375989323) (lf 7969714097152671875092) (lf 6375989323) (lf 6375989323)) (lf 17114783959)) (node (node (lf 100066162565266) (lf 139650460008506) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076653868811560468630) (lf 9150449853951027707962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384979) (lf 747682206847385626) (lf 14564384979) (lf 14564384979)) (lf 3326235)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866527) (lf 8412724213885960978504) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338081) (lf 936839988267057190) (lf 6510338081) (lf 6510338081)) (lf 3260753))) (node (node (node (lf 1409392645) (lf 139646432772107) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1144024264971190312) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 6493920523659648335884) (lf 14564270277) (lf 14564270277)) (lf 69826572574767)) (node (node (lf 3288604689) (lf 16643981352) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 8633913994989921583156) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 7969741118750436147220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204243271870)) (node (node (lf 6862900449933387776138) (lf 123158724870216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184567) (lf 1026922977138868282) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 7674593220167616217120) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 11476967587) (lf 774704905331245084) (lf 11476967587) (lf 11476967587)) (node (lf 12953575585) (lf 954875278705459276) (lf 12953575585) (lf 12953575585)) (node (lf 15369789603) (lf 7969876242132420296752) (lf 15369789603) (lf 15369789603)) (lf 3277151))) (node (node (node (lf 145140367032336) (lf 109960491827272) (lf 145140367032336) (lf 145140367032336)) (node (lf 792728653582860428) (lf 1144039658134208552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410282221763) (lf 6051252709085342334988) (lf 120410282221763) (lf 120410282221763)) (lf 1144045712428351662)) (node (node (lf 12013707411) (lf 116560312827956) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 8412724202890844700724) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 7674755343157132083220) (lf 5839167571) (lf 5839167571)) (lf 3260675)) (node (node (lf 10537361557) (lf 123159530176596) (lf 10537361557) (lf 10537361557)) (node (lf 102816351084699) (lf 8043735284817523802176) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627905638600) (lf 7969786163542802956324) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522869)) (node (node (lf 125905692565667) (lf 9371846795140289593372) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 1026937270790029396) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 7969903271426765963326) (lf 15369543845) (lf 15369543845)) (lf 3539307))) (node (node (node (lf 112711552966797) (lf 1144042957541720170) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 7822257251347178405932) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920104460) (lf 7453313345080875483148) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859763)) (node (node (lf 117110136283269) (lf 119858981978166) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 8265060179407863906358) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 7969786155846221561878) (lf 48933972254741) (lf 48933972254741)) (lf 3244303)) (node (node (lf 6375596055) (lf 125358956118106) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956087) (lf 1053947873438023744) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 7231916401692590342182) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 10847144912193109418018) (lf 954857684640038952) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125908377182403) (lf 1053959968065929302) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526567) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 1138800) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 954868679756480552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503909071) (lf 1144040757645934694) (lf 15503909071) (lf 15503909071)) (lf 131407411962027)) (node (node (lf 1433759) (lf 12482723880) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 8486511174787770613804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712335) (lf 6789140490831622602772) (lf 1712335) (lf 1712335)) (lf 16577650871)) (node (node (lf 963870386419851410) (lf 117660629778496) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 66524279136309) (lf 8265042167208377647162) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 7231952423892539605018) (lf 135804250415255) (lf 135804250415255)) (lf 3178785)) (node (node (lf 123708011454609) (lf 139653681234026) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751548590) (lf 9150593976835685220424) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101264080) (lf 7969849217236121141290) (lf 15101264080) (lf 15101264080)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 116555749425192) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1777865) (lf 7453151215494289850380) (lf 1777865) (lf 1777865)) (lf 110621361578709332567638062)) (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 8265006135112823734324) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 6789194534027151147028) (lf 123709085573325) (lf 123709085573325)) (lf 1040497)) (node (node (lf 8043618172539877081226) (lf 13422690376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136352328261814) (lf 7527172407557188288576) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987498056) (lf 6789149506826970382372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3440941)) (node (node (lf 12013854883) (lf 810733702350274588) (lf 12013854883) (lf 12013854883)) (node (lf 12953526449) (lf 1026932872743518284) (lf 12953526449) (lf 12953526449)) (node (lf 15772442819) (lf 972874282844225584) (lf 15772442819) (lf 15772442819)) (lf 3375461))) (node (node (node (lf 614411) (lf 1144026464867303500) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 136347495825448) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 6493992581253686394892) (lf 129207314768067) (lf 129207314768067)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9371972909123995729972) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 5903651740395191353366) (lf 5839151123) (lf 5839151123)) (lf 3211529)) (node (node (lf 10805813389) (lf 14227996756) (lf 10805813389) (lf 10805813389)) (node (lf 1532077) (lf 963875880890449984) (lf 1532077) (lf 1532077)) (node (lf 1117015867454554312) (lf 7969822192339821985828) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359035)) (node (node (lf 1026919682631049378) (lf 8634040082585348653084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 9371981933915436531796) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 972891875030270032) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935))) (node (node (node (lf 7527046286980976582794) (lf 100066027552796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 7969849200743446724620) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079)) (node (node (lf 954862087049461892) (lf 12214730806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841255) (lf 963870383332311094) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522401300) (lf 6051252716781923729434) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195157)) (node (node (lf 12819112095) (lf 139652607492186) (lf 12819112095) (lf 12819112095)) (node (lf 96114251527134608856891422) (lf 918844282663174216) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 69825364451359) (lf 8781442903887011250214) (lf 69825364451359) (lf 69825364451359)) (lf 3424585)) (node (node (lf 100067236438178) (lf 94565516541992) (lf 100067236438178) (lf 100067236438178)) (node (lf 125908377215173) (lf 9372063002007264231514) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 10470121500))))) (node (node (node (node (node (lf 286725) (lf 12214951990) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 981883680853491752) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 1035951067114553440) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136354878750920)) (node (node (lf 385055) (lf 119857237147676) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 900814490990870572) (lf 35737416622121) (lf 35737416622121)) (node (lf 114362968260748) (lf 6051225691885624573972) (lf 114362968260748) (lf 114362968260748)) (lf 7986798647)) (node (node (lf 1252047977422446610) (lf 116560715481146) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 135802505322647) (lf 1035927977370370102) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761551708356) (lf 6272631660065350516762) (lf 118761551708356) (lf 118761551708356)) (lf 3277079)) (node (node (lf 35736342749213) (lf 136354475212896) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117051) (lf 8265105225299742343240) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658228184424664121374) (lf 7969822193439333613606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375437))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 105560632983592) (lf 129205167022243) (lf 129205167022243)) (node (lf 126458200178882) (lf 1144050653250650224) (lf 126458200178882) (lf 126458200178882)) (lf 130857655943338)) (node (node (lf 139277) (lf 14362001448) (lf 139277) (lf 139277)) (node (lf 105564995944592) (lf 1026915280557473836) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 738671709057744916) (lf 1712209) (lf 1712209)) (lf 16711884985)) (node (node (lf 85232590831888008332066826) (lf 12885819456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023605) (lf 9150485882748046737466) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348821) (lf 972862188216320026) (lf 53332287348821) (lf 53332287348821)) (lf 3162407)) (node (node (lf 1008911880453079184) (lf 864776894657396764) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7453313364872084783152) (lf 1859683) (lf 1859683)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 98965375549492) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 1053962166686400552) (lf 11611234469) (lf 11611234469)) (node (lf 58829979623499) (lf 5682272791614206427148) (lf 58829979623499) (lf 58829979623499)) (lf 140203773485231)) (node (node (lf 936845490254913676) (lf 11543642156) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 31339638464533) (lf 8265042163909842763828) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 7674674278363839266836) (lf 123709085524113) (lf 123709085524113)) (lf 991297)) (node (node (lf 18143888187405) (lf 123158993305676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 8486403099391829803072) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904298930391) (lf 7010528450110397169700) (lf 136904298930391) (lf 136904298930391)) (lf 3260721)) (node (node (lf 1351717) (lf 9150422815860589019164) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 9372062994310682837068) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 7674728341350577111096) (lf 195719848542244) (lf 195719848542244)) (lf 3539301))) (node (node (node (lf 1155085) (lf 1117012563684425818) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 7084360466799689891884) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 6789167508031340363788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811059)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 837769593765707830) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698602707) (lf 6493992586751244533782) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 2214846487) (lf 125358687682646) (lf 2214846487) (lf 2214846487)) (node (lf 1482925) (lf 8412724209487914467392) (lf 1482925) (lf 1482925)) (node (lf 120410684874907) (lf 8781532974780047196196) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 1368103) (lf 1008892085954936860) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 9372062998708729348180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504007335) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 14228217940) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 1026920777309929512) (lf 3825541159) (lf 3825541159)) (node (lf 8412670172895966150788) (lf 1117015860944175200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16644866248)) (node (node (lf 1187979) (lf 128653330300956) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 8412670155297269645356) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 6051252713483388846100) (lf 5436465227) (lf 5436465227)) (lf 16712130775)) (node (node (lf 100615985488019) (lf 126456320278586) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 7822284280641524072506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118761551593620) (lf 6272640667264605274138) (lf 118761551593620) (lf 118761551593620)) (lf 3195163)) (node (node (lf 87046201075363972919820304) (lf 136354743648356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117039) (lf 9371909869724328706120) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 7674728331454972461094) (lf 53332690018385) (lf 53332690018385)) (lf 3178833))) (node (node (node (lf 172037) (lf 126453166161960) (lf 172037) (lf 172037)) (node (lf 8633913990596238000266) (lf 963880277192015912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973352521) (lf 6051198665889813790732) (lf 5973352521) (lf 5973352521)) (lf 62129856929895)) (node (node (lf 270353) (lf 15435874344) (lf 270353) (lf 270353)) (node (lf 3959873587) (lf 7896026217641687826484) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 7010510426915794632724) (lf 62128917192777) (lf 62128917192777)) (lf 69826438225983)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (node (lf 11511308769138242404392) (lf 9371900854828492554298) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 66526963769431) (lf 738678306127511584) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 35737953509409) (lf 9371999941716876279880) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504023779) (lf 7231979457584931782704) (lf 15504023779) (lf 15504023779)) (lf 3162463))) (node (node (node (lf 145138219352068) (lf 1026926277485690944) (lf 145138219352068) (lf 145138219352068)) (node (lf 97318390243469) (lf 123152819290152) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 6789095450437302304780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1144045712696983726)) (node (node (lf 1812127763) (lf 105565196386356) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 954862084565925940) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322158224) (lf 7453367392674450538516) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3187075)) (node (node (lf 88521223397517) (lf 136353133035596) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 9371846814931498893376) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026697) (lf 7231916400593078714404) (lf 136903762026697) (lf 136903762026697)) (lf 3424565)) (node (node (lf 55528894308389) (lf 9150449837458353291292) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1008922872280514644) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 972878680890736696) (lf 15369789637) (lf 15369789637)) (lf 3391851))) (node (node (node (lf 81000834017446539126980612) (lf 1144039659006836836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 9371756731943835041836) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 7010555458514021908492) (lf 42336231399437) (lf 42336231399437)) (lf 2023635)) (node (node (lf 117108525670547) (lf 112162400469046) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 8265042165009354391606) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 7969741119849947774998) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 4228112411) (lf 136353804124246) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 120410617757850) (lf 6494019617145101828134) (lf 120410617757850) (lf 120410617757850)) (lf 3309887)) (node (node (lf 10846928735012546469922) (lf 9372062967922403770396) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 117111478853827) (lf 1008923971792142422) (lf 117111478853827) (lf 117111478853827)) (lf 16577781927) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 15301640203) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 954865381221548072) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14430101705) (lf 1144039658134306916) (lf 14430101705) (lf 14430101705)) (lf 1630363545429098538)) (node (node (lf 1302667) (lf 11543085096) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 8412679162496524402732) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7449731147) (lf 6125057704176870785044) (lf 7449731147) (lf 7449731147)) (lf 17114783927)) (node (node (lf 117658348609682) (lf 109964048269376) (lf 117658348609682) (lf 117658348609682)) (node (lf 1515577) (lf 7527172404258653405242) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 6789167515727921758234) (lf 119311441748119) (lf 119311441748119)) (lf 3440925)) (node (node (lf 106113677893777) (lf 139653412798566) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551833775) (lf 8486511190180933402696) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 6789194546121779052586) (lf 53332287299617) (lf 53332287299617)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1008918473160097832) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646789) (lf 6789068428839538032652) (lf 1646789) (lf 1646789)) (lf 69826438324327)) (node (node (lf 5436088337) (lf 17046683688) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 837768494254080052) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298487312) (lf 6494019607249497178132) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114775742)) (node (node (lf 8043492070650799079562) (lf 125357748158536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184565) (lf 9371972912422530613306) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426865737) (lf 6789194540624220913696) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 12013838499) (lf 9371720694350722990108) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 8412724216084984234060) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 882802290296651824) (lf 15772475619) (lf 15772475619)) (lf 3318163))) (node (node (node (lf 106507) (lf 1117002668079775816) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 126451354222632) (lf 1433647) (lf 1433647)) (node (lf 129206375243971) (lf 6125039685380314759180) (lf 129206375243971) (lf 129206375243971)) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1008905280094470196) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 7969930269934786052116) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 10537361549) (lf 125358553464916) (lf 10537361549) (lf 10537361549)) (node (lf 855786745484361882) (lf 954868681635692608) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454570708) (lf 792723700679311396) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359031)) (node (node (lf 125906229436579) (lf 8634031075386093895708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 9371972926716181774420) (lf 1859779) (lf 1859779)) (node (lf 125909249589412) (lf 936856480941473860) (lf 125909249589412) (lf 125909249589412)) (lf 3162479))) (node (node (node (lf 6346382602072256233604) (lf 10469310492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8412553061706957799468) (lf 12819226795) (lf 12819226795)) (node (lf 1495237412451287052) (lf 7674674273965792755724) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1728691)) (node (node (lf 810733704834072708) (lf 123157516910646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 918834387058524214) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522516036) (lf 7969822184643240591382) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260687)) (node (node (lf 6375858207) (lf 126458467762266) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 1116998268758130752) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 7453277330577507614758) (lf 69825498701911) (lf 69825498701911)) (lf 3227973)) (node (node (lf 100617059360931) (lf 981879282806915112) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747322053) (lf 1144031961552912470) (lf 117111747322053) (lf 117111747322053)) (lf 15504007335) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 16644137080) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 963875879145439272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117661570236610) (lf 9372063008604333998182) (lf 117661570236610) (lf 117661570236610)) (lf 131407411765419)) (node (node (lf 1695903) (lf 12885426216) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 8634085127377715462188) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730831) (lf 7010501419716539875348) (lf 16040730831) (lf 16040730831)) (lf 2039929)) (node (node (lf 1269787) (lf 119859653066816) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 8412616119798322495546) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430134423) (lf 7674674281662374150170) (lf 14430134423) (lf 14430134423)) (lf 3211553)) (node (node (lf 864779649745649808) (lf 16643981424) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9371810785588751548574) (lf 1026930673720262728) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101264032) (lf 972870984309342250) (lf 15101264032) (lf 15101264032)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 837768496066019380) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 1144030862041055272) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027399365) (lf 7674512144379207122956) (lf 14027399365) (lf 14027399365)) (lf 110621361578709332299202606)) (node (node (lf 14026940557) (lf 116559775957036) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 864790092018352180) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 7453277320681902964756) (lf 123709085573321) (lf 123709085573321)) (lf 1040481)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (node (lf 136352328261812) (lf 7822320312737077985344) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709622509781) (lf 7969741127546529169444) (lf 123709622509781) (lf 123709622509781)) (lf 3457325)) (node (node (lf 15235080355) (lf 9150395794262824747036) (lf 15235080355) (lf 15235080355)) (node (lf 12953526433) (lf 9150621000632472748108) (lf 12953526433) (lf 12953526433)) (node (lf 15772442787) (lf 8781623053369664536624) (lf 15772442787) (lf 15772442787)) (lf 3391845))) (node (node (node (lf 1155211) (lf 1008922871206674443) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 139646433361960) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 6789140486433576091660) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974947)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (node (lf 12148056213) (lf 1116991671688364084) (lf 12148056213) (lf 12148056213)) (node (lf 14430150867) (lf 6051225692985136201750) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 10537312397) (lf 136353669906516) (lf 10537312397) (lf 10537312397)) (node (lf 1532061) (lf 9371909865326282195008) (lf 1532061) (lf 1532061)) (node (lf 1794139) (lf 8781478931584518651940) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 1026915284114751620) (lf 9150566931048665137180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 1053958868554301524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612353544697692198) (lf 1071975465952723032) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3342703))) (node (node (node (lf 7527046286980775231620) (lf 105563585773596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 9371810775139363586092) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 972854491634925580) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495)) (node (node (lf 7822230220957683957892) (lf 136351656640566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 981884781841825846) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 6125039693076896153626) (lf 119311307530437) (lf 119311307530437)) (lf 3227925)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608856825886) (lf 9150503904843137646664) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364418591) (lf 7010591501604692099110) (lf 69825364418591) (lf 69825364418591)) (lf 3162443)) (node (node (lf 126455515504802) (lf 1116987273641295912) (lf 126455515504802) (lf 126455515504802)) (node (lf 125908377247941) (lf 8634103170363527299168) (lf 125908377247941) (lf 125908377247941)) (lf 16711999717) (lf 327691))))) (node (node (node (node (node (lf 548869) (lf 12483387450) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 1008905279020367912) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 9371981940512506298464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16644882660)) (node (node (lf 647199) (lf 123155772080156) (lf 647199) (lf 647199)) (node (lf 62126769446959) (lf 9150485875051465343020) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713499443340) (lf 6125012668180596998164) (lf 112713499443340) (lf 112713499443340)) (lf 7986667575)) (node (node (lf 1252047979033059346) (lf 117660227125306) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 135801968320663) (lf 1053942375879884854) (lf 135801968320663) (lf 135801968320663)) (node (lf 118761551708308) (lf 6493992588950267789338) (lf 118761551708308) (lf 118761551708308)) (lf 3293463)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372719) (lf 8486466154184659615816) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424395685918) (lf 828753597209968678) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440973))) (node (node (node (lf 873787397950750852) (lf 98965375057960) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 6862972516324592599178) (lf 1116998268757737512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 5534689831825006821388) (lf 1646665) (lf 1646665)) (lf 129207784521898)) (node (node (lf 2214731789) (lf 14630469672) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1053936878321745964) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 6272640663966070390804) (lf 53331750395977) (lf 53331750395977)) (lf 136905708208312)) (node (node (lf 85232590957989897410068490) (lf 136352327729216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524279119913) (lf 9371846811632964010042) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 8781623041275036631066) (lf 48934106603593) (lf 48934106603593)) (lf 3211559)) (node (node (lf 1008911880453062800) (lf 954848888546983964) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35738356228145) (lf 9371981927318366765128) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 7674674293757002055728) (lf 6913040483) (lf 6913040483)) (lf 3342681))) (node (node (node (lf 13221798021) (lf 1144013270727770164) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1026943867054456872) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 6051225687487578062860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773452495)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869924) (lf 900818889037381684) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1008921229322191048) (lf 7969822183543728963604) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 925793)) (node (node (lf 1279039888305635348) (lf 125358016593996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 8633977051981774651456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043081) (lf 7453250307880231714852) (lf 136903762043081) (lf 136903762043081)) (lf 3309873)) (node (node (lf 55528357404707) (lf 9371783744745506291740) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033730115) (lf 8265105231896812109908) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 882806688343162936) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079))) (node (node (node (lf 42334217805837) (lf 1144034161448697946) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 8043591158634331406380) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 7010528436916257636364) (lf 1679437) (lf 1679437)) (lf 679987)) (node (node (lf 10182836931262867980292) (lf 102266795671606) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 8043645207327418089526) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134467) (lf 7969732112650693017622) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (node (lf 1482909) (lf 8634085138372831739968) (lf 1482909) (lf 1482909)) (node (lf 14698561738) (lf 7969930278730879074340) (lf 14698561738) (lf 14698561738)) (lf 3162431)) (node (node (lf 56628003282983) (lf 1026906484464451612) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 981902374027870294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958119) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 14362435670) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 1053942375476805672) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167501956) (lf 1144037459111051360) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227)) (node (node (lf 1302673) (lf 10469900316) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 8634031084182186917932) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376005711) (lf 6125039689778361270292) (lf 6376005711) (lf 6376005711)) (lf 16712130743)) (node (node (lf 118209782145171) (lf 12483166266) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 8043645209526441345082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 6789149501329412243482) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 10625756967207516225552) (lf 139653278580836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117023) (lf 8634058121173113978952) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 7969876236634862157862) (lf 53332690018337) (lf 53332690018337)) (lf 3211601))) (node (node (node (lf 303109) (lf 128652189450280) (lf 303109) (lf 303109)) (node (lf 8633913991695749628042) (lf 1008916274136809512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1477229061658452036) (lf 6124985642184786214924) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 69826572574827)) (node (node (lf 401425) (lf 15704342568) (lf 401425) (lf 401425)) (node (lf 12282405043) (lf 819754095744565300) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 7231871355800711905300) (lf 53331750363153) (lf 53331750363153)) (lf 140204310388927)) (node (node (lf 120409073901723) (lf 117661166649416) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 1008908578629353530) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882121) (lf 6494001599448057430048) (lf 66526426882121) (lf 66526426882121)) (lf 3457321)) (node (node (lf 2886000675) (lf 8264916049926136627228) (lf 2886000675) (lf 2886000675)) (node (lf 12953575609) (lf 1117002666804641864) (lf 12953575609) (lf 12953575609)) (node (lf 15772459235) (lf 7453367408067613327408) (lf 15772459235) (lf 15772459235)) (lf 3211615))) (node (node (node (lf 145140366835716) (lf 105562445316160) (lf 145140366835716) (lf 145140366835716)) (node (lf 11879686285) (lf 1144037459110920232) (lf 11879686285) (lf 11879686285)) (node (lf 120410416455883) (lf 7010456379322219577356) (lf 120410416455883) (lf 120410416455883)) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112755220) (lf 963869283820683316) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1008921229187940496) (lf 7674728321559367811092) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227907)) (node (node (lf 10805813403) (lf 117661971955796) (lf 10805813403) (lf 10805813403)) (node (lf 105015911276699) (lf 918839884616663104) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930377) (lf 7453277329477995986980) (lf 136904298930377) (lf 136904298930377)) (lf 3473717)) (node (node (lf 55528894341157) (lf 9371810766343270563868) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 8781623057767711047736) (lf 15369789605) (lf 15369789605)) (lf 3441003))) (node (node (node (lf 112711552868493) (lf 128652189499498) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 8264961094718503436332) (lf 12819243183) (lf 12819243183)) (node (lf 44535388872717) (lf 7010591487311040937996) (lf 44535388872717) (lf 44535388872717)) (lf 2023603)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 900819988549009462) (lf 101717107957927) (lf 101717107957927)) (node (lf 8043744303020015894674) (lf 7010555464011580047382) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162383)) (node (node (lf 6375596059) (lf 139652339056726) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 1026926275673751616) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 6789167522324991524902) (lf 120410617757850) (lf 120410617757850)) (lf 3350935)) (node (node (lf 10847144907794660253730) (lf 837764092583575592) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 117111747289283) (lf 9150593984532266614870) (lf 117111747289283) (lf 117111747289283)) (lf 1892519) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 15301959780) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 102262098051112) (lf 1400875) (lf 1400875)) (node (lf 15503909065) (lf 9150639029324633423974) (lf 15503909065) (lf 15503909065)) (lf 1630361895557480490)) (node (node (lf 1433739) (lf 12080021544) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 963864885774172204) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 6272631656766815633428) (lf 7449862223) (lf 7449862223)) (lf 16577781975)) (node (node (lf 117659959222418) (lf 112163071557696) (lf 117659959222418) (lf 117659959222418)) (node (lf 35737953558581) (lf 7822320309438543102010) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577667287) (lf 7010528444612839030810) (lf 16577667287) (lf 16577667287)) (lf 3490077)) (node (node (lf 123705863938193) (lf 15704391786) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551833759) (lf 8634085142770878251080) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510288929) (lf 7010555475006696325162) (lf 6510288929) (lf 6510288929)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1053936880133685292) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 963886874261880872) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 7010429357724455305228) (lf 14564335817) (lf 14564335817)) (lf 69826438291535)) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 9371783757939645825076) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298454544) (lf 6789167512429386874900) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17114710206)) (node (node (lf 8043618172539944263818) (lf 126457259802696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105565532897460) (lf 1035930176393625658) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526963769417) (lf 7969930276531855818784) (lf 66526963769417) (lf 66526963769417)) (lf 3309867)) (node (node (lf 15235063971) (lf 7084360458003596869660) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389089) (lf 8486511192379956658252) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 8781532981377116962864) (lf 15504007363) (lf 15504007363)) (lf 3342687))) (node (node (node (lf 221195) (lf 112159515082828) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 128650377510952) (lf 3288719403) (lf 3288719403)) (node (lf 129207314784459) (lf 6789122472035066576908) (lf 129207314784459) (lf 129207314784459)) (lf 7584211025)) (node (node (lf 10403111059) (lf 119858847760436) (lf 10403111059) (lf 10403111059)) (node (lf 12416622757) (lf 9371954894725486215220) (lf 12416622757) (lf 12416622757)) (node (lf 6107619411) (lf 972858889681436692) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 88521223348365) (lf 126458065109076) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581243) (lf 9150539929242110165056) (lf 1581243) (lf 1581243)) (node (lf 1117012018962530504) (lf 7010591500505180471332) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3408183)) (node (node (lf 125906229436549) (lf 954848890426392604) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161633475) (lf 8634112170965712289876) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 972888576495386698) (lf 1892455) (lf 1892455)) (lf 3260783))) (node (node (node (lf 7526974222789667537028) (lf 94568469331996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920055308) (lf 7969822179145682452492) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 135255098540210)) (node (node (lf 954848892909928580) (lf 125356540198966) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 954863184077553718) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257522515988) (lf 7969849206241004863510) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293455)) (node (node (lf 10805829787) (lf 14630649946) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 1144019866925006912) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 7674638259462424887334) (lf 69825498701855) (lf 69825498701855)) (lf 3342661)) (node (node (lf 127005875298467) (lf 1008900880973791272) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840344261) (lf 1008926170815397978) (lf 125907840344261) (lf 125907840344261)) (lf 16577847527) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 963856091493089308) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 981890277923356712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 126457663258818) (lf 1117021358502314090) (lf 126457663258818) (lf 126457663258818)) (lf 129207851638955)) (node (node (lf 1695919) (lf 13422362664) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 1008900882047959084) (lf 97318457409680) (lf 97318457409680)) (node (lf 1695947) (lf 7453223277486374420500) (lf 1695947) (lf 1695947)) (lf 8120901689)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 8486403096093294919738) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577650839) (lf 7969822186842263846938) (lf 16577650839) (lf 16577650839)) (lf 3244321)) (node (node (lf 1008894837821505680) (lf 17046683760) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9371810785588751483038) (lf 9150611991234194735176) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101198496) (lf 8781623050071129653290) (lf 15101198496) (lf 15101198496)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 864790093830291508) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 981902372551442472) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 7969660049559096819724) (lf 14564270277) (lf 14564270277)) (lf 110621361574202983892762670)) (node (node (lf 11879587985) (lf 119858310889516) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 9150449850652492824628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556937) (lf 7969786154746709934100) (lf 123709085556937) (lf 123709085556937)) (lf 1040449)) (node (node (lf 18143888236565) (lf 139651399532616) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 7896107289032050409536) (lf 1531963) (lf 1531963)) (node (lf 119311441764553) (lf 747687704405524516) (lf 119311441764553) (lf 119311441764553)) (lf 3522861)) (node (node (lf 12013887651) (lf 8264961085922410414108) (lf 12013887651) (lf 12013887651)) (node (lf 12953460897) (lf 9150639015030982262860) (lf 12953460897) (lf 12953460897)) (node (lf 8634112179769926238370) (lf 7969849224932702535736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424613))) (node (node (node (lf 1269899) (lf 116557561593940) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1144050653250650152) (lf 3154468903) (lf 3154468903)) (node (lf 8634004080183119200394) (lf 7010501415318493364236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974931)) (node (node (lf 14161240211) (lf 128654940913716) (lf 14161240211) (lf 14161240211)) (node (lf 828761849185206420) (lf 1144013269855240244) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698586323) (lf 6125012669280108625942) (lf 14698586323) (lf 14698586323)) (lf 3260681)) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581237) (lf 981890279399964736) (lf 1581237) (lf 1581237)) (node (lf 52232909840411) (lf 7969849213937586257956) (lf 52232909840411) (lf 52232909840411)) (lf 3440955)) (node (node (lf 1026919682161262724) (lf 8412724189696705167388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55530505183301) (lf 9371999948313946046548) (lf 55530505183301) (lf 55530505183301)) (lf 1612353545167495206) (lf 3482023))) (node (node (node (lf 385041) (lf 109961632350236) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 7822320301741961707564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 8781623033578455236620) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479)) (node (node (lf 954862087519248516) (lf 139650191573046) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 100617327796375) (lf 8634085132875273601078) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530389) (lf 6789122479731647971354) (lf 119311307530389) (lf 119311307530389)) (lf 3162391)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (node (lf 96114251527134608588390430) (lf 8265096218100487585864) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664186958) (lf 7231952430489609371686) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195211)) (node (node (lf 126456052375714) (lf 1144008871808172072) (lf 126456052375714) (lf 126456052375714)) (node (lf 117111747289221) (lf 1026943867859796064) (lf 117111747289221) (lf 117111747289221)) (lf 15504023753) (lf 1138728))))))
set_option maxRecDepth 524288 in
private def p28942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3347444f27808603d2779c49b1de539263468e489c6301847184e29808638a2122c06104891176031845c80fb017403e407980ba01e222fc06308bd118e0318462845f0184117422780c2089a114c061045108ae030822a9bdb01846f6422d80c208b203bc05d00ed01d602e807480f7017403d4de780be379a09ac05f026904ce02f81328273017c09c4e0b87a2382a398c73104393b4e769804c9e4b05e473a4f018b2a10b47804f238b76009a790c23d1e3f1d3c39ec7df0e792ace7618ab29dcb05e40894ec784b602cc1d582908e2301640b683410e22048a731c6c7031d1c4610f8ec70e211db63da876c8e5309940b68ee50e52398a78ec2e70e591ca639487e70ed13c6e17480af02e21cb23c1c76f0f051c2e3f9870a9e331b240c74def82f20282206c02508191cce399821e8deb01846f7408b8dea022a751c0c309360282737cea300d91c0e13882a28de7022c37987e70e0639ba78bc5e903f93c563168a5c9de710e47794f1388ce132a749ce9301153c4612f8e629e1f030c786477f8fea1dfa786c06104d60282230c06308c11bbe04586ef0fe61b6402880050fed3c2e05f819e9e131ab42c44e9581163a540824f0781763c12232c06308c93c1613680a09e0710a42584f0180a63abc0c74eff8126027c14f4efd85d21cb277dc02b00d93be604982a29def022c3798ef58dba0142779c5ef08453bc62cc84cc8df31be40454eef84620a7a776c08f1dd7026c14f4dfd8b2237f2774c6dd0f213996377808a8fef39940f747e38fee1f8c3344ee7840e00bc0264ee586820de2771c6dd0e853b86056820b04b21cb276fc3ab05293b762c884b69ce70584047809b0d5a0dfc1d282a28e5b3a7c3da872d03da00340028e729d3f1b843838e9e9d273a4c0f8476b8fb21daa73cc08b1cf2063a76dc08f01360a8a76cc23105353b36066816b00b20d0417481231d9a3b5e74b870e8e6f1ed439b47758fce1dd276ac3b50545390e7218eb89d473a8c04546f18de2022a6fec08b096e37f43774ed39d5e0622768c0a500d2013c767c6dd0dd13b36066810284370d0410d4ecb89ae15c42b04ec980b2086a3a5c7f70e95266e35c899a8ebb1fdc3ae4ec78fb21cd2753c7950ede1bb2126c05d0176093475346d78dae1e52762c8df1d872564072888c9d8309b40fd472f8e9e1f7c3974ebf84da395a75ec43909951bde37b808a8f331fdc3cc4ebb85560b2270fc2ab06891cc63988e1f05213ae615582c69d6f05fc1d14e9181723a42755c49d0141397604780951cb9194604986509ccf06047334e8185563aaa31bc6f50e56022c31b81f28e67022c74087329d6b1fcc3984eb381163a4c7314eb18fce1ca2757c71f0dbb1f9c36e4ead81163a540854eab858e38ec1a2475b8ff21d6a754c09d07451d2e3a582c68dcf1fd437342939cc20a4a735c6691cd61eea753c03f00e93a963fa87329d273a4c3944ea38dde1fcc37246d781161b5c37c4ea18de6022a368c1af03dd1b36057821301161bbc37986cd0da21b643818e9f809a000c0814e9d82e6040a74dc0630932028274cce9501151d1e3a3808a9d2f1f9c3814e958e063a4e3f386f28e8f1bd470c81028dab1b543a34e9180ba055c72e46ff8fe61bfa747c02f015a3a360268e5f8116397c36c4e8b8fb21c42162c2c5112d39be0fd82e102051c9673787249d1305ac0814e8784f20c3a742c7f30e491c363fa870c9d07022c3868e818fea1bc273fc71b031539f60c48e7b811639e672f871a826f017c09b4e77811e0a6a73ac0cf02251c1638287d90e5539ce081804d1ce31bfc737c7f30db139b638e86fb8fea1bea735c7f90fc1078e03081e29cd31b5439647cd8fee1f32733c2f502253996396808b0daa1bda0f1c2750455076e0ed801703c5398e0d781ec9cc3022c3a08e5f8fe61bba72ec03d00e9396e0478e5981220e8a72bc1b103f539564fd86bb13fd394e13c8e51836207f2727c019004a076209dc05f02750e7635c86c115550e6e1ce809b0735393604e839e9c970fd42824e3b9c761d6a724c5410d4d391e0dd81bd0ced391608f81469c871fac720c7f70e9538fe34783330d4d38f670780268eab1fe43aa4e3b8ff21d2271cc4d509ed38de15481e905d51f963f286688f371fb43cd4e358d121aca3d4c7f90f511c5638a874d8fda1d32719c021004616fa718c275044d133e1fe8480898f131c04984ce9c5f149c716c4d309e938ae00a8023080d09160d98245044d38a616a80d301e937e61e88df89c4f018c24f83d108c9389606780f49c47178c33b4e2181ea00840ef4e1f8fe61d023b3c7f30ecd3876049809d033d386e20f8697083938663ec87049c2f127c70ac41f1c27178c2f586769c2302640134e0f836a06dc33b4e0d8d2e127c20f4e0b893e1072704c0d509dd381e33586710a41381624684b48f5b1fcc3d641a7819e03da0d0c1a7011e0682589ca7b06b62c4a701c6890d4d380634586a69bff02fc1e082a29bfb1fcc3c64dfb84e2194a6fcc063093e11726fbc5210d2e37d624d84311be70f2420f4df183ae07540134def84ee08aa6f6c1b9044d1ef63fb87bc9bd711142b14de98bf2378225ec4bd098a02826f3c0df026937966f28bcd0a522fb26f2c52d0a662f226f1c4e109c6009a6f0c1b904e6080a18fc31f065228426efc28d0475) (q (ReplayFast.packedGroup 6 0x311c68282351a0d41d626f856c9f0b02547c250738bc219da838c05d00be33f46438145189141be10c83470c2a1f2e3e58760a0db072c8064ccb8b521712435c6c30d8221aa63dcccb028631ea835c05d00be33fc6268145191141a62668484a0cf00ac0278ecf0fa9347e34686a698b3050c62c4c77998e347c0a18c76a0cb09cc0dc81fca0c739c4081506184da394203cc04100f1417e0df81c10ced417602c82570ded3ffe7ff836900ed3e261e48f88a0b7033474a5059a012119282bc05b09261ee282ac26502ea3a82829c2fd022541462c68586a09f05fc1a88132a09b02fc825c17b014141262518422a08f09ac14f50458936132a821c26b047e41060d98226a037008c80d8de301ed40fe36086b9176140f681d903d0d761afc5ba503d984a1b245bc503b8d821ae43628b76a07313947f1503788d611a461c4f2d86761a34796817b06ba067281ac53b0f4e1b8a819c0c1017230f2818c02b08d601aa817c55f088d40b602180faa05717e41014f2d82f63cb2814c0b1091a3a52813c06104ea0282812c6231c4d408e2798538a04303240668c28a03f037409d501d808e009a796c3991e5a0e6a80dc5b70d3219da80cc257035a08cc10e50178cb60a5280ac519202705f406b811a8f9f127c3e74e9982ca3a64084501182fe0d4413a8398a01f0d4471842a58d1e0cc4353429d854a024414e4ced9b0a0b94676500d8b4e1712805c4d30a4a13da804c4e50ad103fe068813281f303fc00a80f8a00f0fd4286500589be392a801c4df0a09400613b82448f9f0f4420f440f8b861efc3e74405880a00642074fff817a01e27fec753058d3fee26f85069ff31e643de85c30cc613d27fbc4df0a153fd634d830c9fe713742844ff187f614327f7c4dd0a0d3fb615782de9fd70ff42ea4e3b9c763aea7f4c79b0ebd3f9e2d786209fcb115c2b34fe3825a15a27f0c275073d3f7e2d985b1004d3f7626f85668323065c0c880a09fb709f43274fd981ca05227ebc1b304513f561c286b49fa716a430b4fd18942193a7e7c4d50ac53ade13a83511d6d3f3602e80b901413f2e15f8fc9802a07627e3c3c9086610727e2c04100ed33be0ba817319dd3f0e37f86e49f8305140344fbf84b60eac1bc4fbd8b6a18827ddc25b07561bdc3b683789f7302a4236803700d93ede054846d006e38327dac271093a193a7d9c17d01ae04ca7d8c6930d653d860348f6103153ebe0be81129f5b05c417481029f5713942b34fa981a205dc0a581329f4f02ac01b846f00d93e96099813701be159a7d1c0c3053d3c8e2de8f229f43008c06980d5084a17de2f885f70ced3e7e34a86b09f3b0f541e986769f370d9c07b473380b209841a087328e4b1c940f74f9984de0ed47c54f978936107a7cac43708453e4e137829a9f2309bc05f83b905353e3e13886b29f1b06ac773872503d93e2e06182a29f1310d420f4f87891e1ee27c2c01b02253e0e0c080a09f03008407a4f7f8d261ad27bec02b085211bc7bdc04f1ef33b3c0354f778c861ac273fc6ff1cfd3dd60c0826f076a0bd41cc4f7386ba0e7a799c25f035e016475086f71d621cdc7994f7184e20a7a7b7c09b03391ca617187289edb098c7504f6b8aba049a76ac26f1da93da60bd819c9ecf0ee41514f658a7e13747254f63822a008c20e4f618dce1c727afc2e71d110c1618282fd0ced3d762d786269eb71bf43744f5985ce3a2438281f09eaf3ba42584f558dbe1b8439086d5031e1b1c14a4f539d5e062a7a8c02b00993d3e15583429e9b11bc0354f4b804a077a7a4c49b08393d1e21a841c9e8b179c2124f43820a1c140f94f418936132279fc02508113cf621680529e771ee473f4f3984fa194a76bc1051dae049279bcf2d07313cd60d78e851d6a3cce0f6821f05c20cfc1cc4f318a1e175c2124123867e048a6f9c4a31be53cbe33487489e5b09f435841b783b206dc3134f2b879210d42054f09807e02e41288f0382b601d277dc33f074a0e62770c6dd00a53b7e1e4840a8e63016411981ad0e610f3e0348e170dd10f361e783cd0ced3b760b787b89da301347388e889d1f0e641cd827d1cdf1a4c35847558eaa1d22732c0c109910c4618881149c433ac478843118d360c2a184c3090cde0c4270bc6dd00991cc612b87309c1b0154737463784ce18da3fcc1651d1d1fd670685208fe70f4470b471184c21c4210dc05904351fb60588f028fcf123c76e47e584b63b7a3f0c4971e111f7e02a8ed08fbb010c71047db82ca04123ecc1651dc11f5602a8efa8247015c091406d80aa01b210ec0590439049602b8124824f015c093406980aa01a2224c05b0891111e02d84468897016c225406b80aa01aa10fc059043d113602d844c8fa31fb43f2477b8fda1dea3dfc7ed0f7d1b3e3f386ce8dfb1f9c37e47b98fe639923bec7f30fa91dc63f9877c8ecb1dc43b247538ee21d4a39fc7710e7d1c663b887188f3f1ee43cf478b8f721e2a38bc7b90e2d1f2e3ef87d08f931f7c3e447898fbe1e223e0c7df0f8119a63fc86688f8f1fe43e547b78ff21f1a3b7c76f0fb91ed63b787b68f4f1dbc3d347958ede1e523bbc76f0eed1ece3da87da8f4b1f643d947738fb21e923acc7d90eb11c863ec87208da71fd43b946698fc219a2008c6d300211b3e36780109da702b47694f29868205b413083789d13) (ReplayFast.packedGroup 6 0x67286bc6d90099435626a84f4840b06ac102424586920912869c16501663a52868c2e1202131460a2813f18a1433e7fd8406a19b0514053806aa1971bf43874f5b8066029c7ad50c98ce2142a863c2e90fb1431611c806ca187060c2cf50c18b021ed438444b58dae12d285fc14f033932262af8c88a17b02bc10582590f723a5436c8003009942ee1de859ca1733e2c1b0829ea16f06bc3fb50b5839e0b3c859ccdf0b951b4612f86d09f1b081c7c650b19d6207ba102c20520f542be0b2818ea15b190435950ab87763e2a7a9cf531dcd42a6306860b0b5a1752853c2651df93d6e0a28f5aa14b1bfc081407380e6122282dc16b20b5428e0e785ca9eb701ac7ad80e8a143169c2e1509f9e5e0b1a84ec1cd213720048065099855207342d3900d0d0a39aa84bc6d307c942561b380faa12741dc75d50918416081c6a4508d86ca07727dfc1671f7d42267388108a0f709643fb50738356099c0f74ef589623bd43c850718032007c0128de30a1141ae3ba8780a003384420f4f258946107a73ec5b50c5135ee2f78e509a43224443e832510f1345e04e8093034934561e5845c9a27059c1d48e7c9a1b1a543594d098abe049a671c1730ded2dc61ec867696bf097c0f94b5b82e2042a5a7c40300861752583c15301fd2bee0cd8b4e94e3128430c83d908bd21167378f7f0a7a336c2ce88450b363c9417e84dd0a0a41cc6fa484f8322167a424c7c70e911f4e08a83128ecb19f433f86810cc2197436186c10d8a21243e98765109e3dfc1b68a7115f621641c28afd15ca402408e834495f73dfc1b68b5f15d240241c8811d068a2c42538cf7f1cde0db45388b7115d219041c88b7316220d0c1a28219023e29e41b489ca94e33dfc737836d10b20e145828ae50c820d0c1a28b070432047c5388369138121264248b0110b22da2424c849109f2bec42c8b5a90933dfc737862b04fa338c4278859071e2c1442486470c820284583819b0c26111457a8b4f8986167a427cce31efe39bc13e862b16e2213c57486470c820e5c1c880a116e62c443098615088a110c10c8b4f14f2130c037848499c739bc3158f7f1a120e2c5b88b5f0c823eac6718b729a1339bc3158b0515fa19047d58b0719c7110c3094ce18ea61fc43504c8191b622240728954989f045400d80a0989707f400e80a0988b1a44358487389ba21c634d867690df1534725486587c221862d485c28cbf197c330907a90b31a541c586b490af13943e785669083137c2cc85691f523fea41dc5af1eba4004310483988ae121a3c5c78b0f85103e2d4840f0c25208e31685ab0c25203e020807c901735bc6c086111b1120162d485c510033ff43e247258e4a0142172c6111af506de4038805101e06dc40083630ff6203441c883106c63e1404b809500be0b9408f880b0d4e1a2441183a310ae20ec10c88610af221ca41dc06100be345468682e31a2d202e02f805d211a019c00d80130a9603dc42085991016018c02e84849047026404b806300c219ac34586892111204634486b485cb41f440841b7901e0d8c40281b7101a3e1441d882305ca21bc41d83631046025c030801d00be047c42c88710432345467082e703f6343242cc06300ba01847ae84850c4e12fc2da860485cb3e1404b809500c60174030801d00be21640338c4b043221c483e8865023e42346268c4504060b942da8c4f0c5219041d14c4b80ba018402f8c4b023e21be83e886490d70fd426648678396172a420c05f00ba4234838906b05ce210464048638c12216e2a38d1e90af348467182e71a2520e604b801d03f520c62a28d1e836f06dc3608848836f203441c81b71061211626e88138d2614820dbc363102641d41af885b0d82215c031805d0026018402f8863108a21bc08f831b036e313411b8d0890af1b04030805f10ad216e360806100be086442bc8450636345408f8862906320e41b1881310d620347c2907d0d7220c442b886710b6047c84848318d82018402f908710c621bc08f82191a2a0c8441848578d82025c031805d00c2007402f885710c6019c08f8c4b211a0864101886f0c821892848c09700ba007402f80672121217e360885ea12307ec846508780c601847ae805d003e004c843508f8c561ada846cc4d188a0b9c624508b8f3e13d2844c6530c5142166488c89028230d2406c80d210a207241cc6c11071421e2438485097e102a842c6c11035420e2a485049a23171466fc7c10e9d337615482c899b714f47f74c6d8c7a1ecc37b4c5f991a05046164841828a336a415c237046631b2413cc5f046a352a410c8210392073c4154821904e072c42048198396332a409c6c1104120361b1880c901f204c363881a901b025c00e81fb00360cd47c2801301ea20343fd907f100a41d400d8013066a03d40468315012a200c40387ff1022047c40788191a22420c2a5819f20e120663ff8013003a017c66f81e9040e206466e85fd03bd344618a805f210634442888d12a1070ba41038e80a0ff15047f7507580c6017c83a480d866a203483f8804901b1fec40180e5101941fe3fd88070036004c19a80f5012e00740fd83151f0a41f483f50818872107a83fc2ad00be200c40882c9023e1d246408c870eb60ba41a2507d80c6017c2b54617888a185a83dc4f720f30b2483bc7530f41341602e806100be))) (q (q (ReplayFast.packedGroup 6 0xc5e8d48317064622628eec5a90c29476e665873f0f8947660e58896a3af073c40251d58b561a1431681e90bb5474e2508b7108c9453625c914ca3a3009427751cf8d12466a8e6cf9d0849472e8a385ca97f31a447ea4bc38d922fda5b5c6c9130514c65e18bf916d614c45d851c1a38224b28e1d1c3126547262738df0a38f036c08b51c589ce19da8e1c52712c54706295894ea2ef0aa40e49176a35f1b0c8d751bfa34e26128dec6931fa914c626a84450a620f7425384f508e21e243ce51bb89aa15828dcc017004a101a8dbc5330a6a24ca891c28b047541a6192832711392fbe4c2893d0a6225725e7c32311652f1e02e8063011a02648344b85970a448c8d5895c970b2f1c5c28bee978f2f1c5e7852f16fd2e162948535170946d649f86b912793c6e67a8d851b5236fc1328f1a97df2e6c2938beea367045418451b1894217228d7c6c115a946b6340867f15592b065608329141546ae2968537125d0af6499852f12c50aee15d82bd004d40a602d9028a35323a418c889ca34f1b1c4ce51a58d961b1c4924c119822121a8d1c487234302f4266519f93064676364891ea3370cdc35351998d82260a736c0e91cda062a8cbc31b11e9465615d85b30ced464e35d91918d7a260a3e9c383056a1f4a8c7c1c9058d46362d985ad2001462e26e85410a094626251841c9003383c0ec46618cc220028c3c03d00e9458e0e79162a30b008c00c80f4a3071a642dc8676a30302ec03a4a0d86360c9c50649f5839e27d28bfc6970ced45f626f917b808e010c2854a39839e072451c506d8f8241b2432c3e110ca422e84587c2a2f3073c0e689f0a2ef0c641634ff987c63fe2430c3e310c21e7427a51758126027c14d5173817201d28b8c68d0ced41e683c84faa2df07344ff43338d1e0ccc185439387c6170a097c12f072615a48b6c66d0d6945ae3a787c1201919a615486850cd145a615482c6a2cf1a64187478b8646297a2e4c6890d6111d623a878b0b9121863e08860a2cb00fc03e4b7187ae2dc28b1c1cd13ed45860338474939f128405047558cda15a2175c2eb0eaa33724e6c9cd0d8a273a4f6c7c30f8a1d4c3cf89ed0599457e24c859a93db199c27c49cd93da1afc4e6515d9c8244ba098c4ed026215a28adc1cd2019456624c845ea2af0e448aac6950d69454e1f18e2ca2a30f4424f845e90a30eac3568850a22f1a4c33b4c2189321332608c465093212225fdc063004e03d488b4be5813a0e825f0cfa90b392d8e1fa80f50a152d865b186bf0d722d825b1cb630d8a2fea5e6cbcd0d8e1b045e74bcd979a1b0c5f04bd197a21aec35c8be097a32f8c3608be496b32d6435d86bd17992d665f186c717a12d5e5ac86bf16ad2d665ac86c517c930366108c110d761ae46064c119842303c3608c1098431af436386c31849302e35d8c0a96d71af43638c2095af2dac56a86bb15ad2dae35e86c715bd2da65b486c90d8a1b2c6064b6996d61b0c3608b6896d72dd43638b6aa2374544362911aa2a32b8435f8abea29f00640ef514d898202828a5c4e7004d45261ec8464a28f1e7c3e1514584ee1ada8a1c17d01ae04d28a0c7eb1c821e64164866709ed44fe06084cca27b16a48874bd797ba18c45eb513b8c5e18d45ec513981ca224a89bc027057a44ae2748676939f1ae44e74bdb81ca21f25bbc62d17b52db65b686c90d9644aa5b6cb6d0d7a1aec5b44b6d96ee1b1c5b6513587c238ba55dcabb0d921b2c56a4abb95761b1c55e51338c0210725b9c4bf0a9e166a5b3cb670d961b246044b6796ce1b1c5b9513187ee1752897c31b19b944b60bb80a095bb2b7435d86c115c1300660086bb17fd44ae60786bf16d144a60728886a24f0c6c193889899233314648859119912d5e35c8b56a24b06e4139822e95bb2b7c35c8adca24714c42998525171544862988525125d068e0bb81a2a23f1b1c5ee511d8d72239288dc6b91581438e0bb819e9deb02c477a4f61814e3d82399c16d0e653c060588f009e3b1284871482b841a3c72413c82b104d405e05b9016a18b02b40c55051891e41427d0c4a31f4100d601a90c4a12308348484d0982de34227a6c0ab1e9941160619044a09b09bc8264fc180663f027bec0ab1ef9086e130821a8fcf02d43f347e581661f923f0c1750fc11f7e01587dea20306ec88050f3808e43ca873c48d21cd433601990cca23305e408a48458d262112815c27b20553ffe05e8ffe9f5f035c7d747d5814a1f5286fc5e521bd091613a82449bdb09cc6f651178796142a88ac12d0ad5444e0e7823ca22306642cf510f839a1712886c6892217152c35351098a7e1412883c38b1a1944161368200a207033c00a80231fde102a781c0b91e05440617781fea1ff06c40ff50fd9f3a3e5a87dc675061d43e6738804e9e5b0edc79650f7817a01ea763c2331d8d340625082770c3a193a5afc1af16bd31ee02180fc98b331ec6914c5198a231646804ba78d361a642104ba197422e9c3168bac974318c43178ba0879f00ac1e750f5835609940f650f3847e174c878c1b303b943be26f85689c1b02ac2488e0ca1db19dc1e690eb8b72009a874c3c91e91439e1e38469088d43962f38f24a1c7187482c43cf814a0f3a870c0ad009919362dd84550c41192e325809f0c99437e33586711c8e437613681fca1b7010403a50d986c2) (ReplayFast.packedGroup 6 0x4bd61059286a5e73f2407a52f1819a0412977c43d0b454bae9758892a5db48a407a52eb8d76223a092c0cd02494b7e82f8226a5ab05fc1a88fa4a187430c96a842725be336c87452e98aba04d296fc18325bd4b0e2e992c2a5cf417c7184ee39dc60a42972c499099539e612d8e78a5c7179433b52e1841e013296ac18325aa4b7e281859ca5bb10c487452db8056013a94ad295031d4b5e96c893ca5ab4b5c283854925aa4b66360893aa5af060c27e859ca5ab060c49e854b0b394b4e03388c693c300544f05017808e009c1f992c29cc3097473090168e6330cc61687311861278601184088eef1ddc37649bf937e26a40f489e0a5a306e413981faa5774aec10080db0136044a6abc0d71aad4b3e24f83d108494b3648d818711054b2e86f90610ba94b2624b863ea58f115c2b652c5819e045a8afc27b040119868af85668cbb039466e440d8cba19820f0c047081a0782259c48d09654b0e02381e0a4d319d493452c18b02049438687ae9e9f188c10b8f4ea57f0e241e152bd808e496201dc177026500461e3803b00214aee72381fe904b018402e825310494ae62f78f88a56f07641ac8e30a56b00b4065813f015a0494933804ea567440421291cd004a0be40ff52b185ce083478852af82e6144492b40eb8e021bec07552ad80c209cc05052ab8196058c0924f7b885611b47bd41c18456089c0e08620a18b163c0b490c4a55302f424c847b00ee006422e52a78b5e188a3bcc7990ef136fe1748dbea54b4a8475d52a399ba4a8683b900aa53f0db435a529d815e014294dc6df009d4a661328378a52f187422f4ecb823e3b2a94aceaf009d4a4e339866b061d4a4686485d4a51f17e48e0501784ba405a01ac0a90069411621c90449f83029c7e0528d819e446280dc025203539ce1348e729f77059c7dd4f3584be3cd27a9c0ad1ea54a2e0b29256a51310a4018804ea50f1cac36f804d000a07ba82dc05720b54a1634486b104fa2042941c6910c921aca940c11f0ac149fe0728ebaa4fb0114203527b81823aaa93cc19b24e949de35a9275871e0e34050465181221942939c05d00c6121a938c7cf1f2e1202937c10f0a4149b6087830ea4d748d491c52698cde1482933c70d0db5499626a84f8a49b0dc4473522d808a03ea8e2c17b02bd41a634d91c4979f2f3c92690692459498e45a86bd115108ee10c823a94fb29f42948535167d2de626e8b789093212430a512b867a35226cbc3fd0911353e1f98d4789c2142a6a2c6972255319e6308d4f046a351a632cd951a8608e46324827904e365c63382391a894966031925890e348d4438521f811a025c14d412b8256487a930c26b045521c62728870a4bf09ac13886229b4309ac1134d5782fa0452637cda118de08e46ab4e77813639da7c9d23b1f253d3601b8f4ca4bb1ae492a525b82fe04ea7e4c0211f9149661e58026a4ab49544725197a32e236292bc0c90209495619388b4843b184410e43d787ae1172929c30f0616060408a51c9a49648e48e452519b52082c6c2524f84f207f2926d0691199492e157887088a7114c2404dcf8682226a188c311061137366df8dcd0d5a373a924c1290ad1491e34c9245a46a19da921c02d009d48c63e38614a3570f241595091a462424469d42bda3560af210ac1c9042949060e48eb8a47f0c3c91ec0db0ced48ee048808f073d48e634d912a85670ac41598026a46b0adc91a52378a36145433b46558122024c32a5231841e48c291ac2b9004d470613d81fc95c324b4299893295831a6c27482b90ced258e33a830a8f1724a44b1878b15c1258e1928ac086df0dbc48945738ae625c42bc8962a24344848e0523392f615c44b75231a12235c2917c2bf0ced2f3e4718bcf124d48b61948896a457249c47e831d1165489e3479226a453034c06a8676a44f0ae41855225864624a2571c2ab05522b8a911c1a502bd488619188a88e6706bc399521f89da15a290ec4d70ac5486e34e8b68a4331b046f2521789d6117a909c95f0d76256a5fac6bb13412b1e567852f158d2ec65fa852f17612d465a886c90d7e267a5a8c9250d7624a2555d21312b92a2e29a894e94ff29fc29a8529150129fe545852f14fd29f659e852f16a129e653e86bf0d7629e253ecaab0d9229f290acb890d762e32909c93d0a4e25b2908d1eb124d483e85982c6a41b0c64459520b8f2a12ca33fc7650d4119ee33d867f17e9482633d86811611481e25f859aa40b1a7430643cf84720f3a901c091011e0e82900c3c9084147fe36086b9133d2f9e26a84d317cd28fe2698a3ea3fb0aa48eb51fb8fd61a828fcc6c10d8a24928f7c3e323dd27ce0e689f2a337153c8cd51f78d9224ea2ecc62d0bb13cb60cc859c832f1514418859d032e3cb28fac9a123e71aec4ce51f1897e155a8f7c3e116f947b61f08866a3d71b244ce51e9898612ec0504a0d941a236a330c6610b8943ae34b86770b6f16dc87551e787de142a8f2c02503b92de634b90ec8f171e2c5bc4e6b9cd640328edcea70961377e8ed8ddea3c7451c86a51e18f5246ea8efc7710dc9427e154831b213d3056363898a9803300435e86c7182922660e78898a3530f8c1f08b7aa33f0f8449d516fa34a467a4fac08b0f4a16023e8c1cd13e91a1e15486870fa11b3e36784950f02111a44cd16f14d915ce2b9857512c1)) (q (ReplayFast.packedGroup 6 0x95404f850f082e1f5c6138171275630bc1398c3120ba1ecc31e86ad18814eae0b882e91e863a847568eb1001a07ca7a1c00900163d0a3ebc4190fad41ee02c81af041641ea9d4cc43274f125c62053a587561ee438d86f70eda0b8417b8fbf1e52309c19f8c290e8e4dbc063938ea74705940b393a1984e0c0461b539f81b248f29cec1ad04be081c0f7539b818642be9cc8c3c8ff3030c61e9399018630f405f8c2b0ff230bc04881fd0146030c61e80bf18561fe461781bb037a00940b28093083e109449484270a1e30fc97c8c410b2a1b6436f86dd0dfe1eb4390938d0212161c8578c3705c21aa41d292028ff3016412f82070ff24e662478c409df7044c6134ec984ae08cc7368efb1d9117ce13c802101ba17cc33b92390d2e080a2f9c02104f217cc0fe53978dfe37a417083010212309a6fec48f1bf94e5621c8c3ca72700340f7437b8d520b8419f8391186e0ea41bd5391867e4e3e09e81328ed70ea40b3805904c2022c689876b027a3ca41bc8c29067e04ca9c6c05904c23a82787c25904be30cc7878c30a71708441038c3505ee30ba9c4c3cd20394e1e970804d185a00a40d88031004e0f3461c5385875a063a7b3c0bf1ecd4e0e0588050a703395c61650b780b242da9bfc2e126fb30c486bd011185107c6943872110560624613813d03e20b8c61b90d700b2015c6188c2901ae413a86bc7b90fee1b6400290e083e307c47498e850002435a9bdc2e71d25081612c87f7040a06bc616824518614de60ba8c408e4b000400587249dfb3bf46135377841e30b29b8d37118563b949bac0d718524dce0b78c40a6e3058c7d78c28a36f05a462047d784d2124420e841f0a1e14642eb8c41187e1ab40ba863d20a21e943eb4e3b9c76387a842c43521c92fbe5f78ae195c246dc29b8952989b313484249298a2e144c33b436f91d20dbc49448e991d223fa2eec5a70bb94dbe0568188a6db44e44af536b8a3e19da9b4d2351fe94d9e088869b0a4121de45e887701ca22da667d037199d334e9b38cd308da30f29b3c46f08d230ea9b2c341043d4a3e251928f0bf20094212524180b24902833c0a520cd03f601e80fc896711a4259861126c71e3c3bf8448a6c3011407e44b388d212ca9afc0b1085a12dc774804ea49b11ec8a848e9a49a23a289cd13911c94d76454889d030e21d29adc0dd02654d660fe83129443280c8bc8a20a6af0d7c1b180f8a6ab005c012840aa6a7227435f88b4a6a313748bf509f8d02427a413c371104d322e269852909ed31466288c8a9fe30ff493948098a923fc2192c803064a20229a7c013003a077a920c2610e8d48c611b8235193139f603180611cf91ce611d821924621ce223bc06708ed33ee1b08357036d19a62d584d70cd1317e62f8c8498a7314c67d814319193c7e9208f1f047531560a18c54904f01740308826a69b025c04a81b707314d2e0a0818aa693140c20553478a9a401a9a2c7cf1f2e12129a1c02500460afa864c3fd21923faa9a0c06100c63d7299fc5b303a63faa99ed06521be188a99dc6c30d822c0299cc59102d2063a55ec6c115794cde465933591de039443d5333864e22aa998c6c311512b4e064817302090b1610882c494d303240834a07940e2b4c0e58a689e97011c7a5840aa2c7458c54c81c9148d1d5e33282c68e971d2c3ab52e588f602f4972532f91c21aec472532d9efe39bc2cd859d071a0e3c93d532b8d822382994cb810d822e0a993c7a70e454c9623f8fc4a6471b9c035532181624a225cdc6c717354c7e47181cf13194c6e2998982a46703944d445738ae648cc4c34e61816e398298ac69906254c361558219068d4c2e20b860c8e5f16d431142158e5e08528cec7b70e913d3e2da86410c45377e7a7864113024c2c8ce88f5261a25f44548ddf262a4c7446c4f4fa6161a44359836d233a23d44c1930d12fa22a46ef83150d92247c19a838511b224240e6931d1d7226043a485b50eb63d3a8ced30d12fa22a46ef919d039a4c6a8cecddf233a4c6e46c8331065e2da28cec98326362604320910723394c6e986897d1bbe0c5466587c50ea63ae4484898306ae46726efd30d12fa22a46ef88d9039a4c6c4c08ccb0f8a1d4c98e88f5263e0c8c42c891ea63f25f445488d9039a260c75c890906b60d5c46081db053a247c1468d48a63b073418c82a910094c6e8cc906b1309377e4548983261a25f498d864113020d7c48f835906ca242446081cb0432377a98dd1990b92261298cc30b061e060491f887302294c5698a8982a62f417c1145315866a4672989c6910c821ac279fc0171e7d4c2e9858982a62300f403e530f8c82441a986c9830bfa4c2e36089849b6710a46d9530987fa1412935d26b004d41ae32085c8831b16440c64ee3815e095c0454e6da5c2083c7714a75819205947364a63878e112483583e693df29d453181cd13dd389626e8fef0a0a0114712530799b614f4980c0450a0933fe02280f4989b4c04626814319fd4c1606880d50ad1442626e9108a607018413b927aa60305146264c49828a04fc62452ff84ca07c24b1c66d12c54bf60528050a5f71ad43254c938936108a647c59b0182167262bcc57185d322e61f8c8b0282324a62bcc870282323a626cc57027e3132528c6c114a14b8601792e0a5f300bc02752f785b61f723a2c7210e89) (ReplayFast.packedGroup 6 0x2eb45c784b70af61b5a769c025084a4b3c9db8421091630ec6218c411da630bc0dc8c310c2210ec21a8c3f187240dc2c683c726c61fb2769cc4109163b4a6fec1691bf93b4e213843b086a30fc61c90370b1a0f1c01887ed1dea1e3c103877f185a11240d9861118613a7e21c8f488ed3124424a8c3d1876018c751437b8d5230ac0b282e101460234619827b022203141bd8c3505e630dc9d983ab06fe1da42f486dd1ca24f021bdc16505c209ec0888213075a3a7c3b6837b1da6040c70c86df25c230b42f48e509da70594063800320424e3c769525582e21b74058938d18621b6400487b904ca30bc2f49064a1f305c405890c721be1b6436e86ff0212040c287800921564a3c62150df81624a2461c83cd009e109c2168c3f21be17bc4948420a18f05c40588001000600bc0818c2d1d2e41842fc8c43215712441348ea0a0ab4de461b4f5780b202c410682e31e223ac47ab4fad9e7a30fa7b5cc3100b230dc36e8f57a0aa3102755c20b253939e61d58e789cf702c42528c3b19a612342584e7184e23aaa736c0ad009d0cb61d280b1077230ac0b48e7b26710876131821c83cf17bc617411183ce109c1968c3d01620444617809d085a10a461f8c391f123f1c2eb85e70a1e14646208c43184e1bcc13393ab20b630dc0bf8c2883cf0cb461e939903cd18de9448c3883cf0cb461e80b1022230bc0f3805700020024614817d02fe309c61b90f91f5907ae36487e683cf07ac615832d187a02c40888c2f013a079c62185e71f1230e431b825f18623404620928919a616447ab4637813a079c62185e71f1230e41968c3d016205841d3cea10dba4a220f3c32d187a02c40f38111185e058404e82671d421bbc36e82072512013c6168c390052000c1e484350ba61074795850f1fde3a5428c8c2683d70cb461e80b1022230bc0b0817902ee05ec31b8c2683cf39b40888c2f04ca07ac0f38c371ce20e9a736c5d7013a39b478ecf89187139b61968c3d022230bc0b08031251239b436c81e90dfe1ee402b80091852040c0be8c268c6f30dc614902104ca0ba49e3432d822230bc0b0832d186e05ec0c0817f1856309c6149021188202b402b84390de618dc70c8f5f0fb630d42878f9921d230cc61c825904163bf60188e8c8c6f0cb461b8c4102fe05ec61580ad08721bcc6148057022230bc0b086df1dce30b431b808a8de7125c2498c431ed630ea31bc111185e026c12f82591df90cb60888c2f02c20274047809b04ca0cb4613817d02f230a46208c2b00ae02b431b8c331e3a42ac38d86f2a157058482b87b91876125c621906388723dae1e890e49e3b0e947c54637865a309c0bc8c2b015a31040888c2f02c20274047820b075618dc379c18f0b16163c2668441187d18de1968c2702f230ac056817d1852015c6208111185e09940b0871d0e361c8475287b9250e4e9c2eb86f318850cb60888c2f05d209940b0809b0c6e0cb461580ad218e20ac6198dffa15630d231bc111185e0ba41328161013a026c3838e190eda39a478e8207041608346168c33186a3e8c7c58dff047e0e946158c3106fe02b402c81af16be1aa431b85d71bf6310a78ec111185e0ba40b0809b214e43d478880af185a3bf66188c33047e3e8a738ce7100a539b60888c2f02c23a3402b8c2902fa05fc7364e99a0be08ba736cefd186d1d661178465067e3daa379c081011204446178161013a124c61d83d1259e3bf40be8c2920b23c743078c31035e4d922bac0af25c10cb60bc817706590e9e0c0817f065b4f0c613432b815e0e9c12d8e6d06f208c41198c31067e37b2088d3c50de605e461580ad02fa30a40c08c371d32023c04d804d0db21b7c3708eb50e421d6436a811103f64b440d481b1186230b4763821b1dde30ca088c6f302f230ac6208181186e3a640b082e102220bdc4528c3507520cb4195818f113a0b042ba885924a939ce2f781fc8de7309c83186f29b9f35ec61646f3985605ec61b8c4102ee30a404d8dcf03f64f441708c431d12125c13487070de61db40578e729b9f30ac0bd8c3702ee30a474c81bb0372373c61850639d3202b48318c4327a206c40dc8c2d186200bc02686d90dc21bfc36a93b9275a30da9dcc16102fe4ee48108104a0c74e9c83193c5805e4f1461650639d324f2c0568161279e01340049062a79f3a640b080ad27963b447468c2904d205fc61b4e9982c2026c2f78e5120ca080461693cf18620b84107938b0422310c02c82631866309c61a93d305e63e2c74c8c3d18564e64058817720421d1a9e9c211186a083c61983c1076a3a6461553d181363c5a6e7c3551b9d4eb676393aca79f30b410793ada75a30ca739ce7318654f362208ef0a7970b8404d93c89d33026c74c82e1279317bc1004e99815a30dc04e93c5185a083c1088c33186a4eb462182690bde41949598c310a1e016462084971d314eb6047809b27594f1e02b8746a78b026c6bd53c39d1230a29e0d2e118594efe968805918614ef611f829e8de7033402b816101361bca9ddc0b11ded4ee62f4850f004a4ede2518424a76b098c6218257186617a43fc53b384b609a46198c430186127478253b1817e37ba99cc0b126714ebe24683c7089121c61e880630c56196c61985ef21be419488292cf10e240929d6cf710faf0d84151463d9886196c24880b70bae)))) (q (q (q (ReplayFast.packedGroup 6 0x86e06d80d91c2605b49ba80d71852015c070821b274e1bc40588c3d013e008c840421b81ae30a40b6821b186609bc61b826b18620d041368c2f035e4dd404f80e1018e008c752870d043e049c30786110aba119461d421b82da027c06d80d90046008410d8c2f0692109408781fe8437082c0578c41092e4dd406b8c2900ae03840b6809f01b60364011821b060f109c70a421b8dde3bdc2eb80311e3905b606b8c2926e6006c088821b0142162461590330bea310c9d88c33092215bc051816d186e0c1c61780d71852015c43882048b1317d462193a701ae30a40b188710b1230ec2fa8c430ade006c088821b0142028c1838c2f00ae038406380230042022c37b8e8b0f661ccc85b863f1862183c3ac48718436035c614805701c2008c2eb841f1f1210e46208c39074e30f2399c0d71852058c02b80e10036044410d80a101461be43ca85f51886008c35487330bae18c420f8427087231043f38c3c8e670c1c61780d71852015c070801b0222086c05080a301163a2c2c48c3b0ade05b461b80db01b2031c0118e93216e0b8461883a3067e049c2ae84650c3e19dc28f85eb08491626399821b01b603640118589084a1a4471145898e661aa42fa8c43092a006c088821b0142028c06b8c2900ae03842878c4102de157c04587a50b111cce2fa8c43092a006c088821b0142028c0b68c3701ae30a402b80e1018e1ccc08783a318820cfc0b78e831a111cce2fa8c43092a15bc00d811104360284051816d186e0c1c61780d7185203840638023084a175c39945f58bea086c329873581b2036c2fb47339882015c0b78e9301160b8474583a30c370cfc68445f58ade006c088821b0142028c0b68c37060e30bc06b8c2900ae036c06c80e1018e008c01086a90d5e19dc620816f089a30ec249855f01163a2c3d28d090b120cfc28785f5045e30c485b85d70c9d17d62da93b68adf006c10d816d186e0c1c61780d71852015c06d80d901c2008c70a8435087230e461e820b186641346158163074e3102226c61910e1086e0b68c37060e30bc049821b041630cc1068c351eea0ed41ad829a843717d42268c3101ae30a406d849f094631042b78c3b188605bc2af8611043629122fac0b106a917ce1068f991869113606b8c2926e6127c06b8c2900ae0384245808b1d16128c06380211876086c117833f1a12310210dcc3b0916015c07086f90f06183c7f3821b0abe310210dc48b00460054226844b078e119c61c8435081105b610d84a30436036c06c85f7043617d406b8c29060e30bc01180d901b61cd40b68e8b018e00846208733187634241a08c310be6186c33b851f276d1cce614873310e315a423247338c1e18743998c308e6b31042498c3b0bf74edc79c936a82db086c2fa80d7185205b402b80db01b20384011808b1882123c2fb93951e4917d600d8111014602c4050849d1879086e00d81110436028c05880a106ab126c61e421b9886035c614816d00ae038410d93a701161e941aa850f01ae30a40b680230036044428c8c41187e1ab43f090510aba157c61e8c3b1f2e45346fc435581ae30a402b80e102da4e9c37c87830046310496784211d3e30ec21a8c3d0abe439c61c421b8222086c34b86990231086e2eb8c4301ae30a40b6836d060e30bc06d80d901c2005401086770b6a16b42f98c3106aa06bc1a085f5043608c49d390b703ba30b40e58c410d661ab459a45f580ae038406387351d4a3a2c3788127092a15747138c3a8be708bc1ad8228860f4ce406c80db060e19dc01085f503f90d262fa85fb0ced0386892834901c230ec4388c4304d217cc61b48718046008481585f90c320ae49b245f384aa0d2401081fb00360954088825d18663a8c61e80e11876127c89282631862187c1a48089010a01fc0638023002a0b8415c8301060648e433b8c27083a13b408184271bf21c24438846724150386892834904aa0084221936305724dc461b830101c23ef40fe40e1804617e49db84e90be603829b8c2b9224a0d24011826904c2310c61885f90c364d9691c93b6a6c70d2412a9339804207ea892c34904aa00840fd83492672310c1318c31224a09a461b83511852008c00d801505760cfc06382e10602309c07084ed1c4e310461d8d090e1e3a5c7445339869209540108f16869330bc132825f186e30c41a48c2f04b230cc088801b04aa4ce41328c370142097c61882671886008c010822f1c62186c14c83991fc20ae491c8641276d4ce66178267253b128c6214f0f84ce310c088849d1e1d4a3e358866b0c413ce6250861920b13bd60ba937105ea30da73dc4270b1a123c05887950f6a12c42338df9086a157461c857f0b012eb63e7858d091e02c421a8c39251215fc36c86e30f5a1e542c087ed0aba119c6fc457f884e1634058817302de05a40ba8c27185230ac61b805f01ae4a2437187951cf6127c8268c33171e143c20b849f0062163424780b125124d7c36c86e30cb61eb43ca8c430fda3ce423386a91bf215742bf4b8f822204521d3c48f01620e9a2bdced3188206ec0de8929187e163462181b91862098c02c8491016200942bd841f2572109c61c86d7204a1394723851f184e05cc1d346d78922129461d8cd31cf618441e393628af7310c618826300b202c424f8415187618a4308858d092210b47378fab1742) (ReplayFast.packedGroup 6 0x1644620457b82e605d49d041838306128c1d6c57b1ce5060e2fd81111895041e05682e1010204440c18c33075a30d43b58107215d1bbe1088c2d0bd241821d6c183186609b49d180ad05c2044417b82f9184e30f408392412042017c7514107818609b4088848b0ed23c140838c428307098402c93a3015a0b84088828103064e941d686f30dde013a379c48b00621c121d6c3ab0db20eb43b3833f1f7d1bbe21386f318810eb604081110db21b7c3b387211e524dbc9c78c28830730cc61a83ad0426060c1b683c3113917ee8829061185a00bc05f8c2b018630f405193a305f230d4108804d0dba41949cc8c31271a1fe49d042f985c20bdc17982f905de309c87c8c3680a300bc0518e6d00a230ac10780bf1865165e10580af1dc10dee1e480af096e196c8428c4284131b8c3e792cf0a1e39ec62041f1885637d461c416d8b5e1752085c5e70412042c619849d02da07c41bd8c2f0416165c21c889e8b2f109c377860b0d4a30fa1bdc0910bd2080432982f706f6309a2b7cc31209e30a2104c16d041230fc22086a50bce182a104c16d021630cc10481f1185602bc24e86ef00a61b7c390856f093a044408380a08adf02bc13e8c3702ce0eac2cb818e84131274088820883e3127408880c103e20826105856f185d07c63988c3f018202bc24e82090e0e30c436c8eb50bf630bc13d81f08e63030424e93cc8e0f127402986ef885630e42f38f888bf702040888e850da23c442eb82e11dca309c1748c3704fa0edc327860f1e690826088930282db10e40b641f1822217a49568e510c9e30c4616860f203105b661a810b1866127425281f1011a40cc6158209185e05b461885fb236e096410983ad015e1bbc61c80311eaa4382377c259015e0b847c68c2d0366020402383c9004d17ee6198c35185630bc2fd8c270c6f0204088811282db042c6198c35094a07c48198c2b093a082461785fb184e096410980af02d917ee17387d882db0164040811102263104170816d02d23aca104cc33042630ac1d68091015e17a472886530c9e30b430792e10e621b646f0876705c24e8c1bd832b274107c661a8c33093a04440f88c3f0c6e02840308c31041230bc2f486530c9e380c3774209986a082461f8637093a17ec61a86d11e22175c17182e70ca6193c61b8c271c063e0c377d3410c0917ee10480af0bf518de057827d04ee09ec61b8c31185e0b8c1048f110bf73a1436c8053085630e42f9c3c9210907c624e84cd099630cc05781110b323104615816d02d217ec617820903e2175c2f9827d04ee30dc61882e31c424e322f9c64f0be602822fdc1110adf09ec2f48c4a83e30eb40578259041207c2085c5e704e237fc088849d01863ed42b784410996133408585f3a682421c2a586048adf0c5424e8dfb1c063ed4088810b2682181a1a4c26d1ce504ee09d8c2883cf05a482b416d88721bca085c0c31ce1041e040801d0026007c2f38439200103866228eb6810305b461385f502da309c08381e7185e0b9c61a82e9186e020408585d705c2038408883490ade30cc1da839906b60a722b7c16d184e020408585d701c2031c01180af041615bc25192871c320414287841d084e1c94377456f81c202bc040810b0bae082c85b8c3102da309c08382e9186e0d2417085f3040a15bc02b83a521ad17ce08585eb0bc6310c08382e10046005400d80210222196c61e8e9f226e39bc1d1456f815e081414a800b21621d0a1a4c26f04ea30cc61880af041642da0f3c5ef02150206040810b020e05b461385ef0bce30bc62182e90416124461b8c330be630f2040c3490102021c245810b0bae05b461380e1018e008c0298427083a143c0828e19250e079a1a4c10b069230f424885e718850d26011848b018e021c0b68c270db21bfc082850f08721072183cc37204e30c2085c0230216107c9ca8c41016205b46138173091e008c085841f084e1094287816d184e038406381051d2a3864000929a821705b461380e1018e122c24f849b188230ec61e817300b602c474a849b187a02c40b68c27091631040b980e1093e30ec02d87b90db2008c2878511084230fc2198636820f041c620816d184e122c0b9849b187a02c406380e1093e30ec02d8746820f042c61980af00460c1c20f85d7083a03840838e1925ea079a085c349187a006c088810b018639c49d44349988202c40118307083e175c20e84e90a1e05b461380e1018e05cc2478ead00ae3d0c6148c2f01ba0d22183c3071c321b7c2fd8c2f0ade30cc21c8c3d015e4a24382d2b9187115be0108111021609b42b745fb860e386436f87071cd2109c07085fb0e0a30cc040810a8e0b10e421a8637187917ee1058eab000a07b2183c16d184e0c1c2fac1731881041e0b68c27018e143c083430782da309c0638102821705b461380e1018e008c183826d04de09ac6178c37186205c402c810b1d4202c461e8439083a107c28785d716b61c145af430782da309c07080c70046006c08880a1014602fc615816502061d1c70c805700021b7c614804f01ba037c183456f8ed23c5c621410b9d2e3ac40858f3116bd086e24f8c410abe30ea0b6c0e1018e008c06b80d901b630a402b816d26ea086c621827104fa09dc6198c37186202bc1a0856f188217ec61d8d0909263a0a2c4c1a5185515be10d87351885)) (q (ReplayFast.packedGroup 6 0x128c621865b052a0e9404f821f18620444287827f186e0c1c35483a11fc20b8419f835103da30a4006821b024d0c1e2878183035630bc12c80af04da127c61d805b0df21dbc3da820b021630f42518c430cb60a4c1188c41013e087c61890510c7630fc30785130a2e4c5a13fc183035630bc12c80af04da127c61d805b0df21ed41058c4120ae1d040858c3d0946310c32d8295074a1ab43f285871856162c68b421f821630f41368183035630bc12c820b015e044402c81af216e417475085d70e6e1ecc36e812118720f2409d87cf1e4a107c61d8c43013e184432d8e61043e18ec1d283711e6630da09dc183035630bc2138596824300c421493828217042c0c181ab185e082c05781210bae37d461c80310276385c3c0413b8872126c09085d7083e0f1413f8c3b188604441839055204e30c4308826d1e261122090c27f1876310c24d811108720c1c82a9027186218440d58c2f035e09b40c182590416020436887271d4a1dfc10f833f0996119c225855d024204ea183c27f1876016c24d826d030606ac6178259041602bc0888355216e0cb41834355830606ac6178259015e09fc61d805b04da082c2eb8df51dfa30e2196c26d030606ac6178259041602bc04081111d260b84208427f865a175c21c81ab02223a6c0c1828118860d5413f8c3707a2018c24d826d185e096405780811c16386c28793ab184e147482f86b3004e00a41aa8c3704da060c05781ab185e096462086ad02ea082c4198e8c86ab0f4424d826d030606ac617820b015e04448138c3108723a7c3e785d707821b4483d8c391d0a00c436c8eab085630fc28c824a865b10e43e742978872382a139c5e7209109b6620848f092e087461e426b89320f02125c5f5184d08760858c428357092c10e8c3d035609cc618827b1886027c95c85ef18721f3c1bf8c3a849706ac12a82731862087461e80590829087621c81ab04e630c402c8279186e09ec6218255030617bc7798f970f9e0f5461d8629092a184410e90ff05c241a488082ff186a309c0b886cc843b30c41408c2d04a6083c11989f8835706ac61e81110936028400f85ef08723e5a0d5c5ef075a17bc08884a31895060e619824b187a06ac617826d0bde060a0d5c24b187a30cc088832d035612442468c43187609c403180a083570d54196826b1862097c02c81ab041a30d41258c3d016230cc14b81111d423ac45af82e1043a310c138870301420d5c406421d98660a5c1358c3104be092c61e80b106aa01647508eb116be0b8419680810222087461d8063014209bc259cc3708230ba477d421d98660a5c1358c3104be092c61e80b106aa01647508eb116be1bdc39b86f90ede06bc10e861104de18fc10f8377186d0d560d5820d186a30cc76a9054865b09ac61881af04be06ac1068c35049630f40588c33013e122c24f84a3188230ec621821d1dea05cc613421d80b21bdc39b8eef043909ae0d5820706aa30b20d5c24b187a02c46198297022209ac61a832d1e1a0d54245849f094630b46208c3b188606ac02d907304ce39a425987f6865b09ac61a824b187a02c46198297022230c402c825f0da23ac4734832d0822028424586f7188212ce77a8ce3184d10466188063105a104461d432d98620164058827104de310c61b9055215509ae1258c3d18660a5c088826b185a0d5461886d10e4e3a9419684b31876018c050827104de310c61b84911ead12ce1358c2d06aa30c461982970da21c9c752832d049630f40888443091a3d5c61b826f014220b4208c5e30bce18a46218611105d0cb60d7825f00b2092c61e8c33013e122c24f84a31eae310461d8c43186e08741968ed886ab0d54619426b849630f46198297022209ac36c8e85273a41cc6188c4309463c32135c0b11dcd092e619811109361044617826b1e1a30c40d784390216310c14b82a3053a09bc1188c3704961c9c3958ea50f4a087461d8e0b0a1e1f3c62185e3204a15743f08c4084970a749ce824a882309b42f78c4a84d70d841b1829f04d630c41378c37074a020408883bb06ae30d4099820d0e5230a21e0c43d074f11e4265424b849630b21aac26b27790a5e2eb83550f9e0a5c61e90451bea121a14bc297074e09ac15143a7852e1c0c62185d706aa1f3c61d8c3106fe30e47c4809f05450dfe30884a5092a00c42148cd314c617043044355884e0d5461782970e06310c1338439087610d461e8c3906fe04447868c31006230f40588c3f06aa30bc24883a700c602841378f6b009d0e9e61e81110dae162c2ca858886ff127c6208c3b00b60e9a14bc355185e175c14b8f71053e310c04f826f04d630c47c48c3900620dfc3058609083e1f3c71a8f5d078a30ec1e08c3d090e41121e0c495016210a45d084b286ff30c461b8427087230f405884911ed63d5c7368c35078230aa14bc355185e175c14b8735187a0dfc2088c3100b2097c20acc41074f10d461c843b187e15fc1d34411886a0204088823f1e1a012420884151da638421bfc2970bae18243058355185e1cd461e81110f9e1ccc94e8c411876123402d80b1074a18ac1338fe70b920cb461b86ad02ea1bdc3b6837f03d23c5452c47338e66028239ac5d70222126c75184390e67007c20f43558bae04441368c4b04da060c1aa47319c8e07f2383c0af27091c160408b8e8de7) (ReplayFast.packedGroup 6 0x30ac0b2882b0e5a30d417083b5001a016402b937c801b01446138101017e30ac0b280c3187a028c04987b91d1a1b6400180311e7a3a5461c8c3f0a1e3f1a004c00b00a2309c08080a30126082c103820d186630b461a80c3017e0ed461e8c2b02ca00243dc86d92512003461c80031d2a143c081c3c91e8d00260288c27020202fc615816500b2015c9bf8008801b04040518093011a0204944804f187210b42e98047187e3cac3528f891f8e0f2419d923516f1002e0288c270202028c0498c3702e2002c61980c3187a040c61782e91f1a00346164103801630cc0818c3702773afc616802f020217ec0288c27018630f40b880a31d824b440dd8c310bda4e3436e90de8017040c005820f041604ec61681b1185d002e08080a300a2309c61b81710016429c617400b8206002c0178c2d021706c4080809103f5002e0288c27186e05c408080a300163a32083c0310215002e0818c3700a2309c080809100b200040058c31020e30b40d9813b02161b6474281671cae30ba0b3c2e903d904ee0808091041607ec617410b8202028c0264107820601446138c37041e041c61782e91051041e9df8103986e040c617810700b230c40dc8101012239ca083c2e100a2309c0b88101014602443dc8ea10db21c6c74b813b020e042c6198c390242083c6e7413b80a2309c0b88101014602040888c3d2066030c6158c331d120eac7dd8c2927224dba085c10101264ae2083c1010146014461381711d423a5c1708081022202fc2fd8c2b0d320be474490f9186a30a415a938f1a25040e1708051184e30dc0b881010146024c8538f8d041630b461980c3187a003600487b91d421d1c36c8eb1001a4a240f98c390bae3e22004c101018630f40288c27014601640048c31020643cc70c8c390dbe4a22028c107185e18dc0f880510202042c05f8c2b014604ec103820d185a30d417a8c3702ce09943dc80591862410c0d483a5030507c6080939b021506a60838c2f0276081c616810b02bf08fc14e413b820e30bc31b82e100a23a143b38101021602fc61580c3187a028c09d87fd1e221b7461881a9074a07c419f815f186e059c97f826521560e042eb87b918861aa432a848d0c3a30ea0afc7050202042c05f8c2b05ea0d4461a835902be2f3c418935c83e3041c61780511d0a18dc1708f1118621eb4080810b017e30ac0618c3d0e0a143c0519043185a3e3487a939b010a30dc91d86a9188216442c341a9820e30bc0288e850c6e0b847888c310e0a1a6c080810b017e30ac0618c3d0122227414c81831b424b7c0d4851503da30fc0428f008307041c617863705c201443b38101021602fc615833f070630dc0b39298820f18dc17080510ece040408580bf185617ec18082f7274630dc61a83a9020e0cfc1bc82690bd2310a083c101021602fc6158637060230dc0838c3105ee30d41d485fb03ee36848218299185a4e2c44e40518202042c3828183185e17ec34b8051187e14547238ec10202042c0618c3d017e30ac6208591030630bc38d80a306020bdc9d18c37186a0ea40c740518e0a04040858183185e17ec34b86d9018630f4051808d010210b40289289185a30e475f81b105fe4e220c1c7a30db2040408580bf1856030c61e87050a1e028c09d8207185a060c61f842d0b2a39b49448539005230e427881ab8ba63caa0c1c5190e0904ee080810b018630f438280a304fd042e3828c33021630bc10585190a3a147c61f8c4102761b643c68183187a123c216858d02420dec61c41838202028c046808100a64b8402681f1185a00a420c8e3c82771c1428c8c3f1866042c6178259041604040518183085a30f409d81f10e42175c94341838e0a310428c8c3f1866042c617820b0202028c2cb871f0f2204ec61e848f0b1a12c425b837b206e196c61c8c3b188604842f3820882771eb43828c410a3230fc619810b185e096428781010146030461581690b1e079c383818f187630d41d283ab186e0bd490186a90b0e160c24b84390aba310c3e786411c4d042e61981110102044c17b8c3504260c0461b82ff0e0a1a6c1708101014602440468c410af64e1c36c87670656373a080c081022204ec6208173184e045409d8101188205cc613841b043504060c181ab185e082c09d826d184e05c461b8111204e30c4102810b0db23a147888101114909b61028704821708140858c3d030606ac617820b015e04840298c39084e087e1e4841c840b042c61e8183035630bc10580af0222081461b90271862087c2eb86d11d0a1b64136827f8a323eb2136c24b0275087e09d824b0437143c0858c3d04da06ac6178183015e146461f8c41085a16345d6859718761e44258837b206d08169bc813b821630f41368183035630bc12c820b015e0204088821f186204ec61c80310852048477b86d900b6002c7428c3b03da127c1709027096504ee10f8c3100c2042c61e826d030606ac6178259041602bc08883c902763a8402d8c3b093e409c0508c3704ee08142eb863d0e4a109c705420580b630ec24f8f888277087c6188061021630f40c181110276081420f90270142107461b82770c79081609d8eb104da060c0d58c2f041602bc24f8c3b00b6086c21085d7065a081461b421b830602bc13681ab185e096424f8c3b00b61bc4386820b1882415c3a0810b187a))) (q (q (ReplayFast.packedGroup 6 0x3b8a3fbc549240d1cde21b87368fcb11a49d747e180ba3c1a3edc0a525b51f6601592fc8f9704fc955424b8296092a3d1c4dd260d1dbe05e93248edb007c80d476ba4a23c6a3b4c2b9247d1d6616088988eaf0e348a24325864a20722cbc59715551d1e18d920c8e8716c48c64741856e460a39cc3c91a8d1cde24d85828e6b430492b472d9c1643a4242472b808638f2394c0a726951c9e07a80f9008a400a392c16b25e11c1e173820d1da201fc7ac43a789320e9a382c2770c3a3f5a381c66d21f516de0ba86ad18d903c607880ed0b6d0e4e25f83f7090109e613c82008703169c1c0914707251bde2a083ac8de710ec87246ef8a9a40120e1c1f703851b862a585068daf382c24046d58b5a3faa368c49d010d1b367bf80871cdd195664784cb0b350b7616e80f88c97039427d464781ca051a31fc1cf201918f62e28cdf096518ee6cc8c79046a36aa318c631183218d460f46318c5e18c460b4637983a30943168c228bf70ad406e803a8beb07240e58ad88bdb036415f45c78c4e188413b86528b2f165c2978a8a8b2f24b4294892e8b1344848e189528b071664732457f808a4d222bdcfc918f515be2d6917e8a3f4d0c7ce451b808a140c71580fa89670aac1664451a2d60b3a20ac30d061e09e4398441184f2080a204c66d09fe0b6435343c18af24a021d6c4dd1fde141402283c908110ea615791c883f70db40fd43a189ca3f921c1c1cf0f7a39043ab85c4870314948a9437fa3522e041ef8bb286f73fa470f43798d3a30321b9d191133d0d5622084c686a347dc48a434982ca062a196c2ab241d0cae2f4915e860f1a44181c6470d6104e62b381388603019411a8c6485ff3e7420e42fb802e008407b42f981223dba17bc88b12ae039446e42f5817201ea14cc6910d690a5679b86b4852710e47a0427f885643147578e6c84db124c817425f81aa452a12cc6150f960d0a09ac0d10269092e06881770269090601e8076847f3e74210421d804a089c11682770c9907ce0e681f3059d086e6d384291b450826104820f040e34ba104cd2b041634a2102c021002a07720fdc217068507ce66f85c683e3073440241ef891212141e5846483db0e2c7bf41bb80c609ec4e741a9897e12220cad219130a2574292896c830719b433a830c82e3026c0fe416786c60d5c099415f80aa095c11a829282770aac0e7930d0432444c0a182cc8223039484984fa8217033476b410988ae189a083c0bd00e90406339866b0615031631685ab0e71022624781750f71021e13e904a810723a41b7837306ee2402040c17f2389014605a8f86801b145428d8e468017192c32984a10c4d002605d8243208d00162288fbc8007000c170800d021630ba001c005000604040048c33018a097410e4009801a30bc0018051184e04040048c31276a059a004c083186e0034617800b00a2309c08080a3010206e40048c291da200a40178c2d047e4ada041c101018630f40068c2f001601446138003011202140518269218e310c02686d924aa4292006c0051856000c042808104b23c3c132825f186630f461b8c31001a30a41a8904f208604f461686f31ea500360288c27001a30d4173800304be30c408082591866002c0518ed1006200bc61c90f3185900360018265186e096461983b504be30c4120829c8017000c0058c2f04b2099412f8207041a30cc61b8c31185a30d41da815e8017000c0448101011a04440b88c3704b64ecc1348c33187a310c09d82f90dde30d2002c003020202fc619825904b630bc61b80050216083c0058c2c800b040405f8c330006096c61b8257186209746218259185e021408080a30126023404085f91bd20bec18191cd0a1e4e1c9cb86d880070404002800d00064e64819400d821230cc105800d185d000e0028109020203140438c3b185601446138083185e000c36c86ff1d0a10e470587cf0a1e175c9c987da810f124c62040039856020c6178051184e042408080c51866028c02681070872000c61c8df521d2175c28792f51c321f6a041c087020202449c081091866021c08080a30122044497086d90dc23ad436a818318623b1c0418c368307021c968400d821230cc0069376821300149cd8100810f00140438051184e0404051809305c204246178183092212346218c3b07a2179c84284251872143c8449288830701446138101187a40cc0618c2b0fb230ca084c2e1010e01446138101014600346169399187a030c61992e10db21bfc084850f1de5003608080911af5002e0d882f3186a084c1a48c32800b002c0028c2f001a05c608582f3186a084c1088c3302cf30b40d883488217040404893c8801b059c0064083835a3b22006c00b000a30bc0068051184e04040518e8d000600bc3a38c2d05c2042a006c08100b2015c6188c29037200268278369201d0016004800b00a2309c08080a3001a30cc04183a5000a1b6436f86e102e21c8436a8c2b052a0594731400580120404051804d02ce000400241719d0a1bfc0288c27020202041db8195186a4ac47af856e810700240058051184e020c2fa800482cf01441254005801a30cc0048051184e040405180930f723a8474690bd0db23ac4002850f00a607bc21385d70845020e0288c270202028c02c8057010630c461490d10e590036004800b00a2309c08080a3017e) (ReplayFast.packedGroup 6 0x233c0e789349a1b1a242a58d08830f061c4994d09a0fa26f267cc6450d65336642b855699af017407e80271bc632a61f7850498ff033c08a4c7da73e04522ecc5ab0bb131ee108820d1a7d31b6654820719311cfe2a78e3e82771eec3e2875b0e7e1d4c09d47d39f66035c809817d0fa5317e33b835325bd31763618b9898b31284358427584ea20b2629d195226d311e23587d4873731141cd4a07a2c6281a620cc4118bd18463088da49887017c8964c4198a6051409f8c46987f1cfc11d4c3d80ce000a61dc23318b90e8e35883a29873192c07288e8969730e45a486c1169530e636286c9175d30de3618bfe986b02541ac839e978b15cc6ed462f8c5e2f12554c289051e2aa2619c48d08d612c4753806c8fdf332c3e087ef0cfd30c62a4850c985f378c2854c2da0d249aa52dc67713fb13b42758026851b296c4fe828d144d30ae248865b096d30a663d93610ba9309e297896a984b140c07c45bd8f96499c59642238b7a088c3114c238a52256a60fc4a1252d307602b8edc983314443924c1782fe0d3c9ad4bed811e02742664a0b9c861a823acc759141629b60e581cd14d92f0e2728520975b1aec4e04b8f911e03944704881a462000a229c3e111010fae1f58452965b00b48704abf80b2095c7504a8b818613324e5c2bd127918de0e7909a8c6318c431b4779890a436c24046478a4e38bc3bc842e8bf312942cf45f1812602740ce4593a51a168a2c3c3952505158627180f486e34c243388fea830b0fdc305401180222a2c0c289850d96164a0c2c5930d9617c4008836906b60d942c98b2d04622f0c3238909157e254c08f850f09aa039491085f924fe06143a487510f521d6c38b879f1f9e15841b88fd909f2124c23680371556161c3d686e48b2700441b0891f0b2617c438cc3611239164e1b08a8b0b261b1c5ba45938d8e0d841b283690b26191c5aa4593965a0da41ad8361139621f40728e390f2e1e843d487191202047c72285932375272e3638b2d06d20d6c1b08523171e347c18a89cb1622047c2fc927f0b1e47843a44b8f95162de61b0892696c341dc71c49b7957226dc08f8ab08c8f1a3426e85410c8d2d5e3638898965b0d841b2801115752c4e92f8f8a957f1b244f24abd842e3d3a55bc3371c912a2e0088361243529a63208fbc93b348d401385bd10e507ee3208d0d03f61cba4e6c3f702d9271e34986b50b3a1e2e0bd82948e8b017412947158936166a355c01b01e9191e712852080230044291859d191e166c1b4836506c2273404a809d02f205ec3669269207a1a344188f9d08723e5c2f79315066d17e608f927f0e2a191a1bdc1cd06590be604b923505f10dbe55b89c701ca2cb20d5c04703550a4621c90e4816702cc1488745031d0be634d8e8726d106b60528f508023004466d836906ca1e8c07a80cf06f61fec2cd408392a2039446b401186ca0da407c836f0d560dec2f8850f06b60d845bc859b0b3a273417c809d02f205ec3c58057010633dc62c80cd0e4a4aa412482510ede38646e98d9b1abe37440d6801081070d841ad837b06de2de42cd83690b3a0be44e6809d02f205ec1b285f10d561e2c703926901f21aa404182e10d360c4c2fc89d91bba335c0a18c7d255209246eb86211b3a184476249d98be2143c1b486ad19b233e40a180c914d231fc38092a904921c346ec8d9f068234223c5d2690d52349469186ad0106349c34d83130bf317e4329436f8d560dec2f8836906ca0d6c1b089d916f216744e6817902f63dfc9348e0712f6244c08f8d2306de3fd443983150f16257a4eec4dd0a0927661bd836906ca0d842ce89cd02f63dfc47249cd991e06742ce46ab86f60da41b086aa9127178c7c447fb89ba37dc282478ba2721e2a355c7fb0d56224c4e2c693137b1ac4368c6b50b361b442ce46ab8d7e21f21bdc6ab0d7e1aac29e85450be20d941ad89bd138a273407286c513421a4c35a836d12f2244471c811f06f52736362895c938b1b1447149bd8d5615141b48365138a1b144de49c586ca15141b483611a421aac29e85f106b6271436289d8938b271436289dc938b273436289c4939b1e2c3628b5e8f17424c71c46ab8a7a15142f8836906ca0d6c1b086ab10fa15143c58abd157d1e2e29e8919123a03942a28e390f2e1e843ad875312020aac08f8ebb068a1e2c1b68f7e8d570da41b2836104621aa44e68b5722362d8435c80e509aa2c4c71c811f0f2e1ea43ad85610d56387a4e6c6a9139917c61b4835b06c22a2c2f8903c96f30da4647859d02ee43625afc95d112203944714aab814e01b22f8d0090d2617c2545c36906b60d843468aab16be40242f8c6b50be22a2a555c68d09ca40242a28aaa96bf0d845b64b5b8ce610523fac4e50fe920ce419892091332494458832311c117c634d84e51cde1ad444c83950ace128430c85f10c9d270e59589c301ca2ad23fac7f50acd2cd627290090d262aae7d98520951705fc14a426184ca09846b74a63930624940c3888e8feb13948048fb30fe929665388566948b1d4c25949cf89f641dc25948e9a0ee0b3244cc4e520121a4c35a911702fe4d6a438d0090076167a419c8ab0646236a417cfb320110dc61b88e1e905b19bc33a8e9890571b0c3608bec905304e42b6472982c61ca2368c0c10da11ff60b192b484ff00c413f47f980b2)) (q (ReplayFast.packedGroup 6 0x30ae0528dd0909f41f442745438d26150a481c385120502de05b8c2a8ff714f43fd43d98ce20f620c6c0b5031931ce3378c72974b14045d24275869a09d20afc4e123cd02a6054815e9ba300dc7bd444d82de4b02180c281060101460b4805084cb09949d543d987b211320c6c1690319176634185d8909719b44254dcf803201c40228c108567106415948299052117c04e8dc581fe43ba6d2c6c1184531ce33a8c730ad1368e1f083df12810c7e360831e9b3f19dc1e6850124f936768f4859e9b370b6c6174c35812e30d2574d1ab21d51e2e2cf878b0d69213e1838c450c92213a512c8fb064222c22a1c54313790c7e18f8a2506422ba22d0cf7f076e16826ccc6c91435308e611896a96031a446844533960214cc57b4b3b8d822cea645c0e519152b563618ad49af712741d14cfd9efe3f6c7374c5785522b9262ac5ab20dd312662b8c4918aa33f26a3d127112d16de24b85b69a5303e464d4d2781ca41e252cc66b14b1314e4148ffa93bb16b434b84dd0a7a1e8c4ee83f318a533663b2920898e7305c35a45378a6e260a42ac3f305622c92094c85502520a52638c04501ed313e07c8002986f3dfc57d927497c30aac474437fa0720dfa5c1c5d1170529663388a590d612c469db86b08d8b1b145884bd9a54e3d74321845c943f48a407b40db81b60c324d2c9a51426047c50f4b9389d22e4a5d7d31b12b52eae45a8ba98d7622c225dc4bb0b3d2e9606a922c974730142998bd8972b19ac3398671082a033c08a809b03022e525cfc5191fe92e761df859e9737137429e9366973341948e08622972f039444b4b958b6607f40804b938d3649ba5c1c4fd0ced2dfe08a830c96fb1a541cb86b483bb009400c81dc8307060c398482989be20a4068856c83f31f44502410d8d320c2c18681f9021a313a5a5d33311b52d2626f8676968f2d040134b459bc6491a5a1c39501411db600c876c964b03cc5924b41a602141a59ec49b05fd19ee3b2867a96771b0c4f2452d930614b44b54b2581de009a590c6c1186d2c7e067830e963b1da492948e989a6039447484f6963714f44ee4147a186051a58cc343207d2c567ce8e1495e30c8c467413b8b5204ec2e24aef8552426a1a8cce1059d0d0e49d8d2915de0b841a183510c1a152c7018357101a1b42577c93b1a520d0c1a8860d0a9638fc4754aeda5f61aca562c7bb0f8e4772543c4df1ff62f842b44a85a60a1c9a541c5e90bc24c62534c179023128be2f8864e93a30ee435a492f925e2744235846918e127466e1846f18e524be63a8dc908da3712481c38b269a49d2430c64f0d6d215692d86b486071a4c18148538546094a368c6890da2172237ac6f503c61aca040c29501021ad2425c67505fd0d0e1a18351070a2044306476181ca233a330c6890a8a26f231ec569242e15aa1bfc4e51efe49247474343920619841bf8343170218f44298b7e8c7b2e741a1c93b120619841bf835110a61d8442588550d8e0d8454189d10686115c534835f172a2b142d3863c90ab1984481837f06a2214c5c9476186c60d421a1c68915062e5c2d482190d6a0db41c58aed055a0d0c12c87610cb21cf411d81cb145d214e83e8b1e88e3169c3418e6a86ff0dfc49986c712750dfe1bf8661120611c449647899f4a15aa238c6550a4624d4495907d1af624bc1f186890d6a0e3c8a9879d0f1211c42fcc56b06c63e92238c6890d6a41f422191b108e249e42fc437f8cc2240c5a1885317020dfc5a48b9916f6195429185451712134c8a9879d0f8221848508d2690a72d0c3308903168219542918545167a1b2459d8b3f07c6134c8a9879d0f8242845a2906b10c22d1a330c84b12062e7c330885316962ebc5cd885915e20ab442a8afb16162e9458a85a7097649d493b83610d6e19b4543862b0ad23f9408e906f1755214e5a586c10cc22e7c425890318ba216457782ad10a62bec5858ba3162a169c25d927724ea0d8433686b7150a15a47f2862b023a41bc5d44b17891e12c258accd90b3519869948661162a2e6c5d74b158cc21b0462e466196962e7c48186550a4619845bd8baf0eca2c547fc91fa962b21645778321146119864818655173e1b045be8b830a46336462293130c562eac2078861088613442b346559a121954336866096171a44183927690972c9458b8b1d1096240c5918b0b16322c5458d8b1f8d124a144088afb071e49dc8f491b10ad644447d24b1996360f8c344884b1af6342458c852309a638b43ce87c121422c7c83588611641344e15782fe92730db470f4903925a24c430683511a56240c6a389391c06148c1b188bb119e21fc68980e516c212ca49cc60d06a234ac4818d47126a0d8c49c83af1c6a190430449399176233c43f8939113e04ec89e4d7b8a8a4cb26a3c35f06a12e4e3638b929a5f085c3114d2b86c20d42694c6c712652c6e3638b1a987f30fc6654d27975241ac5d14b998d962e625a0c6c7168134960208f02987f30fc3e2434586da0d125a0c6c91681348e01091d0964b2c9459143d78cda3ddc1eb463d839e039431e4b7f8d8e2dfa690c69121592c963608b24973b2e0459ec6c916792d0e5ce86c916852c2e59186c916152e7e5cf86c11739203e03e880f007e05b2084c45702124b542b54b83970647bc5cf46198ce219ac2b386190d61345e2e686769a27) (ReplayFast.packedGroup 6 0x3cb48fc4655887a10fc2cd45378d8214da190c32106c647e2190c6551da6351c19086551da6309a190c65506363b4c19088968d2f28ac2978a368d03039432f91410d41195636088fb0d2e1b044f591f91da6195451d8acd17660d844eb8bdd152245dc03381c90e9e1cf411e821906ae2caa32aced30d8223844f586c1132e47e434b89eb0d82293444786b90d0219743a987f10d421d243d486550bfe295252bc5ab213d2956291899f1ba2308a32ac5350a461a745bd91b5170219545c891bd09aa37ac08f8b22949b1b044f591f91da62cec56a865d0d861d3c5268bb918121cf41b08a9f00ce072411e821906ae2cba4f5c16d086a1a7430589eb0d721b049898b0893d71a7430586971da61a0498986c10d3a2f448da8add0a6a27aa34bc6971d2128963618a6e94231b0c3608a9e93a31a0467091768d2f47e476986c10d2e0fec404854902da420c66c80e309a219b427185ff1422274434e8a25067203d400b8a64942328445048a5514ae0aa489785ab1e5d1a5e8fc83611b661a5a6adcd470642309e19388ca8d2f1b047698d9f0b5a33644588d5b0ea61fc43508c270f46336c34b92ec9ab72314470917711f531766ad820f1b512b961558ae48a6f14dc62e49eb8d723b9c4f58b090fd603948ae4ee78d721a84584831b15bd3b969ad85689dc7417c9738da107853b863608c27984e24ea628c6c3232d28166288b3a8167096c1d580b28c9743543258a049dbb179c6fc8fe69daf081c9ae4d9f8d3a182a656c5cd1b3d3276656820719391cd60b9873494bf4a9c7f38227013e3452490c6bf14bd0ca64558329124129ee02e808d24450a3653d828c9c1338249714cf999f208b2429c06100ba023404b88529bcf4d0476b4b43872e2d0a665d1e9072a1ad24f8c6c913e111164bc844512992dd66f391430a412aa636088b294f72aa45ba8aa914f52b165628cca9db30fc48544ed78c8a190c0504baf8d822eba53dc28b14f5085e1a38fcf042e110c7ae4ed583362c2a769c35f23f128fe26a8a3e9da31b046024ec98d821b0c5974ec78d82262a6ecc6c11665353e6ec8d4e9d8306142ea4ebf830a05b241dc45710753ade74891be90c3026c04e838f10c1031614580c48eaf1d5c8204eb586be3ace8fc92109d63139488b4b6fa50a193a4a3c3dd128d2d965b286c90d962ffa5b2cb650d8e2dba310c6270c4219148204eaf97b20f2c7ae427b8d921b1c48f42038406104413d4cf9844e38c467c4bc5826e05fc35a425f804e097c0678520928b25145e24ead982200f408380750902024c8a44eab9102325a07bc03d01ed158e26b856297032e04294853517113aa68aa8b7d1f3e0e547e887888d8b1b043624563823e158a582cb350a7e215a084c6191fca04248b6467d8cfa1a043608b049d4f0fd42444e99808a00f40d4452d8d8214b2610c7cf1be618825f2c09f040518be3178bbe97af4e2416f48ed9842121a1c0c8f111de23e447688f7070223d25bbc09f17c9139e27391708b772ddc89d8bd6843b16ec10e8e989d4b0244049865296ef2f8c5bb8bde90ab19d442a8504830f061c48a4ea38bd2188a750c6931eed3a6e113800a9d3311543134e938d7a2652748c6c323313a3e35d88fa9d0f230435e88c89ceb10ec29044ad895a2bd249ac8f50d8e23ea495c92d12560f8c49a46119062182a172c61105ca084c4054db19dfe2a2a6c6ce750a4131261068c48929323b40f4894899ef363467b4d8f9b1e10ac2168db09d0b262c1f0895a9253178c4944e238d2e388a669c8fb0d8223f2445c1e91115333e3e78f251fcd03ae06480eb24ad33366698ccf19993a0e2da93509ceb027473a4e7b8046102a735ce451315398645886c711512e562d68b949b7f126c2664bc5927624ac2558932939731041038c4892972f144a2c94b130612a44a242bd857a272a6dcce59078536ce3608a249297129c256894a857b0af47304bc98d762f2263ad3bb1dee029463a4d8d885a10ac6c6400b8016188a13bc277044d1896311862500c63c8a6cacd95040e082c6a94d959af2083c69e4a1f808a287a6c7cdb31b71362e36189f699ef363c2148d9099eb174c7354ced9a76318c11b8d6e8c23082c1068d950c2236aa173d251041a084c6bc42e399da0b8c6df8cf485c70b9c1718cf699db33b46c54e719332260636189809cd747942054e698046006407b49d18b3a27448ff4a979c5a2a5a732c6c1116139660488e649c5f38bc5f68e590999399604d819e9aeb02fc775819e9adb084c108820d1a710b966b682e51ae9398e056818e9b3707540eb8d9a9cc32614295896c97432e8449d4e57a0921722722c6bb131d390e35d88fe9c7b1aec4af4e2f813e3aa2715c3e1239644d2712d24f061d388670e913e98171b1c6054e1f895237fa70bc435231537fe1ee86469bef1a5468448739fbe48d44394d4fa1923fc41fe8d4f182200fc617933f00ea024c05e8465099d37a65be869522ae1ac43c484a108be18f46eec02302652b261a18ac88d67083c74644c39d2201d426185a284f709ec3594a8fa59e12024d8c9b101ca2a3a2a8c5511b09204e272881289f3198c27c4b81979214bc5c04ddb98e619da6ecc3fd1fed375e0e691689ba716b49a84bdb97b62462532c1ff212128868bc8a21039629925c7cb8f12b537464e2809919f9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce61c58baa85eb1a3c0058357062a39242e086090bca17a48838a251c3a44fc17a81ef0e71281e2e08a070d7a29b217ad17305ea02e400c84650ef1289656c8a549423228c43a8c39112d1f8e2e086bd140d1b3e347840d03fa14565158860881b008415b87e280170d8c00540298d9e1032005c00b261e38fc00585b5062a1a3c0148a11144a002c01483571b4214523e1c5cb0f862d643cf808294233bb478583570d1e0c545088ded0f7a3b8a508ceed062a0ec42da8ea310c100a600585b51c7e1a3c18a80291422289615b81f7144348dc1874a1180160d5c5088e310a2b179c39743058a2a0c12508c5b5062a0f0c72c82270bce188a206c895039a22da014ce3f001616d418a860114221a3c01482b7081900a671f8315001618042a985b514220d5c3478a21071238c463e8a55144a1ef401447398b82076c2b98a330e0f25146b44627a30a1ce2014c1331c62154c2da85d70b82076c3138bfb005228cc2b98ce91a7e1c1c6854a3395ae1b3c0e68894944b16d47514a218b6a0f0c72c9119044e3a8c1844a11804200540118ac1168a154a005c00b00930e2c408400b9c7e1704304854d01f210fc18a885b06ae076c5088017002a01240058eff1dda37ec6d087e1022a4a4c311400b8d1e28949298673001528462e08609062a216c5088eff1dda37ec1d8933d10c104061d88623267a0402508c3150b82182442d8a211e46002e3478a11056e002c9294a1186ae289474d809b142128c62e081db1d0e1b3c7554a21862a17043048021144a38fc2a68613062a0d5c15c885b0d1e2c749498fb31c7e153407c8a20944b07f49278db8944317040ed87bd0ad23a1c2b986cf194928461c38860940325146b049d3857249b24e8ce9312fd266e35e89a89033206452a415fa30a057a4c0c38b15d9218691391b29087113c3c448198ce24a4c6ab85688fdf152c71f47e3a2320c323e6c6c713211ef6347872d8ce219d458e413b839e04ea083c03f020d121e705872d090d1d167cd8fec8d9f073c8ec46979c562c9c5f089d28c9b28cc51e8e2b148514d68b380cf24a514a634b85290a6a28b231fc093084918562e08a208c274db435d8b8e8beb28c41f08a3a8ac32df434a8cca8a5f0abc00d8095186a2dfa26dc193257d0fe603883f90351136634e84c39d6a2dea206c1f724a50e7604f841c870701843a2432d9c96158480342ad838e47e2112c64d0c46089401341c786c6071a0e8c025229d071e7698d5b23f23b4c1b081c7065a074436086c3267647f454f41d1a35e071e1b083570d820cb40e38bbb13a2475c4fd41c786ae2ee435c832d0706447442285c10fee2b24360839d235a16a4233884314d62b3c5638ab50cfe1fbc10c82ad0fd607440e387e30f9a136426d84d70c2a1b3c7e9439da35a2984556852f07390e0e1ab8361065a0e0c20684c3144a4c746c544c3a3ae1b0c571440da35e0e0e0db8383081a2f44611440d87062ee40db832d0b52183c5ee867f159a1fac3e68afb161621843c48443089e184c93a908e873b1a843f58a010f7a20621c1c32d0d72447447f82a9263a475c4ff432d86c20cb21bccea1186d0cb6196838313020de41ab8a11039e1b0c59793130be90e0e8d7832d9772304c2e0932b065a266c42287f716320e0c3608aa687070e0c36087eb17e614bc33f432d8d720d5c196839d0d8223121cec1cf0d822eec163874f26261f0431f432d97720e741c181cf081a1b043f58b390d420cb429183db163614345d88e99098606a2206c1cf0819304e6098c270d3a170436086c316762f3434085f526163792613d1af18270d5c0db8c1317a20e74611cbdd0d822a4434089b297a30e0c36087eb19b21a842918bd123fd304e0db8bb911be44740848acd17bb148c5e8c9c51b492b36360867f159a2b443f584d50f322e3c27b4bb98b821a7475a8bb897770aac62b4bb9a3f2019c5d0c36103b52e4626f8a591bb51a7e2da924680cf019c8fc45f58d3e1b0499d8a9f0bea3012597c6c1165e1d946288a0a80cf0d7c0338b7ba6560c9c732463f932218fc462492b9b4624aa584c3191bad070e2dc81c287b312841ec4b0389c232a2086c2b902192a0e34c8a8295df00f466b45b784d216da572c0b51bf92a165428ffa95b305dc8774aa59bba4562033c36300cd1d563aa86b093a3073498e8ae51009019e1b0806687c714d43404067a3fe216403391ff154a2b64998869d039a2bbc1b683850d821b0c59d933b17722cbc54f89d1065a3a0429183db07c6047c5e6900317ed2bbe0e686c10d864cec98e82a91302426c6908c0495b31a7475a91ae954b0d5c0db8b09154a47fc34880670d8223141c187eb0cfe148c4de4aa58d3a3ad49954a5186720f0a2fac1cf15dd019e8ff885906422b645bd869d1d6a0d5c5288dd90d822a946098bbb13ce2c0c2fa91770432019c7904b7ba3fe4c4c5844ad98d3a3ad43608ad896b707345354b23a6862dc2584c32115bb1a743034a7d8d822e3a442c6c914f91056087841489f702ac619400b8372002a190c32123f1020e27d90d5010622122ddc5bb0a6a2e8256ac09f1c9929963388b5a9053314c7fd9003079620a252ac4df1dca2d22526d229185128de2ea92cb020128ae0bc830886430c8442c91fe83870adc0e141f58c823032005c1f5001527ae21f92ee93af) (ReplayFast.packedGroup 6 0x2f3c42c84d923ea002e00585c1062a0174041801b0026007484687448107392400e835f055e025c00d868f0a5e494c78b85c880bb002c02e83150d1e1a9c4188099003e153c20e405d81061704005934f011a004c04a805d0036017c16280fb0386069453d87c3042231020e1c00b00c617041628013003e0c541b9885b081601740468099099a120c041934f0422070a1b9ce3f00160b1404b8095003a0c542a9860103fa21841c58372858b002c83a82c511ae020c2e0934f012e0234031805d00c2214c44c82a30fc62084682828b18ce157c6aa42c590b20dca041c7ff00171a3c2e08315001620c4353854b01060abc0e583471f3e0d7c5a84083858a002c18a868f0d4e153c2e086090782103c1b4808288a71aec44c408380160c5434786a70106153c2e086090782226441886bb11023e7c6398346881f17040ed829d1ada17a47cf8b5087830d8418a800b0d1e1a9c2a785c10c120bd41ab82c50a9620c41b192130a4600a41e088d51c56233a1e0c3c10d761a5c4b742c5862a1a3c00586a70a9e20c42e08609058a0abc1a38f9f06be4d4a1a3c68f0bc217a458e42c580160c5434786a70a9e170430480830a9620c416288991146227c1f086bb11023e7c31586410bd21ef42b386c90886103c51142c586c217d400542c395e224520e5c36510f9020e00582c303960d9400582c3062a1a3c353854b0a4620c41628083113221641ab83630bca2e3c27b87970f520f041a38ad0878307344954347959e2b7c55a83c11375020e005831510620b0c0e582c50d1e1a9c2a785c10c12152c291845306d217942e086bb11020d0c1ad83e110ca020c3ce87970d921f043ad85c30b9619940e689b711be2ac455e834688a7002c16182c510b2114a2f2c4d509a62582229c3150d1e1a9c2a785230d7624fc35d83151062114c0e688e4858b002c18a868f0d4e152c1a2895b10b238f20e5c3150d1e1a9c2a785c10c12152c2918831058a17940e5893b17ce0f8427a879d0f82219c46241cb83960c1c68941cb86be170435d86c914f22d744c081cb1c5517961af895b0d922462162c3150d1e1a9c2a5854f0a4620c42e082c506c61f8c44c88d703960d1426a86bb11020d0c71583e111aa422c851434591a60c8c48c42c58b82076c18a868f0d4e152c2a7883101f20b143f18899053a1f0c0e5828b19320d1446988d51c561d821a2c32317b50b1618a868f0d4e153c2e086090a96148c418835705ea0b142f28b8f12b62f9c27b879d0f82467c2e542c58b8238f435d897b22721d6471c84530f422c9c5228ac88587002c18a82c30d1e1a9c2a785c10c1222c434786a70a960abc2e0883106ce153c1af85231b3228fc162834307c213d43ce87c10b96170c0e285a51fda19dc914876d09dd0b1635d86c914510b0e00585f506d2002c2fa83150d1e1a9c2a785c10c12152c29182c5113227e446b88a3113e13541f088650c961e743cb87c10eb61b242e58a0314460b0c35d888106b6348450989a5068917d618a868f0d4e152c2a788310bea0d8c44c889f0d9218543f945f5862a1a3c353854b0a9e20c42e085f51132228c35d86c9130218543e845f58d1e1a9c2a785c10c12152c291883106ae0bd432685e5141228ec50b85f5171e273a17ac83116fa0bd2326c6bb0eb2193246bc8a711ae0c8c48e49178646245a4fcc7c310e926061a18b4c8017002c1b288b6925725ac4878be1111d23b63638a5c916f0dcc42c87e0910322d491288e486e70dcc35d86c7130d1fce50d87d19c5628720c1c8df039a060a2f2c5e516b627ea2f2c1cb039e28220fcc1f90fa2072c533400b801617943f98601062a1a3c3f085c110b621f615783670e0e0b7c43cc2051033494c7298e51061a026c08a47f38d1e0c542a686a68bcb002c2e085e50c1246946ef47e391720c8c45b47e196ae22a448f832311b11f0e43e832310f11ce6365889c88130abc34786a70aa605c60b880ef0812391c929470785f605c60b8924f163e494a0b8c30d061605c463f45e580162db228ac8ed098d114e1f08e2b0b96478c5f4400b86be0d8c00542c590b22eaa115c68f004207f43b4418391be073c4fc41378d1e060c184400d801a07f2005ce3f0876216471f800b0aa608ac6ba8eed06ae04dc27290090f124d6c3f941c38b8210144958a00826f154c2e08609005203e477681db0a460c5409b87c30a32070c1c3829f01763104229887e838717bc184400b8e0e08ac7768eff0b82002c71f835724c2076c34783151c92153430481c305ea0b145038a8b0ae6145463d815f0bca1f842328b4507fe120a383c00b06ae21d444b889b112a04ec45742f5a20e0e2c2f48860845708ac17a87070b8200a407c831507860e2c0ed87e28e0f0c541e1838b24c50bd62e08357062a08ac1e1838b257e076c71f868f1c92153430482c505ea281c2b982131aa914562b9870685eb0c54115873907850b1640c85e514a9000e07c82c50006220411c8cb48457002c1ab8e590456387471f868f062a0bd4300885b0a9a260436783891f9a145407c85c103b6281c3f1c6130bf7084c64c451581f2228c5188b9710e90bd617a87e310b238fc18a85530b82076c1ab85231ada182428a882f22ce17ec80447e38b8217bc3044515916a1f8c3e186bb0be90bd62e081db062a392417a85151ada)) (q (ReplayFast.packedGroup 6 0xe5445c43a982f620421cec28b051224921cdcf9d16210e2635d896a85af1aec52141d786ce0d7c19d86a503ad0b0e01d8568847f1b1c45841d785ae075a115c6c714c5075e168835f047e075c1958c4516a1075e1af833b047e0b641d485fd06be0d941ac868b05860d0c2048ffb0a1a08ac34583cd06be0d9414e835905320e741cc808f073619048e987790712075a204c29d0b12365439c8dde87530d7c19d823f0d162cf42cd439585120a3c4624389839606841048ddf0a564b321a3c09f1df10ca65b89158864b222c43d4323802a39ea161c35f16d908fe1af833b0d460b4411f426f84de38d2115cbed0529075e0d089451b22359c76b8d3683a709e48af8e34839722740b8c6c911610406313842081b7412435840c5a1920c8204ad31f118d0036336872c801721343658868800700340628eb5000617f40054003855e000c00593410132025c04a808d00360c546258311186a114c75a40c5801a000c00583250bfa003400183250016007c00d8013003a180c800400d8006002c00685fd06be0312006c35f001903163ff881d064e200a006c003011a004c04c8095012e312c00e87ff06c20a7c0ec8d6c8017000c0058816800705c406d869b00060abc18a800d0b5a374c1d48fed0bfe17f408090a8801b000c0b8800b001a031418a80db0d360abc49486a682e3000c75a8003062a036c34d82af0d4e05c428c830e82e3000c18a80db02e2072c1b38e4905f620c41af841516d9072e15782df03aa075c2068c2c82e3003406d800b062a218c062410186ce287a06dc10101b6000c2fe8eb4820304040058003001a031418a80db055e0d1c6224101801a2d4206dc00306ce000c75a81010006036c18a868f02e20abc38340db8d1e040400182af062a0b7c2e78819163a394c06d4171881e180c204868f055e0b7c0ea81d7185e2e0c353410180060034005831500ba0316194898c80bb0abc34781cb02e20abc16f836510f100361af8003800614bc00588330c062f3a001c00d000601741b08bce80bb002c2fe853513162164722400d916e0c54308860b062a22dc304840f000614bc191889900ba0b0c0808b7d018a074c20a8861072a00345be85610912120403791b10141031606283230d060c5445b840f0586226434786a70a460f6c2e68e2d0c8e1e7425487c90b924a141c4862b04560dcc2ef81e524a50406080852f86c2000a26dc54d1c7d114e5b785c8882b493c8e08e34881b19c42d8869b246a105401341d38b66074c2ea4387a30a41c217ac69b13a5036e06d86768007000c34e8bcf10b24974001400d9c3e0e22001c315070e1a540068003179e1a9c17a854f106217f472b43899142245c4684323914a2354191891a870f000c080c45311010316456892306462372001c85923ea21641b1800d0fde03e41ab82f50bfa0c5441880c5081a000c1c3852f1f9245941c48e53026604021c3c7ef0e7e0c5441884db1dda0ec41c344db8fde136a001c0c5001a1fbc71f85230e7e0bd42fe831510621a3c00181c50b860a9c508889f11420f744514003801a1cfc17a85fd062a20c4001840b9dfe108a1c3c5fd146e21848dc90dc8007031417a840d001a1fbc07c873f0bfa0d5c18a83c3070e167c87b8e550816078c00186131d55102e2d7840b02d91036006840d05e9136e07c8613026d103639f8315106217f418a83b30d9e027c21140c5801a0bd418a840d018a136c1e183871b39170e7e48818818b20c47768eff15f63c14062440d9c7e20c434785990766170c20681d9008e3c2424445c39c7e16640c985fd10621a3c1d985c310c21b3c206848920ca470404f840106e617349538a5b03dd170e69291730baa005488c8a6485eb170c29a800b131a0034005831505ea39aa2f0c6bb14a5170e00686090a6a002c39f898c8a6b002c4194531a59e10841e98566881f1a3c885430595962ca45de8a89177e0aac62a407b80f6231a006c305081e0032182c6c3001901ee4a680f916be01ec61e8890801b00344c286c70609103e46c832711510d1612683c2861307dc4fe4305801a267216ec03f22e5003600687e085870d1445141b183622e620b3ca2116390176161889e801b012400685fd00b903161d88eed10c10036207800d03b6180c2e985cf1f92393c71f868f062a0d8c024853105ba154c0628e5307120c140b3830f246a498c01f810198924baa062c1db0c0638fc18a85cf0ba614c42a9836300920d5c1e18101049a41846d88309091220bc062453186c638fc34785410a5e394c98c87bd1c52142a297c3c31dda4184430440f801a076c3018e4f06c6387420f440ba3723a6a062d19301890b164f482c515b504de10885fa801b012400640c5826e2b5c5ac80c50a62303a062cc0b0d8e2a845988c070392031209bc8ed149d003618a805d026e00341d88e3f0a824d5c1b1926323264db447288c9039217ea1e0d19326d9003618a805d001a0f0c51b8eff1f110dce1f88401246904de3018e3f0aa604dc9488b950ba904de71f85cd078100361b18e3f062a35d472c83b306e604dc0068d6d24c504061ab868f07863bfc6fd933d0202258c77143c18d1e100c27e83f324890dce1b18e5907661b3a162c0e517a90176600800b80163ad402e41c39242289a0d2c6990a6903ee4f685ca8107047449c405d8016) (ReplayFast.packedGroup 6 0x164405d8d710152028c0498ceb06921c7c39186dd0f2a0f3405b8d7f1f12179c6c446338ffa343a2bac1210ce619bc33a8091046208d462f8d6e8acb165494a440f891a3602090c0bd1b06024c6c381210b1a361421d83d50846212c70943d58876145c2898b148747119c2378c1f079635fa159c4b10f220a2605483d48503143c6ab4121817a360c6c3848f05660a246c083d10746318c05d8d7104ba095c1408d891ade1e4460f86dd00de11f43828d7f0bf604821d1c0a907461ba41eac6dd0fb50e8e6c382b30512360405e8d83091e0f546b880bf07450f561e880a904ba095c1408d891ade1e4460f86dd08ce1f6414187d487470a246c08085017a360c24780a90146024c69883a30db21b7c37187ad0e421e5425884b708ce11bc6fc8d7f0aba16042c2850f0c664b3c7e38d890bee36142b290c50282343a1d1c0a90fb50a2605e8d83091e02a414487910f1e1b743ba877f074635c405d87db18c50e8e12e82571b1202a405e8d830be635fc018846902420f1c3f283e7041e2b12144c0a9017a360c05184b108d611a46318d7f017635c412e8288856702f46c18d87091e02a40448c63017602e46b882b3016e0a046c48d810be610346bf42b39a6202f46c180a901460002140c0a9017a360c05184b108ce0a02000c7910f1a1b740288001009d0a066fc80a9017a360c05b8d890bce29c49678eb11d49022605e8d831b0e123c05480a3012601540448ceb02e61ee437c878d0f6a12c4233846f08d635fc6c08df90aba160406bc50f0a223f1c6c2408980aa02f46c18d87091e028c0498091011a0a0469893b11ae20acc60e80891a1e035c6be42898be6362206bc0d7005635c405480bd1b06028c3ed86db0dc61b9c3ca8289105d0ace05480bd1b06028c3c684b1051302dc237882d1b110a0602a80bd1b06361c02880a901461b6496d40a9817a360c054842d1b0902a605e80930152179c3f940a9817a360c0518093011a36242488d87051235fc7c483c91f8e224c2eb89290bd6143c28c851319d605cc0548d71017602fc6318d3100aa16441738cab0a06011491482b305024d846be813d04d21f42173c1451cfe4a2a140c08f0122023415d9235074502a66c38d89017a360c051808f01220234140865b0152318c02080b9057648d469883a3078635f47d888510b6d02a605e8d831b12196c12e82811b0e05cc24880a30126015467185b70f6635f431c860f04ea35bc40580a920b219042fd4289817a10a46c140bd851236240618d71017a318c40b81ad0056028c027884905ce03046988821084e15d469d8093012202342f982730bce43946c38d7f0a1e146428b87cf0c9e182c30483c507aa33ac6c0860f0a8211b4249840f089232ac3c08e9724ad205e1448d89017a318c04980910db21dc440b84271b0e17cc6bf85e721ca1f3c32783c51b02183c23684930891214e8788d6e909310ac416c5f31afd205e4168816806b419c01a8231046a34ec3828d6e905b0a248318d88902f10e46c086db0dce0a246c480bd18c6030c6b8889f0be635fc40b893a85130a246c3481785163ee2144c0c31ae2097405e8c63005601540608d310146125c0b486f10f721b9c38d8e8d102e32ac0a28fc10512062240bc0c11a6205a405e8c6300aa125c05180c31ae209744248d85102e35fc220882d011a010c4298ceb10c2143c289851721a6383c063802707a2216c7ce48619d3e324c70583d31c26216e6c082d51f6e08c472748538126023c28c8f629093205c6bf80c31ae2097405e8c63005601540608d31014610ac73686d91b0e125c0b487b8906710e470a482f80da01ac11a813d209e35ba416c055005617ec746482182d2361a40bc0c31ae2097405e8c63005601540608d310146024c046843107924b7470d850f102e14642898d8719d6125c0b48e8d21a617ec0638e0f2039205e96e843101260f2470d80c11a62361428780c31ae2097405e8c6300aa028c0478d870b1e125c0b48f3b13ea04f40a0855d16ea343a3f9cd8308523e246bf47ef8006071c506445d804627847fb845c8fc70aec41646538ca6379c32744f98f3e13e23f0c00311f91f460568f3a81f7039407d47c3878e11b413691df00d51efe281922c8f2f1b24470476d802e3e023b0c0591ed911362af844c8eb30ecc2cf473f9aba36ac11c8c788e5b1a7476c83208e4f1c9c561835f0e7e2cfa0ebc33103ad1c9e39f8b3f242a1c9c42c8aea8e4f2e243b08a810e5a1c9c3ac8b868ec31cfc1b08b3e8eb328b410ac28b03d208548bb47458432212475d473f8d922e22367c28b0d9d1ce60e691230e761d343df918f0cca443a396ca2d00060c64575472797121aec5c683430bfa1b045c546cf83923c7a351c30716fa161c050469782b20daa098c4df1ff62a1c0988fe30e4d1a0e2fd88b28c9b032474e431780060c5a2f6c5ed0ced192e35e88f48c8f471c2b445ed836a17b219dc33b06be0ce2320c6771c1e037495e4615815a014a18fc003063e48aa308c32b0b9117ee6b690908beb0e540e545e586623fb22efc3fb02d9170e7058c932402120229ac8c704322442297d1d5233a3372273c091011e0e62229c08f013642e2207d229205a37c416a84e6881b123423487ec869f0d3c80f44098ee2439a1e6c031009e4c840568d32873b348c7074395873a))) (q (q (ReplayFast.packedGroup 6 0x109c233851b0b39042e6c1842d0a32361201bc0a50216361401b800f027a162c02b8d871efa360c2cc8d3102d2062c38e86e700d6119c24d8ebc821704f40858ceb024e343c01b800f0b1610ac05b8c2b0fb6119c6c086df0e421ca4698928d02c740246fc41618e4220840c5410b814600dc09e81610dd601ac233846d1b0237e42ae81271a1e05ac0854127827a052c0934161827a003c2c58e190e421c941a48d0f029634c20a9c1531a1d02de3ed80a51ef1003e0078439016d049e698827f1b0d033612a80a0801f003c6bf8435016d00060b480b50f221e4c00086dd0e421f6c02992f91cc6318c1428d3b049a35c2007c00f1b0a360c6c3858d091e0334698932104fe1b8c09e879502ae1fb2066c057030e361c0078d851b0603346758c191c321b7c99040cd80ae05e406641239f861c92066c123033d003e6c1800f019a35fc69880b5016e109c99086e30f2a049c0ab8d870b222c5a0abc05708ce11bc1208c62824f03346bf93210dbe1c8469880b5027a3df463181511a1e058c0c585911b0d033621f80b6801f360c05b800f087e35fa007c00f00ae02c499086d90dfe1c2c09180f9033e361c0b0817902ee05ec2478ceb1a1e0d646be8725019a3a2460e8375121215c40934123827a055c0d340b7801e015c05b8d7f024605bc69885530a1e06346c193210db21bfc28c8ceb0e4a061e687814b21c505be0b781b5037e0d7c0c3887e837f06d400780f8836b02dc6bf813d031a360c0ae81a79efa318a0c6c0571b7d05be05b8d7f00ae10a46df8d82824736140078bef1a3e048a092c58f206a39b2091cd85001e162206ec1a719d502de022800f1dbe0f242038467016e343c06e8c710042031c06980cf19d6048c2d68d4524521a2c5c28550824705ac1e487cf0842107c6f98ccf1b02143c04f848b1b0e1c942af87010e1a1dfc093844b067e08bc40540dd81ba003c02281219dbe173406a80d3079248a42f585f3084230846c48517222e1a346c285bb0c6103760078045212902de007804501a2425463840a38a22361a007c00f1b0a028c6c1842d001e36140518d83016e02f66c3858d126502de0078d850146360c05b84351afe400c99086e30f2a02f42068d81259e37e42f384671b1212443f640bd8b1a361a05bc4352211003e21d800f08ce02da007c0a31b06140c6bf842909e224cc01893210db21b6c37f86d307ca0fa400783c70b8236041a18e0b127e143c28c8d870aee041467540b3a64211a41e380b2816f028c4a28d828167425c36d40a3814610e426340a98ae6361a051c0570146126c4358b030a0a137474f40a380ae10dc6df408981f203d406a8504810b384c900406d84e212846f74069801a384a02cd11919d5015e0428c63017635c46c3806d1a6205a405e8d830b2201a424781210152028c04780591ade015c11882470bf6185405986d90dbe1b8c6be87210f2a0d3c0c787e71a1e0a1c60e405982d21644247805904ae1fe455f8ae50e421b740c7828f0c29015e0428c63017635c46c3806d1a6205a405e8d830b22123c09086730cde19d40518091037e089c62f834d1a1e35f402b8e78810b361c0368d31017a360c2c8848f0152028c15980bd1b0611bc6bf8069017a360c049846708d634546c0406d9b0e0484049808f01223f3405f8c631ae2021465580890e1e01b411882350aea35bc687816f037e089c0a180cb024501b604486e9011e02440498fcd18c600ac03480bd1b06028c7d38c4700da35fc6c084671a290226047809101263f341448c62810b023c04880931f9a318c01580691b0e04843378675015202f46c1808d01a6092c687816f010a02240da82d50e560f140ef81d90b82174c1188d7f08de3e9c3bb83e68113023c04880931f9a318c02a802b017e35c405e8d831b0e123c05480a30bf634ec3ec8c7504721b6c12e82570dce36246b78c4700da0e8c6c04085817e35c4047809101263f3463180a9017a360c02180450bf634ec6bf87d904723b3c7d34069824219d42ae856900d204f405e8d831b0e123c090808f01ba305c0998d7d06a605d46b7808518c602ec05c8d711a621fe42c883ab0e42398a042c12100d204f460b8d7d01ba023c09983531ade361c0ba80bd1b06123c0518289271901a605e8d831b0e123c09080a9014602dc631818d1a6202fc6b880850b1a361404480d719d601a4092825b1a1d01a601580550e1e3a2c36e86eb01161f64141806884b702fc6b880a90aea1f7a06bc0d90a324462044cd87017a360c2c68d85024205bc0b981751a1e33ac6be82fd2029021605b8c6301ae021404440d7814602f46c180a91b0e123c05b8c63031a34c405f8d7104c2096c6bf81210b02143c06b8ceb01b24462130c02b0f621ebc3d286dd0dce1e4c3ec8069051612da0c6c0b718c602f46c18d87091e048405480a3011e16440b4818d1afa1904675825b1afe035c2c087b50799035e6c3809301ad096e23791db1e9906366c38169017a360c2c880b718c6028c0c58d8702d202f46c1859100aa123c05480a30e361c8c3d687950b0a12c435486ad08d636243288d810c3a09843dc40b7817a360c6c3848f0242028c04780bb017235c4698859102d202dc3208d7d0756096c0c6871b0f5a30742c082811a1d190606c9052879b1c8c0c540b7817a360c6c380b91a62) (ReplayFast.packedGroup 6 0x35fc215804f016e1b6436d813d028a050c3b386ff0dce34c468792af1886068c6758255074a0efc1d98fb31ae235f419f803502ea0df43568d88815713cc496406d80ae09ac2c58d85000e32ac0168d7f085613cc02786df0ee614e42878296806700cc6b88157024e011c0038cab01ce032c68780c919d6174c03687df046208d4429406d8216355a019c0071956039c0648ceb02ae03dc1188033084e042c1e48eff083900ce07b823102ae049c02380071956039c0658d0f00be032467580c71b0602ac0198057016e1f6c23586dd1b0249640d98d871ade123c0918d3100da3e446c48d7d02ea1d82093c12702c203de0038cab01ce032467580cb1a1e055c3ef842702160f24210841d20261a6477f834706d21f4a073c157000e32ac019815301ee02dc3ed87df08ce1b6c11886fb01d2039c27882c102c2174c0f041618462019402b8127208e33b20acc467127605642028e0b0956011c28783210a7505661e590cf1bf1054e0a98d851b06001c65580331b0211ac21680b682a7055c6c180ab000e32ac01981531b0211ac81880b70dd2109c37e8e97079203a46c384f1026a06ac20e81271dfe0d841a3415382ae0496092815282af360c7be8d7e82a710cc7054135800e32ac287851915a633aa093cd3b1ae217ec1e741258a1e001c65580f70a32361c675817324ae386436f87da8247001c65581450b22049a07bcd8701ee109c24f8e0b00ae048c6fc855d024a0e9c6c141258a1e001c6558057094a123c0858ceb0e6a12bc2c884a701fa34c4631814d1f89048e2138e0b0a1e127c233847908fa360c63180ab091e03f40858cea81fb01540038cab00ae03240b98e9524ae09543808c430dce433469840f7884e382c2878007195600b468780f708ce11e423e8d830216318c0558ceb0286048c03540f782c6382a06ec4410b0503560038cab08ce11ec8668c62809b12641e89151249a416425f8486805f360c01783c9086a382c6c080a3083a027c0588007195600b42c580570356037470287910dba013406a85fa81bb00bc6c183c9086a46246c4841d013e015c32d8d7101ab2e7415140a388ce11ac203804118c5003e1e48435083a361c04e92011b06361421687270a22003c675402f805e35fc2c58d83006e3604029c43b1c1500de9908ee9081900be0038cab005e33ac6bf8d8509e6028c4a7402f8b4605e46bf8d830b164c843718795081a3604967800f8bd6178c63e4007801e00dc01780071afe035467580cf01ba360c0ab80fd00a603dc63140fd9636164a06ec007005e003c06e80fd163614142708e9e81fb035467580cf000e35fc0178d85085603f206ec49b000e35fc0178d85001e162c36f87730872037420e850f085614ec0038037001e107458d8ed301f1037601b802f000e0f4c282801901ba0356092802301a6035409a8d830283126c4194135824a034468780071afe056499084910db2362437f8fa10a1e1c92092c0071afe00bc6c2842b1b0e0494687802f1b0a003c2c5851118321c2470c87a70dbe14e427880fd806e015c3ed8c6301fa461a092c007005e00dc092824b1f52400c09041259b0e05cc0178d850a22001c6bf800f0b1634c40188105024a1b7c3908e63074a47e2090c35901f104160188e6c81fb0d9407e4007820a00bc01b800f000e360c96e8431106231c4280812126121832090c4310936015c2654007800e318c08283c9008a00bc01b800f00a6119c2358d8100c6127c92c8df9086a3e246388f3f083a27743fa4053805e361421687db0dc61e54052800f0b1605842584007805e361401b8057230e09043b7847d08ce360c6c0848d016210b409a87910f1e1b743bf92f9009e014c69d8007049a091c22485f305c904160178d85018e033c0688ceb1a1e05ac0908c63014604143848795026b00dc3b78d8300ae09040178d85001e162c058842d02a504861e48435019e33ac0688d0f02d6035406980c7005e361405181051c321b7c3ed842d1b06126c70a402f806e00bc21d81211afe011428183c918e23b7c93e80d3090e4d142d68d448243048402b800f005e318c01580a500aa162c0b78d830b32126c6988d8702d2061c6c08493078e11b40a08d0f00be069c73181350f021e0c36e86ed033e1be209ac3a51b0200dc223855d026a05fc6be83ab1cee35c20d3c0a500560504687805f08da05a402b871f0e3a1c6c36e86e720ae067e0d68aab04aa0a0c05084531ae105060a087c2830f003c0b78d83087600dc70588310a321fec75a80f882df05640b0c48f1b0d04860178c63046205846c18121084e10cc833846f1afd04860908d810022382a090c1611b0608c40078037005e318c015858b091a13ec0ac84271afe0114281812118e10586118800f006e00bc631802b0b16166421b8d311b0e05a47b0835b028200446878e0b1e9203441e98138805f015c0078037230e09040b08d3b005e05bc6c1859908f634c46c38d81049e092405681690926016c6b88d6f04ae1aca0b7c00f00ae00dc12084a502de152429e85030dad05be02b8037230e0d9407c416180ae00dc128918682b300dc007858b02ae4c8477487ec806f00dc0ae8c6282a7119c23e840f0961049e05287db02c21b7a01bc15302b234c401580a5006e35fc007813d0b161ca438f871d06ce1b7437387db00d6)) (q (ReplayFast.packedGroup 6 0x46c0846708da3ffc63140098002360400280091afd003e0028d7f0002360424d8d830013361c2149321006e1c9c36c857108110016002850f25ba003c1e480050a1e10748c49201006634c402c800901ae01a453440099b0e143c96e8d830162362424585d7000e32ac01680011b02016c6758173005e00246b8865b04ba16dc7468d7d048a17ea017c173016236240008d8100b6001c6558d6f10161d8413186dd19c61bc492187b30efe4b2431c85790952112a004cd8719d605cc0588d89013a027c0198d310002360402d80071956002436c86dd0dfe1c2c855864d1afa0b841dc80e10732186c68740099b0e33ac0b980b10bae001c655802d006634c40008d8100b6490c0178d7d04d216dc2548eff001208c47068c62805f027c7b34005800e32ac0198d310002360402d80570be6362424a80351b0602c401780050a32361c6758135019205cc3808e97205242ac3b086e704aa09746be8d6f1ae20ee414d82310486311c6314005800a00d46c18d85085a02f2017c005006a360c2f98727085a36142ac85c90aa600047ee80a8800b00d42f983c9000200e40209201005e107400780050bd6178c1ff84fd0132027c33b89690fc6202a020c039006a000424280331a6201040ad80331a6200448b94039807200d46c185f31b12001c0278727128612a44b5404f8be60f2466d88311cde106c0d58405199e0c843184039806a360c2f98d89079200046c08007083a3e247d58cdb106239bc05181ab080a0c8476e862f178100d602b849b0996015c01a8c6325ba126c0008d810be6362424a80331a62001c6558467007233ac28e8d870ace13342c5804f1a1e053c8a1404f8196050c2264039806a318c24d80011b0217cc6c484951b0e02940038cab005a05cc07e92571a1e1c040a19322806b11fc0208ffe806700d40198c63007235fc02b804f08ce01e47e2404f9b0e00d46c18591016a00046c0849302d2016c0278051096a1c6c78c404f807235fc2f98d8904ba35c412a80350066318c02b826904c635f46b7824307620a8201cc0011b02361c01a8d830b2200da01ac035086e013c02a8d7f1b0e00046c08007195600e463180a708da43340f386e4807300e401a804f000236046c3849302d2016c02b8053026a3864056808a80a73d241e98019004605540354039807200046c080551afe0f1c6c380071956343c2af87cb0e261e0c13683dd0ff900e60038cab00aa35fc01c8d87000236040298d0f019604fc2af805f01d1014e056818d00a633ac2c5804f000236046c3849302d2016c3e8813d22863eac2b384eb1e91014e0c6858b009e001c65580551afe00e40008d811b0e124c0b4805b00ae032453a80531d2a04f4631850f1e92008c00c83d300d704e41ad8074806b36140008d8100b601546bf8d87092605a4027803480bf432c3e5404f8872013c28780010936108c2f385eb1b123ef417f826904c635f413a8d6e809f01fc02a805f19d6013c035825500ae126c28c8f490846007c7c18d7d0bce09a46c4406b9afe001c6558d8509e610ac286892c809f001c65580551afe00e46c38427009e1b7c3b984371b0a163c811405f800e32ac9458e190dbe3a5c38f807f04aa001c65580551afe00e46c3816900ae013c5968427093613342c5806d031d01566c38169000e32ac02a805f19d601dc9458e971c321c7c36f80cd04aa01fc0c483a500d62cb2066cd8700be33ac03b8007195603240008d81092605a402d80ad1d2901de28792dc80bf015403b8d0f00be05f406680d51b0903360008d811b0e124c0b4805b00ae163c24d80cd0fa1035628c92dc80ef02b40038cab00aa00046c08d87092605a402d855f0b7a1f2c745870b01161c6c12a818900db0e94035c2851f1635c202ac007195604f40a2876f18c5014e2368f5a806b10ac0568e5f020900ce0038cab028a00ca000cd8700a634c40b4800118c6001c655814500661264053803500ae10dc036850f0a3204d4675870105ce1b9c2c580d5099100060298d3100aa360c05a80771afe361c0b4859100d6062c0c7813d085200040f5406b80ee35fc38f86dd2641015601a843725c9014e01a805518c6014c24c847b01b9014e01a8d8300d6014a02cc0071956031c064805880d701dc6bf806b0db24c82035c0350dfe04d46c3405581ee143c02a8035000e32ac02b80a500d6050c687849f07a214646218d8719d6095406481731d2a125c3798d8880d7029401980f7000e32ac03b8d7f007200d439b84671b0e01ac7e1813480db00d42218e0b01ce01b207bc053006901de01a8077024a318a03bc04100ae11f403b807986d201e201acd870216318c221803501ee360a091c1cf13e500d605880348217110c6c380a5006903de21c92e481cf039c0568d3081cf10dc24f8599227d01b621b80359b0a36040318007195600b402b80351b0610b42c6848f009e4d7c36c86df0dc61bfc3be87730f2a4abc2588ceb08ce03dc0738d7f09e614e428791511bf24b3c307855d1ff6175c2f3806d1b12028412a92c90afa00bc42e87b881ef360425086571b11039e6c280351b061634216848f000e32ac016804f0dc61e5425884670dbe1dcc68a8ffb086a0562036c007195605e40be86331a6100d66c2806d006a015c14940358932001c655802d00ae119c23d847918c6) (ReplayFast.packedGroup 6 0x455c02691e9060e2c1c31e404d80663ad4016859f109e3ea487780f8806700b458083070d2241f4330854f009a00cc63982fe810f01041b5404da0fa00b41838c450c92013498982990b3e47a431e808706960332043c02d160217f462285e90d4a013483e86610d2219242cf91e914b231f418393130c7a028402b8041025604b409487bd061e159c157915903a2021a02bc0bf0186167a026c02d0752167c14c817f0ad64c4c026402d80ae00b483e859d0a9e198472b40878bf6072a02bc02d0b3e1674220860a807746148ac402da0fa00ec016814b0ad215ac3368c59006500b6016866d0ace1a4c967402d8076021c0478eb5260a0104684802d0d6217c407c87bf1722015c327408f80821a2468683a902420a52043cc7300764c145be8df70d2a455c07f859910e243bc07c82d90e0d00ee83e80871bee1a548ab808f01d200cc639803b10ae155c26f8b9116920b0c0848d4f1c6500ee043915716fa41f434a80e9006631cc8aa802d1f9a41340478eb5008202cc7d9803b004203da059d07d0a86455c5be878918e63ad48aa8f9f0d2a01042b483d909da31f419e80f724a620640dc80b281ef0cf471240e9810e023c75a8f9f0c5637dc2cc91570d2a000c02084a101d2190c2f88fab0ad6159c0958557023a053433a865509060cf43038819125e0da41908304811f021c34a802d1bee45547cf915716fa010483e8661011e18643218033209a3f3463987890cee340427686a524a6394416f80b384a60daa047c0870d2a00b47cf91571d52193c250814f0ad5021e0438811011e181a043c08f0082021c64784e70166153c30440b380823ad41ad8034810f05ec020907d0166021c13e84a1073244540ce40b382f6023c020819d06d201042e48eb50069023e020808f0ad6159c0bb866d0d6a0a5401686b1202204b47ae8a2e811f010404785c91d65023e83e84a1011e06443278c730b5e116c758842481372d7c1468cba811f0244016866d0ad2026c85f8041a0fa0d5c1b080f7011e06640c992791daa066c36687890142204435a86b70c8a19b42b48fa900760054011807508be01042cd80b30c0e0fdc24440b38332155c6a78604808303dc047819906ae064c3c4907d24f21adc0cd80a10c8a1ad433685690076008c22f81bb1022216436680410b32210425f90bb0b2e0b8c669408f81ee0d841ab859d0b3e0d8c04785c91cde1ac43aa86b70cda0e3c4818567026603fc57d84c50042033480792a708ba155a047c3630b3e03dc1ab80b3011e2bec07e9313019a18f2080c33b078503f62cf80b3098a215c29840b386c203dc48188111d6a03f405983c281fb167c1b082711f4503de1ab809d01ee167c24c85f881ef0c1c04e836110b20d5c0cc88430f1212848d88c590d6e3ad433682c3076e0ee401084111f92019c34140e989423f7202fc05f0a9a15248df40dd859e0b3400182a911f901fe7f5832080bf1b0c3608549130501661b183610a46016403f83fb00be141c7f7866d01ba148c15e8ee1103a26f206ec52300b20d8403f805f1fde0fec2fe810080bf0fec20180f501a60d5c02f86891959017e20180f501a6008428083fb0a464c4402f85af222e0af40988eaf04ee297a02fc3fb07e6148c4148463045a017c19085d1222e3b8203fc5230a1a14140448671169d017e4cc8037016a14d4634405986e20d8c1fe85cf0a1a2d3c04440558c06395a029c05511b6014c997405591c21b044718603119e17f4997807f01ba395c997405380aa014a02bc83909be3fdc02f92c680ab170402a836100510156074805900aa015c30440e980b2225c46d88590c02232c46e868503d24034073c7bb0f6e177202ac0591006015446c80e18a961b4206ec4270d821b1c47188d901ab15144188e6f01aa168206bc3fb10121524021808881ab380c34480d19efe0344733802321c9034693485e721f903365528fa4819719b433a84e3103102f61788116816b11144cc40b390b20ce2057c04325e502ae2d885d4815318d439f4037929a4b4c4484029805200da053cb03168d02960ca8cc681471aec57b408b894e12b203fc6c9119901e65af8c4e80ef000c6ad88e30e8e23f2036c7ab0ebe085a035c69d1d7e0c82034c9cd0641017e01e80d102a203d202cd32b11c5015e46985fd11b6016402b88d480b3233c1b080291c55015e401866111b2015636388e080a71e5c466405181ca277a007ceff001d013e35d8aae80833ebc3234039886a480201bc8c311b607244554035a3f20a7414681db012a2f3c8954033805a0642017cd391a82352c7668ce4805b1ac413e86b4801f0a7c93a8f8e8013340c1058d06800f04dc64d820f1975001691d83128003001400084351afd00060048d85000a109c0038cab005a00046c084f3016610e46c14009887600160198d3100ae00146bf8009085610a40178d848013361c00480051afe00cc6988057001e04d470c86df264200be6c1849b1de1003e00480051afe001c6558d851fe602aa004c009005e361a004c0091b06003c0028d7f006634c402b842b1de23612017c00f083a00640038cab006634c401792430fb602bc6318d7102b6093c8b9402f8e4e00046c08493005e00146bf83c7000e32ac01686d90db61dc436983e7088e17042bc8343127d00be0048d83001e107400c80051afe)))) (q (q (q (ReplayFast.packedGroup 6 0x18ea0a2c12f06c602a402786a701c619b47008e3f028a00040f489a70dc21af44df41458152013c35380e306be19b409b86e1133604fe027835f0632014a09bc9b90632269a09ac00103d2228a097c0a90d4e038c3368e030a0e257a054c35f1c0613c40548137025e04d209bce031a3e25ba09ac0a91c0604d42928986826b04d4054804f1c0622d47008e3f03d20c6400090ff220a317209ac35f1c062b5c054835f1c0613c4097cf2d26d902a61af8053025e3cb4278804f06be380471f80e5016e07a418c80010656378413c90ff03fe441400b8021078618941b08f03111a02a443b413181ca220a097c12f1a3e0e22097c6bb0146013c26984f11c02347c71f812f0b1202dc0f4831900020cac13c8dcc825f180c05b90991315028e1af8052809f04b471f8131009e028c0728bac814704bc0968e3f014504c6796812d1c7e192a097c6a70cda038c71f86e10c9604b2027ce3f06be013c096ce031c7e23fa095c627083904a606b867f0fd63904167932a824f072454a40d7a3fe14b477080d7024e3b1a06bcda5008e148c07b89d701ad049e36086b9133e0ab442c91f882433aec484411782be3ab2047cc6d041e082c64a405b92ee012e364891c808f011c1688eb5008e1a940258eb5008e0cd4198805b06b2271a025c0471d6a1a240eb86010735011e02d802d1d6a1a24886883100960abc02383670bca39a43838e090349012e1af8129008e0d9414e8120808f3ad402d808f06be44340e280bf01fa0d9414e8395008e012a058c5f30b91016e75a80b10d4a016a02ec27104dd016e095812700ba0d7c08b835906ce068411581290002082c02d8d34825708fc08b412780ba0d7c08b86c7024d04a63088eb4824f22c447d831d124903ae1b088c28193082c109800080bb02c475a868906620abc02e80c90bfa0d9c7f680eb06160c3c1cb851918fd017675a82af0162017430081270aa60c0c1ea41279d6a0abc198805d1506172202ec33110c60172092c1e90d4a000208bcb6b06be247a075ceb50d12105472384ff05f5032675a83310bfa0abc34481d50b9e10540b3405b9d6a3b6c02d40b19d6a380c19a916e80b71a2414a404b884e016c0eb83310a1e15143468d8f0162353416981171f3a35cc0a08f9721ca02fc272851d0bae36d46db804b19e2125c133826520b636b468c819702fe2dd2058c42703ae1a342878331058200c42158d5305b60b4c08b8cbf1f3a35e40a08f9721ca14742fe8dbb1b7a33cc24b826702e6032405f80eb00960f8440a8e9480b720c402d80b11aa23bcc090c5fb017d02c6058821b0006045c6bb820d016d045e2f790fe816320c421380b103ba3d22058c4270bfa324a02dc831094a086c0018427085202c46a6805b21fe35cc10680be80b709cc6db8e0b1b5e125402d800306be175c2fe85ef03ba08146b99133022e099c106830716ee36d46788cef26f5047615482ea8217007400981d881c30f7407e405580be1562026c125023a02dc026810b1225013602a890b06be014c0708121039a2414486860101fa38ac483890f01aa0132090c0551216014c0e6900d0f8a1d4c584885911cd0156487812112221b2435d86c71202244c484860301aa17f402a40e181c2049648881218d82243a070c0e112121b1c48740e18216244c40380e0823b2404364890e82171aec4874109863202da044c0890a19041607280ff839a0b3c0f984f90ea103f607e88eb016e24ec69588bb25ae1aec364893f122a0d0c1af8053017a17f449b40fd92761aec364893f10b2245207bc371064103a63638952819b17ec05bc1cb016e0d8444a40b79cca22cc5d488b50d1202dc7ea889a816f39944598ba9116a0d8c73080bf00a60aac05b88ab039e21d43ff802d0cc2229c45284d708e204ec4569313115d02fe0b8835f113902de4588aa90c0639845d488b5019a228445880bf114a1a243ff889f095237fc05b88a2819b03342fe88ac819b02fc30185d70b8502fe4588aa90c06398445886bb0d9222d406a889c816f152c4de405d86620172015c02b016d02f618c82148143027405040b381b202f2050c09f1af5011e0238cf48137039408f929f1c75023e2a78e02810f0f8c4a9408187160cca026c6c7121101060e685cb19be0b2a01dccc50d4a3352019c3df039a42cc584402d805a31140408c73009a00cc02091f8806700cc0168c45010231cc2fb4033806600b458084e5017e00ec2ab80b306b613b4272802d0d22010483e84bf07f2167c3c59119011d00ee05f8081007600cc75a802d188a1924183804120fa021c09780a100ae0c7c04d4087810200cc75a8086817f00cc75a8041067902ce0168307262618f414c8691010237a4020817f06960a52040c02d188a1924989907d109e020433a8567249247a48a84081807600b4348907d06ba213c02080b3017e158423d8080817f02cc016884f26261a4419440b3805a2c047d58fdd0066213c622864920fa0a642b5817f097a155a01dc0331d6a00b4622803b18e603e4026c4df0bed00ee059804d006600b49898b010d2201041bf884f007619d426f91f1065102ce026930500663ad4016869100823f742b580f9025a04a201dc0331d6a00b4622864926260a64348804120fa15a40bf829523d23f8c01d408f86121c0a026c02d262631143248b7d20fa) (ReplayFast.packedGroup 6 0x180c0428e3f000e44141da8335008202dc014850f062a3bb408c80c71946357c69e8ce705d24cda042c0e70c0618041b08363019e003c71f8007066a010405b8029062a0214063c0c7266e0352063c0c722d214943a78955117a41b44ab4085816e01040038335062a04740e488770c060d5c04240e786c20d8c067800f016e01042878007066a38fc2c480e7022604bc09a8ca3266e0bdc0f481371a7904d60e48877041e32fa097c5fd005204766518d5310ee0a2c5c74113801e033c1b1836101ce010428780070b120cd408985fd1dfe36c407e80291946359c5c784290cae09cc10f8d6482270d84020850f0815039e020850f000e0cd472781db0bfa1082069c6890735033e0079356810b07240e6916313de4a94546400f86c6033c0078084814f01042878e1d0839021600383350eda01042878e3f16060d5c406808509c62e945778e0b1e92120a042c0410a1e141405380d30109033e1ab850d06c20ff41ed8041000e3fec1b18335062a01340148eb90e9e1d243e087a90b9622244be8ecb12e5003e1b180070c060cd472583610cea19b4020850f200e40143008b03065a004c31f800f019d035647b845111f1003e0038e3f066a076c3b681ff01ce003c01480d481cf01042878e1d2399035602080071c7e0cd43b681ff016e0354104858f0b2a036621c8d6881ab143c77f91cc801f001c19a81db016e01042878d95001e00a42b98d6a819f180405b8e3f11ea031e4bf8983017a2302047c09b1211010605b8135018e023c02085fd0c02262c36386bb12fa03544c74041811e031c1b181cd0d1617f43008007066a0c5471f8041127623ec40d82a9100a265c0678b8f12b63a1407f40cf8b6a106426e8fef1d062d043b6922905760afa020c60101fa18040038315019e137406c8e2301c60a9c02083db0a09036626e81cd08320c547f983db0b96106c70a87c5054e3ff2067c007062a38fc0e680cf0b961f143a982cf22d24cd2067c3e111de4c744ac80110b6a22f439c85e71a5d031e0478601000e0c5471f8727026a031c06781cd11e20aa4163874f0f82172c1ed83e10a1a253a067c08f0bfa2592063c00706c6023c2fe92f70c020cd48c280e3026a1c9c18a8e3f018e23c44b282a9008210ac2148f491acd031e04781350bfa07344b2408f819e180c003808f066a38fc02988f112ce039c4b2408f819e385c0038e3f028a3ebc0978357066a0d8c07c811d019e180c34692bb0022076c04783b51dda32740898021002a008c06384e901b2368433b814f0b7e053430781af02a21c448c089ca82a3081c642414f990e329c1a0804c828b04bc003833506c603e408e80cf0c061a741d28011028905361038c96828b109c0ed8029194632346418165087232842ca853b264e398a097c3bd000d0476067860306c6001c19a8e3f01c604747f982f7266e32040738134823b10d4067c363023a033c008800701c60cd471f8fef05ee21dc0299335017a2e3a067ce3f019e07fc1008025013e107a067c11d0d1a0d8c00383351c7e033c8c280f9083e13746c640cf823a1a340038e3f019e004419a812f0226027420f83570a3d04be19a80231f92107c77f808e819f0d8c067811d1c7e001c18a83350d1a04bc19283570f9e0514032851f1f2e33342418948828b014c0268ebb0ea21c5c5e18149023e25d40f488f2825f1a3400383351c7e3e241e48099013a04bc0a281130a4213740d583bb011d0516274852101b2345c881412f8eda011412f40cf823a1a341b18007066a04bc6fa8145019e33fa0a2ccb3196210b407e412f86c6001c19a80fd19ee3e5c8c28caf085632ca08ec007066a0c5471f872712ce014c478868503d2051408e814d240204ba0a6c8f103a625bc1bb814b86ae01320a2c00706c6220c19a805301c603944a78421240241c209fc1cd1801049e0e6812681cf07a434285a701ce443a067c0cf1c0e48a209ac007066a014a097cc9319ed001e1af800700a504b6215842d1ba9013e0f483190001001e09a812d058204bc0278e011c7e22c40f48319000207fc87f910506c6005c01080f5000d04d60968e3f11f504b635d812f026a180c71f8e010d4e19ac027812d016e0c640a241359a3e380490081351c0638fc7214135825e013c353866b1c02380c71f81350c06042409f8145855207a405e8001065637841b0852f213a188c551413f85521aec529863706c227fa09ace3f1c021a9c335812f026a02da09bc421084600945f2413583d20c64304800121fe1752097ce011c06265470086bb1321013e097804f06be380470182f71e5a2742097c0e30d4e19b40278e011c061b840978c070d8e306a097c0e30d4e19b40278e010dc21aec35e8c0481532f245e5404f815204bc02788a2825f038c097804f827e013a097c6a70cda1b847019262809f1a9c071866d0a0e04bc09e80a9009e0d7c7008e031c7e04d451e81e900020cac6f0827921fe07fc8828357002e00841e1836106de3c0c3128a9318ca08645ef4135825e04f4054804f1c0238fc09a835f0656378413c90ff03fe44141ab801700420f0c1b08f030c4a04dc31a8dc10e7e0ddc539413791be2acc4d8837718dd04be054804f0d4e038c1af866d1c0238fc0978363028a0cac6f0827903fe441400b802107860d8478186250a0e26b44ea81370c6a)) (q (ReplayFast.packedGroup 6 0x22fc8bb885911e502d638c897b008e012c05b81f9012a2d4c55c8a7707c247b405a87c50ea60d745848b0f15ce000c1bd40b581f62722048c54b000d012e4bb804b000e152c04840a59c9215040038336812b02544bb401b8d861fac720801a80d3000c18d8afc80b301a402c83210ce619ac1c991d30d61025604a86c1003102563648931123a001c2a780918d8e25c2042cc65060208dc6a4407d8aaa029203dcec10c0d006e0298ae3003501e65dd808480db4a8416740658d863b4202cd131064100de3448018804b011c4088076803346fc02c8eb500da019409680d5016a04bc463803700322d7c07c807b00f20244049807d0176118400b8cbd193e08a41198cb8803304b4032812f006e016406a80b512f22534448899923d6249c012899d0032198c2d589930bfe03f425484730f0a1ea46f5811f029500664ce812f118e016403280d5016a25e40968891129a26648f5892700320f6c8b087850d761f1c4d086171046046429a4019804a26740968065025e00dc02c80d5016a25e44a691eb124e3ad40298b1b12da2fd426b8019101203f425484730f0e1a1c42c88fc80333ad406a806500b204b400c812f006e231c05a806d00a64c4463081c91165009675a805900ca04b406a8019025e00dc05a894d00da26644c680950b5211d4630931101b900662318025004600642708bfa80cb47ac493836323d6249c0a5806501ab00b48fa40659d6a047409788c701aa057c029889100b226644bc811f261a1d8c38b8149028e019460840d5912201644cc91eb124e3ad4029895d23ea00b44bc811f261a1d7c3a6879b1d76035471c411d912247ac493805913323ad402980e316be353c4c6811d009a04ec1b088c6823b01644cc80e31d6a2d7c6a7898d0b52336c4b691eb124e0d6c04a899d0b8a1eec3db85d913262fe45fa40dd87b60f7c618893c80db07148f5892700da03743a787490e7a1d6c0a591eb124e0d8475a8053067e01644cc91eb124e231c29a930d047a050c1b1889081bb071475a80530242013403b8eb880db071475a805300da1d3406e406da3d6249c1b091eb124e052c463873b00b226644ce81c504760a2c45940599d6a014c08e898d024201340968059038a04dc5af84b30e921ea4097813500da20ec4bc413780b2071475a80530242013415581370e9a01dc1634137823a26344ce8059025a2244090804d0b5e1eac35d89a10d8e2614097802d108a18844bc896d0886158a036c12d11220484026811f00b204744c685af133a47ac493881d0d761b1c4d089850c420de4221921d12d9016609788c7023a26340b683db025a224475a899d23d6249c03685df07fa03f44a684a908ee1aec3c389a10ef60164217406da34e261408e898d02da0f6c09688911d6a014c090804d055626744ae8b5f00da25e40168bf480db047c932879b00d904d6096811d131a3ad401b880f00f104be8f58b78825b47ac1b18926824347ac1ab8926823b47cc4d093131d6a014c08e88fd0552264c05b8077213904768f989a123d6249c75a805300064c3c1ab8993009a0aac84e88b282332fe44c94113805a148c0ca8bef102640240188fae8207017c80340f58d82238433d835081cf011c5a840d985da38d206ac523000e01da009c0130d55033e0298ebb0099031e0908052815b011c8e740a7808e2db2045c1c71641005600a80f4810b0b1c470401b858e014a00ac4350046005400d80210d3602142bf825e810b0054274810f0572008c34d808505f20bd42b78730810b0054011801b00421a6c0198c2504bd00ce1988eb4806321643018b68801f21644098faf2011001e1b180850c02001c71f8041006217f400780b7066a00ca042c031010a003c05b80410a1e001c71f80a70c061624263808b128a23d4056897e811738fc0038041016e003c0428031014e180c287858901161b1c2638945132202b628781e9018e3642045c0a70c06003c01880411c7e1b1c49d8af715ea022c6ff40a7800e0cd40298e3f008202dc00780850062033c0538e3f000e0cd402080b7001e02140188c150159033e71f8007066a010405b800f010a00c43e680ad80a625fc4be80a78a1e456c3e2875316120e02018c3630062001c19a80a70ba62e82053c007066a00c405386030fba1432053c007066a0e1c05390e50b91029e00380fd066a2a1404280410a1e15cc00780a7025a252a053c085001e131a018c007066a2a1404280b70082143c71f83a5019e03542b9850d258a4614053803101ce17f43018420806333a46b58d631a5a02b40b28031085603f42b280d881cf04fc02940a7800e0cd48c280410a1e021470e80a70c02109206ac0070776001c020850f1c7e0354063c5ef018d03560678007066a2a1404280b70082143c6ca80e701aa4b7421a857301fa10b46b440e78a1e387408140d5800e02dc6ca80cf066a0214020850f1c7e082406a8053039a039c90085fd12f9039e3018c0081ab14ac2c7859500a603f40e686010c0610f44c488f703d2364a067c007075e2042019c40501f2014c07e80cf01aa00cc47740d58a4e33446d18946806725040198954819f014c6409337039a38ac0198940818f080404f92b2801f001c19a8053000e42ec0074085a176001a007c007066a0d84073800f0c06076a007c0e70c020d841b180cf001e) (ReplayFast.packedGroup 6 0xc03e80310a6d02ee0238fc90175030e570807c80cb0c840e2869d235e39c499d8a5700c902ee1ce8109245d02e67ea808b86c6022a034c0d70d8223845dd80b9017601a418d80dd15ed02e647080d701ea282c4e1408b80ce022c19081c50d2619b402380b90ba6142c07184d9025102e6033808b0d261a7402380770642071402380d714fa03d2045c06701161a44335869d06c602e40c2869d0baa0b740d4860a81731a54045806719f60d8c348866b0d3a011c05c80c30baa182c0d483390689030e348806707ee367a05dc8e10636270205cc38d071e3672045c04700ce1a44045806b0d2a03dc00783570eae4a9c6f38e4f17b21abc34e80b906720f0c06180bb0ba6122205cc04700ce1a44045806b1f921a4c34a80f70236003c1ab8757254e379c7278bd90d5e009432290ff06c64d04336869d1e160ef405c927b01f6365c2aa40f780ce1a44045800f008e01ac72783570eae2f6495386af004a3f2434a90ff06c61a4c336869d1dda03dc0bc83bd01f615542ac917b16c503ee9848baf0ed503de045806706ae1a440358757254e3bb402386af0d2a1a74528408b8d2a011c6288047001e1a4c348869501ae19e435087e90d3a1b0c36091af1ce24cec032882b0cd22fda033c36315ba03ec902804705320e2c0e3808b082e035c03387f70fde03da045c08b053103ee5fc8adc81ef1b044f388e10d022f4a033c04701ae2d2c03381c501cf011c33f87eb0d82390403c40c7808e2c8c232408b8716022a007c859038e003c0168b2080f301e447040bf81ae011c26c867f0fd62cec3cc869d10562f3464591ae810f4cec36186c1235e2cec18d8087127501f60238765021d01560238c50801f0d8c03e8055005a1a7400785550ab613948de88590d26011c2e785ed1ce9003e023805501f200b434e800f017e2dec663833901ce455c06340bf80aa00b405f400f805a1a740078194817f011c36191af2252254a03ec32106c60154016869d01ee0fdc2ad80bf0b9a044c33680fb00fa0ecc35a40fb864201ee34e80fb00f501f602a83210d3a011c1b180f901ee0fdc016855b017e044c336812502020ebc03e804714f904961d886b482271a7419080f70b9a049408941018d3a0402092c69100f5044e190836300aa00b434e80f707ee156c02380f9022619dc35a83b3182e15b423e8a0481ef175433585b30b5a03dc35a407d898601f207bc38b075e0ec420880cc80ab00b434e8125064203dc1b186d506ae2c1402a4125a2fa0d8402385d306c64bcc7fb412198a2006e023801b0cfd031e3f58e410d86031a08fc0d5016d047606a8e368233010c0238800821f014c5058ec88213393c7e484ee81f703ec1ab903b07220a6207dc0d70b5a03ec00180e70fd6390408c8eb9038a17541ed810f06d204243cc811d0d822a5c548411d8392399208cc10f06c61b12087c10901f60b0407387eb1c82000c08c8321038a043a08cc1090bfe03ec08c811d170214a40e48a7f06c2221208ec0e70fd603ec08481190eba047442f8121024a0aac3608a3b03922a441b08b550d7e2f8c016830716fa161c08f86a2824b2cac50a81c914e60d843648b0c82431a7408e8109179904762d68119038a175420083db0bfe1cb407d80e70fd61e6400186810239047e8f4806f03f607ba08ec5ad09ea38b4268881f248d046608480fb0582000c07387eb1c82043e75c82cf0d82270a084c0fb0b5a01fc07387eb1c8207140018eb9009903ee99585ff0041039e8fc86c100061ae4073867b01ae1a82073c6c103da267a05fd1bd166900ce3d18014804303f4019802101ce0d641e48ba7055e0d7c02380fb023a043c20f8109186a48ec9c48027008a0d9c5eb85e51ed20bcc1b28f93112604649a880bf1b2a16745f7410981ce0f24023835f055e2e9c1ac8021006604740878108823b0f241ac8ba7055e0d7c023811c81f70f241ac8ba7055e0d7c02380fb023b087c04f8ad51ce60c4a07dc35907922e9c157835f008e03ec087c09f15aa106c9ac40fb91262b02019c0e707922e9c1578033247a03ec28e924a8067039c01985e3240100ce28c80e70042043c449867107922e9c157835f008e026404f8093093e126c20d8e11271207f41b382a506ca1c543bc8b4122ea2fbc0338d9503850086073835907920abc1af8047004200cc2dc81bd083e027456a83110662182a019c02107922e9c157803301f6147433b40fb843e027408a403381f60d641e48ba7055e0d7c0238ad500660c3207dc3c9174e0abc20f81f700660c3a073c0fb055e039c7ce411987aa1072084c41f055e384c28e85ef262903ee01980fb021217bc7cb41099f2e3d2415791670a3a050207dc2af06be011c07d81090842107c04f809d06b20a941cf8b9e82132e9c1578e130bc617bc3b4896322ce060428e811481f7000c1af8365053a086c769828c81cf1a3c2f5860a81bb03945b082cc81ab02d4029835f01ce035205ac327016903565bd8053016b02d418b800301aa0c54701852310220c641c288e705560374886883111de23c41b1887b042223a206ec0031269035618c800311fe0c640018e8e816b0c643f0404b92f6011c029800712f6012c4b985fd10b225d445388f303a60424092404b92ee1b240258719016a25444bd8047016e07e404a83e10b961f143a9805312f6))) (q (q (ReplayFast.packedGroup 6 0x3e037800e80eb10a407e400f8ad2003a039c457001d01c622c800e80df1394007406d81aa07c200ac0450029019e06a86ce80bf126c7ca40418a1e010202ec4dd0195016e06a852e80b302d40f9405781aa4272029c4a701f9006602c8018809b0fc40554043856a19da01ec3a1001d00d67fb800e805f159c007402d8a9e001a014c547000d009e06a837a8027371c6e1855f1a3500360e782ce801300242e485450a9e09ca004c0b1006a380c0238007066e1a24004803d01b5002605b8013000e0a747018047066e2df40138315005a003c34486030c02034c33a82a7056e0bbc05982ed056a407c2828cf90052014c02685f50012003404d802e806b39bc01a84130522166a01ec3070bce036417f40359cde380c34480d10b3500ae53580e51521009e2cd8013008e076c3018e4f0bfa3e5a009c5c90026009c2ce4013804e00ac24e8013008e0ea406092850da24d3c2fe86528057166c013c5450a9e395c2fe80130a9e151472b8307008e019a009c01300ae004c02e87d680270e0c009854f0cc2395c35280178bde0332009c3830da100364aa909d12ad0016006854d000e00140238b7316d90016006854d000e001400b80ad0025005e006854d000e21bc33680052335004e006854d000e2db2006c7f71d6d001601e802b000a009c00b800d006a4d1c00984c1097e12e401a8b6d1686204201ec005097e005c0534027802e00141fa8ff10c06009c01e8d9b067900ae00b802b0c060d9c19e802680570d9c0068017084e00d49a381db027a0a74233815d005217d40158c5a802f001425f84db002e303201ec44106e1009e2ff800507ea3d94220850501960dc2006c365000a11041fa9273000a4014803836106d20cb46e785050ce22c4c01e804304a608848a684bf16fa2db2002c0051eca0fd45474005800a0d9400680051d4e01c41fa848124e601cc0af80890a9a152471385b5168a07d4111400d800a3a9c037807107ea49cc24080731eca3fdc26f86ef07d6113c3a08027164a0d6c1b0833d00b60432002c00500be4012002c00507ea389c2404005800a003403692a70e5e181a036cf6507ea120422a806c801b0fd424084551eca21bc338806d0c45001608183f5090249cc7538455007a0014725869f00f90016753803d07ea120430f861d24e6115403f8f650cda138c27f8de3044a06e4006815d007a01d472e808900f6011c197800480ff19d491a803d0a1501f61fa8f65086e2a3a02dc4df00b6371203dcc7f022a138c2854079890e126c8d0405980b247fa02dc17f0ad1003e007805a80970f8407e40338066462a01bc0371fa9003e0258019001e01e2025c9770d76012a03cc6b912f501de4a9912900a501b62518f4480d729f45af4069840e0002033c1d10839019608f80650b82019c1a1806907c2011c46f806b13563b0c07f406b808e237c08288b080d30f8402388df0d8e278c0828a4a80cf016400c806516ce011c46f8007023e148c2a38ec50092019c03489e32546276a034c65d0ea21e7c27b84d312d1019e57f8a0f15f207340364065a23e254a01bc03700b3003c8fc4055816e251406a80c91b4d00fe2f49106806331940428c3b18d5006e1d98810802f0064007c361003607b4023800f00ce00c41b18017003602e40db805900aa019401f40559a9e02bc02a406580ca00c400d80b9036e016400783630116109c7b284c109720254481802500d501960338031003602e40db8059001e005c1b180470116019406384cf00d2109c04a8b7b00d7011c34e86c316762f3404791ae80d3019c01880b9002e003c0458065018e133c0238031003602e40db805906c6021a032c03100360d8c0498e6f09421de202ccc371efe0ecc25d403f808e021a00dc047001e019c0188363002e00fc02a80b900b201ec89880d716f619fc3f58e4125b21b0447088b11776463c00d405980ce16b4023800f00620d8c00b803f00aa1a7405f80590c15015603f80c507fa045a01fc01700ce00c41b180471f9200fc7938d4e807f02e4033808b001e21642e780ba802f21640458fd500ce005c989806a80372a441f189b2802f4c4c33e804716f6022c35a836d0062019c9a0801b001e005c1ce8379008e4c4c0e291af008e1b04458807917761d4c3a587f10cfe2e8c08e8532802f019c00d85af262600c4045801706c6011c34e860b25da040a00dc03100ce4c4c9a0869d00aa006c1fe8de3008600fc305850d0882365a00dc0670b5e022c00780bb00ce16bc0188363008e022c52680552626080c0e2821d001e2f149a0837909d2009c01f801b0d3a0ce403b8001175e398463b832480371a74023852300ee006a02ac0670b5e022c0238fcb0ced00c60458067001e011c19080b910b200c42d7862107ae2c8c7078cf917b100c60188055108a035c03380b910b20c840e284d901cd015601880b910b2022c02a86b501421d6202ac0b910b2019c19081c5001e019467e836300a901960328067006202e442c81b70642071402389c50a462dec073406580ce16b405c88590642022c00780ba80ab011c3b280688063003c03e80b900ce0c843ab80471c9e2f640e2803100aa030c21380950bfe019426a86c312a501f605c80670642011c0e2808b006204840238fc90216148c06b84dd1c1e046480b85088063019c19080b9038a) (ReplayFast.packedGroup 6 0xd7c0028d28801f00642fe80a303920734075400d86c60d7c002806b0019002e03583630146001491989528007000c00c80070b320d8c710400380320d8c1af8005000620c403580f9023e33247058f491986008c1e98139191200ba001c001000638bc1b0800a800700642638013178e11e423f8bed00020d8c001868f06c2005c54583c3002a17f42e683730b8e19dc0f1800f01be04ca00ac3c306c600141919355026638c400a401780320d8c263801306c21a3c001847908fe2fb404f849d03823e946d8800f80020d8c1af8005002a174c2e68031149a3134007401580020d8c1af800506464d549b092c3189a00c4007401380260d846d84013802600641af85fd06c2076c00b401389361f3c00a400f803a26ca005cdb1078500060108013000a0d8c1af80f900320d7c1b0800f0bfa076c000800b0042007c0038523004a00ec00d8d58804b00640008361001236c400c835f06c2003c2fe81db004222c42f785fa801f0064010800f0002002c1b0800906c60d7c002800701f22e3c6628355009a3e5a00dc0a306be00140728a390055003e304800180320d84010800506c60d7c300811f0092180c07c8b8f03a622c40ed8001040e326a005c021094a002c029801b004a003c002895a801f006401080a3003e00dc003852301ca197c00786650cce0a9c1558bbb09ee441c040879d0c56079401f87c90bb62cda007c0190146007c07283610042002c01b80070a460d7c69382c907b6012c3a487510eb61e7c71c900b001e17f40269270801f006434480a31666003c5f8401b8042004c00c80a3003e00840028bb301ca006c005836306be03e4648402581aa0084458401f803e0086363800a803f0d8c447400b803200241b1800b110d004602580268017006400f80d501460024002803712120aac4a980070a46039493f87510f3e13dc269800b00521804010805712cd002e00c80050012254c05180e5000e148c00f80d5006e242493f87510f3e13dc268811107b61a2404d8011001603842fe816d10b216bc03881b115e6013c5db402180320024014860317d5002e00c8009000a254c34480a3000e148c04d811107b6012c0708bb5001601cc0378014803f00640088009000a00dc48480a306c6254c34480070a4626a4072811f0136044493f87510f3e13dc2698a41005200f40708a3480230d8400c8009000a00dc48480a306c6254c008801f0bfa00844d78a9f153a27dc54d80e500b62164537402180320d8c00480371212028c008801f0bfa1a2437a80211812300c52580bd10b22bfa010c0190012001401b890901460d8c4a9835f043200844f288b101ca03540e48cb70af6350a010c01904320aac0048067149226a431685ab01ca09643a2836d0049007e0518bff15322ff40338a468023006405182ab000a0024032806d13ee08640e7813b187e2b1432c89e4801b1b1c03b400580320044002800d0071007635d89b48023006400e8035001a001c35283630a9a001408f801f1c16108c210809d00464ba4008401f80320244003854d06c6388400c80070d4a0074006801f0042017428540218032001c2a6801d001a00ca00fc019000e15341b0800d003e00740108033a5221822010c019000e153435283630122041c6d883570786396c28a401f8032001c2a6800d000a395a00ec019001a001c1b1854d06be00148c28420802b468c263401381aa22c2007c00f01061ad2006c0910c02004c002800c80270d8c003801d002618043528091000a0d8486d85ef1f8e121c00a401d8c020d7c00386a5012217bc1b080051c160d8c240812b002b3bfc02a40138c020d7c002809306c604aa008c07b00ea004a006c079098d002e0398480800b006400280a51c2e00340058608801b462c2a080050d1a003426e80ef01e62ba47c28520801b011c2a0804119b62db2005d07f001617f4301868d0a82137407980ef0e8619dc1588855003e4002005c54100822adc002c019231600642a080050c0617f45c9840307e621cc00e9000800b0014010853f054a0062002c0190a820104002800d109a002c42286bf10d9002e020800a801b006400680050a8201045b2400d80fa00648c580150a820104008800d01e20d7434b89eb0c11003600c918b00fa011426e869b00c1001603e8019231600541ed85410082038c34d80110006137400285a50cca16a402181db00b22e6c42280630066237c164874f0f820032031c69b00860f6c001808d012e026490f839f010a10d439985f3216a39f441b40598032462c2a0807d0082005402c8aba80c319dc1e4923480b30014332807d01c6000c00c80110d3613742d2804305921d3c3e085a923160f6c006803300c2018c2f98628801b060c2e54005800a00642a08041001a2aea019c0ed008a00444ec821d07da1bda006c07d0032462c071800d07b60162006d18b07b615040208011000622c485a89f0800b00648c58541000a19541d64005802200642a081db00fa00cc076918b0d3621145cd804507b60104071800309ba00141ae8609053a01fc04b8f73001a021641a883f107a209c423400d80b20034412407f87de48d4876407da0fe0062026ce4f009901ee03d8dc8801b073c688800c80d701f41af836300d60024309407d8122006203dcdcb0abe3472038c073005d01be3218071251d)) (q (ReplayFast.packedGroup 4 0x600c80030002134c1af811f000e148c27b87a10ea60d5c06740018032000c287835f023e0d8c00280f90016001c000802d0072017c660807519890006002800116b1000e0028001001e02a400c802900220d7c08f8363000a03e40038523000602da008c35f000a00041b1806b0781003e00c836301460044014813100320044301836100320044014800f06be047c1b1800501f2028c0ed8127193500460008011071225ba008c019001e0d7c002800106c6001c2a283c10032001c1af811f06c6001407c85230007004401d83570005004600c836306be001407c811f000e002c34680751982144c7c481ab013e326c3988068801f22c400c8001000e003c2a29262801f000416b400b8032002c2fe898b0032003c1af800506c6002c5c780f9116203542fe8601014607340258c9b1e963302007c00512b6002e363801906c6028c00783570c02002c0088001023e00540258013216a0d844d14015801e002c008836100320d7c08f8363000a03e42fe80a303b6048c64d40138032028c00385230096044435d8a188023006400785fd00021782007c0190bfa00041b1835f000a003c00882c50d7a01ac051800500a2254a008c019000a003c03583570c0200041b180a306be1aec1b7801101d1003e00c800f01aa17f41af8ba106c6) (ReplayFast.packedGroup 1 0x180070002260c3658004800f002400c4001800209ea002c0011249000e5a880018032001c352836306be0014000800d171d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28942 : (runProg 6 (evenMask 217) (s28942,get4 s28942 0) p28942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h94 h99 h111 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3984 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5073 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1757,Z5842,Z1757,Z1757⟩,(R u116 Z2700 116)⟩,⟨⟨(R u7 Z306 7),(R (R Z4741 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5249,Z1182,Z1182⟩,⟨(R (R Z1971 u110 110) u118 118),Z7037,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨Z512,(R (R Z4813 u12 12) u76 76),Z512,Z512⟩,⟨Z1384,(R Z5491 u120 120),Z1384,Z1384⟩,⟨Z2171,Z7303,Z2171,Z2171⟩,Z3424⟩,⟨⟨(R u71 Z748 71),(R (R Z4885 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1579,(R Z5669 u120 120),Z1579,Z1579⟩,⟨Z2423,Z7591,Z2423,Z2423⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4112 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5121 u84 84),Z1053,Z1053⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5870 u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1232 u120 120),Z5297,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2019 71),Z7090,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨Z615,(R (R Z4832 u12 12) u76 76),Z615,Z615⟩,⟨Z1403,Z5528,Z1403,Z1403⟩,⟨(R Z2238 u111 111),(R Z7359 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3472⟩,⟨⟨(R Z807 u76 76),(R (R Z4903 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1604,Z5698,Z1604,Z1604⟩,⟨(R (R Z2505 u111 111) u128 128),Z7688,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1104 94),(R Z5158 u84 84),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u116 Z1861 116),(R Z6898 u111 111),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2862⟩,⟨⟨(R u71 Z369 71),(R (R Z4777 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,Z5351,Z1288,Z1288⟩,⟨Z2069,Z7129,Z2069,Z2069⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z654,(R (R Z4849 u12 12) u76 76),Z654,Z654⟩,⟨Z1461,Z5591,Z1461,Z1461⟩,⟨Z2271,Z7501,Z2271,Z2271⟩,Z3545⟩,⟨⟨(R u65 Z856 65),(R Z4963 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,(R Z5750 u120 120),Z1649,Z1649⟩,⟨Z2560,Z7740,Z2560,Z2560⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4608,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5193,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1921,Z6953,Z1921,Z1921⟩,(R u57 Z2941 57)⟩,⟨⟨Z436,(R (R (R Z4796 u12 12) u76 76) u120 120),Z436,Z436⟩,⟨Z1341,Z5417,Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z7176,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨Z705,(R (R Z4868 u12 12) u76 76),Z705,Z705⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5630,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7541,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z915,Z5037,Z915,Z915⟩,⟨Z1726,(R Z5786 u120 120),Z1726,Z1726⟩,(R u116 Z2640 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4000 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z975,(R (R Z5085 u84 84) u120 120),Z975,Z975⟩,⟨Z1761,(R Z5847 u120 120),Z1761,Z1761⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨⟨(R u7 Z316 7),(R (R Z4745 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,Z5266,Z1193,Z1193⟩,⟨(R (R Z1976 u110 110) u118 118),Z7058,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4819 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1388,(R Z5507 u120 120),Z1388,Z1388⟩,⟨(R Z2186 u122 122),Z7310,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3430⟩,⟨⟨(R Z779 u12 12),(R (R Z4889 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1585,(R Z5677 u120 120),Z1585,Z1585⟩,⟨Z2427,Z7596,Z2427,Z2427⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4131 u84 84),Z35,Z35⟩,⟨Z1072,(R Z5126 u84 84),Z1072,Z1072⟩,⟨(R u4 Z1831 4),Z6885,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5310 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,Z7096,Z2042,Z2042⟩,Z3211⟩,⟨⟨Z629,(R (R Z4837 u12 12) u76 76),Z629,Z629⟩,⟨Z1412,Z5540,Z1412,Z1412⟩,⟨Z2245,Z7398,Z2245,Z2245⟩,Z3501⟩,⟨⟨Z811,(R Z4914 u84 84),Z811,Z811⟩,⟨Z1612,(R Z5702 u120 120),Z1612,Z1612⟩,⟨(R u57 Z2512 57),Z7693,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4360 u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u94 Z1110 94),(R Z5173 u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1894,Z6919,Z1894,Z1894⟩,Z2869⟩,⟨⟨(R u1 Z389 1),(R (R Z4783 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5362,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2078,(R Z7134 u111 111),Z2078,Z2078⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4854 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),(R Z5595 u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2279,Z7512,Z2279,Z2279⟩,Z3563⟩,⟨⟨Z875,Z4983,Z875,Z875⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5758 u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7754,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨Z268,Z4652,Z268,Z268⟩,⟨(R u7 Z1149 7),Z5201,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,Z6976,Z1925,Z1925⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z462 u12 12),(R (R Z4800 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,(R Z5440 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2125 121),(R Z7212 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨(R u7 Z714 7),(R (R Z4872 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5635 u120 120),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7558 u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3609⟩,⟨⟨Z926,Z5046,Z926,Z926⟩,⟨Z1738,Z5795,Z1738,Z1738⟩,(R u116 Z2646 116),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4020 u12 12) u76 76),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z984 4),(R (R Z5099 u84 84) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u99 Z1792 99),Z5852,(R u99 Z1792 99),(R u99 Z1792 99)⟩,Z2735⟩,⟨⟨(R u71 Z321 71),(R (R Z4749 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z5274 u120 120),Z1203,Z1203⟩,⟨(R u7 Z1987 7),Z7072,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z538,(R (R Z4824 u12 12) u76 76),Z538,Z538⟩,⟨Z1392,(R Z5518 u120 120),Z1392,Z1392⟩,⟨Z2196,Z7328,Z2196,Z2196⟩,Z3446⟩,⟨⟨Z788,(R (R (R Z4895 u12 12) u76 76) u120 120),Z788,Z788⟩,⟨Z1592,(R Z5684 u120 120),Z1592,Z1592⟩,⟨Z2463,Z7623,Z2463,Z2463⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4180 u84 84) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5135 u84 84) u120 120),Z1076,Z1076⟩,⟨(R u99 Z1845 99),Z6889,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2830⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 Z1270 121),Z5327,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z7102,Z2052,Z2052⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨Z644,(R (R Z4841 u12 12) u76 76),Z644,Z644⟩,⟨Z1424,Z5571,Z1424,Z1424⟩,⟨Z2253,Z7413,Z2253,Z2253⟩,Z3517⟩,⟨⟨(R u65 Z840 65),Z4933,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u94 Z1634 94),(R Z5706 u120 120),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2541 121),Z7707,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4467,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u94 Z1119 94),(R (R Z5180 u84 84) u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1900,Z6928,Z1900,Z1900⟩,(R Z2875 u120 120)⟩,⟨⟨(R u65 Z418 65),(R (R Z4788 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1315 94),(R Z5394 u120 120),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2083,Z7148,Z2083,Z2083⟩,Z3322⟩,⟨⟨Z683,(R (R Z4860 u12 12) u76 76),Z683,Z683⟩,⟨Z1487,Z5608,Z1487,Z1487⟩,⟨Z2289,Z7517,Z2289,Z2289⟩,Z3569⟩,⟨⟨Z883,Z4995,Z883,Z883⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5773,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2596,Z7772,Z2596,Z2596⟩,Z3806⟩⟩,⟨⟨⟨Z292,Z4716,Z292,Z292⟩,⟨(R u71 Z1165 71),(R Z5219 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6993,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨Z484,(R (R Z4804 u12 12) u76 76),Z484,Z484⟩,⟨Z1370,Z5452,Z1370,Z1370⟩,⟨Z2136,Z7240,Z2136,Z2136⟩,Z3384⟩,⟨⟨(R u7 Z722 7),(R (R Z4876 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1557,(R Z5644 u120 120),Z1557,Z1557⟩,⟨Z2402,Z7578,Z2402,Z2402⟩,Z3620⟩,⟨⟨(R Z942 u3 3),(R Z5060 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1744,(R Z5804 u120 120),Z1744,Z1744⟩,(R u99 Z2651 99),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4032 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5114 u84 84),Z1032,Z1032⟩,⟨(R u99 Z1805 99),(R Z5866 u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2757⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5292,Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z7084,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4828 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1396,Z5523,Z1396,Z1396⟩,⟨(R u99 Z2224 99),Z7345,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3458⟩,⟨⟨Z800,(R (R Z4899 u12 12) u76 76),Z800,Z800⟩,⟨Z1600,(R Z5690 u120 120),Z1600,Z1600⟩,⟨Z2498,Z7651,Z2498,Z2498⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4244 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z5151 u84 84),Z1088,Z1088⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6893,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,Z2848⟩,⟨⟨(R u71 Z362 71),(R (R Z4771 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z5344,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,Z7112,Z2057,Z2057⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z650,(R (R Z4845 u12 12) u76 76),Z650,Z650⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5585 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2264 u12 12),Z7490,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3527⟩,⟨⟨(R u65 Z849 65),Z4942,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,(R Z5735 u120 120),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z7723,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4548,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5189 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z6942,Z1911,Z1911⟩,(R u64 Z2887 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4792 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1326 94),(R Z5405 u120 120),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2097 57),Z7169,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3351⟩,⟨⟨(R u94 Z690 94),(R (R Z4864 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5616,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2293 u76 76),Z7526,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3585⟩,⟨⟨(R Z911 u84 84),Z5019,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1704 65),(R Z5780 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7839,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3823⟩⟩,⟨⟨⟨Z296,(R (R Z4735 u12 12) u76 76),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5244 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1951,Z7000,Z1951,Z1951⟩,Z3018⟩,⟨⟨(R Z489 u76 76),(R (R Z4808 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1376,Z5477,Z1376,Z1376⟩,⟨(R (R Z2161 u46 46) u58 58),Z7289,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u71 Z736 71),(R (R Z4881 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1574,Z5652,Z1574,Z1574⟩,⟨Z2413,Z7584,Z2413,Z2413⟩,Z3653⟩,⟨⟨Z961,(R Z5069 u84 84),Z961,Z961⟩,⟨Z1751,(R Z5836 u120 120),Z1751,Z1751⟩,(R u99 Z2658 99),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3988 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u67 67),(R Z5075 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1758,Z5843,Z1758,Z1758⟩,(R u116 Z2706 116)⟩,⟨⟨(R u7 Z308 7),(R (R Z4742 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1183,Z5251,Z1183,Z1183⟩,⟨(R Z1973 u118 118),Z7039,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4814 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1385,(R Z5496 u120 120),Z1385,Z1385⟩,⟨Z2177,Z7307,Z2177,Z2177⟩,Z3425⟩,⟨⟨Z758,(R (R (R Z4886 u12 12) u76 76) u120 120),Z758,Z758⟩,⟨Z1580,Z5670,Z1580,Z1580⟩,⟨Z2424,Z7592,Z2424,Z2424⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R Z5123 u84 84),Z1056,Z1056⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5871,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z334,(R (R (R Z4758 u12 12) u76 76) u84 84),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),Z5299,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7091,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u116 Z3106 116)⟩,⟨⟨Z620,(R (R Z4833 u12 12) u76 76),Z620,Z620⟩,⟨Z1405,(R Z5529 u120 120),Z1405,Z1405⟩,⟨Z2242,Z7366,Z2242,Z2242⟩,Z3475⟩,⟨⟨Z808,(R Z4904 u84 84),Z808,Z808⟩,⟨Z1605,(R Z5699 u120 120),Z1605,Z1605⟩,⟨(R (R Z2506 u110 110) u128 128),Z7689,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4303 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z5164 u84 84),Z1105,Z1105⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,Z2865⟩,⟨⟨(R u71 Z370 71),(R (R Z4778 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1290,Z5354,Z1290,Z1290⟩,⟨Z2071,Z7131,Z2071,Z2071⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z657,(R (R Z4850 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),Z5592,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2273,Z7502,Z2273,Z2273⟩,Z3547⟩,⟨⟨Z859,(R Z4976 u120 120),Z859,Z859⟩,⟨(R Z1657 u128 128),(R Z5751 u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7742,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4640 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5194,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1922,Z6961,Z1922,Z1922⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,(R (R Z4797 u12 12) u76 76),Z440,Z440⟩,⟨Z1346,Z5424,Z1346,Z1346⟩,⟨(R u121 Z2119 121),(R Z7185 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359⟩,⟨⟨(R u7 Z707 7),(R (R Z4869 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5631,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7543 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R Z916 u84 84),Z5038,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1729,(R Z5787 u120 120),Z1729,Z1729⟩,(R u116 (R u99 Z2642 99) 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4008 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R Z5087 u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1762,Z5849,Z1762,Z1762⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4746 u12 12) u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1195,Z5268,Z1195,Z1195⟩,⟨Z1977,Z7064,Z1977,Z1977⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z519 u3 3),(R (R Z4820 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1389,Z5509,Z1389,Z1389⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7317 u111 111),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3441⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4891 u12 12) u76 76) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1586,Z5678,Z1586,Z1586⟩,⟨Z2454,Z7601,Z2454,Z2454⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4168 u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1073,(R Z5128 u84 84),Z1073,Z1073⟩,⟨(R u4 Z1833 4),Z6886,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2825⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5311 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z7097,Z2044,Z2044⟩,(R u64 Z3221 64)⟩,⟨⟨Z632,(R (R Z4838 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1415 u12 12),(R Z5548 u120 120),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2247,Z7400,Z2247,Z2247⟩,Z3503⟩,⟨⟨(R u1 Z814 1),(R Z4917 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z5703,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z7696,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4376,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u94 Z1113 94),(R Z5174 u84 84),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1895,Z6920,Z1895,Z1895⟩,(R Z2872 u120 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z4784 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u58 58),Z5371,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2079 u120 120),Z7141,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z679,(R (R (R Z4856 u12 12) u76 76) u120 120),Z679,Z679⟩,⟨(R u94 Z1476 94),Z5596,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2280,Z7513,Z2280,Z2280⟩,Z3564⟩,⟨⟨Z877,(R Z4988 u120 120),Z877,Z877⟩,⟨(R u65 Z1692 65),Z5760,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7760 u111 111),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨Z269,(R Z4664 u120 120),Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5205 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,Z6982,Z1928,Z1928⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z464 u12 12),(R (R Z4801 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1363,Z5445,Z1363,Z1363⟩,⟨(R u121 Z2126 121),Z7217,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3376⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1547 94),Z5636,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7561 u111 111),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3610⟩,⟨⟨Z935,(R Z5055 u120 120),Z935,Z935⟩,⟨Z1739,Z5796,Z1739,Z1739⟩,(R u116 (R u99 Z2647 99) 116),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4024 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5102 u84 84),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u99 Z1793 99),(R Z5857 u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z322 71),(R (R Z4750 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,Z5276,Z1205,Z1205⟩,⟨(R u7 Z1992 7),Z7078,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4825 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1393,Z5519,Z1393,Z1393⟩,⟨(R u99 Z2217 99),(R Z7329 u111 111),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3449⟩,⟨⟨Z794,(R (R Z4896 u12 12) u76 76),Z794,Z794⟩,⟨Z1595,Z5687,Z1595,Z1595⟩,⟨(R u64 Z2464 64),(R Z7624 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4187 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5137 u84 84),Z1077,Z1077⟩,⟨(R u99 Z1846 99),Z6890,(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2834⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z5336,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z7103,Z2053,Z2053⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z646,(R (R Z4842 u12 12) u76 76),Z646,Z646⟩,⟨Z1427,(R Z5574 u120 120),Z1427,Z1427⟩,⟨Z2254,Z7418,Z2254,Z2254⟩,Z3519⟩,⟨⟨(R u65 Z843 65),(R Z4934 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u94 Z1635 94),(R Z5714 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2542 121),Z7708,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),(R Z4504 u120 120),(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R Z1125 u118 118),(R Z5182 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1902,Z6932,Z1902,Z1902⟩,(R Z2876 u120 120)⟩,⟨⟨(R u65 Z421 65),(R (R Z4789 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,Z5397,Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z7158,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3323⟩,⟨⟨(R u94 Z684 94),(R (R Z4861 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1490,Z5609,Z1490,Z1490⟩,⟨(R Z2290 u76 76),Z7518,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3570⟩,⟨⟨Z897,Z5001,Z897,Z897⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5776 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2602 116),Z7783,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3809⟩⟩,⟨⟨⟨Z293,Z4720,Z293,Z293⟩,⟨(R u71 Z1167 71),Z5225,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6995,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨Z486,(R (R Z4805 u12 12) u76 76),Z486,Z486⟩,⟨Z1372,Z5457,Z1372,Z1372⟩,⟨Z2151,Z7244,Z2151,Z2151⟩,Z3385⟩,⟨⟨(R u7 Z723 7),(R (R Z4877 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1560,(R Z5647 u120 120),Z1560,Z1560⟩,⟨Z2404,Z7580,Z2404,Z2404⟩,Z3633⟩,⟨⟨(R Z943 u3 3),(R Z5063 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1746,(R Z5811 u120 120),Z1746,Z1746⟩,Z2652,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5117 u84 84),Z1044,Z1044⟩,⟨(R u99 Z1808 99),(R Z5867 u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2758⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z5293,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7085,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z545 u67 67),(R (R Z4829 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1398,Z5525,Z1398,Z1398⟩,⟨Z2225,Z7354,Z2225,Z2225⟩,Z3469⟩,⟨⟨Z804,(R (R Z4900 u12 12) u76 76),Z804,Z804⟩,⟨Z1601,Z5691,Z1601,Z1601⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7656,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5154 u84 84) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6895,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,Z2849⟩,⟨⟨(R u71 Z363 71),(R (R Z4772 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5345,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z7118,Z2058,Z2058⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z651,(R (R (R Z4846 u12 12) u76 76) u120 120),Z651,Z651⟩,⟨(R (R Z1445 u76 76) u84 84),Z5587,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2267 u12 12),Z7491,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3530⟩,⟨⟨(R u65 Z851 65),(R Z4949 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u94 Z1643 94),(R Z5740 u120 120),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2550 121),(R Z7727 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4552,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5190 u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z6948,Z1914,Z1914⟩,Z2888⟩,⟨⟨(R u65 Z428 65),(R (R Z4793 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5407,Z1328,Z1328⟩,⟨(R u57 Z2099 57),Z7173,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3352⟩,⟨⟨(R u94 Z692 94),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5622 u120 120),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2294 u76 76),Z7527,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3589⟩,⟨⟨(R Z912 u84 84),Z5025,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z7843 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨Z297,(R (R Z4736 u12 12) u76 76),Z297,Z297⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1954,Z7005,Z1954,Z1954⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1378,(R Z5478 u120 120),Z1378,Z1378⟩,⟨(R (R Z2162 u46 46) u58 58),Z7293,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u71 Z739 71),(R (R Z4882 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1576,(R Z5660 u120 120),Z1576,Z1576⟩,⟨Z2417,Z7587,Z2417,Z2417⟩,Z3654⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5070 u84 84) u120 120),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1752,Z5837,Z1752,Z1752⟩,(R u99 Z2659 99),(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3992 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5080 u84 84),Z971,Z971⟩,⟨Z1759,(R Z5844 u120 120),Z1759,Z1759⟩,(R (R u116 Z2713 116) u120 120)⟩,⟨⟨(R u7 Z314 7),(R (R Z4743 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R Z5255 u120 120),Z1187,Z1187⟩,⟨(R (R Z1974 u110 110) u118 118),Z7054,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4816 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1386,(R Z5500 u120 120),Z1386,Z1386⟩,⟨(R (R Z2183 u110 110) u122 122),Z7308,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z761,(R (R Z4887 u12 12) u76 76),Z761,Z761⟩,⟨Z1583,Z5673,Z1583,Z1583⟩,⟨Z2425,Z7593,Z2425,Z2425⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R (R Z5124 u84 84) u120 120),Z1067,Z1067⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5872 u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5300 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2030,(R Z7092 u111 111),Z2030,Z2030⟩,(R u116 Z3117 116)⟩,⟨⟨Z621,(R (R (R Z4835 u12 12) u76 76) u120 120),Z621,Z621⟩,⟨Z1407,Z5530,Z1407,Z1407⟩,⟨Z2243,(R Z7392 u111 111),Z2243,Z2243⟩,Z3498⟩,⟨⟨(R Z809 u76 76),(R Z4908 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨Z2507,Z7691,Z2507,Z2507⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4304 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1107 94),(R Z5168 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1879,Z6901,Z1879,Z1879⟩,Z2866⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4781 u12 12) u76 76) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1302,Z5356,Z1302,Z1302⟩,⟨Z2074,Z7132,Z2074,Z2074⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z663,(R (R Z4852 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5593,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2274,Z7503,Z2274,Z2274⟩,Z3548⟩,⟨⟨Z864,Z4977,Z864,Z864⟩,⟨Z1659,Z5752,Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7743,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨Z247,Z4644,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5195,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,Z6972,Z1923,Z1923⟩,(R u57 Z2946 57)⟩,⟨⟨Z459,(R (R Z4798 u12 12) u76 76),Z459,Z459⟩,⟨Z1347,(R Z5428 u120 120),Z1347,Z1347⟩,⟨(R u121 Z2121 121),Z7204,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨(R u7 Z710 7),(R (R Z4870 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5632,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2339,Z7545,Z2339,Z2339⟩,Z3596⟩,⟨⟨Z917,(R Z5039 u120 120),Z917,Z917⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,(R u116 Z2643 116),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4012 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5096 u84 84),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1763,(R Z5850 u120 120),Z1763,Z1763⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨⟨(R u71 Z318 71),(R (R Z4747 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,Z5271,Z1197,Z1197⟩,⟨(R u7 Z1981 7),Z7068,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3047 121)⟩,⟨⟨Z531,(R (R Z4821 u12 12) u76 76),Z531,Z531⟩,⟨Z1390,Z5511,Z1390,Z1390⟩,⟨(R (R Z2188 u110 110) u122 122),Z7320,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3443⟩,⟨⟨Z782,(R (R Z4892 u12 12) u76 76),Z782,Z782⟩,⟨Z1588,Z5679,Z1588,Z1588⟩,⟨Z2459,Z7607,Z2459,Z2459⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4172 u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1074,(R Z5129 u84 84),Z1074,Z1074⟩,⟨(R u4 Z1836 4),Z6887,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2826⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u57 Z1248 57),Z5318,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,Z7098,Z2047,Z2047⟩,Z3231⟩,⟨⟨Z635,(R (R Z4839 u12 12) u76 76),Z635,Z635⟩,⟨(R Z1419 u12 12),Z5550,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2248,(R Z7408 u111 111),Z2248,Z2248⟩,Z3505⟩,⟨⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1623,Z5704,Z1623,Z1623⟩,⟨(R u121 Z2535 121),Z7697,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3750⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z4448,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1114,(R (R Z5175 u84 84) u120 120),Z1114,Z1114⟩,⟨Z1897,Z6922,Z1897,Z1897⟩,(R Z2873 u120 120)⟩,⟨⟨(R u1 Z398 1),(R (R Z4786 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5379 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z7146,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3318⟩,⟨⟨Z680,(R (R Z4857 u12 12) u76 76),Z680,Z680⟩,⟨Z1484,Z5597,Z1484,Z1484⟩,⟨Z2282,Z7514,Z2282,Z2282⟩,Z3566⟩,⟨⟨Z879,Z4989,Z879,Z879⟩,⟨(R u65 Z1694 65),(R Z5771 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),(R Z7763 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3803⟩⟩,⟨⟨⟨Z270,Z4692,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5207,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,Z6983,Z1931,Z1931⟩,(R u121 Z2956 121)⟩,⟨⟨Z473,(R (R Z4802 u12 12) u76 76),Z473,Z473⟩,⟨Z1368,Z5447,Z1368,Z1368⟩,⟨(R u121 Z2128 121),Z7223,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨(R u7 Z719 7),(R (R Z4874 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5637,Z1553,Z1553⟩,⟨(R (R Z2346 u110 110) u125 125),Z7567,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R Z938 u3 3),Z5056,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1740,(R Z5799 u120 120),Z1740,Z1740⟩,(R u116 Z2648 116),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4027 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z992 u52 52),(R Z5105 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u99 Z1796 99),(R Z5861 u120 120),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,Z5279,Z1207,Z1207⟩,⟨(R u7 Z1993 7),Z7082,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4826 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨Z2219,Z7333,Z2219,Z2219⟩,Z3454⟩,⟨⟨Z798,(R (R Z4897 u12 12) u76 76),Z798,Z798⟩,⟨Z1597,Z5688,Z1597,Z1597⟩,⟨Z2472,Z7633,Z2472,Z2472⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5141 u84 84),Z1079,Z1079⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6891,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,Z2836⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R Z5337 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2054,Z7107,Z2054,Z2054⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z647,(R (R Z4843 u12 12) u76 76),Z647,Z647⟩,⟨Z1433,Z5576,Z1433,Z1433⟩,⟨Z2256,Z7434,Z2256,Z2256⟩,Z3522⟩,⟨⟨(R u65 Z845 65),Z4936,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,Z5732,Z1637,Z1637⟩,⟨(R u121 Z2544 121),(R Z7709 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4508,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5184 u84 84) u120 120),Z1129,Z1129⟩,⟨Z1903,Z6933,Z1903,Z1903⟩,Z2877⟩,⟨⟨(R u65 Z422 65),(R (R Z4790 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5400 u120 120),Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z7163,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨(R u94 Z686 94),(R (R Z4862 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1499 u125 125),(R Z5614 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2291 u76 76),(R Z7519 u111 111),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3572⟩,⟨⟨Z899,Z5017,Z899,Z899⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5778,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7809 u111 111),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3818⟩⟩,⟨⟨⟨Z294,(R (R (R Z4733 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R u71 Z1169 71),Z5229,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6996,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z4806 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1373,(R Z5461 u120 120),Z1373,Z1373⟩,⟨(R (R Z2157 u46 46) u58 58),Z7253,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u7 Z725 7),(R (R Z4878 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,(R Z5650 u120 120),Z1564,Z1564⟩,⟨Z2407,Z7582,Z2407,Z2407⟩,Z3635⟩,⟨⟨Z954,(R Z5065 u84 84),Z954,Z954⟩,⟨Z1749,(R Z5815 u120 120),Z1749,Z1749⟩,(R u99 Z2655 99),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4044 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5118 u84 84),Z1046,Z1046⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5868,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2761⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5294,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2013 71),Z7086,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071⟩,⟨⟨Z599,(R (R Z4830 u12 12) u76 76),Z599,Z599⟩,⟨Z1399,Z5526,Z1399,Z1399⟩,⟨(R u99 Z2230 99),Z7357,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3470⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1602,(R Z5695 u120 120),Z1602,Z1602⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z7682 u111 111),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5156 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 Z1856 116),Z6896,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2850⟩,⟨⟨(R u71 Z364 71),(R (R Z4774 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z5349 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,Z7122,Z2061,Z2061⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z652,(R (R Z4847 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1446 u76 76) u84 84),Z5588,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2269,Z7497,Z2269,Z2269⟩,Z3531⟩,⟨⟨(R u65 Z853 65),Z4950,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u94 Z1644 94),Z5745,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2551 121),Z7729,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4563,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5191 u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,Z6949,Z1919,Z1919⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4794 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1331 94),(R Z5415 u120 120),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2112 121),Z7174,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353⟩,⟨⟨(R u94 Z695 94),(R (R Z4866 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5624,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2295,Z7530,Z2295,Z2295⟩,Z3591⟩,⟨⟨(R Z913 u84 84),Z5034,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1723,(R Z5783 u120 120),Z1723,Z1723⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z7850 u111 111),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3825⟩⟩,⟨⟨⟨Z298,(R (R Z4738 u12 12) u76 76),Z298,Z298⟩,⟨(R u71 Z1175 71),Z5246,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1957,(R Z7031 u111 111),Z1957,Z1957⟩,(R u57 Z3020 57)⟩,⟨⟨Z491,(R (R Z4811 u12 12) u76 76),Z491,Z491⟩,⟨Z1379,(R Z5485 u120 120),Z1379,Z1379⟩,⟨Z2164,Z7294,Z2164,Z2164⟩,Z3415⟩,⟨⟨(R u71 Z742 71),(R (R Z4883 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1577,Z5661,Z1577,Z1577⟩,⟨Z2420,Z7588,Z2420,Z2420⟩,Z3661⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5071 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1755,Z5839,Z1755,Z1755⟩,(R u116 Z2694 116),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3996 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R Z5081 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1760,Z5846,Z1760,Z1760⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨⟨(R u7 Z315 7),(R (R Z4744 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1191,Z5256,Z1191,Z1191⟩,⟨(R (R Z1975 u110 110) u118 118),Z7055,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4817 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1387,(R Z5503 u120 120),Z1387,Z1387⟩,⟨(R (R Z2185 u110 110) u122 122),Z7309,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3428⟩,⟨⟨Z774,(R (R Z4888 u12 12) u76 76),Z774,Z774⟩,⟨Z1584,Z5675,Z1584,Z1584⟩,⟨Z2426,(R Z7594 u111 111),Z2426,Z2426⟩,Z3674⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4128 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1070,(R Z5125 u84 84),Z1070,Z1070⟩,⟨Z1818,Z6884,Z1818,Z1818⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5307 u120 120),Z1235,Z1235⟩,⟨Z2041,Z7095,Z2041,Z2041⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z625,(R (R Z4836 u12 12) u76 76),Z625,Z625⟩,⟨Z1409,Z5531,Z1409,Z1409⟩,⟨Z2244,Z7394,Z2244,Z2244⟩,Z3500⟩,⟨⟨(R Z810 u76 76),(R Z4911 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1611,Z5701,Z1611,Z1611⟩,⟨(R u57 Z2509 57),Z7692,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4312,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5172 u84 84),Z1108,Z1108⟩,⟨Z1893,Z6918,Z1893,Z1893⟩,Z2868⟩,⟨⟨Z387,(R (R Z4782 u12 12) u76 76),Z387,Z387⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5360 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2077 u120 120),Z7133,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4853 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5594,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2276,Z7506,Z2276,Z2276⟩,Z3550⟩,⟨⟨Z871,Z4978,Z871,Z871⟩,⟨(R u1 Z1666 1),Z5754,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7745 u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3784⟩⟩,⟨⟨⟨Z267,Z4648,Z267,Z267⟩,⟨(R u7 Z1148 7),Z5200,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z6973,Z1924,Z1924⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z4799 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1349,Z5435,Z1349,Z1349⟩,⟨(R u121 Z2123 121),Z7211,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨(R u7 Z713 7),(R (R Z4871 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5634,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7557,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3606⟩,⟨⟨Z924,(R Z5044 u120 120),Z924,Z924⟩,⟨Z1735,(R Z5793 u120 120),Z1735,Z1735⟩,(R u116 (R u99 Z2645 99) 116),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4016 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R Z5098 u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1764,(R Z5851 u120 120),Z1764,Z1764⟩,Z2719⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1200,Z5273,Z1200,Z1200⟩,⟨(R u7 Z1986 7),Z7069,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z535,(R (R (R Z4823 u12 12) u76 76) u120 120),Z535,Z535⟩,⟨Z1391,Z5513,Z1391,Z1391⟩,⟨Z2189,Z7322,Z2189,Z2189⟩,Z3445⟩,⟨⟨(R Z783 u12 12),(R (R Z4893 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1589,Z5683,Z1589,Z1589⟩,⟨Z2461,Z7608,Z2461,Z2461⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4176 u84 84),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1075,(R Z5131 u84 84),Z1075,Z1075⟩,⟨(R (R Z1839 u35 35) u52 52),Z6888,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,Z2827⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 Z1265 121),(R Z5324 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2048,Z7099,Z2048,Z2048⟩,Z3255⟩,⟨⟨Z641,(R (R Z4840 u12 12) u76 76),Z641,Z641⟩,⟨Z1421,(R Z5569 u120 120),Z1421,Z1421⟩,⟨Z2250,Z7412,Z2250,Z2250⟩,Z3512⟩,⟨⟨(R u1 Z823 1),Z4930,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u94 Z1633 94),(R Z5705 u120 120),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2538 121),Z7706,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3752⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z4460 u120 120),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u94 Z1116 94),(R Z5177 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1899,Z6923,Z1899,Z1899⟩,(R Z2874 u120 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z4787 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5387 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2082 u120 120),Z7147,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3321⟩,⟨⟨(R u94 Z681 94),(R (R Z4859 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1485,(R Z5605 u120 120),Z1485,Z1485⟩,⟨Z2285,Z7516,Z2285,Z2285⟩,Z3568⟩,⟨⟨Z882,Z4990,Z882,Z882⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),Z7765,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3805⟩⟩,⟨⟨⟨Z289,(R Z4712 u120 120),Z289,Z289⟩,⟨(R u71 Z1163 71),Z5215,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1937,Z6992,Z1937,Z1937⟩,(R u121 Z2957 121)⟩,⟨⟨Z476,(R (R Z4803 u12 12) u76 76),Z476,Z476⟩,⟨Z1369,(R Z5451 u120 120),Z1369,Z1369⟩,⟨Z2131,Z7239,Z2131,Z2131⟩,Z3382⟩,⟨⟨(R u7 Z720 7),(R (R Z4875 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R Z5640 u120 120),Z1554,Z1554⟩,⟨(R (R Z2347 u111 111) u125 125),Z7568,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3613⟩,⟨⟨(R Z940 u3 3),(R Z5059 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1743,Z5800,Z1743,Z1743⟩,(R u116 (R u99 Z2649 99) 116),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4028 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5112 u84 84) u120 120),Z1023,Z1023⟩,⟨(R u99 Z1799 99),Z5864,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5282 u120 120),Z1210,Z1210⟩,⟨(R u7 Z1997 7),Z7083,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4827 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1395,Z5522,Z1395,Z1395⟩,⟨(R u99 Z2223 99),Z7334,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3456⟩,⟨⟨Z799,(R (R (R Z4898 u12 12) u76 76) u120 120),Z799,Z799⟩,⟨Z1598,Z5689,Z1598,Z1598⟩,⟨(R u64 Z2473 64),Z7634,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5148 u84 84),Z1082,Z1082⟩,⟨(R u99 Z1849 99),Z6892,(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2842⟩,⟨⟨(R u7 Z344 7),(R (R Z4768 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5339,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2055,Z7108,Z2055,Z2055⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z649,(R (R Z4844 u12 12) u76 76),Z649,Z649⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5578 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2259,Z7479,Z2259,Z2259⟩,Z3524⟩,⟨⟨(R u65 Z847 65),Z4939,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1638,Z5733,Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z7711,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4544 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5187 u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1905,Z6936,Z1905,Z1905⟩,(R u64 Z2886 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4791 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1325 94),Z5402,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u57 Z2095 57),(R Z7167 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨Z689,(R (R Z4863 u12 12) u76 76),Z689,Z689⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5615,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2292 u76 76),Z7522,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3574⟩,⟨⟨Z910,(R Z5018 u120 120),Z910,Z910⟩,⟨(R u65 Z1703 65),Z5779,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7837 u111 111),Z2613,Z2613⟩,Z3822⟩⟩,⟨⟨⟨Z295,(R (R Z4734 u12 12) u76 76),Z295,Z295⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6997,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z488 u76 76),(R (R Z4807 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1375,(R Z5470 u120 120),Z1375,Z1375⟩,⟨(R (R Z2159 u46 46) u58 58),Z7261,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,(R Z5651 u120 120),Z1566,Z1566⟩,⟨Z2411,Z7583,Z2411,Z2411⟩,Z3641⟩,⟨⟨Z958,(R Z5066 u84 84),Z958,Z958⟩,⟨Z1750,(R Z5820 u120 120),Z1750,Z1750⟩,(R u99 Z2656 99),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4088,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R Z5119 u84 84),Z1049,Z1049⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5869 u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2764⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5295 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7089,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u64 Z3090 64)⟩,⟨⟨Z609,(R (R Z4831 u12 12) u76 76),Z609,Z609⟩,⟨Z1401,Z5527,Z1401,Z1401⟩,⟨(R u99 Z2235 99),Z7358,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3471⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4902 u12 12) u76 76) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1603,Z5696,Z1603,Z1603⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7684,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5157 u84 84),Z1103,Z1103⟩,⟨(R u116 Z1858 116),Z6897,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2851⟩,⟨⟨(R u71 Z368 71),(R (R Z4776 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1282,Z5350,Z1282,Z1282⟩,⟨Z2067,Z7124,Z2067,Z2067⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z653,(R (R Z4848 u12 12) u76 76),Z653,Z653⟩,⟨Z1447,Z5589,Z1447,Z1447⟩,⟨Z2270,(R Z7498 u111 111),Z2270,Z2270⟩,Z3534⟩,⟨⟨(R u65 Z854 65),Z4959,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u94 Z1646 94),Z5748,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2556,Z7737,Z2556,Z2556⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4580 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5192 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1920,Z6950,Z1920,Z1920⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4795 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1338 u122 122),(R Z5416 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2115 121),Z7175,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3355⟩,⟨⟨(R Z700 u110 110),(R (R Z4867 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5629 u120 120),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2310,Z7535,Z2310,Z2310⟩,Z3593⟩,⟨⟨(R Z914 u84 84),Z5036,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1724,Z5785,Z1724,Z1724⟩,(R (R Z2638 u35 35) u52 52),Z3830⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4739 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,Z5248,Z1177,Z1177⟩,⟨Z1963,Z7033,Z1963,Z1963⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z492 u76 76),(R (R Z4812 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1381,Z5490,Z1381,Z1381⟩,⟨Z2166,Z7297,Z2166,Z2166⟩,Z3422⟩,⟨⟨(R u71 Z745 71),(R (R Z4884 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1578,Z5665,Z1578,Z1578⟩,⟨Z2422,Z7589,Z2422,Z2422⟩,Z3663⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5072 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1756,(R Z5840 u120 120),Z1756,Z1756⟩,(R u116 Z2695 116),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28942 ok28942)
