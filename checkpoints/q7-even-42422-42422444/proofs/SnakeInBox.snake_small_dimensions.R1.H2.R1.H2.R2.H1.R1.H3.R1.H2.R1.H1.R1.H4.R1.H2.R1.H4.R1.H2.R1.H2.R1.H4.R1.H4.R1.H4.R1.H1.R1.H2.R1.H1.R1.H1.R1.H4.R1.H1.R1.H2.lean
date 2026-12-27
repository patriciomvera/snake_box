import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16107044888) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 5534653800828964536328) (lf 119311307530437) (lf 119311307530437)) (lf 1085497268139327664)) (node (node (lf 1450121) (lf 1080987063388209176) (lf 1450121) (lf 1450121)) (node (lf 8120623157) (lf 8634058110177997701172) (lf 8120623157) (lf 8120623157)) (node (lf 1117015867454570708) (lf 8560226073697495678984) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3318163)) (node (node (lf 48930482233353) (lf 126455380754476) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 1053947873035092032) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 8191075027137100775446) (lf 123709622460577) (lf 123709622460577)) (lf 3391803)) (node (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (node (lf 128656552321218) (lf 8855401037858544992332) (lf 128656552321218) (lf 128656552321218)) (node (lf 16712081641) (lf 8560262142076933308496) (lf 16712081641) (lf 16712081641)) (lf 3359083))) (node (node (node (lf 106663500726404) (lf 981883680853491736) (lf 106663500726404) (lf 106663500726404)) (node (lf 132504104607917) (lf 7896026217641687826484) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 7969660047360073564168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 991349)) (node (node (lf 12013756563) (lf 6862963500321660567580) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 8265006136212335362102) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 8559955859918876213260) (lf 121510733439179) (lf 121510733439179)) (lf 3195157)) (node (node (lf 119859250946194) (lf 136351522422836) (lf 119859250946194) (lf 119859250946194)) (node (lf 117111747289221) (lf 8634040102376557953088) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 7969930271034297679894) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 99517413499013) (lf 6862999537914772619308) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132676) (lf 8634058127770183745620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1062978719843958954) (lf 3359091))) (node (node (node (lf 13221798021) (lf 1116994970222805016) (lf 13221798021) (lf 13221798021)) (node (lf 12550824083) (lf 9150449850652492824628) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 7969714090555602108424) (lf 135804116066455) (lf 135804116066455)) (lf 2023607)) (node (node (lf 810733704834072708) (lf 9150404801462079504412) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 8633995060882726027318) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 6272631652368769122316) (lf 15101305037) (lf 15101305037)) (lf 3244321)) (node (node (lf 720662262378037388) (lf 131953878499386) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126458200121538) (lf 1035940071326974024) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029942616103) (lf 7969786163542802956324) (lf 61029942616103) (lf 61029942616103)) (lf 3342673)) (node (node (lf 1400875) (lf 8264961094718503436332) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (lf 1941677) (lf 3506557))) (node (node (node (lf 11611119757) (lf 963882476215304216) (lf 11611119757) (lf 11611119757)) (node (lf 65425170161703) (lf 9150503893848021368884) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106505241) (lf 7674611221371986198536) (lf 48934106505241) (lf 48934106505241)) (lf 1007677)) (node (node (lf 14362534034) (lf 1080949679992668188) (lf 14362534034) (lf 14362534034)) (node (lf 35738356162593) (lf 9150620988537844842550) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373654) (lf 7305604288900155785236) (lf 123160269373654) (lf 123160269373654)) (lf 3457325)) (node (node (lf 35736342732825) (lf 15435874376) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259970569) (lf 1080983764853276744) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 7305793455477668479024) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)) (node (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 972865488697360416) (lf 14430150867) (lf 14430150867)) (lf 62129454063665) (lf 1035913683047514136)))) (node (node (node (node (lf 155659) (lf 918828887084204056) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 8634058105779951190060) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 6124949611188743929864) (lf 121510599237829) (lf 121510599237829)) (lf 1007715)) (node (node (lf 1712305) (lf 1117021358502264856) (lf 1712305) (lf 1712305)) (node (lf 4362510361) (lf 8634085131775761973300) (lf 4362510361) (lf 4362510361)) (node (lf 136354476007638) (lf 5903624713299868942348) (lf 136354476007638) (lf 136354476007638)) (lf 3178761)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 8043699256020504772672) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 7674593214670058078230) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244351)) (node (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (lf 109412288176133265261609034) (lf 3506539))) (node (node (node (lf 2483101701) (lf 1080962874132037656) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 8633895980591412068404) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 7231799291609604079624) (lf 119311441748119) (lf 119311441748119)) (lf 8121147495)) (node (node (lf 29139004497941) (lf 6715425576528734748700) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466155454634) (lf 918834384642572342) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 33537319477275) (lf 112162400469046) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630279) (lf 8634058116775067467840) (lf 1630279) (lf 1630279)) (node (lf 15235326117) (lf 7231844337501482516506) (lf 15235326117) (lf 15235326117)) (lf 3457353)) (node (node (lf 810742502000967812) (lf 7822230229749414133804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315742765) (lf 3408249))) (node (node (node (lf 581639) (lf 1053947873035026456) (lf 581639) (lf 581639)) (node (lf 93091568025196665124454420) (lf 981883680853655604) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 7305649318299359805448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2039929)) (node (node (lf 7822230220957683957892) (lf 7527136358968959959068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 96111964126363120197550110) (lf 8486457137089800208438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 7674593209172499939340) (lf 14832738461) (lf 14832738461)) (lf 3260709)) (node (node (lf 990879889489035404) (lf 116561118134336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 40136939708425) (lf 981901273039798344) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118569510) (lf 7969876236634862157862) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473749)) (node (node (lf 90068884532267569981440010) (lf 837764093523214380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192777) (lf 9150666053121420951658) (lf 62128917192777) (lf 62128917192777)) (lf 13503521126143666995246) (lf 123151744958471))) (node (node (node (lf 112711552835717) (lf 963886874261880856) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 8486457135990288580660) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 7674638242969750470664) (lf 53332287332377) (lf 53332287332377)) (lf 1933532)) (node (node (lf 13745439023113) (lf 9150620974244193681436) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691323553) (lf 864793387868880954) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 7969714097152671875092) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 10625612834976808796184) (lf 116561923440716) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 57730333745161) (lf 1080987063388209224) (lf 57730333745161) (lf 57730333745161)) (node (lf 8781695141208057757862) (lf 7674737355146901635140) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342687)) (node (node (lf 33538393350157) (lf 1080958476085690412) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 936845487771353136) (lf 14698602707) (lf 14698602707)) (lf 13577312605488242360368) (lf 12080021528)))) (node (node (node (node (lf 548883) (lf 1116987273641295896) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217476) (lf 7305541231908302716936) (lf 990910679573217476) (lf 990910679573217476)) (lf 111830139851395718072385586)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (node (lf 1405158271735988248) (lf 8855491096656953032756) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 52232909840411) (lf 6493920523659648335884) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 102814874558611) (lf 112162266251316) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 7305793441184017317910) (lf 1892579) (lf 1892579)) (lf 3408193)) (node (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 9150621000632472748108) (lf 44535388872717) (lf 44535388872717)) (lf 131407546245323) (lf 3309935))) (node (node (node (lf 10000343173) (lf 918834384642424856) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 7527136372163099492404) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 7969669054559328321544) (lf 119311441649815) (lf 119311441649815)) (lf 7986798647)) (node (node (lf 83417800140907063963435012) (lf 7822230220953321111580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855786745484361882) (lf 1008906378532159542) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 7231817308207136849932) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277083)) (node (node (lf 33537319477269) (lf 123157516910646) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821732469624815622) (lf 8855446067257749012544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906414757) (lf 8191075029336124031002) (lf 15906414757) (lf 15906414757)) (lf 3440973)) (node (node (lf 10847144912193109417990) (lf 8633886968994110799916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 9150666041026793046100) (lf 6376005711) (lf 6376005711)) (lf 16175177963) (lf 3506553))) (node (node (node (lf 1188989884648439812) (lf 116553870278680) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 99517749035156) (lf 1116991671688036404) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 6272640657369000624136) (lf 53332287348821) (lf 53332287348821)) (lf 16712122600)) (node (node (lf 47832447000599) (lf 8265006121918684200988) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691405495) (lf 8265105215404137693238) (lf 106115691405495) (lf 106115691405495)) (node (lf 105784551419033653416149022) (lf 7969786150348663422988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227943)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 1080980466318344264) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 7305793452179133595690) (lf 131407277777095) (lf 131407277777095)) (lf 3408215)) (node (node (lf 102266125508770) (lf 7822284272944942678060) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101206733) (lf 936830094608564244) (lf 15101206733) (lf 15101206733)) (lf 16175194347) (lf 16107044875))) (node (node (node (lf 385055) (lf 1080980466318344216) (lf 385055) (lf 385055)) (node (lf 855784546461073558) (lf 8043744285419708792884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 7969876220142187741192) (lf 66526963769417) (lf 66526963769417)) (lf 16040845503)) (node (node (lf 48930482233367) (lf 100067101294636) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115624206496) (lf 1008908577555415098) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457250336) (lf 7674728321559367811092) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424565)) (node (node (lf 15100813469) (lf 128656551526476) (lf 15100813469) (lf 15100813469)) (node (lf 58829979623499) (lf 1080992560946430024) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 8560226106682844512324) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 130304007577771) (lf 8265060173910305767468) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569875) (lf 972886379418288198) (lf 14698569875) (lf 14698569875)) (lf 132507192074417) (lf 589848)))) (node (node (node (node (lf 1597573) (lf 98960878764056) (lf 1597573) (lf 1597573)) (node (lf 1369129474381430828) (lf 7084369478396991160372) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990910679573102740) (lf 5534689829625983565832) (lf 990910679573102740) (lf 990910679573102740)) (lf 1859795)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 7527136373262611120182) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 7453151215494289850380) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244303)) (node (node (lf 102265051635858) (lf 123157382692916) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111747289283) (lf 8634031095177303195712) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 7674737329858134196246) (lf 15772475619) (lf 15772475619)) (lf 3342661)) (node (node (lf 1315075282931302404) (lf 131957099724906) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 121510062301387) (lf 8265105231896812109908) (lf 121510062301387) (lf 121510062301387)) (lf 129207851638955) (lf 3441009))) (node (node (node (lf 11074117765) (lf 1116992771199516696) (lf 11074117765) (lf 11074117765)) (node (lf 12550856883) (lf 8265006135112823734324) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 6125039683181291503624) (lf 118211661586583) (lf 118211661586583)) (lf 16712130775)) (node (node (lf 99516339626117) (lf 8855247889082935050268) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 7822338321638029361206) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 7305631306099873546252) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 88521223397525) (lf 136351656640566) (lf 88521223397525) (lf 88521223397525)) (node (lf 14362927298) (lf 9150639008433912496192) (lf 14362927298) (lf 14362927298)) (node (lf 129757540286628) (lf 8560262115688654241824) (lf 129757540286628) (lf 129757540286628)) (lf 3178833)) (node (node (lf 15436406946) (lf 819749695013699628) (lf 15436406946) (lf 15436406946)) (node (lf 7449731147) (lf 8634085152666482901082) (lf 7449731147) (lf 7449731147)) (lf 1974509) (lf 3391869))) (node (node (node (lf 352267) (lf 126450682888216) (lf 352267) (lf 352267)) (node (lf 4228309015) (lf 8265060178308352278580) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348809) (lf 7674593206973476683784) (lf 53332287348809) (lf 53332287348809)) (lf 1007723)) (node (node (lf 84023517546408279848181766) (lf 9150449837458353291292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565935583414) (lf 8855419040162426601526) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025195735) (lf 5903633724897170210836) (lf 123710025195735) (lf 123710025195735)) (lf 3162411)) (node (node (lf 4228112407) (lf 13690830920) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 1053959967663112264) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 7969885246033140170794) (lf 131407143526599) (lf 131407143526599)) (lf 3359067)) (node (node (lf 128655344099490) (lf 8486367059599694495788) (lf 128655344099490) (lf 128655344099490)) (node (lf 1728595) (lf 972859991139221526) (lf 1728595) (lf 1728595)) (lf 1974385) (lf 85766739034136))) (node (node (node (lf 1319053) (lf 1117010363385823256) (lf 1319053) (lf 1319053)) (node (lf 1107989974220062870) (lf 8855401024664405458996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 8560181037701221892104) (lf 123709622509781) (lf 123709622509781)) (lf 15973728446)) (node (node (lf 2214797333) (lf 112161729380396) (lf 2214797333) (lf 2214797333)) (node (lf 5033730115) (lf 918839882200711232) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 6272613643467817746454) (lf 123710025179345) (lf 123710025179345)) (lf 3211577)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 8265096220299510841420) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642313) (lf 8560262136579375169606) (lf 66528037642313) (lf 66528037642313)) (lf 3359079)) (node (node (lf 1062946280693907620) (lf 8043735273822407524396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623764) (lf 999917872787210328) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1085498367919587536) (lf 14630469656))))) (node (node (node (node (node (lf 155653) (lf 16643981336) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 8634040091381441675308) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 5682227753418909384712) (lf 119311307530389) (lf 119311307530389)) (lf 958547)) (node (node (lf 1712265) (lf 1117015860944044056) (lf 1712265) (lf 1712265)) (node (lf 4362526745) (lf 8855419039062914973748) (lf 4362526745) (lf 4362526745)) (node (lf 123159866687700) (lf 8560262102494514708488) (lf 123159866687700) (lf 123159866687700)) (lf 3350935)) (node (node (lf 5972959257) (lf 128654404042796) (lf 5972959257) (lf 5972959257)) (node (lf 15235326147) (lf 1080969471201968192) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764496) (lf 8781370837496880168982) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440955)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (node (lf 128657491853515) (lf 8486484170782192386124) (lf 128657491853515) (lf 128657491853515)) (node (lf 136355549880550) (lf 8781623070961850581072) (lf 136355549880550) (lf 136355549880550)) (lf 3391851))) (node (node (node (lf 1089541) (lf 1008905279020367896) (lf 1089541) (lf 1089541)) (node (lf 16174686381) (lf 8043600170231632674868) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151126) (lf 5682272789415183171592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958549)) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 8633941017687197483062) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 8781316788803793485836) (lf 121510733373595) (lf 121510733373595)) (lf 3162391)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (node (lf 13758931077) (lf 8855401031261475225664) (lf 13758931077) (lf 13758931077)) (node (lf 15638225093) (lf 8781587010278994346006) (lf 15638225093) (lf 15638225093)) (lf 3293511)) (node (node (lf 12148121765) (lf 7084360466799689891884) (lf 12148121765) (lf 12148121765)) (node (lf 8117504253868195217548) (lf 9150566961834990714964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613) (lf 3424627))) (node (node (node (lf 73735) (lf 105557948629016) (lf 73735) (lf 73735)) (node (lf 1482805) (lf 918833285130944564) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 6272631650169745866760) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781975)) (node (node (lf 954848892909928580) (lf 7084387479601361141788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 8855355989767643299894) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 7674584201973245181964) (lf 15101304989) (lf 15101304989)) (lf 3277089)) (node (node (lf 990879889489084564) (lf 136351925076026) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535120453701) (lf 1053954470104891464) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 7305793448880598712356) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)) (node (node (lf 58827831877675) (lf 8633895976193365557292) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 9150639026026098540640) (lf 53331750395977) (lf 53331750395977)) (lf 15906480301) (lf 3539325))) (node (node (node (lf 13758603405) (lf 1008918473160097816) (lf 13758603405) (lf 13758603405)) (node (lf 105015642841255) (lf 7896161325630509187124) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 7969759126551875895304) (lf 66526426882073) (lf 66526426882073)) (lf 892989)) (node (node (lf 117659959222418) (lf 9150503880653881835548) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738221944865) (lf 8855491097756464660534) (lf 35738221944865) (lf 35738221944865)) (node (lf 1843297) (lf 7969687075554907602964) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 53328528777241) (lf 15704342600) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333810761) (lf 1117012562409111624) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 7674728336952530599984) (lf 131407143297191) (lf 131407143297191)) (lf 3162463)) (node (node (lf 59926672416811) (lf 963864884029227052) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698586323) (lf 936838890701586468) (lf 14698586323) (lf 14698586323)) (lf 13577312605488510992464) (lf 1053928081825431576)))) (node (node (node (node (lf 286731) (lf 963864884028997656) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 9150566939844758159404) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 6272523563778688778248) (lf 121510599237781) (lf 121510599237781)) (lf 1007699)) (node (node (lf 936845490254872712) (lf 1117024657037197336) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 8120705077) (lf 8855446060660679245876) (lf 8120705077) (lf 8120705077)) (node (lf 136354476007636) (lf 6051198665889813790732) (lf 136354476007636) (lf 136354476007636)) (lf 3211529)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 8633995066380284166208) (lf 14161633475) (lf 14161633475)) (node (lf 1013430876934635680) (lf 7969741119849947774998) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277119)) (node (node (lf 12013854883) (lf 131956025983066) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8634085144969901506636) (lf 44535388921925) (lf 44535388921925)) (lf 109412288176133265261609002) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1116991671687872536) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 8855256909476329340980) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 7305586267904576503816) (lf 122610110881991) (lf 122610110881991)) (lf 8121147479)) (node (node (lf 46731190542357) (lf 6862999529118679597084) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466155454618) (lf 954863182198407222) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410684874907) (lf 7231799293808627335180) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 15944730714125) (lf 116560447045686) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 8855419045659984740416) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709701) (lf 7305631313796454940698) (lf 15906709701) (lf 15906709701)) (lf 3195211)) (node (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 9150621005030519259220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194637) (lf 3424633))) (node (node (node (lf 40133852209157) (lf 1080969471201902616) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517816152213) (lf 1008905279020531764) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 7453223270889304653832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121032793)) (node (node (lf 954862087519248516) (lf 7822284264148849655836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11732417495893935570974) (lf 8634031089679745056822) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8265136760400524181660) (lf 7231889365801174908940) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326245)) (node (node (lf 2214846491) (lf 117660629778496) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 1008922871206674504) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777123) (lf 7674737338654227218470) (lf 131407277777123) (lf 131407277777123)) (lf 3490133)) (node (node (lf 102815948431523) (lf 8633913990591875072044) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292552) (lf 666609718516678668) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 110620845065368920025317422) (lf 123151744958475))) (node (node (node (lf 112711552966797) (lf 981901273039798296) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 8634031088580233429044) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (lf 16577847519)) (node (node (lf 1677910037) (lf 9150638988642703196188) (lf 1677910037) (lf 1677910037)) (node (lf 106115624206496) (lf 8633941019886220738618) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 6272631656766815633428) (lf 53332287299617) (lf 53332287299617)) (lf 3260721)) (node (node (lf 10625756950164884652056) (lf 117661435084876) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 99135754527527676485877828) (lf 1117015860944044104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076843046387410583718) (lf 7969885260326791331908) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375457)) (node (node (lf 90673421238059478307651620) (lf 1116987273641525292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 972881981371777086) (lf 14430134467) (lf 14430134467)) (lf 13577312604388730732592) (lf 12214255640)))) (node (node (node (node (lf 548899) (lf 819754091852234776) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 8855491092258906521644) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217428) (lf 7453115184498247565320) (lf 990910679573217428) (lf 990910679573217428)) (lf 2023651)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732671028) (lf 9150639001836842729524) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 50033349713947) (lf 7010429357724455305228) (lf 50033349713947) (lf 50033349713947)) (lf 3326217)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 8043735284817523802176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925347) (lf 7453367393773962166294) (lf 1925347) (lf 1925347)) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 136354475212896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 8855491109851092566092) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 131407411962059) (lf 3342703))) (node (node (node (lf 11074084997) (lf 981884780365135896) (lf 11074084997) (lf 11074084997)) (node (lf 12550840499) (lf 7822284277342989189172) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 8781325793804024987656) (lf 135804250415255) (lf 135804250415255)) (lf 7986667575)) (node (node (lf 99516339626131) (lf 8264952078723155656732) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575931) (lf 1053942375476953142) (lf 4362575931) (lf 4362575931)) (node (lf 990912328639266970) (lf 7305604284502109274124) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326235)) (node (node (lf 10478020867438799962132) (lf 126456051843126) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821735768226848774) (lf 9150593972437638709312) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757943185604) (lf 7305793446681575456800) (lf 129757943185604) (lf 129757943185604)) (lf 3457357)) (node (node (lf 88859811120685952352403462) (lf 8855247897879028072492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 9150566962934502342742) (lf 7449747535) (lf 7449747535)) (lf 1941739) (lf 3187075))) (node (node (node (lf 1188989885655097350) (lf 117653516124184) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12148048020) (lf 7822338320538517733428) (lf 12148048020) (lf 12148048020)) (node (lf 48934106603593) (lf 7231871349203642138632) (lf 48934106603593) (lf 48934106603593)) (lf 16712122584)) (node (node (lf 84022336846697872777953286) (lf 8486367050803601473564) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575611) (lf 9150548930943806783542) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393756454942) (lf 7969930265536739541004) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260711)) (node (node (lf 2080595991) (lf 128655746220096) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 1117009263874179144) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 7674728333653995716650) (lf 131407277777063) (lf 131407277777063)) (lf 3424599)) (node (node (lf 128654404575394) (lf 7896071249239915102252) (lf 128654404575394) (lf 128654404575394)) (node (lf 16174948557) (lf 972858891627593748) (lf 16174948557) (lf 16174948557)) (lf 16175194343) (lf 112155286896647))) (node (node (node (lf 647199) (lf 1117009263874179096) (lf 647199) (lf 647199)) (node (lf 1107989974220161190) (lf 8265105214304626065460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287234073) (lf 8560172030501967134728) (lf 53332287234073) (lf 53332287234073)) (lf 16510730462)) (node (node (lf 1677910025) (lf 102266124582956) (lf 1677910025) (lf 1677910025)) (node (lf 12953452704) (lf 9150503897146556252218) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401054597152) (lf 7674755343157132083220) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506485)) (node (node (lf 123708011454621) (lf 131955086458956) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 1117021358502264904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 8560262135479863541828) (lf 66528037642343) (lf 66528037642343)) (lf 3490145)) (node (node (lf 95119232770189) (lf 8633995055385167888428) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043744303020015894674) (lf 936859781019861066) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507057856721) (lf 13690830872)))) (node (node (node (node (lf 1335443) (lf 918833285130780696) (lf 1335443) (lf 1335443)) (node (lf 1369155862660497452) (lf 819754093060210740) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1761367) (lf 5682263782215928414216) (lf 1761367) (lf 1761367)) (lf 1859763)) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 7822284278442500816950) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 7674512144379207122956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260687)) (node (node (lf 119857237680274) (lf 126455917625396) (lf 119857237680274) (lf 119857237680274)) (node (lf 13758931139) (lf 8855392024062220468288) (lf 13758931139) (lf 13758931139)) (node (lf 15504007363) (lf 7969885235038023893014) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 1315079680977813508) (lf 136355146301546) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793849541) (lf 8634040113371674230868) (lf 121509793849541) (lf 121509793849541)) (lf 1071986469458690250) (lf 3457393))) (node (node (node (lf 13221601413) (lf 864793387331960856) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 8486367063997741006900) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 7231844327605877866504) (lf 135804653068487) (lf 135804653068487)) (lf 16712130743)) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 8043699250522946633782) (lf 4362575925) (lf 4362575925)) (node (lf 14832853197) (lf 7674566187574735667212) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 121506572230805) (lf 105565599039546) (lf 121506572230805) (lf 121506572230805)) (node (lf 15436669122) (lf 9150666030031676768320) (lf 15436669122) (lf 15436669122)) (node (lf 129757942939812) (lf 7674611236765148987428) (lf 129757942939812) (lf 129757942939812)) (lf 3211601)) (node (node (lf 126456052375714) (lf 7527091331768779194412) (lf 126456052375714) (lf 126456052375714)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (lf 16175177933) (lf 3416479))) (node (node (node (lf 614411) (lf 128649974579224) (lf 614411) (lf 614411)) (node (lf 3691307031) (lf 8486421107193269551156) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769431) (lf 7969741112153366380552) (lf 66526963769431) (lf 66526963769431)) (lf 1007707)) (node (node (lf 84023517546408279781031942) (lf 918820090991411228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 9150566945342316298294) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 7674521155976508391444) (lf 15101321435) (lf 15101321435)) (lf 3195179)) (node (node (lf 6375596055) (lf 14227767368) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1080981565829988424) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 7969903260431649685546) (lf 131407143526567) (lf 131407143526567)) (lf 3391835)) (node (node (lf 1417261) (lf 8633941012189639344172) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 891800695001890848) (lf 5839167571) (lf 5839167571)) (lf 62129856913489) (lf 918820090991050776))) (node (node (node (lf 1450125) (lf 1008926169741606936) (lf 1450125) (lf 1450125)) (node (lf 9076653868811560468630) (lf 9150548929844295155764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 8781541966586139164680) (lf 136903762043093) (lf 136903762043093)) (lf 135255903944894)) (node (node (lf 1677893641) (lf 116559775957036) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 954868679756546112) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 7231844335302459260950) (lf 123710025179297) (lf 123710025179297)) (lf 3227961)) (node (node (lf 2617548835) (lf 128657088397396) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 8634031101774372962380) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551800392) (lf 7969930299621600002122) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3457383)) (node (node (lf 1062946280693907596) (lf 8265096202707324796972) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308434414017740820) (lf 1044953869060997208) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1085498367919587504) (lf 15033171992))))) (node (node (node (node (node (lf 286725) (lf 819749693805658136) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 9150548925446248644652) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785941) (lf 5903588682303826657288) (lf 121510330785941) (lf 121510330785941)) (lf 1007735)) (node (node (lf 1450145) (lf 1117019159478976536) (lf 1450145) (lf 1450145)) (node (lf 8120705079) (lf 9150566944242804670516) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454570708) (lf 5534689831825006821388) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3482023)) (node (node (lf 5972893705) (lf 131952938975276) (lf 5972893705) (lf 5972893705)) (node (lf 13624729795) (lf 1116998268757803072) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 6272631657866327261206) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506491)) (node (node (lf 12013838499) (lf 136353804124246) (lf 12013838499) (lf 12013838499)) (node (lf 1053962173263995074) (lf 8634058123372137234508) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1925227) (lf 8781695128555888640080) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 872488965) (lf 1035926877187244056) (lf 872488965) (lf 872488965)) (node (lf 16174817457) (lf 8264961099116549947444) (lf 16174817457) (lf 16174817457)) (node (lf 103367511405016791359471638) (lf 5903633718300100444168) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958517)) (node (node (lf 7748434236364146507923) (lf 774704902646890524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 8855301946572114755638) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 6051207673089068548108) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 18143888236565) (lf 105565330604086) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295801989) (lf 9150548936441364922432) (lf 14295801989) (lf 14295801989)) (node (lf 15638225061) (lf 8560262110191096102934) (lf 15638225061) (lf 15638225061)) (lf 3342663)) (node (node (lf 11611185285) (lf 810742495758942252) (lf 11611185285) (lf 11611185285)) (node (lf 8707800064226900869260) (lf 8634085149367948017748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194667) (lf 3506547))) (node (node (node (lf 188423) (lf 954868679756480536) (lf 188423) (lf 188423)) (node (lf 4094074901) (lf 954862082686779444) (lf 4094074901) (lf 4094074901)) (node (lf 8191327264458147414166) (lf 6493992579054663139336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781943)) (node (node (lf 954862087519248530) (lf 8633913981795782049820) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094009373) (lf 9150503894947532996662) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 7969732107153134878732) (lf 14832804045) (lf 14832804045)) (lf 3293473)) (node (node (lf 990879889489084556) (lf 12885491776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964805) (lf 1117004865827602504) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 7305793449980110340134) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 90067113590792198824411146) (lf 9150404810258172526636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 9150666047623862812768) (lf 62127843418185) (lf 62127843418185)) (lf 1957999) (lf 3383707))) (node (node (node (lf 13758734477) (lf 1080976068271767576) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841239) (lf 8043735278220454035508) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 7231916385199915925512) (lf 53332287332425) (lf 53332287332425)) (lf 1711434936395595836)) (node (node (lf 14362787991) (lf 8634031075386093895708) (lf 14362787991) (lf 14362787991)) (node (lf 4362477601) (lf 9150639002936354357302) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018385) (lf 7231844334202947633172) (lf 53332690018385) (lf 53332690018385)) (lf 3178801)) (node (node (lf 53330676293661) (lf 16107044936) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 1035951066443415624) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805189808295) (lf 7674737344151785357360) (lf 135805189808295) (lf 135805189808295)) (lf 3277151)) (node (node (lf 24741897609229) (lf 981879282807144492) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 972868787232243750) (lf 14295916739) (lf 14295916739)) (lf 13577312605488510992432) (lf 1116978477548142616)))) (node (node (node (node (lf 548875) (lf 1053936877918584856) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 8634085127377715462188) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 6493884492663606050824) (lf 119311307415701) (lf 119311307415701)) (lf 811091)) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 8120606745) (lf 9150593965840568942644) (lf 8120606745) (lf 8120606745)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 85231410240267290920763402) (lf 105565196386356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 8855355995265201438784) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 6494019608349008805910) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 15235080355) (lf 136354072559706) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (lf 109412288176133265261412394) (lf 3244399))) (node (node (node (lf 2483134469) (lf 864791188308672536) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 7084387492795500675124) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 7453160220494521352200) (lf 122610110881943) (lf 122610110881943)) (lf 8121147447)) (node (node (lf 46732801155093) (lf 7084360458003596869660) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155389082) (lf 963870381587365942) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253867210) (lf 7453160222693544607756) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424537)) (node (node (lf 33537051025429) (lf 117659958689846) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 9150566950839874437184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709669) (lf 7674566195271317061658) (lf 15906709669) (lf 15906709669)) (lf 3342667)) (node (node (lf 10846928735012479320070) (lf 8043591158634331406380) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 8855491114249139077204) (lf 5436465227) (lf 5436465227)) (lf 7584194605) (lf 3449251))) (node (node (node (lf 1188963496369373188) (lf 1116998268757737496) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12148162724) (lf 1053941275965325364) (lf 12148162724) (lf 12148162724)) (node (lf 9076798001593970114710) (lf 7674584199774221926408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496543863466164312)) (node (node (lf 1237015) (lf 7896071240443822080028) (lf 1237015) (lf 1237015)) (node (lf 11732417495893667069982) (lf 8855392018564662329398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 7674611223571009454092) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 2214846487) (lf 119859653066816) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 1035944469373550664) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 7969930279830390702118) (lf 128108608643239) (lf 128108608643239)) (lf 3539285)) (node (node (lf 129204227498147) (lf 864785691287486508) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716465226540220488) (lf 666609718919331852) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 13503521126143398363182) (lf 15435874315))) (node (node (node (lf 918828892453707908) (lf 1008922871206674456) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322647) (lf 8855392017465150701620) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 7453367386077380771848) (lf 48933972287513) (lf 48933972287513)) (lf 16577847487)) (node (node (lf 18143619768329) (lf 9150666010240467468316) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953567408) (lf 954865381221662778) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315920) (lf 6493992585651732906004) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873)) (node (node (lf 10625756967207516225560) (lf 123158993305676) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 99135754527523827993837576) (lf 1080990361923141704) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 8560181070686570725444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 90673421238059478307602444) (lf 7822338316140471222316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 936857581996605510) (lf 14430134419) (lf 14430134419)) (lf 132507192107241) (lf 12482723864)))) (node (node (node (node (lf 1204357) (lf 837768490630152216) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 9150638997438796218412) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 7674476113383164837896) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023635)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732671000) (lf 9150666023434607001652) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 12765696389844703002698) (lf 7231790286609372577804) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162383)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953832472922519257092) (lf 8265096213702441074752) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859779) (lf 7674728322658879438870) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 9150639015030982262860) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 131407411962027) (lf 3375473))) (node (node (node (lf 13221568645) (lf 1008906378532012056) (lf 13221568645) (lf 13221568645)) (node (lf 12148170915) (lf 7896071253637961613364) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 5903651732698609958920) (lf 122609976631495) (lf 122609976631495)) (lf 2040055)) (node (node (lf 117108525670547) (lf 8486313007608072929308) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124085) (lf 1080963973643829302) (lf 4094124085) (lf 4094124085)) (node (lf 999919527894007962) (lf 7969687071156861091852) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391773)) (node (node (lf 10478020865789331144716) (lf 128655075131446) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217821735768159698950) (lf 9150620994035402981440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757943185572) (lf 7674728328156437577760) (lf 129757943185572) (lf 129757943185572)) (lf 3490125)) (node (node (lf 127005875298467) (lf 9150395803058917769260) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 9150593984532266614870) (lf 5302214727) (lf 5302214727)) (lf 15906726093) (lf 3219847))) (node (node (node (lf 1122436) (lf 119852807815192) (lf 1122436) (lf 1122436)) (node (lf 1499191) (lf 7896125296833490157620) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 7305658325498614562824) (lf 66526426882133) (lf 66526426882133)) (lf 136905708339416)) (node (node (lf 84023517438318590189256710) (lf 8633941003393546321948) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575607) (lf 8265123229802647207990) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393488019486) (lf 8560226075896518934540) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309863)) (node (node (lf 4228112411) (lf 131954281152576) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 1008923970718318664) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288199) (lf 7969876238833885413418) (lf 135805324288199) (lf 135805324288199)) (lf 3473751)) (node (node (lf 128655344107691) (lf 8043645201829859950636) (lf 128655344107691) (lf 128655344107691)) (node (lf 16175079633) (lf 720658412006014998) (lf 16175079633) (lf 16175079633)) (lf 16040943847) (lf 10469212184))) (node (node (node (lf 647215) (lf 1008923970718318616) (lf 647215) (lf 647215)) (node (lf 1107989974220161174) (lf 8486466143189543338036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769369) (lf 7674737322161552801800) (lf 66526963769369) (lf 66526963769369)) (lf 16510730430)) (node (node (lf 48929945346057) (lf 105564659515436) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 8634031091878768312378) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 8560262109091584475156) (lf 123710025212121) (lf 123710025212121)) (lf 3522869)) (node (node (lf 15101075617) (lf 136353133035596) (lf 15101075617) (lf 15101075617)) (node (lf 99740291179273090748661770) (lf 1117024657037197384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243913) (lf 7969930297422576746566) (lf 62129454243913) (lf 62129454243913)) (lf 3514795)) (node (node (lf 97318390243469) (lf 8855355984270085161004) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 972888578441543754) (lf 1744981) (lf 1744981)) (lf 132507057856689) (lf 14227767320)))) (node (node (node (node (lf 1597587) (lf 954862082686615576) (lf 1597587) (lf 1597587)) (node (lf 1369155863667154990) (lf 7527091336166825705524) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 48934106488855) (lf 5903624711100845686792) (lf 48934106488855) (lf 48934106488855)) (lf 1728691)) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 7896071254737473241142) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350219) (lf 7969660049559096819724) (lf 122610379350219) (lf 122610379350219)) (lf 3293455)) (node (node (lf 119859250954395) (lf 128654940913716) (lf 119859250954395) (lf 119859250954395)) (node (lf 14295802051) (lf 9150539929242110165056) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 7674755344256643710998) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 11611185315) (lf 136355548954736) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849485) (lf 8855401042256591503444) (lf 121509793849485) (lf 121509793849485)) (lf 1071986469458690218) (lf 3482023))) (node (node (node (lf 11074183301) (lf 102259413696536) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 8633941016587685855284) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7305631303900850290696) (lf 122609976533143) (lf 122609976533143)) (lf 2023655)) (node (node (lf 117110136348821) (lf 7084369465202851627036) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 8265060179407863906358) (lf 4362575917) (lf 4362575917)) (node (lf 14832853149) (lf 7969714092754625363980) (lf 14832853149) (lf 14832853149)) (lf 3178785)) (node (node (lf 121506840682645) (lf 12482838586) (lf 121506840682645) (lf 121506840682645)) (node (lf 126458200121538) (lf 954875276826345544) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892455) (lf 7969759141945038684196) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 15436529831) (lf 7822239236948668891180) (lf 15436529831) (lf 15436529831)) (node (lf 7449731143) (lf 8855491117547673960538) (lf 7449731143) (lf 7449731143)) (lf 16175177901) (lf 3441021))) (node (node (node (lf 1155085) (lf 131948912115736) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 8633995059783214399540) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348761) (lf 8781397851398063046664) (lf 53332287348761) (lf 53332287348761)) (lf 1007675)) (node (node (lf 118209782145171) (lf 1008892084880998428) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592305) (lf 8634085132875273601078) (lf 4362592305) (lf 4362592305)) (node (lf 15101321431) (lf 7969669061156398088212) (lf 15101321431) (lf 15101321431)) (lf 3309867)) (node (node (lf 6375858207) (lf 14630469704) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 1117010363385823304) (lf 57730333745221) (lf 57730333745221)) (node (lf 127008828350631) (lf 7969930282029413957674) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)) (node (node (lf 26941055131685) (lf 8855301941074556616748) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 891800695404544032) (lf 6107603027) (lf 6107603027)) (lf 62129856913457) (lf 954848888546885656))) (node (node (node (lf 1712269) (lf 1117012562409111576) (lf 1712269) (lf 1712269)) (node (lf 4362526773) (lf 8265123228703135580212) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930391) (lf 7674755336560062316552) (lf 136904298930391) (lf 136904298930391)) (lf 3187075)) (node (node (lf 5972893717) (lf 119858310889516) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 963875879145504832) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 7453205264187376533526) (lf 123709890961569) (lf 123709890961569)) (lf 3277113)) (node (node (lf 2885984291) (lf 131955623329876) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 8855392030659290234956) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175145191) (lf 8560226109981379395658) (lf 16175145191) (lf 16175145191)) (lf 3228009)) (node (node (lf 1062944631225090188) (lf 8634031084182186917932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486509076) (lf 1071975466825269336) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1085498367919390896) (lf 15435874328))))) (node (node (node (node (node (lf 548869) (lf 94562832187416) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 8486484153190006341676) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 6051162634893771505672) (lf 117112149942421) (lf 117112149942421)) (lf 974947)) (node (node (lf 1712289) (lf 1080992560946429976) (lf 1712289) (lf 1712289)) (node (lf 8120623129) (lf 8486511179185817124916) (lf 8120623129) (lf 8120623129)) (node (lf 136354006221012) (lf 5682263784414951669772) (lf 136354006221012) (lf 136354006221012)) (lf 3514795)) (node (node (lf 84628054144109948558278664) (lf 136350985551916) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 14161600707) (lf 7822338327135587500096) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 6493992586751244533782) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162431)) (node (node (lf 15235063971) (lf 123159932829786) (lf 15235063971) (lf 15235063971)) (node (lf 128657491845314) (lf 8855419052257054507084) (lf 128657491845314) (lf 128657491845314)) (lf 61030076604459) (lf 3457387))) (node (node (node (lf 1409359877) (lf 1053941275965161496) (lf 1409359877) (lf 1409359877)) (node (lf 131954281685164) (lf 8486322028001467220020) (lf 131954281685164) (lf 131954281685164)) (node (lf 119311441748167) (lf 6272568599774962565128) (lf 119311441748167) (lf 119311441748167)) (lf 2023543)) (node (node (lf 1220629) (lf 8633850931400998748188) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 9150449851752004452406) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 18143888236557) (lf 12214403126) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 8265123235300205346880) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906660549) (lf 8781623039076013375510) (lf 15906660549) (lf 15906660549)) (lf 3408201)) (node (node (lf 12148056197) (lf 7527082324569524437036) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132620) (lf 8855446078252865290324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315742797) (lf 3252619))) (node (node (node (lf 319495) (lf 1008911876090232856) (lf 319495) (lf 319495)) (node (lf 3557072917) (lf 963869282075738164) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 7231862342004387381256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577650871)) (node (node (lf 954862087049461892) (lf 864776895194464284) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 7231871351402665394188) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 990878240020267148) (lf 112163071557696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 963886874261880904) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 7674728331454972461094) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424597)) (node (node (lf 90068884478223274941366282) (lf 7084387488397454164012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 9150666050922397696102) (lf 62128917192781) (lf 62128917192781)) (lf 62129856929895) (lf 196619))) (node (node (node (lf 95118293049477) (lf 1117004865827602456) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 8265096207105371308084) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 7305703361494888349704) (lf 66526963769429) (lf 66526963769429)) (lf 1941725)) (node (node (lf 117659959222418) (lf 9150539909450900865052) (lf 117659959222418) (lf 117659959222418)) (node (lf 11806208975238779502624) (lf 9150666024534118629430) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690018337) (lf 7305631310497920057364) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 53330676293657) (lf 16643981384) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874249) (lf 1053965465221333064) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394310) (lf 7674755358550294872112) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 26941055082509) (lf 1053936877918814252) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 909823889604427824) (lf 14295916691) (lf 14295916691)) (lf 13577312605488510795824) (lf 11543085080)))) (node (node (node (node (lf 286739) (lf 1080958476085461016) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 8855446056262632734764) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 7231754255613330292744) (lf 121510330671253) (lf 121510330671253)) (lf 811059)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (node (lf 8120705049) (lf 9150620987438333214772) (lf 8120705049) (lf 8120705049)) (node (lf 52232909905947) (lf 6272559594774731063308) (lf 52232909905947) (lf 52232909905947)) (lf 3260681)) (node (node (lf 85232590957989897410068490) (lf 12080185396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 9150503900445091135552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 7674638250666331865110) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 12013887651) (lf 128657893703776) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 8855473095452583051340) (lf 42336231399437) (lf 42336231399437)) (lf 109412288167125515646877738) (lf 3285391))) (node (node (node (lf 4630618117) (lf 100060390408216) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 864790089333997620) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 7674521149379438624776) (lf 135804250415303) (lf 135804250415303)) (lf 7986798679)) (node (node (lf 46732801187861) (lf 810733699665920028) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816283967642) (lf 981884780365283382) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253867162) (lf 7674521151578461880332) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195163)) (node (node (lf 18143888187405) (lf 119858981978166) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 8634085138372831739968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15637979301) (lf 7969714100451206758426) (lf 15637979301) (lf 15637979301)) (lf 3391821)) (node (node (lf 10847144907794593103878) (lf 8264952087519248678956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 9150639019429028773972) (lf 5436465223) (lf 5436465223)) (lf 7315497005) (lf 3473785))) (node (node (node (lf 9740205143286557491204) (lf 112155286896664) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148162708) (lf 1080962874132201524) (lf 12148162708) (lf 12148162708)) (node (lf 1777753) (lf 8781388844198808289288) (lf 1777753) (lf 1777753)) (lf 136905775456473)) (node (node (lf 47830836387863) (lf 8043645193033766928412) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732412989545260630046) (lf 9150539923744552026166) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 7969759128750899150860) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 4228128799) (lf 123158187999296) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 1053958868151468104) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 7969786166841337839658) (lf 135805726957799) (lf 135805726957799)) (lf 3359063)) (node (node (lf 129205167038635) (lf 7527136367765052981292) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716473473078771784) (lf 972854493581082636) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 13503516619794991923246) (lf 16107044871))) (node (node (node (lf 253963) (lf 1053958868151468056) (lf 253963) (lf 253963)) (node (lf 135801968320663) (lf 9150539922645040398388) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 7674728314962298044424) (lf 66526426865689) (lf 66526426865689)) (lf 16577716415)) (node (node (lf 2214797335) (lf 98967589650476) (lf 2214797335) (lf 2214797335)) (node (lf 12953567392) (lf 981886979388538938) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315872) (lf 6494019607249497178132) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326257)) (node (node (lf 12953329821) (lf 126457528238156) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1117019159478976584) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7969930296323065118788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)) (node (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 936857582399258694) (lf 14698569923) (lf 14698569923)) (lf 132507192074449) (lf 12885426200)))) (node (node (node (node (lf 1335429) (lf 864790088797028376) (lf 1335429) (lf 1335429)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 990909030104334484) (lf 7969624018563054534664) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023603)) (node (node (lf 12013707411) (lf 10469572636) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732654616) (lf 864791188845625398) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 12765696389844703002650) (lf 7305577262904345001996) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211535)) (node (node (lf 120409073868947) (lf 119858847760436) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953868503918561476612) (lf 8486457142587358347328) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859747) (lf 7969876227838769135638) (lf 1859747) (lf 1859747)) (lf 3178821)) (node (node (lf 10773132750418740527108) (lf 136354877866086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082885) (lf 9150666036628746534988) (lf 114912724082885) (lf 114912724082885)) (lf 131407411765419) (lf 3408241))) (node (node (node (lf 10000375941) (lf 1053942375476805656) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 8043645206227906461748) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 6272586614173472079880) (lf 122609976631447) (lf 122609976631447)) (lf 16712130791)) (node (node (lf 117110136283283) (lf 8633886960198017777692) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124077) (lf 1116992771199664182) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 7231844329804901122060) (lf 15101305051) (lf 15101305051)) (lf 3440925)) (node (node (lf 10478020867438799912972) (lf 131953610063926) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127008023044291) (lf 8855491103254022799424) (lf 127008023044291) (lf 127008023044291)) (node (lf 127558517031076) (lf 7674737335355692335136) (lf 127558517031076) (lf 127558517031076)) (lf 3539277)) (node (node (lf 12215181474) (lf 7084369473998944649260) (lf 12215181474) (lf 12215181474)) (node (lf 6375989323) (lf 9150621006130030886998) (lf 6375989323) (lf 6375989323)) (lf 15906726061) (lf 3375485))) (node (node (node (lf 221195) (lf 123151745351704) (lf 221195) (lf 221195)) (node (lf 4228309031) (lf 8043699249423435006004) (lf 4228309031) (lf 4228309031)) (node (lf 48934106603545) (lf 7453232278088559411208) (lf 48934106603545) (lf 48934106603545)) (lf 16712007896)) (node (node (lf 84023517546404981246148614) (lf 8855301932278463594524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325111) (lf 8486484158687564480566) (lf 12819325111) (lf 12819325111)) (node (lf 12913148743045081579550) (lf 8560262104693537964044) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326247)) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1035945568885194824) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608413863) (lf 7674737340853250474026) (lf 128108608413863) (lf 128108608413863)) (lf 3490135)) (node (node (lf 1053944578930204834) (lf 8265006130714777223212) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131956429430988) (lf 936831193717538838) (lf 131956429430988) (lf 131956429430988)) (lf 131957436268774) (lf 819740897712504856))) (node (node (node (lf 9961593105864873558022) (lf 1053959967663112216) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1107986125593821334) (lf 8634040095779488186420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426767385) (lf 7969885227341442498568) (lf 66526426767385) (lf 66526426767385)) (lf 16510599358)) (node (node (lf 5972893719) (lf 11543314476) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 8634058113476532584506) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 6272586621870053474326) (lf 123710025212113) (lf 123710025212113)) (lf 3178809)) (node (node (lf 123158188531868) (lf 117661971955796) (lf 123158188531868) (lf 123158188531868)) (node (lf 99740291233317385788735498) (lf 8043735291414593568844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755017) (lf 8560226107782356140102) (lf 66527500755017) (lf 66527500755017)) (lf 3539297)) (node (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486623812) (lf 972891876976427088) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 132506789224625) (lf 14362001432)))) (node (node (node (node (lf 1597603) (lf 963869282075574296) (lf 1597603) (lf 1597603)) (node (lf 12953460909) (lf 7822239241346715402292) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 7674512142180183867400) (lf 52232641372183) (lf 52232641372183)) (lf 135255098540210)) (node (node (lf 14161207443) (lf 6641602571436743295004) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 8043645207327418089526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 8191020978444014092300) (lf 122610379350171) (lf 122610379350171)) (lf 3326223)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14295867589) (lf 8265105220901695832128) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 7969903249436533407766) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 12148056227) (lf 6715425585324827770924) (lf 12148056227) (lf 12148056227)) (node (lf 121510062301381) (lf 9150548947436481200212) (lf 121510062301381) (lf 121510062301381)) (lf 1071986469458493610) (lf 3506545))) (node (node (node (lf 13221666949) (lf 1053944574500093976) (lf 13221666949) (lf 13221666949)) (node (lf 12550824099) (lf 8855301945472603127860) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 7674566185375712411656) (lf 135804653068439) (lf 135804653068439)) (lf 2023639)) (node (node (lf 117110136283269) (lf 8633895967397272535068) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 8486421108292781178934) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 6125057699778824273932) (lf 15101305045) (lf 15101305045)) (lf 3211553)) (node (node (lf 121506572181645) (lf 128655343566906) (lf 121506572181645) (lf 121506572181645)) (node (lf 15436792007) (lf 981896874993221704) (lf 15436792007) (lf 15436792007)) (node (lf 61029942616135) (lf 7674638258362913259556) (lf 61029942616135) (lf 61029942616135)) (lf 3293521)) (node (node (lf 126456052375714) (lf 8043600165833586163756) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (lf 1941709) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 136347495497752) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307581975) (lf 8855355988668131672116) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 6494019600652427411464) (lf 66526426882121) (lf 66526426882121)) (lf 1007725)) (node (node (lf 12215050386) (lf 1053928081825792028) (lf 12215050386) (lf 12215050386)) (node (lf 4362592289) (lf 9150593966940080570422) (lf 4362592289) (lf 4362592289)) (node (lf 14967070935) (lf 7231817312605183361044) (lf 14967070935) (lf 14967070935)) (lf 3375405)) (node (node (lf 1318945) (lf 15033172040) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 1053962166686400584) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 8560226092389193351210) (lf 135805726941383) (lf 135805726941383)) (lf 3473755)) (node (node (lf 33538393350187) (lf 9150449846254446313516) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 936836691275677728) (lf 6107619411) (lf 6107619411)) (lf 62129856716849) (lf 963856087935844376))) (node (node (node (lf 1319049) (lf 1053965465221333016) (lf 1319049) (lf 1319049)) (node (lf 3691421721) (lf 8486484157588052852788) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 7969930263337716285448) (lf 136904298930389) (lf 136904298930389)) (lf 3252619)) (node (node (lf 2214797321) (lf 123156845821996) (lf 2214797321) (lf 2214797321)) (node (lf 13624713411) (lf 1008911876090298432) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 7969714098252183502870) (lf 123709890896033) (lf 123709890896033)) (lf 3359035)) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (node (lf 119860459299010) (lf 9150539935839179931724) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712016103) (lf 8560262138778398425162) (lf 16712016103) (lf 16712016103)) (lf 3309929)) (node (node (lf 1062946280693858444) (lf 8855392013067104190508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237843) (lf 5460866824533992112136) (lf 121510599237843) (lf 121510599237843)) (lf 1085498367650955440) (lf 15704342552))))))
set_option maxRecDepth 524288 in
private def p24036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197414f43f78c460fda3a9c7ad0ea51ab63d686ac8f171eec3dc472f8f761cba35ac7bb0d691df63d3877c8df71e9c37d47758f66399a38ac7b30f151c4e38a87128deb1c5437a46e38e2a1b8a35dc7150d751dce3ba87728ec31dd43b047578eea1d5a3a5c7750e951cd63ba87348d731dd435c47878f3a1e1a3bdc79d0ef51cce3ce87328e531e74394478f8f8a1e823c0c7c50f011de63e287788e1f1c3c3c947698e1e1da23a0c70f0e811c6638787188ecf1d9c3c8477f8ece1dfa3b2c78f0ec91bf63c786fc8d871e3c36146c78f6a1b1a332c7c30cc91efe3e086648f731ee433247a58f7e1992308c7a50c211e863d0861082d3010c0b44e818536055410582c89cff174416981d89c2f011c70b4e2d812201147164e598cb63962704c6391c1139f618283388db31b640e34e7b8b7e19a20b4c1690099393627583651c99147e28f80209cf316d43344e778a261682739c20505c20862396c4fb02ed1c2671d87088e1b1d9c386471b84b61b52352c70f0e591a5612d892482d7016c35284eb02d61a5236dc6db0391124e2498da68d37011c73940778d3601da352c3ad00ed1a66021807700861a643d386a50e36034a73ac4fb08911c6e12a81b6862b0c5438d4e6b9c521a22340c04300b61a04735471d8d5e1c726e3c0431b8d38ce71980769c2f082470b472b8f6a1caa739c257036539c602180770d2a1ecc3448051000a386271cc0771c72035238fc0770d2a1a643d987a70d121c7c0278007065939360298e4d02d91c5e0aa80570e2d39be12f86d48e2f024412f8e48862b1ecc38b83149b8f08746e38e169cd70eb402182fb1cd539b60218e6b869e0cba34fc69f00ed39a602180ed01a939560768e549ccf1a5403b4e658dca0b9410e4e199c3206ba731c0f30da9398602180290099397e34686e89cbb03b410186d49c3b0b8410e46d5808638f43b386d5035a003c0028e1c9c7b010c34886a91c7938ce71981b08e171e3c3854e2180ee38840b646dd8ece1b7272dc42d01c11c9638787248d2f1a5c03b4e27853601dc713810c82d339340b441c58536071272cc3df099e125a72bc05903891c063dd87009cab010c0a6816901a638ec3604e538afe1942056ce53015202b44724e5390de02bc3f14dc58cca1ea43dd87b88d0f1a1c3a5475b8f761d6a3d5c7ad0f551a7634e80768e8b1eec3a246d98db2371410c4e2580f20bca3dbc7b70cc900c601880548db701dc71286da9ca31ecc36c4e4f80660152368c7a70da13936360868d8f4e1a32725c0ed02d1392602280771c72036a37fc7c50dfd390e708821a9b4f18443328da70f411ef63de86649c6f1ed436d4e339c6e1b42366c17305e51a0e0238e428d031c9403b86830d3d19f636686d50cfa1a0434487231c65391e34c80769c6738cc0284e458f4e1c7a721c17f035d390617d841f066938fe0798e0e928326640e189408cff011407980770d2a1a6433e867f0d121a9471ec04d0006034a71ace3500ed38ee3d386a49c731a9471bc7a70d3138d634d8dbf01a51bb634086ec9c67001c19746a38f661a8a718c045005203b4707c04d00ee383c34446b18f1e1ac2717c3110a711a8635086cc9c5b054c0694e2b8f661b32357c7b50d5d38a63d9871a9c4f1abc712c7b50d2d05ae33e86bd02d5388e0b480771c43383c35e4e1f8126037a353c6a70f1e1b4a70ec0d3009a1afe35186a18f661a22058c16901621afc3da86a09c371a0436a47838f761e0a70cc6d500ee1a0434e4e1782fe06b270ac09b0241384e10c8e1180ee1b94707c7b30d2938360c081b68f3706040dc46858d0a1e6a705c019003e06a26eec471079215e46ee4e0988f6194a703c18b031a187a343c6870f61381631485770c99380e08581329c0318bc19584209bff08c41274dfd8c76194a6fdc185004137e6277862307b61dbc3a383f89bef08cc1274df589da37ce3a287bb0ed937c625d86689bdf0f4c2fe46b78d6e1d1e3d687469bdb18d433a4deb8142187a6f4c7430eb31f143ac4de782e6142a3d1c6110eba1eb43d14de588421d0c3a7c7c50e9d378e15582ad047e074a378c7ad0de137860c881d29bbf18cc22e80d108450e862da84bb06f60e826eec64d09da1eac3d6876e9bb714cc33384109bb3188c22983db07ed375e00a801d064d37561578dd38306074a6e8c2d30555373e21e843501493736182837e9b970c141c3435186a231fc1a68c7686a3370c640835118e9372610d8dc78d9a37163d986e48e0f1ecc3834dc386c60d2c63c4dc18676190c19c4dbf8f1e1a9a0c3c233049906160c281870c3d36f604c83f2874f13041d34dbb8c6e19523b1c7b30ec536e604980c29b6f13041d5444b8c6a194a222c44b0c2a111227fc4ff0cd113de27b86689b670bfc6d94db585fa0cea6d9c39706fd36c61f583ed0c3a09346d7c1a7033e00826d6c5c31b5713243344da98cb60dc42d384950cca1d646d3c7c50f6d36960c481d09b47196c2d383710b191b8633286e10f3a1efa6d0c5c31b3f13043344d9d8cb60dc424d4d9b8ac6363a6ccc0a3023527fe58d82bd13fd365e1f283e7004136562d489989b2716b46c8c2170bd5363e0c481be9b1b196c26783df0929362e2d58392963f2c7c22d845f15fd2c7e57e8471163d36265928b3308b22c12326c6210c99361e1e283c91719) (q (ReplayFast.packedGroup 6 0x3027ebc4a91b993f560ac80da9fa70a244904fd1864a00f429c4fcf82ea0f442834ecf828a3b3c04a81209f9b187c7cfc5931e2b0c341c0455989ba371c75784791e2a3e7c70f826507c2110c2088db50ab2187a382c7050ec2125a402c7870ebd1f5e402805f0fad3f2e2e98fc98c7a19ca7e3c6290c993f162d783929f870f847e0c6470c3d3efe26185069f7b190416a86769f770fa42568f3108993ee61bd83a89e5314d429980411e513ede39a87909f6b171c2878588807700ec0364fb38f163ec630583f89f2b02ac7ca4e7b898a39ea6d3c6310a1e369a7d7c44f08953bc631a8ef09f5b0f142f14fab8bae19ca657cfab195e0e2c6554fab871a0e3c68a4fa9878e370a7d3cf6309dd3e967918f429f4711fc2254fa188fa3c827cfc3e109ba18fc22346118c221d2c1fb4f9d898a39e27cdc61b04993c5625f84791e2904d633286bb02693e662348f9787ba0fe27cac3db08ae0fe23a6c6f50e993e4e1f184b29f230094026454b8a96187a7c7c7a51f1b1a142f14edd876a3b727c5c5110c3d1bfe32e82b70dfd3e263d28f878d0a179a7c2c3e909651a1e34383f89e073c0c3de4f839e460fda7c0c5d10bf932f60958cbc9eff06240dc4f7d8d7e034a7bdcdb508911bfe2d481c30dfd063e0c781910c3d3de66c6845b099e1d6c3b684ee8123024471c4f7787020e1c25d8f3a9eeb016c1db87749ee70a9408c4f7183de060c0e84f6f803a3d746cb80c29edb0fa47844f6b871a0e2c64a4ec99d920cb207acc9d01ea32127b4c08700f2326a76cc3af069e3b64199430988560c2433985590675345e1b2835b1a2d3d9e01e80c69ecb158c0df4f638ee61efa7b0c08f0122321a619c0a1024130b66198587185938e60228e389ebf01040104f5d8a363d6e322861e838f08040be81dd038d3d662ef821c9eaf026c0734f5588560cfa7a9c2a505b13d4615281d09e9f04f43344f4d85a208e41544f4b899201ac0a44f4985e63d1e044850a9e8b130c7974df988a237e27a1c3db08a20fe27a0c4bf0cd13cfe25f84109e7b18ec7784f3b87d212ba065c09502310316065801501891ad635a876c9e73068c1264f3786220fda79ac3e308213cce25e8ef69e630c1419d4f2f8b8219a2796c5b90c013cae3d286850bd53ca617f83269e4f160432b4f258c3614e2791c74b0f7d3c8631c86529e3f08cc1284f1d863e105a78dc7b70f02163278cc7a50f0e163a78bc6190a6a14cc0208301064d3c561f084129e270c7c29c4f11839e0aba381c7470e053c3e289859a9e1b12ec1bd84ac9e171db42764f09822a12ba783c51700413c163ae8f038e8e0fe2780c4bb1cf53bfe05d84169d7f145c75f4efd87c612b277dc4b70cd13be62608e789def16e43344ef58bae16443344ef384420bca778c5810ca137166e2864c9ddf08cc1544eed8f561e12775c21502be0bc2774c5b70cd13b9e1ee849a9dcb18fc33d4723808e1c8c7228e1b1c8e002c0d74ee380b60ee43ba4ee1897612ca76fc29b059d3b7617d83551db70cbc76cce6b00a13b5e21a8ec5094e05c42704ed5840a0b841644ed38a32166a768c20505c21a7438682c89d9f130c0a44ecd80560d24765c32f1d9339ac0274ec781360462762c4a71b313b0e31f86749d8309640694ebf8a2a008273bc5b31ced3af608c811d014612b228fc5210a3d157e2ac855f0c3d3aee26386689d730c24183861e9d6f1c941964e2780b2082c71346db80b2082c14d86da9d6b0c0c19346a182f6398435081ac9d6708c41264eb1899239ea757c63f09ba19da756c5b50b413aae2da8daa9d53096c70b4ea78a2614ca752c6fd0d913a8e246810e9d4313143344e9f853605540864e9d8186032c04b824c9d3716ec3344e998126039a74bc53d06751bfe37f829c9d2b06bc009832e9d270bf419c4e918d4e06c2747c43d067d39067208e169d1b096c7164e8b887a0ce22f9c5f30cd11bfe37f87b69d130bf421583389d0f0bf41934e858eea1a7c344872500a2001c1964dc9840615042ee8dc9035d3a0e20f80da9cdb0bf41a04e698d1a0142733c4c30cd1397617b832e9c9b18fc3394e418da61bf414847578eae1842719c6a31c5938c614c82db05b1387634680528db301640ee817d0db10c0e18183010c3d386602686bf1c59371e31f84dd0ce5370e3df877309d9362e29686688e6b1cd43df4d8987ba0c4c1fb427981da38b2138c2710c2e09e214ac64b05291f160218e4c8db3080436c47c3808e38623e0c0471c651a061da86808f77080c6e3467d809219f23dcc14d1c61071602c81c48f6b081470e4717841e1c5a3d9c3b71c810d462b883508f5b2c7c6c447a7829a39a23d0c14d1cb91e761d78e6c8f270d946e1405180860142026c0430099013e021804e80a7010c029458d8cb216322c7c6590b1d162e32c858a8b1319642c444998cb6126224ac65b0929043602b810c835b011c0d641c780b2071a087c057021d0cc60248330865f0124197437580b60dd2196c04906590cd602483348667012419941b3808e06ca0d7c047035d06c602381b081b7011406d40d5808a035206bc04501ad036602280d881a70114069437380b60dca3c8c3c71b150926312824887fb188c1fe43fb8c460fea1fcc62307f1072602c81c886ef016c1bb429d8cba0a7224dc65b0935125e32d8496853f) (ReplayFast.packedGroup 6 0x289286dc2851455435e32c8a3f147216942338f1b0f163c642e285c70f5214343038a3b217f193431e90d6a0eb2a5445d85a51e323c6c286850f0b8a2a3c773c63d0ade19ec16b81b6916f367c86c88b7213243646cf88b720f243646cf88b706de42fc14580af165e2ca423383dd07f21d0c3ac8ee7021241d416b90a8a0eb072c7f79074a0ef0a2c83b50c78ce632f41c385110616431a85fcd9f116e436484390a785ae429a45bd0d906de2a2451e8a93116e059485f863f070e3f7411c907ca08f18fc8438673054a0a847ee9046a1b30b4c84348bb91760afc52050d78ae2159a122c7850e8e09141fc50d59dce04b41fc5079a0f22352869c57f0a2218da811c57f204543461e48f62a19f1e0c3cb85e2a19b143c78c45f39be217ca31bc6370acd432e4aa827d126d4326185801d0c7211347ee823901bd17ce1c3830b061a17ca85dd08d08a629ca3c9c3ed0c3d0d461a88792a173024c13b43999be20e1c18682ff21760e622f9c635218d0e6685c8df1070e0bfc186830b0a6614e40f985f3073217f486386170cda0aaa2f9c5f30755431e30f82a10ced2b2e13e8acaa18b19dc861c6170555430613e8ad2a17f2a045448a931ef229da85ec28b133542ee0f78538a17337c41c3801d02351dae3ac876aa16f087c0ff45478656151a85ac1830a7142ce22880af02ca40cc7a150b1889e194a857c27d15b942b6232845116b142ae14088bca1530a2c83a50a79672429613e8ae4a14722e415f8a3ea1430c8c0d28538a133426458c509f966e2b8e13e8ae2a13b18843118a6e91a30b0c15d88d09e33196478c509b82ca3d8a84cc28b175d232e232846716e522ae4558a2d057222b2458c8b105860aec46548b191620afc5195097889e110c8405095969e11645cd509388ca114457e50919176423e14288a8a11b11942288a46a1170884176413382ca13cc35a8132a11306240ec50878cf219dc31e8cbca10b076400d8118a10718d433b508188ca119c2288b5ca0ff28f4549907d850a28a283dc2b505860aec4615079851623aa83bcb3920eb0a04551507388ce114453d48ab857e0acc4554f1b8cb23c6a832c3db1b4d416e233846910553b3e2618ece861310bc1844e2782aa389a36dc1550db53b7e1058ede9cc7080c731501d8782416a701c2b91c05404e1aa90129af340746bc4fdf82ae3f7a7e9c28f1fa53ee625d8fb89d83056476041c5841607123d9c0490f6540fe25e90729f6b12e48324373875a0dca2acc63f0ab13db62d28fb49e1f12f47b64de18b663c3a6abc54d207d354e2ca8de098c3355c6a9834918c13c261c18381003e0c2c78481d68cfb151433e5073822a12c2838c667022a41be257861d055d41b60e9801f070141ae1e384eca0d3185c15450678c9a1eac3984fbf82e63efa832c115209d418e30b8dd0a0c308e4139505f8afe401a38fc71f00020034764505d8eea00341964edb8a2616cc29a4e7384660aaa697c1dd1ce532f62cb85d68cfb3b6c33e44438c7e0fa426f8442996b137c79d4817856a0acc40b4c21996a32f46974c1999b230c40758c2081fb03f460c505b869e35b282cc6450a22159a82bc9670ae6258280ac85f0ae621621a8d01506a1415615781ef1ba9414e8298a2f051a210a829c28b20370a3c40c4793a02a32043c98c82a02b406c80a44a78146129a353c6a701b141460bd820f0359413e1f184aea09b187c181904b8a3a00821b9c2f907160dca824c5510675411e2cb8f76a08b06240e94257841e095c3e0504381fe0132820c553037940fe3098619207b381c0dc4cdd984203cc66e503b88ae11742318ba8a07313240a45037898a105a81ac3dd07ed40ce3a2876d09e53d8e7b184f2a06312a408d502f829a38e2816c1a90a7140ae12a8f52a0530fcc30f4cb5825e049465a4d6d9ada0d6c1b08d769adb35a41b38d6c987f186420b4c3d987630fc1a18c3ca04f0d0c6175013869a404a812c25f0f41408e2888532a043187430b844ca03f080c3ba8e390d12000c0264d799af235ac1b48d6c9af30d7c1b08d78a03b0d241aa83531ae5406e1a9834f06aa360280cc17f0f851a0e10486828dcf1b1c37350178b7a19a269ac6350ca931f663e838f182934ce699834f1a69405680a836506ce35e280acd7506d235da809c34718dd40462888534a01f186430984489cdf160c28885388adb083c73745698ada184c2b44d2b829a3212659ccb31a5604ac65c4cb3825e04946594f1d8d46034a60ec3e1098a3c7260dc37b0b3502460a98090980b301460e8bff024e306a602d00f180a04ac61a500f825e04946014edb8026001476d500d8b7214ca805c5bb1d414026241844aa00f18d432850058c721942801c3db07ed3b3617b8ecca00303dc6124fff81de30627fecc2501d6307266cc0ff01f603cc66c41b383661a9c06d4ffb8c7619427fcc6f10edd3fde25e86688dff188c37f4ff58b82068c792cf2504993806288856a8eaf18bc3ab8e009fe70f6c70084ed0e9e1daa7f8c68f0e420d3c1968007009d3b560a78ed48e3703cc38d467d8cfa06ba7f7c1d904720aaa7f6c4bd02913fae0bd8211035d3fa61e58e699cd21cf27f3c03500a93f962ab879a9c47053c16f8e229fc7190433a44a7894e04827f0ce07036d3f7e248810e9fbb0fac7edc30d0c3d3f6604b8017046a))) (q (ReplayFast.packedGroup 6 0x2cbc77290aea17b16ac2d689f2a16b408c855c6351f553de686c8f78a14739ec1c1509985760b044ed503385860b0445349d78582275a0c8d03303220e0a84bc13905dd2c1e58382a893bf0aec16089dea123191428e861e8ad315a45994b2d84fa2cb2847c4c71ded421e82282a8a0ff26bc15e8a38a0fb0af4767507783a60aba83ac28b05020a344164dc58c4237120c8d00b032141c630d82a8a0d316e4288857d0a65411e12381eca067064425c8ef69f8f190c30f48ad89720f8c020803d082d0fee7e381d2861b08e4158419187f60c340c88382861b16e4186489f8ae2401a37ac6f5113e0af4456502d85760b0c16088a2832316ec0c84fdb85022aea3d1c7a314793f1e28b90b49f4b0f7459149c1850227024dfc281137d3e0e15e87be861b0c341c343fb8b720fea784c6671e1241c27bcc2d316353cde822827287f737c41fd4f238c2a19da78cc281136d22fe13e88be9e0f14ec29a83231e0d3bfe1408ac69dcf11c45224ecf82ce3d8a6d5c62315462a742d48fa4975716048024b238c463e0a58bc22505e52c1e8229060957318d433943fb87f60c341c049d184fa2c3a4dec281157123a614089bc91a7185c32848c986163f6a460c28113750c3600f8019061922c62d485a7134d1bd616282bf13451bce15d82c113a1199630a84ae8c0f1aec09b430d861a0bfc81643fb87f6181c11181fb00fa160430046078c0e3b94773866514de1ae65918b1c8ccb22f445b460787f62c6c7728ee70c0e41fc85490a68c0f3fdc77d8ee71dca181c33288d9215622b2332cff71df6181c772909105162302303c65907f63b9c31181910c0e19a425182af0452186c1c082ff0a72065448680af0586092437a86650b4e251a303c6591dca188c59882bf0cd2128c15782290c360e0417f82230a7207ec0ca805d0c0e02bc12486f30dea1ae433281370b4e05944b64607857e19643118607151a29845288165212e169c6d54607850a24222b4c27d15bd1286145899287f707040c88ff706de3bec7e584a11dce19a425183fb0ad24264535456991623bfc312856905162eaa2b4cb171d9e2c1a1fdd0c507f615a48538a928ad33b941fd90770de10fee3118ee51f96072c0e08b3106de23242b483fb0c0e238a1fdc3fb0b4e2c3c45dc27d158915a645d856914c123267e58ee503820dbc78c8f230516232447488d29e47423c4564f199dca07041b78f1907f6169c1458f1b85022a6278ccee503960704598836f1e1615a415f890c9e1728c41428a1c97572dfc7678baa9dff42745298ecf14d10ff681983fc951f0a2c4a948e98c463b3c15d88948c0f236447482bb1d9d0fee31182c3015e3c6430683fa8ad3169c3118ecf1e362a3c30385c50afa06dc2b44a8f8b4e188c7678f1b0b8a181c2be90588c0f196431187bf0e963c643068a8f150e119c79b86069ddb0fc408b84ae9dcf0b4c33486770946418a250c635210619a433982a109423f32772c2d70c8219da767c5a7219938be79183fc9b570f0c7b14b3584723d72598c305070106460c88669073a088c0fd4b2384fa2b3a460c27d11812c6e834867695cf18fc30f4a3b9b2e104420982ff016a00823d5cf6d1dda189a303c6210cb23c643de850d0c0e1eac29985710c9923b685e8b3891af05943f148d1898a0c8477f46f1a0fa28f21fdc6590c461ef478c86f10e8e14341fd48cf82e63b3a466c75b1e152116145828d108922f61458281153522e61f58020832336ac0c848b794660a1450f48a9a1ba28e2122c2d704891e8e1478826848b190433d4191848a06423c4c63d0add06460ec8191030614e42f9c39b0cd10e660ec801f070d09166f883990be60912313c5731f8d183e13a809b023509161b790d91b3e22dc32c87890c4a183c16182bb11a222c446c88cf07ba0914454867b1dca189c320863d119a22f44698d8d0456143c3d148a985ae42aa122c4670cc607041b785c5048a1632307c7890c4a22dc86c81cb1b9607041b7860f115222e42d28f1b1e3217142e3850d1dce0a2c58b48b9a1b20a2c58d48a99762169478d8f190b8a171c2868ee71755183e3c48625116e43640e58dcb03820dbc454860f1172169478d8f190b8a171c2868ee70516234a45cd0d90516235a307c7890c4a22dc32c81c106de02bc30787891152367c14580af21b20dbc5988b2b08ce0f741fc87430eb236348238b22916b0a0455248a98f12189445b81cb1b9607041b788a911da169478d8f190b8a171c2868ee711d122a61b781c11b96072c86c88b70f1218944548659015e22d4307c5a50f7a3c6437887470a1a18341fdc60f04920fec0ca8e2e916b421c16b88b384fa2b9a454cb3b0b4a3c6c78c85c50b8e14347738b348f1322dc86c81cb1b9607041b7909d20ea1e2453688b10b4a3c6c78c85c50b8e14347738a688f13367c86c81cb1b9607041b788b321461e2445688a90c82423a454d0d9115a22a433d82d7211d22a665e83870a220c2c30f8285047222a23c4c663057e28e451b84670f123db42c6858f147617142868ee68f130f743c287890e8e1d8486a48b38cb2367c6e581c106de3de445c88b30b4a119c78d878b1e3217142e387a90a1a181c85f88b49ef30dbc0e08dcb21b2367c86b90c70c7e190431e90dd02ca3de42d28f1b0b8e0a145134f7995063de453c50dd850a) (q (ReplayFast.packedGroup 6 0x429e4d682bd146d421e4d582bd146941d65468a25050e208a3d6c1090f5920ae7918a8d14f61174415484d898e3bdc09c8b371d622c1c843907515262a145288a9514c2213453d5075a14e2b948578a131b8a3e947e28ae320ea3772857c65b0cb22a02853c62d0c56288259bc615166e2c62851c4ed0ed6126284bc62d1b89421e4548a8ca0eb41d454284cf14f541d683a84cf122d41d640f828f1469418e54084cf14ed411e2448410a06708cc05e824e9f9b3f3440c845d148d3f362398459103d2b8e5218a4715c629227d8cfb110513f164d882bd14793ec61438a2a9e473c8c411846314e53e964d982bd147d3c8e23a845b103d3b3e1e38a1695cb247c2bc890e917f2a442bc8a4c9073292c2bc8a8a872f16bc52e4139898e04e41cb852787c604547e684b2872f04e4192831d098e0e5c31a86690a5622fc572439782720c9418e8b210a4e20e409c831d063e131c77b832509122a941cb82d31d9e425c585caa305551eb62668244872f1eb41cb452782720c7419284c70cd2149c58583e115462b9a585caa516153b3e26384130c2a36ee2708b18907304e42638839177f19a42959006907304e4192831d10722c861f0863f15cb2b2c5534ad188ea116c238885290732a9441c4aa7954600840889076954b06440888aa490eb21d4231847716a921d642b845f10e92a960708bc88e6b1cd45dd4aa3847e09040104139827204540c88bad10c321843f7827f1249218613e82890fd504e62638b0702720f8438884171066218426381390e222a8a09cc4e1027120ce1699097175904e62638ef71b762c1c09c824510722182122d063163104e62638833082e02ec05a8b0701be04e431f844d1596008475c82a30ced04e62638833082e04e47588411089e2c1c1228ef715460e5c54ec2d305dd0e5e83a839715392a8e583883985b641d413e82891071218683a8397154d20d61e48d9290672c1c12284c71dee0f6430a83e116323ac450988350ca6113c2018147021220cc54e827f0fdd20ce31282bb04fa0a24419865b0f6e1d6472c849b10ee0dc443048359d62185458c83e107b22c1c12286251546277c41a8ad095472c1c30a8b1920e9051e0a18079028d2a7654f8a99153a2a945518ae3878e211a569c65b0cb22efa568cadb15a62b145728aa1899e36a2426c3c9108f0dc450b483584fa0e5e13f884c848b091408a8191175a211c41a8289154109161cb84c7048a2b8c2088417016a396c5e48eb1164213343128ad104fe1fea590c2c1142211ec2704ad195ba2b5456f8abd08f636a41ef8ad095c72cdc122c397098e2c841228ecf21062b8a767cef7048a0b4c7674b21898e3bdc30a8b1916420e5c767c5691b772ae45f4d00717a315fc2eb484784fa09fc4234b3787c213821cbcb37022a06441cb4bad85a6378a59bc4c7166e0f842088417016a2f4459b83e117592f4672d8397179308e416b8641210e09ea59bc4e1166e2eb61cb82458472091416b864116c30aa46a9861e966f185458c8b210dc5275e15d89d696430b5c7914b1985a619da585c39715c7220c13f8ade872f0a041cb4acb847e145c30f47358c4a2f145c68a1116d60dc416083c50e6a3f1250bc4cf119a3632509ca130b4e16a42d289f4941f0f1c1e18b60941311cc7674a03878e428a4f3cbc90b52169450b49db93b6169c2d489f693b728542d78b9491d715fc6dd42f182de0bc2472ca090b5e2e1245fc615080219523ccc2d120c11cde288833a8e6316942d48a0e8e230f8423d84108dc70a041458aa08d7706d41fec3390ad50e6e0c281a8872f0a3441a419184720b5c155413784720b5c15441338266064409b82ff0dc642bc1c081911ef20bfc188839b072e0c8c39887110d7616b445389e713b602bc1e4846502ca0ff2388c1911ef240cc31286bb070e3bb40648737015e1e6458083c90e211e66057862504fa1e647728ab28f330f242328bd121351cde45388df11aa00841e48465042e08fc28b828b11d618d455c861f0b8a0f642f383f70e8e1e62398cb191dca2b2a388c46517a238ba371c13705fe3ac41c046078cb63e9209bc13303220dbc5f490331ef242bc8538b31142604dc35d88bf015e1b8c3038b3916161cc43a383811e8643245904607815e2cc41b7860713e628541e390b3140643241c0460782ca085c13e860721063b941638ac105ce42f439787108c0f2e5485f805f0c0e1cda371c0af0c4a119c1458fb116151aee59b8ee515c504de5099033175a27f45bd88e5163242f402f8165042e1cdc35d86e3208e04da853cf790b7e42d42df90c51672429c13e8ae504720fec15450c5a1522c1e11c82d70c822c1a585c9db217a2c2a85fca15172a42f61e3805f07293ec639887330e8e3ec43d250a387862dc25f4cbe9097a045425786190c3a375429c85bf1e112fa675883829653196c5048b29170a085c1e38be897932f242d68a14a0f308e431d8b06a09b008411f904c917f3de446a8ee5117d04ce0c890a3215e04cc7e6c31f05fe0e02099c1911ef23ed481984b907c612bc08484170822029c22790bd1f9a41e45478bc916722e541e381329f9b18d48418ab905463f3285ec4b907c610442278417014e06447bc8fb5206612bc08485bf216a41e45478bc9167204cc1e48b72a15f3de48574a13a17a2e4c2d78a12a15f) (ReplayFast.packedGroup 6 0x85c1c247afa1b628fa3d6c4cd09d91e962e286728f0706444544569832215a239ac5110a6d1cbe5e48a21026d1b8e0c886e2893729645258a7d15120c4c1ee8371206a37a424d46639d62198c1cb81070f062c1c83a872f14c229445378a8515260f7440f472f8cc63ac40838b0720ea1e0c397873514460a1c4104735872e1cd43d28a1b050e20623d2c3dd0f4a0dc448e47358e6a287224dc4950f5a126a39ac28710351cbe3318107160e287c143881c8cc72c1c75881070f5e1cbc39a86630582209c5058a1513ee27ac414c3dd06e211943d2c31307861e92413c2c1137e119c160866311820a041ee89b91386207e18983c306e21e961fb879187261ccc3a44735820e1ebc39786250e6a276c569878b0f7e1db43a5879116c62b6c5c4846506260f0c6ec84ed1766133431f8b1916591e464ed86250f7e1d8408383dd0f22209c09c881f1196119431f8da9099a2c643d2482787ba18943038313156e2dcc6d48d9d099a042412287a584fa2c123c8c3dd13b618943c5876d172a2d1456284650456181c6d38311172241a431e8b971b0e13b42668b1913a11cd631284670e6a1e4447288cd0eda1ea41408467155e0f0c70284ed15ae133431e828b16322a7a3c8c73513fa0f7432d84670c4a181c3df828106261d845598d9d1b520424266824505162a5a39acfdb13fa196c23386250f7e1e943c582810c0e1dcc34287a913762aa41888e05157e18f48348ac3079215e46c984ed104e2a62397c9c1144a27c4312872f171a2dac3c88bbb178620a41898da90e6a13347e5472f944a27c439747af820e23a43d74827899a2c623d7c107116227b44138b5316fe0f0c3d7847310e51ebe5d1862510561efc3b08b7f175e0dc46c68b9f0c7e2b3c3b984ed099a2c643d7482793da20ac4de88270c4a1e2c3d487bf0ee60a0455583c31c0a13b456484cd0c7a2c6442349fd850227f42d785a7138527f656085a91375270616089c114211cbe39786250f7e1d2c1408abd1562362456a48e9858223a450049ed93da16bc2d389fc93db2dec2d489ec91633bfc5d447b194a629145328a6b0f62299a1cbc8b1072e26c224bc3dd092d291e5c68791177636745e14a2b87ba36721fdc3fb03a6289e00b801f064d1e667a690450c821e62466c7450f16196c3058659119a0fda512c65b0cb22ee2510c64105ae08e47728fe31aa6138421b861e943314447ad48e591ca169c2d489ee93e328642d385a913e128665c585af1419267e28b8515154d23365c2831316bd22fe26f8f0e909b0c6c29c484785162a6a412c8250a4d20e6233846b08de215a415c65b0cb22e82414cad30c4a2b7c5088bc10f222f0c11582c11b4d209e238828115552096234846d16d5207e56f8465156d1cbe14084670e5d204e30d851720ed1ebe13e8b1c8f232eec1ee8ba88f071e0c5288a8d08ca29ba3c1c78320b63b9a3c1ca4b08d6299a397cac708d62ac2356c28b0fdd149e441885f08ca21ca1cac579100107a655182a8827304e48408ad110e640ec5cf4139872a07a409c439597322ea422f8b4a870b2e9c5d285a50bd507a622a846b16a904e65b584531769041e2638139177e041a09cd033020e0c9418e8b21020e0c7c26385271dee0f5c509831d070a0c4409c86ad091219a429581e9119a0b8c6bd8d81072a2a4c530837115090e561ca88cc8d5b29f45398a5915122a345458a4b10720dc4315845f078a419c1c94527898e149a1cac8bf0af22b8a171c3c70792290a0f4c1e908e2116453d41e994a2116c5234107a06607a475884c71dee0f5c5098711154a18d409c82e307c63ed408a8411082e2b2c26684b3175a3a6422780a706de2cc46f1867121a606fc409881f0f5e0f1c276876d0ede1cbc3c186ad0f220e5402e814502be02144148825020e034453b8f6d14e9041e0838d191a46342468783bd0692081c33e4825904e3db4412482994523db451347af94aa290c40d8a1d14b60f2406887ae903f284c53c8a5f152220a45278a2b147e3e9432c80d1078620aa409c3d714e629645458a251046292c54380d1078a1ebe1958d1885c7131c0f48711154a3ac477b813907060b8c4198fcd103e204c3d748338c6a36ea40fd0af07ae284c466884d078e207c42390af1066133c50b84ed06e21dbc3a99062919b29e452f8a831522293c1b883c3142d204e09c81e91d62131c77b8711154a0e0c17190af07ae284c31a83e7166e038c3298403028e0424409884d078e211c466881f94e229dc40f8a35210e291c1b88bf3141123364668833946e292441090a71065233672c84cf1199211e5148a23108e2882426ca551486206c50e8a3121660f24419c0d110572f5c504481394f2297c5418a91149e133c3d8c3710786428a171c3d7098e29f45398a5915122a2c512882314960dc406883c51a3a0b8c3d7c0e3016a105a171c3e507ce0e140718d1c83d340cc26381e907c63ed426f904683d3131c77b8139160e3ac441583e10822105c2279075106624840f48fb10af2414a0f4d0af14262134171862d1b8a07a485342e38c42287450c8a1b133e204c1e382bd141107a63268dc50f521ebc3d88fc50e5e1a143b990b3078e0dc42f584f3072a0b8c0f489a2909b28ac7d290969057131c09c882b109a411a831ca77104e28a483183df1bbd42ce4d382bd1461)))) (q (q (ReplayFast.packedGroup 6 0x1b8c50981070d722df44ff8371133e1edc3ac8d8d173a2b9c1ec8d9d02120644566828710e11ae62c686b913ba0a3c40746b98d72212c509858d08ce0f7432c86f18c4208cc45946b98b1a119c11986e31426267c11988cb0de11636083858d0d722eb4169878502123bbc5e28bc317762e3452381c106e21d7c3c38da31eda17144048bc08d731634083875d0f061ae456e887f05062cba35cc7830d722b5443d8283164d1d765128233142628445d48b330c460af43db87591056291a35cc38312da1fec47f83711322089c3c186b90eba2bfc1e283d71acd1d7614189308b1b16343c2898c8b1b16343c2899a8c231794276458f8c4611a483e458d9426041c3088799175a0b4c0848eef03821e142c789750f0a0b4c77781c1175a04244bf837107ba28ac3ae875f0ea61e1c7b6858d0b8a19d476186790c7a13344428ae11bbe2eda2c7cb9706e2163c5d888051455163e2c7858d0a1e17145e388098c7a19d23c2c86b200d1846083880911f6202430881070706089c41383d70f0a25a2413c217129120265098827119a20244148806919b18444138383044e284c1eb87f310521e1410b8842904f209c30848cb9b622b9a413ca13104e23e441488f6904f284c41348c18cb60dc41e38a1720fa252a413c4690c46196c4138959128e0f2483e482788d2188c32d8829078e41f44a2478586e20f1c6b34611820e18444be46f387d62b9a308ca130c222e5c4148b748c23284c30889f5105227a2378c3dd0c461bc44aa8983057a2a82378c65b161a209c5c0461194261bc4308885d10522192378c2330dc6041c2bf86f11a6a044437984828c2311a411986350c46196c50988c10c22171433984cd0f0a20ac24b47858ec21d6c3df876d057a13b41238b0c8c23143c311865b142618443c287bd0b120af41b88b0c8c2308cc30848c1971e20a45b648bd8c421ef4458846f10fd22ce15e88b29177190c30f83d907da0fac1fc8daf014e09423a3c217057a3e22308c7470c223e6245bc3eb0c3d22d66d8861e827704ec12748b38f7a22c63a388b090570424415460d97462c4c5bb89f90c420af430648b18c220fe2379c5110c86187c1f586f291532974526827d150121ae119824d049e3754296813b0cd120d6119882b9baa061a413c2bd099e059c7d346f3864e36bc29b46e38172069c1284611814e093a2b4c6510cae18e42414133848615a4099900684fb0c4c1e184651bea40d2099c66304fa04ca2f2c7730f3d09f62c0857f05a6175c6f641338cc6401c41584bd022a32d433181071d621e0c37186250afe04cc33082c105761bcc84c89b7139e274c4ec89cd212608ac1ed86330a1e0c4c3084133820e1b8c758882b1e6612f45098115196a189409989530cb2251c123884721262bec22c8b10848f0f1c1e18b028267041c37186631d6220ac79984bd07ae15fc2b88a13022a32d43c186250266179432c878b0f2e091c413827d108e11942288b5b1b22278a13ec3c7078609f455a482794261e2c3cb8827108e20d42f5821711f520d65ce845916a1209e1e383c316a1179641385e514062fdc85690948bcb2d0c5c98b7b08ca0f245fb4133820e1b8c3318eb110563ccc25e86690a5a15fc2b88a13022a32d43c18625089e04cc32c88470f161e5c12383c707862ad45b68b5b16a208ac83242478bca20d2099c3d7142618940998827099a25ec4b88a0317c6091c40f482b8cc63ac43c186e3020e20ac803460d969221ac1e18a0889330dc46ce84990c1a13342c485c5157120ae2b885810afe284c1eb882b05820aec3799099139e273441489d49057284c312882b0cb21e2c3cb88a9219625342f28a0f0bc6364c2e38a069153189432c87b70f02432c454894706e23db44a848a98cb21edc3c0878b0f2e17941b883c71eda364c48045e591f2085c6c985e50792171c5a0483584fa2b0a415c227104e196c5948bbc904f189484f895314261e2c3cb88271406364c481482793e620d45a147af86262c8a378c8130de11e5610b85e48dc7198c37182d31bda401c2c08bd08dc7198c80389d71d6227c431285710b0215fc4c7899112da1b8c32c878b0f2e3cac2f283c50b8e2d923c1c2d720f11de63bc87948de3375483b8a270a6d1b8e47f86b9842e253a331c1071d62198c25e81151e66284c2b4909d0d7229845378a8d136a2a4c54a83c70cb232d45d6907314820af442346b9820e198c08a8eb11e6615a484e8a13097a1ae465a8191175a22dc23386e3099a1bc432c87af1e160f1c42384ed210e1db41ed874507f2029c0a346e3822a12f425784b10c3a3c241fd46b98cc604545d68663022a1e0c2b4c663022a2eb431281071d62198c7998115097a1b8c4ed89df0ad232d40c886b9104e20ac59c8b0f164a19641e38451108d20ae7588663022a041c79986e313b6277c2b484bd0c4a32d40c886b9104e22ec1e3882b0cb2211c22890c0908f1e2c3b68115097a13b4266906f20da12c2415c663022a1b8c0c890a4826704cc258482791662cea40fc4ed0eda1d147d945698dc6198c08a856887f70fec15746e38cc6045425e8eb1020e32d477b81910dc622f4145881f05823c6240fc4671426189445a8f1b078e0a0485486591ec6057c0a189b7014e36aa371c663022a1b8a40dc3131bb10e165a589fb16f22c545d383c50af2) (q (ReplayFast.packedGroup 6 0x18485b43479af231c41a38c8292d3037419d844892af202c41249538c2a185c05249018a2a0c7429948ed8c36184c13a48e98d5e1a2a472c5610c3d22de0b782f290d7145c0ce8534818f00fc06347ab87d60c3a3d2c647116d1ab63d5886b0d5a1e92413c1a7104d233614387ee918308c47ae41eb838607aa45ec2b31341136626c8f3a91770c741f284168f27190c3c948b5916a353c66881e51a8122d645a81dd03ce333a45accc503c234f23aec1130eb922ce66e80fb01d630c2454c2ff0041221617f837e81ab0354004877490f7105c43ac61d049d212e07082768d73212c41286b890e3189484e486b8d5a2432434c5a10306207a425c2311f81211e6348d63069235921a3c34718ed209e6d7880f104d211632287819016187a2c5c7810b15210e17e880e906b2b4443a4833908a244a415c2771053027c30f48278166093a412c6470f2520867cd8534903f07442d0481381660082407c235046e0082405c23b101510ce21984290c3d1dbe1f4876e901708f401044759016214423a8b4a901711bc23388568a4f011c80f42e3904a149c1718ba88943128448c48098b4e20a2402c64707da08f430f47b792a215dc4a247b1923615dc487471f80921c7a3d6c03f064e031c11883028f57255c7e988028f4b3f4c3f4479992ae1e1e49c828310051e1614782850fd51e0e4308909121a0a0c3f44097812e026430f47778c46207a3b7c4bd09591ab614686ac894312844a7475f82fe1b6a3a5c3c30e951d761f884ae8eb316ac6e247538792283c59f474b862611946b747478cda187a398c3ef07011cbe3a5874688af1cc4397846d08ae2d72235c46b08ee21a23a5c74b10ee114c42d474b88da115c5ac4747973621bc2308b4e8e632e7c439846116a51cbe42f845310f11c4e68a8c29069e3442388c27f10051bc606f84488cc72bf454b80d1108518de08a84b28c4f23b4549460d8c2e194a301c1710a15151e2e385468827131c209458f8bc2390a2c6c6430a37187c278c51b2095126e8488020891f045415543198632105a211c4cd0f4910861f5851b1f8d0fee3ac8496872f13848414393898e1c421c2c3c71ec50ca6464838685cf007c1f94143898e04547c9413b9d720d02099c3c50725041e0838133027604540a182e7106a299a173c143027604cc083848f0cc612f477b8a6d022a204c0c88bad196a287c5198a631d6219a431983fb099a0b9c22c8a4485cf294c1e389a9042e0af453586590b52211c27686030ede1dc43a986850842364c2f383290ae214fc2e2863714d1050e09d84bd022a04cc0a1848f05ce32d485d8a4a85cf050c09d84bd091e3bdc0998a890e62196408a8bad196a41fc5398eb107b6296459183131495050e7588133070a123c4d8813b097a3bdc54885ad0c46045452e8191175a32d41e38a29147a3f1453b86690c66085c22883db07f6133440f84ed014e1dbc3bb81430ea61c4c0af842304b20b9a1c2ceb1091e04ec25e8115026632d484684bd1dee04545d68cb50cd20fec266849b070a269c4d989ab078e0f6c276876d0e8a0fdc18989a4870b0e5c32c8623097a045415e8385108e3e9c3a5815f0286029c7a18a79078e295224dca31147e28d41e383db09da1db43a283f7062628ba247c13b022a20d21fdc4bd022a3c2425843858cb216a47c1413b9d6204ea171c47316a504ee171813b1de2198a09dc2e31dee041c119813b0b720fea171c1070266284c1c28663215e0b8c5448a7d14b2299c54583dd0c46123c411849b093311b4525448f935e28e430683c514950b8e31a8a13091e2eb41698833163204246f684cd0b8a126417188a88933207452284730f610b8e24c82e309e2125c410846909da40143b885711f1913c63af875b0d0a1db42f38eeb09e112662c68a82891f42bc509848f14ba26c45358a91147a3f141e382170c461e2c79587470eda15c42e28d351572113c3d6448f870642bc509858f14ca28cc4d48a5314da085c1b883c7091e2fcc0448be6891f294c1e38371146626a410b82bd0f161edc7db860d1e5629143b687590f020d7424c848f09d9163e31a90af1426188c2c78a57135a2a0c51b83c70e8e171c7298a7e8b1f42bc509858f12220f7431183c7105228bc4d2860d857a1d1c6d485c5099a2ae22c7ca130b1b297c4148a4e870b18342c78a250b1a08cc5098107070a2ee45d28a0d165e0f7415e88bc870b163c512858d0c42284c083862713f62c5415e878b0f2e0e12313c58f130e163c4b6858d0b1e284c47f8a250c42189c4a746b987d636ba313c233057a1edc3ac882b1455163e2c7860d85a63bbc0e98183030d163e2c68a13020e163c4bd89891206254c1ee865b08ce1bc22c7c58d0c92284c08386590d721cbc306862104661b8c233858f13de2c244cf82bd050a1e2c3df8abb0f521d2c3138aa511762e0a2c7c8fd078e25342c787f88e5f1ae42c68a13020e1cbc4b4810711f6209c4a483c70cb2188415e8f2b0af2256a397c6b90b1a1cbc47c88f506e2119c1e38a17051e08cc371880b133e232a397c58d0eba251c142872f12511d762c686b9142620a43ae8843142620a42c682850e5e249a3aec46706e21eac1e386590c4208cc83e88c112a218fc28888b48d73163411986b916560a1456c813705ae2a943238f368d7319642c686210466) (ReplayFast.packedGroup 6 0x16c0408c911492134c39e8e47029e05440a6814b1926327c6428c8701362c3c5558b119cb63272587c5df16192c261348c8c89a70eb472289ff0836012402d8a491612327c0a884e9083e01dc6428765146e321c24884d296130eb417d8e45065e27fc20d8b09029e05340a58c93190a321c7ab8269191a1514586c67119452c26024805b075a08540af82e5147e2514651867105d52c1e3388c92949308041018207191e32345248ca2960b0d0c57ecfe719292bde172816c95c707746474ae180fe3da45ff8adb15bf00a402841f78302322c0c5c01f031a062c56f8189032a01fc0418081192207dc0c48c8f03ba327464d8c8909d6007c19c84350a1223fa56fc42f0671071e2c281c7191d2b762f083ce95b70d3c56cc07f17fd2b5e2cb8cbd07020e0c00f84a3202e074a569c1dd04352b4602c9018959f2b2c566ce4f17fd2b2e108834f0a052b260a88ac88e1f0ebc2e5c083193509b61368c8f0d061b5c38785cb0b0a161c64c84a91b9509b6152807f094e32240a68c85087a38547638f57093e09b40308a54959317742a082030f86016402b800b191e321c6e481af054a076c36b81d50e1e16142e547c38406011c3e1869d1c8605e40bf876703b6323c2e58f5103a216141509076939f14f42b18551191a32841018087193601fc5ff83671592273c64c4ac980b60eb473849cf80fe2ffc2b18c8d1cfa10f44e78c8493fb057c0a6814b190a321c81c89fc8efb28e464745cd8bbe081c29f83af0efa1e342e6477d8bbe14fc1a6877d0af52b163bf857a95870874560c2e519112afe072842d193a0d2c1a98c9b10db020c5ff48398bb6177464d8817811232422a5ce75089911de2a7854a80c301840a4447588ea31c41a78d6e88eb0d0c1a48c7e88e3196440b42e385c611d441c847708e221b255dc24d1bfe00f40614a2d90760adc15e8a2c885f10bc213861e886b10d421d8e069483290462080f319fd2906082900083cb29040f281dd1951290665281e11a0d236658e88d9015e290255ac4410c3d20ee15d82c1056a271a40bc65b0cba2bda40ac81710760aec40a4ab181fe03cc67d438f956233cc1c78c9a95630e441c58c98955f39a450d4aab875e13ac1a583ce94370e2c50d4aa98fd21fd405787d4954b0afc84d489991322a92553c3dd1e0a125244cc89902ce058c44a4899929e058444c4aa58ff61fbc0b287d49543028408c40f999b203e47fe4a9f869e0d0c6394a9d82ca380a54dc3e11f8d29761ee80ab07f11b7e6108a5c8b1707940f08cec83d707ac0e1858b0dbd2a662b883551ad9296e6598a5a95272a4c54c8c0703ba303254cc1e103ca311254bc4b709652a566168c268f6731442c38c5c8e3b1ecc38e8fde9527302c62181e718bd29d631e851914e92a462df8f06951b16fc2994a8b8a2228e42b74a89898a0c7c61f89c0950f145c0ce89c0950b137c7264a8389521382540cb4b015e23724cfc2d3133d29fe1538ec516c1267e4cf8a9c94fb15bc7f082630c3d29ee2158e7c94f312743344a77861612941c341eb856e07aa53ac5d50acd29ce2e081a3202129c62e081fe92af255c01049ab8ba615f42dc89ab0bf129be16a8a6d933e0bba535c37b207d151e2ba854694d3054c0a581571a011b9e0a9814b1849065e100817d0052077410c86e7032d29963338144948f291c730411b896e130c08d4a638cce07ea0f8c1f1044d298680183db1bc90ab62db81cf055a0aa430d80a1206216822f8c5f11979297e2df853a8cfb131c20b41b1841e06c2281c3bd0cf904be28180870a0904ae23f8654824b04bc0958125196d04be658812f1a51296e52d8c9694bb3274671812719d1296e673812719c12966014804e94af03bc07f8103186129560c781d094a70a9475e4a4d86a60d5467a4a498312154c0dc4a479cbe086214fc22f053d03e607c815f19b23ffa51fc2071c22274a36ccc9119161b646474a3d8a2215fc29a4a39831206da51bc09b01c128d61828340946708c401e824e94631c8c1978a2b801a004c3e149f98b6627e2514c5bd03f1288e1bd8ee0944312dc26d84ae943f12e465a4a1d899e13ba50dc3ad0799234e469824c942f08cc30f4a158c323c542594589a19e1622506c0411151282e26f876e9413381c0dd4a078aae36d2501c1a91bee07424ffc3b505f60cb24fec09b206127ee0ad8e8293f3144c2ce45fb8ba217ea4fac5d10b3927ce2058ef693e312e482747278e8a1c9a4f7c5ab1f6d27b610782c88b370dbc2cd49e9a02e041a4f1c5b30cd1277e1a48d7093bb12e433449db87d2137c226478f8cba08b43c746878d0e19324ecc41f1361275e2e88de093ab158c0dc49d3840e3d624e8c1551dbd273e12d8e62935b18e44d64637897a18da37ad02d0de9270e2e190a0938316fc78949bf8b6a3ee226cc4b709b11d7625e875c90d7170443549bd89723cd22acc4bf0ab126ee00f8f6e8927196c24949b7808a38d21d2c14f1da10e8e1d28667074526d61ad802b009d26ce369868f009a00140d749b181da3fc41a78dbf0f4e00440018ec88123015c0484989896e26224d7c03f1bae030a4d6c47d0ca926ae2e9857d011217ea4d4c03f064d269e11b824e8eb316e42fe45738ae61d624d0c3dd01560fe435b8e02933f0214176498989b6141a4c3c16509dd260e0ec81fc92f7))) (q (ReplayFast.packedGroup 6 0x17146f0419989a2006c0db84d10332328c1068c8f2112084c16b8c92841708f404d8269055506662688075003a005400d830d03b2323c100820b1922324c040808517fe32240dc853d0aa6156c2b181991942325c6458e0d04aa21141348b2f01fe028c64280071c32321a186c4d1003a005400d8aa3061a06e4359c55b11c90c3600e801515460a64268808d0036027c1f880a3190a0e1c6438c99061a14f42b18c9705561c74414430d837e0b5c7f7830c89a3023400e801500363234108820f040608246518c931922323c40b8c9b010a02046448bff13b20a6455182a5190e13440e990550446322c33885d70052327c33684e90d66027c1f88c85070e03b464c8e6111d23f7a359c53d00ea187c2af8477192e32841a78edd1fd232641c48f9e89a332341078c930422328c4148c8d0412323c1088ca30b2e32642c2820f192627641528c870532080c64880851912205c64d807500e2023400e84e909223f7c35986a50ed20ddc26882fb08360ce464b49d9991a080c648808117fe083c64980851912205c64d8209191e08446518075003a006c0ec81d10b2a087c16c823d104a19c458485d5193e027c1a08c8513b2325a584c66d0b2a187a53bc5931eed1f4e0228047161232123cec3b30e77022464d46a799123244076814d04aa0b9471e870d059617b40698dbf0d1e014c7308b81191632842a9879a8bdb03b40a6808d00063d845998168831b09a43388c9f0cda0ec40a884e909aa106c3dc818d0ab606fa2edc1590d1a01145958c8f0d1238a400480110eea083c1028c8d192202045ff8f7f0a7a158c3ce8c96885f26d464a8303009e0d3c1b38365192e328464e8d570aae10bc19e438f82b201140008007000600a40698c8b0d5638ec3cd87250a7a1e7464b856319460ecc1098e4686e7151419740d98bda165c53b866b031e07fc0e940d581aa0364650808301023244524807f19120c1464c805b05fa3254183801d19360e8c1c783ad0bb63274275835707961f4c39d87390e561dd41b9814d029612346428c871d1e10f40738b350241176e524807f19123d5458a85510aae328c64685df008e1dd473240d981aa0c1417e8c950106326c1d1838f06b2256206ac07f19120cec19c841b085610f464e8c8501b232342b18557194632840b585cb076603520b5c207036103560a6804509d6176c1b180d5079d036606c8083193601fc644816b040606c60408c9082d70cec29e8339083610f4642814d0362324c5688091191e05ac64340d980fe322419c843d190a053420d833b0a7a01d412d80d88363097c35381b09717328c64c830520912e160c781d8970707641c382991d452e061b08355192a325c2b18db495b32b646444b6d840e2db25bfcc951b6a325a5bec2dd040a291c16481db03ba323c14c8da496f70cfc64b4b798aae06e253dc3bd077e0ee464b8c9f14f632625bbcbff19260b841028e0d191600a452381db03ba323c0c48d9b1b1e074c64b853d0b2e3b7464c4b6d8bba08725b2c82506712d8e0c48c8f0302322c5b0c20d19460804648819913612cbe1348c8501e62cba5afc2670c3e0c0c04f8d9707e52aae12c8c8481b33a4406c477f9d720cea0d9c29b021d002e004800b03651a2e0a6814f0af732141348c92833301642b18c970092154c650819917fe020c03f80811936322464883af0bc208040ee8e43043605443778c9f0e822c545558c9c833305f42b18c970aa63284014835500a21a24345857b0d8e32440ee81988af7022464d857b075e0ecc64b8563194515ee0428c890112326c014853d00b215ec64b8ed908361dfc105820d1926328c2ad85610f7232145aac41f105319c464f47b984d2039c04e88288eff010c3dc8775190a052c0a78c87192609a47ab457b8112326c014855719420d9c028853d0d121a44715877f16aa32342b18557194632841b385db0af52d560be8209035d2d060448c9b075a0ebc1d88c99192e327c1828e8a936302045ff80851912022464d8b41191a26c45a481b8936302045ff808519122d0464689b1192e2d540dc49b1810a32240408bff01da053402c80430112326c1a789b1083e296464f86890d1a1dd4595820d161a324a5aac01f06752d261d683af0762326464b8c9f086a28d25a0c14d04121c6a59dc0ed01be3212253c20103ba291c7188e56873338a4351839904aa09a464280f301b10e666cd8d8f192e14f42a9833306aa32821bacc9d0ae21954082864b10050be638d8c8c82d70a94253816b193239f42548399087604842cc8dea82d72cec15284a7008a016c1d6869f0d4a05ac64e8e89085632547b5833905f20dd400f8b3f8b0a07620b5c045075a016c03b86c3054a03c4275816b02da048c16d8f73210a3d4c00a801d0a32211259dc0451e620cec7aa8c99003a32747b980f1024605aa59cc00f035d035639e87391c760352165c25505320b5c64982df05952cde14c8b3382460462597c355065e39ac0294b2d85be053c02c820b00ee388c38581231d020b24643829902312cae02c820b1c8d273e03983af075a0ec41d98c971932327c6518a35010a273c64848178406205a594c3bb077a2c3464f4b2786063d7a592ce61009a322c0118181005600841818c949643041458844d3960a134a58ac14d029632146438b13885a28da269c049075a) (q (ReplayFast.packedGroup 6 0x24464b8199011a2d54724410d838a328c0848c8d00ee32140a980570122325c02281990036072434b869d0e2e055c086872b0e1a106c20f841d191e0a6464f8c9d03b216142cb8c9905f60ddc24684e109f60b341708c888393024464b8077190a0ebc64d80831ed22ffc8128c88838b01dc6428109191a096c0488c97077a01dc64281530332015c0848c8d0a8a1f02084c091192e006c08481b704aa2ca403b8c8502a6015c0cc808d136e19fc0778ad8821301dc0848953003606dc11e8274821b024464b8077190a015c0a9808d0332392420e8c9d083e327c022869d0e1a1a5c35783a50592043464482db02461cb20abc091192e01dc642805702a602340cc8e49083a327420f8c9f008a1a7438686970d5e3a7c14d8e8102460e9416d872d1911036e03b825b190902460488077190a036c048825509a103c60158aaf079a32641c48fd681b7096c646409181e2326c436801d06720fb420d833b00ee321404681570856327c0ad80db1b7e03cc29e8077190a06644d98c8d0aca158c0508ca3190e0efc0484157803a0cec29e833907da370403b8199193a111c07a81571b7e1a3c4d98c8d0aae32841b4805281e3007419c8077190a071464f842b193a03c40e48bfe81e301fc06a80f11911072600e8339038a327c2158c9d00ee055c6df80f506ca1a3c02941c5803a0cec29e833907da106c03b8c85033202340ad83b11c92015c0058c87191a02842b241b3940e32820bfc051000a06b20abc077190a023420d842b01ea035a0aac0771555043e2b2833a8137097c0d640778136321c00e817f192e01dc0ab8e8b193d01de03b8c891ed2055465180851922177c1d9810f1926082c646809b190e015c0e287c280ef055465185670136321c0a581c5036632640aa8ca30416323402380570332023400e801b00ee1a74358876715a2173c6478585170507160bf8c97003a3a5a0bfc1b319320554651820b191a011c04d8c8700ae027c0cc801d0a8a0ef40e28c8902961a740bf8767095e16142e741b382aa328c1058c8d008e026c64380570332023400d83b90366325c2a281c51912052c03b869d02fe2b443588767193e323c7ef81f10b9d071603f8f6915b6140c5ff41b3803a0ce40aa8ca30772082c64680470136321c02b809d0332106c6e78c9f02ae124403b876509ad05fe02b87c11462095455f4155821e324c1058c8d008e026c6438057013e02740cc808d003a006c33686710c3e327c0ab815519320edc7ba849100ee1a7434f86e50d621d9470d86a51fbe135c14c841b02fe07646478ad11c2e14f412a85d705b2176416d8225043a32420bfc5850a320ddc1a082fb192d05562c984ae821f1a6c35882570136321c163820b191a027c04e801b036614f42af8c97021e0714647410f82aa0664046801d02fe0a6c5688683021e0ed4367848d193238dc1c38585039107162ea826e83671a6c35882570136321c0aa82c70416323404f809d011a007400d86d3038a32643af826f070e323c24681b2838b007412b84410136321c02b819902aa082c6468047013a027c369869d0dba1a6c38586b1058e023400d8bcb0b2a09bc647866b02fe0a6c71389d1038a187c36d810f058a098412e850d0b52124a2cac0470b0a19ac30f85950dd5110612b809b190e015c0cc815504163234023801d013a027c369869f0d4a1a6c35882c7011a006c64f8769193212447ef829b191e09bc2ca85850c3e0ddc17d8c9708820d023b4cc870ebe12be1c38381097612ba3afc0470b0a165c375c75f191d1b4e3698c9f07760edc64b8c99068229dc55a46d38da6325c1d78c9b0dd60ed464c46eb91ca0f4c2e883808da710f41a0469b84ae026c6438155041632340238057013e02740cc801d00ee1da464f869b075e0eb464b8c99087a157c51a469b803a027404f82570136321c0aa80570332082c646804700ee1da464f86eb0da60b1c00d8c9b1ed202246448c9105c208742ec869b192e0ed464c88e50a7a1a0c647859704dd23962eb88258b2619ac30f47698776325c34dc55f0675095e651809b190e05541058c8d008e015c0cc8769104a1a747238e1b1c8a095c20d8829192e151419a80130d3520a600e833a84af082c646809b190e015c0aa8825003a0d0464b854504ad209604e809b077e0ef41dc8c9f192e32646e78a348ed318f404f809d1f15159e04e809b003a0efc1de8c9f192e373c19c426f85560762105c09b190e015c04f809d0332134412a826f04d2187c64981550ace325c024830d0d661464651820b21120ef4647869d0e1a3a0416e82df19221c760428c888acf134404e809f04de187c06e801d0aba0d022b2c55d0aca187a268c01b036d07c614c8b3e833307c465181990baa1344186c01b037107c60cc84d100361714109820d040e324c6478c91061a06dc0dc8ed30b6216dc0f882d103a10c36268801b036e06641068c8f0b32081c6488213192617141868c9709a201d4038808d0036095411e826904d6187c64283f1037214f42b3871d01022ffa38ec0f31d9a034c64a8dbf1b6614bc3478c9b19160d3c52c430d833213441868c990e3a1da4651471d803a006c7b285630b2608f438e476989a2006c0db830d193206641068c8f0b32007411e8b648e3b20941a0430d89a20dbc00e830d1946158c19d430d8332) (ReplayFast.packedGroup 6 0x3fc0e241c781fe1a2c005826904d6098c64282e5164a095434486a301a60b5c2f641c599220b940af82c705d61fba0c6c085191203fc0de879b191600a40428c890112326c021868b009a1a340dc8f7f1692323c59589b10af5036664880d90d1e1bf42b8844f020a192c0de8255052a0b74649826b0caa217a06cc10500a500461a9879b19162b7c3448e29038a0d4c650879b19162b7c34987410d121d8c3518e510d1a024464d83af009227fc1968c9905ea004406c9041010a17c46448c8f0f4e1a2c5958c85031a324a06ccc8b192203642eb8cbd038d03666488c8b0bb20f3c1e684e50712327c1c080d9038d0716005841b083a038464241bf8406002c34686d100a605fc08480f483330bf456e83cf1942177c8248ca282d30d4c1af8b7e81af144c29c40cf991e3dcc64340918112324465085ef07823da40418c8917fe024464680d7191e033c0b48151029e2c1c64f416984aa080c07f82e50b8a2f2c5e68199192a00ac82181690d1e1a4437e86ed0522086410e82c30b5a3e3a0ccc20301fe09543508c8b0306010c172800b008222a40108c9905fa016c64b83b51c261a740ed870d05960742067cc9119122ffc64680cf190a055600580de81af022464883c119423da4644808317fe17bc0488c8d019e321400580d70213095406f40d78112324410182e50b8a0f045e58bcd1c2e1eec36886e90432078c0ef8f8e819f096c3d040919922322407f82e50aa61e6c2eb8c8b0b0a398436c86891b1e1c1c12a868b0d4e2df42bd408d85fa412203bc1b704d232140798077192e06e429e82f7069200ac0468ca30f3a3b2a046c53d0aa6328439d83af165d01de0db8269190a098c0dc86450a7a002c4ea8b791d72328c650808110722ffc044802101e6326c0118367085e2b1434840458b6e07fa00ac08919122ffc6488015191a19c43538c9305c22ffc076807516ee38346508c8b0aa6291c6c78ae2802b01cc03a871a801700740488c970212321c05080a300160ef41dd83b51946327c64c84a9104a0e1a005c077190a066404680cf002a328c0e2800b19363da40418c8917fe03b4817400b802a328c0e280cf00ee32140cc808d001632240a6820a8017024464b8adb002a328c0058c9f00fe2ffc03b8c850332011406781c501ae3a1200ac091192e00546468545019e01dc6428199021a0534644807f010e2ffc5658c9a819f024464b8077190a0054646800b193e0664067814d02b23224649807f0ce22ffc651808719362b6c28140cf80ee321400a8c8d04b60554649800b193e033c58641558122325c03b8c85002a3234022819904be033c65181c51c8e1a343688155065641440bf8acd191505560cc80150f823232067c015191a024464b81990a8a1f040488c97002a32342a285c50016327c0848c87003a016402d87cd191e326425483870b321e2200ac00b193e042464380a3014201dc6428199011a006c067801519461acc0e281bf04aa392406bc159160d005606781550122325c03b8c85011a006c00a8bff069e0c3429e83330e4236fc0db825501e6035a06dc0f300a5033e0aa800b193e04246438091192e01dc64281990036106c20e8c9d0392033c06d8ca3002a2ffc0768c8909f62a0c64c81570d01036e03b800b193e042464380a30142006c35981bf0ce2036a0e4c1550212321c05180a100ee32140cc808d003607245ff807f1912053400a8ca30d6607140df8255136d00560848c870146024464b801d002a006c0db81b9108a15340f8cca10102173464841c98122325c03b8c85083a327420d81550016327c0848c870332023400d81c90d3205340ac8c89192613ec5418c990016327c0848c870146028400d866f0c3e06e40488c9705f6006c29e854d19422cbc0db41c98122325c1a7800b193e0424643801d00b6000464c804f09520dfc34984e107121d0427183ca82ab002c64f8109190e024464b8077190a0664046801b1936021c644814d01062ffc07681550836107464e84f909c212a464c805b0d3105560058c9f0212321c0488c9700ee32140cc808d1c721c7c02d8349193232542548db28017042464384cd02aa095400d800b191a06fc05180a10d663f220aac00b191a055403b8c8502b6024464b841f0212321c05180a10332023400d89fb0d561c94724805900b600346478c99066a0a9429e9089037e1664135861e82af14f40dc41559926024464b808d00ee32140aa89fb0d561c940058c8d02b6107c0848c870142066400d8e49001a0cd429e81bf01b7190413a400b81b6024464b81571946151403b8c8502b6107c0cc808d001639220abc157192207140e4871c838b0424643801d0036016402d8c8f038a32620e4c077190a056c0488c97083e0664046820a82af01dc642815b0122325c20f8199011a055c5ff807f191207c465181c9041703bc71c41c98036016402d8c8f193207242cb81d883e301dc642815b0122325c20f81990a8a04320e4c109190e024464b8077190a023414c82a51926097c4fd87091da907162cb81d9022e0e1a0abc077190a06640ad871a821b1c8c5158334821304340848c8d00ee32140a9819901021c6c5ff410d80ee32140848c8d04b632440848c8d0122325c03b8c85021a0ebc3878f6917fe1e84644410d9922043464981c5194601dc642815300ae))))) (q (q (q (ReplayFast.packedGroup 6 0x158c3598553192e10a452687f0802300cc5ff8007010a32240aa82691926071464782df031a06d40e8821f0fdd00363448007010a32240448c9b04ba00cc5ff800d193a10c464b834f01fe014a006c3650202014a003c25d000e325c2188c9d19220044646820300662ffc009836519363da40068c8902d21b0c080853d1365004e12e8007192e10f464f8431193a00cc5ff8c91002232340df86c10e7a003464d83b109ca0f2c1e7819915ba3dac2ef8b8b1941003612e8007192e10f464f8431193a32440198bff010e3224080815109ce2bda003cc9100223234101825d0836001c3448e291c56003406a8103035e004c19840d584ba106c00386891c5200346488011191a080c715800b19360ebc1968013021206b2006c0070d1232440088c8d0406097420d803317fe0d3c1a98c9b193a040c216800d193d001e00580df00662ffc6488011191a097420d8255000e327c2168c9d06a6052c0294007840600cc5ff83bb01aa05446448f6915b6011c0bf80071d6e1b5a06ac03317fe010c086810319360d3c06a40119922097420d803317fe010c00580df0c8e09a41338c93040a043c64b80110d122c9459080ff193e32241dd815d1ed22b6c06ace850002011a008c10f192e00cc5ff8c910016037c1348c93040a097420d80431c520044650835501aa036464e8e5b193e0eec0ae905c81ab002c06f825d0c8e106c0198bff0a7a00341ba8e5b193d004600580df04d2324c102826704ba191c20d80110a7a1534006861f086e327a008c5710e0e002c06f826919260b7410282550f36322c0088c9d1cb6327c0ae82cc802300cc5ff802904aa04140088b7d19461a2c06a8f691911043e00580df04ce097432384391d72043a006c3bb1c5200cc5ff804306660cd41a7800d1ed2078c3ba41b19c563aa20c5c02b06b601420b5c14d1911052e019810517fd040e2a285430122328a06ac03317fe011c34882dd04dd01261008ad2808f0d3c028403596763222019c14b008e328c0818c8d0ac2156c06a8ca1010232440418c9b0bc200cc64b834d075e14f403f8c89006a32141308add0e7a1cfc72286ed06661ed420d87b9192500d60818c8d01aa32840408c910106326c0198c97069a0ebc0a5853d009201fc644800b029a05ac56e873d0e7239141978257001a0bec64a8775193200d45b188a882d7052c0238ca30106326c0408c910a7a00cc64b80d5194201fc64484e9193e05ac1028b0682d705341a683af009205ac7148775001a0cba0b5c5e11cc9040e0198c9701aa32840418c9b069a0ebc0408c91029614f403f8c89040605ac081414b8066325c06a8ca100fe32240a58c8d0a8602040418c911936040c10183af069a05ae1308d2b1461052e03f8c89037a3dfc3cd868b191e322c02c8033192e012406a8ca10102020c6488c9b040207741d7858e806700cc0c58c8b02d6052c646416b81aa32840238ca3010232440418c9b0bc2062c645807f191205ac39f86ed0f6a324c39e86d10066080c0bd8ad3043a086c0d68c8f05b6076c12a8d5305b20cfc19d82a10de5062e01980d5194202046488083193617843cd8c8d040605ac39f86ed041505ae01980d5194202046488083193617840c5833a80670354650804719460204648808319361784005853d0ac63234101816b0dd21bbc3688741035e05e40bd8c8b006600840c5c2fd060a325464c8359143505ae0238ca30102324406a8ca10ac63234101808319361784105404781aa3284023853d0a8232340b5879b191505ae06a8ca1008e14fc64b8541191a14f40a5c18b0371011e2e58047192e03540f840478362011c64681f700fe32240a58c93029e0b840418c9b0766035465085dd042a171464d85ff0fa21f3c51f414b81aa32842ee82150b8a01fc6448083036e326c2ff868b0fa60ecc3e882e5147d011e06a8ca102d601fc644814b193e05441368c93010232442ee80470f6909b61df80d5194201fc6448ac90361052e06a8ca102d601fc644829b00e6053c0a58c93190e20e4136429b81aa32840b58081192217741058047808e002c37486e50da23b8c0d78feb193205e464583050066008214acfed024107260e48118841701fc561410384060ebc1a6854315ba1cf472286d11d29035606a8ca30206325c824801900a9040e03f8c890206321407787f101062c1464d40d58102324406a80830416326a06ac08319360204648807f1912040c642814d01de0b9406a8c9f09d22bdc362826f8dda274a081c5cb04ba01fc644800b020605440a7814b193e324c643843d087e325c2698c9913fa12a41bf812105463f72081c1030361097600580e082070984524807f1912097464b82e519120f0400580e1086210f464e8c9f0a12040c1d887cb0f92388212ec25d15f9098603f8c89001613a42758b11193d09761a1807f19120b9410a82f31289095e1d783431cb9082e64b807f1912095c6468acf0a8a322c7f586d10dd2082a12bc2570dd239141d78fe700aa325400b834305ee06e429e832e84af01fc644820b85ca274a0f1c151191105760ad815d0af5077e0ef8341086a06e20efc01f0371071607f868b04aa010c00581c519220b7c596879d0112328c64d87c5075e0eb41d88c9d192e326464f8563085628d20e2c0ff042a07120e4c2991da9071e64881c71926) (q (ReplayFast.packedGroup 6 0x323c1038ca30406323403a8071000e32140198bff0016158c6cd826304d604ec079841b164a0e643444001800e32140198bff000201cc00180151ed1000e0008033008a022c0048c991912003464b8007190a2ffc0078c8d00061a243518e2b1cfa3cc420d853d16721e9a004c007190a00cc1dc83b70011000e644800f191a001c642803317fe03b40218001001a325c0268013000632546da8e930a7a106c4d98dbf0f4d003e0038c8500662ffc07680451922010c000800d192e00d464581811fca3d946508ca314f6003c64e86e906d2387201ac007190a00cc5ff80ed008a32440218e610d121a4472886ed008e323c69780351925011e34886ed0d121c540228c91008600040068c971b1e366c29e8557194632842ee821b03b641142c285c8808b00040398007190a00cc5ff80891936005600a82f8808700040398007190a00cc5ff8255008632340228085191203b436a4045800209540218c8d008a0ec464f83c1001a325c0398007190a00cc5ff808b139e1b5421580f4808b001c642803317fe326c7b4808919121e84648404380662ffc00a8c9b1ed202240e38c88802b003464b83b10766327c651856303bd003e1d98b6d1ed22b02006c007190a00cc1d783bd0776326c7b480099946005464f4005802201dc64a4001800e32140198bff01e6001c642800f02d6003c02586910dda1a247148007190a056c64f8153190e00240008c8d000a00346488f690086098c1358047192e013c6458049191e06241528f51008a4222024cb0f0091013e7b4800b0302004464a815704ad011e0038c8502b6327c0a98c8703be3b5c2b24043801e012c3448e51000e32140a98c87001200046468005001a32440198bff0016010c6478035009d010e7b9816f1ea500d60be84a6801f00240008c8d000a001c642803317fe010c7078003005226dc64582551c190016005805900b6015c6478c99190e06241528f51211204842db84a30cd100060038c850002322c0bd80050d1238ac12d81ac800b0004645803317fe00a40038c8501e60132000c03317fe001c64280f30012001c642803317fe010c5e58bcd001e324401a82db00021a243478691008e1b0c3768c89043208740a68e4b0b5a1dd41628057026900060198bff009a012c0008004808f38ac3518007190a002c0b78ea91d1a033a01ac00f192200240038c8500662ffc01a800502b6053464f8c891ed2012c34486931c561d040238c9715962c32023c007190a05346448f6902b6327c0a98c87001200cc5ff800b1dae011c0288c95161e03c2028c04105fa00840bc8185035e10ec29e8e6c808f001c642814d19123da40ad8c9f00662ffc1ad8365008e3252025c007190a05346448f6902b6327c0198bff136a014c64a8adb06ca325c023ce89193900160078c91000e32140198bff00861dd47238e0f0a4e1a2436880050836014c0d7832b0a7a2dea01ac007190a00cc5ff805900ae01bc6478c8720561b52007c007190a00cc5ff80851912053438d400d800e32140428c89029a022464d803317fe010c3ba8e0f0d12000c01580531c7232541a7841b1d26325a004c03317fe010c0038c85192605640048e470da238ec3ba86bd0d1200340098c95006a323412f856d0f8205fc04d80d90a7a012c00780471faa325c20d8e6c806b00340198bff006a00a4027ce0d191500d60038c85192605640198bff0086002471f401380662ffc0158034801300346498007190a00cc5ff800b00b2016c0008009191e32640098c8b0306283464a80350d121a8c0798ec0806b00cc5ff800b031601347b480348027324c0198bff000e3214079803317fe00240038c8502b20964069400d800e3214649815900662ffc0058255001a323406a805900b600246478c990312013c64a8a0d1916004c7b48c8901da034a009c00b00b2323c0c4805b193228346458057190e00240008255000e32140ac803317fe0f04080808b01a603d400986890d463f5420d8e93192e27ec64f84fb1505004e0198bff00a22b8400940d381a61afc7304101800e32140198bff010a322407687c6809f0354004800104aa001c642815900662ffc0808c910112021464d8c8906b603b47be804e8203035402b8c87001209540038c8502b200cc5ff800b02023da464480ed05c2034c72a86a902461c340e4410184aa001c642803317fe040435180f301a504060198bff0d12062a06cc007190a05640198bff0086002c64d8f6901123224648827905c20e946438b371c9503560038c8502b200cc5ff82550cfd004e64b8367036500460c08b26801b001c0d58270800f00cc5ff8007010a322407f8011191a055412a800d1c561c1c00380851912385c647801305b6035414c80d91926053c10782ce81b30974003808519120a946fb81410d5a3e8444c40d5802232340068e2b02aa095470b8c8f0ec6001c0428c890112326c12e841b00662ffc7b88c8b0d4241445a080710422324c6518671193e13a426a4013802232340068e2b02aa095470b8c8f04ba191c00380851912022464d803317fe1fbc10f801303a229540bc8429035a327403887c480270044646815504aa00343838007010a322414c82d11926053c4f6401184ba055412a800d0e0e001c0428c8900662ffc0c6826904ce1a2c64982df00220a6416482131946) (ReplayFast.packedGroup 6 0xa2c5b942af96160abc337818e875f136c0974165a09a3cc20b0c16502c2215a1d6c399128a0e1c16b83a1124d0e961fc8df3130d0e8614187f08533196c4ae426f853209ba1ccc99f070d097e2d885fa81930e1c2d98edb03d619a44ee8041097a12ec24f849d0272120415683d700760c9c7398bf517ee2f3c064838d17a6290c59e80af11b5091609c848117f22fac5f28bf117b2107c12f8aac81b72c6430a82d301b619e458d8245022e12dc25680611ef216ec56b438f9cfa29d21c4c4db0a090e1e32e893c86ef12ec73c437589be111a1b5c5d51f910d5605c8812850b0a14147882e86a7024c07040fd81fa303a1a6c3491a8d0d2e2878546868b0844281434189b619ca19ac1a30b822082199c5bf1b3d0bae33682ea866314bc019406fa0d6108c037432f869234da196c32b0b8e31ea17cc0bd05f1012e035804a864302f443a867c863303bc61d43158b4a171c2f14203840632044ef8d76861b186c30b861d1fc215aa185c2b705722292182ca550b41080e80e820318f10bee7bf90608147028c0a342f9898e1062170c5ab1f590b7e31f8f7a85bb020403fc07f05e5095e4a282570516259a12bd01b14a100be1c8802f06860bdc18a8256859f191c224900f0c3a0b2a166c371154d0b2e3d289568593187c0adc3f107de00820a6c30b118103de65780f7195a0e4468e40cd819a0534534815b1a610a8e22a846713010a763738c35029a308a14dc2a31541078669d8cc303c234fa14ac58b0001050614a81408533106c41a8b6b08ba217a13cc1cf13f109be41a887916ba11cc5da426d88a63764393836a839b11641ef84cf0ead064e0e68521032509ae0b18469134109a613582690932299a135c8191046119440e426988e611a452242618baa3b4a12ec5130c3d09661e48aa484ab0c4408d40c9803a006406440a581ba029210ec33b201d086e08583dd0e0a0a7a10cc3e11e7d084e31186251225083e4aa88010512247a106c3e909be32d431f8ec7088d059e3ec88c702ce2372105cf9f095908263a68248840f3eec2168ec71e75047e2e88a8481cf185c30e8b84813b027407340a18142047a102c5ad0f290666755819884070d3454f42018b8637c20edc1db145907fe262831883ef088451441f18b6227d20f7c4c11f9d07b625c8efc83d716cc75341e59bae1eb20f1c6290ae5077e11e882a83bb131c51d415782ae115a0e9c7850f0d072628a8736838f00f46fd41c5829a03bc0b641c18182031401f89bc806700cc23a835306960d146374033806607041af835718e907066b4836518d500ce0198d6a837f06fc0b1816711a906fe46b884883671d242e2868500dd06be25e8f2e835b12f44f441a18b823aea0cccdad020d06363c583c90eda3e3c21184ec83170344690406f8b5601ba0c4c1b5032505fe3118f0282fb130c7a441798c82064411c82d70c1d05ae2618de6815702ac3434033806635d20b4c57f1ff505763138a8f0f450566162805f0dc207b20abc15708be11aa0abc15708c611bc5a3415790a21154429405d80ba079465341558892024c37841538b02053a0a8d03d04ed053e2dc85348297380c35a8a1c8277183412640d78b6618741f283e71b5e035c203825082631d843ad87bf0eda04c4277413584621ae208dc5b301ad043e26f83e91e19043621680e4821311642678dc28013144c00585bf01ae26fc0c181f30011040e08188a305662282081c2bd056e230a080c6231c5d03f6637838d18d903de6578d1280bb01740f28d0503ce343207ac025005a00bc62340f19d720ce2076c0170036030a075c0b9016613c206dc63d0ced036616c867681ab026445c40d38462230424d40cf81963e1204dc3f107de36ba048c4ef0ed61252045c753141e2e1a03bc5b5183501d600f81d080e7119c6e240719d7e14da037c3c70bc5018608d8668808f02e4023405b8ba219d202cc80f04a1015e29b861b04a1014e190903680a328cc759404f83820a72025c5c303fd012604282ee808f068478f40458b561eba021c04319b603ec617404381d603cc60f403586561522019c47506b631da00aca571481004e2e385750bc5003e2db81cf0b41003605f88ad1e3d002e1bd8eac801301f41d081d2800f186c3098272800b16b42e3850f03d5000e45980f7020a03f2000c00304aa00346468007190a00047068c8b16c21df2001c00d191a001c642803317fe002464480ed0002002c0028c910116081c10082050006328c6478c93192e02440c4835500a6003c3448e33190d00160068c8d0002001c642803317fe002c0c68013192600546478b61041a322c6518e0d030215841318004802b004c649800d191a001c642803317fe002464480ed001606240078c871c32008c0148c8b03de280a009c089193600346468007190a00cc5ff8009191203b4000807500e2084c1c78ca3009a1a242ed8f1c801f0a947b98f51024212f4030400d80120004005820f0412324c647800d190e0a9414a8f72801b001c642825b0002205c64d803317fe002464480ed1d1a38646df802b00521a3c64a8c8b00a614bc1b38ca0801300040428c91040a324c1008c8f040e328c1018c8d00ea01c40038c8500662ffc0018c9700121a245aa839880133da40198bff010a32440018c97069e001c06d8c84800700041028c930402))) (q (ReplayFast.packedGroup 6 0x14444d5880515ca0ec4759408b87ae196c512808b17ed05860b08641008206a45938f2f0716088c11c80e700fa298a1dfc40704860efc1d9441789ba141a203c9ab07f70a2c53783e687f314541f28dda87d70fac2bc88f712c6070c49e43eb928224121cac3950fe10f9e4a2857912a90f7e28a8517070d0d4e309861b0c320d4c0a843cf9b2a24121ccc3990c92415c4b243998af215dc4ca42a385460e621e6cd9714310f2e3f882a712b10e9628886450ae21cd4192831d0d760e921dfc28d0f610ef644c84f30ff50eee06e8150800f145c0dc80068773191c4b443b79d6637fc05b8dae851f0ecc14787b6876b393c7f3853a87671fc42bb87fc876336bc28a8134843b145410e41618ae205821c5c5710b7a088c300410382060e2c15c82c5138d09c651b8270875f0f8422643ad9b2e187a1d2cd9710890e664bb845b12f10e5e00c89ba870f02fc1c3423f847208fa1c5c2bf020507b61b781ec859f2aec07680dd059d05662d78158870f02dc01043858b560e121b9c1df109508261ed80af04120fe217bc0d51f8d0bc61f5858c85cf025406140ab88de02aa10cc479043105f60b9817c831f063c0eb4131928a04c448742d3844a37ba158c927050e1fc2157c5d70ce90ab631e851a840f137c10342a984fe249a153c0f701e603f607e8c7d07160e4460942a5990603cc692429f84720b5c247839682870dec0a141fd83f201ec0fe4115822a2ba415e89c8853302f443a428581da094212fc2d305e1036e26d80da848f130c301424585ae3aba097c4dd08fa04ba120cb1304e908fe0c88a3704e908461ed84551161083626d8a210e6212c2102c4df0409081e31f8207041908161f48fbd157218d425e875d141619a406f8591166211320eecebd096107067df81ad81121b320ccc4b7075d059611880f082630a243f8412d82162974381829e8253133c0968f971bf21d0c09483fa825b04b4098849682c316c42e885f90112097a08fc21f116d045e00d82e6822b0adc15989cc819318f42ea86748183073c838800e80770c947e88416807301b401d8039023502ee05d82a5144502ee2da837b0ce2167a02dcf0d14d61864005400d870e19641cc8299001a02ec31a805b16022d3c06083ad1bda420c26684db09be2d9c0d690ad11be045448e8eef1ce6127c80b8a7e8183016c05d83ad17d237b202dc0bb0c6a42c405d863501820eb402d40c18176003414c8399070e030426684db019216cc0b08ded0b8a3fdc156811706ee0594581811f16a1059600683990cbe19840b2819915f2231c1238afb015e1dda0ccc65f033204544c38b3d13c21dc41e382171f0d066632f88a511b6085c1e3906b0bca179a0b2c0bb001a0e643058aff11fe2d2c54083f90e921a1444f8204822f227c08b411f96d204544704117945e292c4578a4f134a261c2f28204822b182c05783a4819302ec31a8299070e08cc1d6848f05560aa46f682ad14fd002e25d837b0016294c25840c181760eb484140bb8cb2258c00682990192030405d811f0271032628985b3001a0a6432c8605022e03042e889ab03e2047c6f08077090239f47948bfd17e215c41de8f7f17ca08442a285cf16de2d5c5a6878d0c9a39143d483730e8a0bdc80140c18a260a641c380c10c7a17546f089f9022a137c2528e7d0c3e08e454540c1822e0a6406084df02c2160c06441618b6619c453c8de0818303042898299070e05841f4844315ce3cc415384b482c3045c0068387075a3b9433b8b1b1b1e430c19f8f570489030608b800d0532120431f84df0181045e28985b3001a0a6426d84b701760dac1d686770c2a3c3425685831e51045631e85d5075a19ea060c3ad0ced02ee25b85b10cd102d631a83e31572420c4f881ed0b260a6c30f400d816a19641cc8b0110b607740068df7070d02d614c84b913c5003614c838702ca103405a800d007a046c08a40b5853205840b380b502ca11ec1c384b90c6a0f8c05d861f0182045c05b84b3022a16641d682b0822b0e6432c823e81830e640bb83870cb2038428f885b16b20ed45ea80d115660b5c47640bb848208cc06040b582c20a640b3863507c60e641c38659022a02f40a180b5017606640e0861f15460df411fcb0110b60776144891c838312e428f8a1482cb0a6425c83e3070e104401f8165022a3ed40a181dd05fe08fc1574165853212e41f18411007e0e1c0b2816102ce18d41cc8285076212cc08b81c10a3e285a1d8c4b907c6104417f8aa304b90a160bb865910b62d645b383b508ba2f820b3c4b908fe0eba0b0c29907320e1c1d9816109b63b940b3865916020a145b94167853212e433484db0b220eb433c416187660ec414c84b907c60e1c2448411007e0bfc5518161022a3ed415781dc82c30a6425c83e307621224208803f070e0ecc17f8aa304de0e6432c817717c2059c1da85130c3e190474c8bd902c2198a1d9c3b1053212e41f18399070e19640f686370966136c0bb8117091209bc5f081c1046600341da851f0766187a1dac1bf16cd0ec614c84b907320e1c26f83b5001a0edc1b583b0876f137c31f8fbb1dca387a1dac4b909be3bb40f6863f117e0f8c06082330b1a3f747dd80211c3e063c09b41658972137c77681ed0c7e0f8c2088443007e0bfc0b242a7854e39da1d9c66b1bc10ec632c8b01123a) (q (ReplayFast.packedGroup 6 0x3a7401b803f1d660ae40ab8487065a121c10a8129010a0052094c15702510cb645a89eb140228443a589f681fb03f44ba428d8046068c14682e70b06121c28884a50572069c0d1863d05da0b1c045824f000608a443988410dfe2042078c55501e10a3601181a313ce14b429785830a2201ec0448487094a0ae41468db70cd212dc042801510be222c24f8872851b160c288848702ae129415c82150ae2196404280150253217c44587e510f221cc09487fa804712a40119006813b067c50640238a0e15fc2eb8ded05b6093409d8253048602742418e9d06660064011803f006e06c414684fb15710a3619e8381051a03f44b7895912e60cb44b5428d809a0a9c55880f309ce25620d8c0890a020bca016c95b0dfe24f2012c02503620bfc146834302f60a5c37c86f70d8e1a8c0cd802d09a90d0e6258c4f0b0e310a0d8c5030a1203d4014817b03363a9414b4029989231341a18c46804b134c14b802500521bdc6528cc1036232fa284c50918b1141e2bf85068a13314c1a18c548a0f14b427a400590ba21644038005107913d622586350cd2120c2eb84f50ce513f624184fd0cd10d361a6835b069e35121a6c34d1a951416664835b198d009e01380250001140e6078c150686304227ccc650686319a146c7b318ad080e146820289df2a54077825b187113ae07984e989ce1c4a18cc3190e25013614b86fd0d1e0132273c35b09cb0d2468c44d3852e1bf434790431f22134a26bc03f0082094a26acc0118123a3460144d399760d3c65c44d1984a30e47468c3489770f2424a4371902228141b889c488c31184259c47308b221e2230c88308c22ed2257c6671e4912a60188e4f04a5129e70681b7049a3f6412944a59bfe10f43228096894703444c2437181a2347c4ba83711319127e2d2887910ce21f41e2831310360dc43c8449b8aea265a106c4b7041904a61e486231e5617ac3cb87451036188c0948f9510fa3c0443344998112125e04382f2892b18442f54493849a093c01e8db88923157413b448f8ce229f2246c52f06520932240c5a31d42284a23ec233030e37dc29284030c3d11d67fa81a3086f10dc129446f878a11ae189826c88d315340dc44679d7e202c7e1445b803a04621f4c62b08b637121dfc3bf12190f3645f83cc871312dc1c4437587d218fc1ba40598346170c12880590c36213202cc1a304a2016430d89c2879b18fc1e6446384ca187a150c09b1b5e0a8222fc5bf1cde297a22ec843074d014e029824e83a71e140e9892488af0cdc24586f088ab185c224c48b074d012e042804a86430c8418e843885cf108c11981871bee41dc0d382e688870c7440741d38c92074c466444187920c521efc9c107be2a2210ec51104390b4e2dd82d286ff18943c742a181362a42132c61706fd026e28a809a81cf0a84073409d84ca027221fc13d08160312084c65b021110f61188aba887716942c441838306280a009c5a500250d2e317834a8873209c1d24437807e3a7215cce99134e038a15bc2b9058a0adc46242b993960ae445344358a222a6a14cc0bd0532104a217c6430c3610bc407437f8c3a0dfc510442f866e15ba0ffc8430b19014e30e81ff046a0e1c029880e8157001c32e86050c1619644628af5015620fa216c7e7056e1fb2008c01111260b1447944298cce187c04b80a28847067c13d441d87ca36ba20cc16309e5101e2eb8dc687fb41ec45543fb9136240c02f897087d7197432c893e87cf05bc58b43cd89be03621d9c3b305860b0444643b3911e0b1447740cb8536032c12743a78c3a08dc37843a5849a094c05c880e8733203c1aa824e83b720ec0ed88bd13450a163eb883084f708d41424007800e0ac41cc827b050e0eca1ccc57704f6001c499420b896e184c10543958c7a187c19c830c83db13340f6438f8b863a821bfc4db053619da194c31d046a0e1a146ca99202631ac1ac8c7485030a3414082870fd10a8e4078387049d0a36484828d0fd509ee13d800705610a3e1f68dae84f715e44d5800704c324dc1438800844713740f742118c160fda104c2c30411004615c82b71119001e003801104f60e641478231033e069c1e640078022001c1d282228417186426d820b0681059680a885c813f01f4532409b86362a32008c27b0732001c2b8809f00220a3c2b88a730c92001c7598dd30462286404d827b0a7a19040b283291c9e0844298813707d6055c2438c631ab235546ad802b1db908462b8864102ca380482c82311432026c0d3819f0a2214cc78b8b5f09820f441d3807904ea19c4283401184f600441cc41a986fe39da008c0070ae2004404fc5b304c1022e04b80c280230a3c2b88a7304f600445098a6f044e08c450c8649000e0a8c310848107ce3c5c1eb8eb3013614c4045809f05ae374c1f581a91aaa353c6ae87bd06b217845ad821112f9027e003864109c219da008c28f046228642b8851104f6001c32086490b7e2a3424082d52022393c0088097013e000c1ca4261871e09821dfc2b512750e2e591883285ab144470082fd07f90a3e13d83fb15c909ee4d5822394de0a3a0d4c2bd056623ca0b0c65d0cb22baa003c00703520b54147400783520e6432086770446001c2948805026a058411d8181030a10dc13d4007873216e42b880070a65088e0d483990ae2001c0a741a9877e) (ReplayFast.packedGroup 6 0x29bc0778029097e21ec201847f0496066c0d882038562259a0d8c33f0405001e003849b1339066e288863d0c3d05ee0d8802881df008c01484bf1b1501b603d8e248053008c130824d04a60ca4130824d004600a430d861d01de01b20a9c2a7125103be126861b02a61222014c02304c20934129832904c2093430d861d004600a4036c4110cce14e202ecc3d01de0c62014c261049a008c11a8253017e07e475981870546122424c88d30ae2192422782f503ae0ae41fa82db04860a74036857f067e06ec01488f702f6017454980f30fe105ee10a8481215613344b2895912be03d61e38494805301cc01580290a0605ec07a819b0d921b2c37e87190526096c3898c2f07220c5a14ec26107be008a077c0ef04df409c615426180460a44130802304de12241524261804609bc244852f020a02dc6d7802304de1224292852f020a098477b8405201616e44ee857d067e0e0c187426f84c23c9c130802304de194430b8613049e1034806426f8b020982015c07309d600aa130c26f00460a74130858305220a9608280bf033e0fe4151429d84de112a14bc5310cd109be13080230912401c327852d13ba13847d5413b827609ba130c02304c20a46020819f063a0a8a130c2610046041405f819f0a22092c31e83ac84c3417c24441fb897e3cba0fcc1a30b82093411a86170c3a061c4c1807b170a07e20acc2210b7a3bcc8458079010e07ec73f85fc829f0f0c1e48864827720d4230410590ea1052026c04d020a03cc68d83451a4d013608280f31a1500ae14b86fd0d1e02c40268f910055018608d88a91ced008e254813b00c2008c2d88225010e3e0209dcb1700c3018401184370235018603082331bee00f406180951ba102ae006889712b623dc4ac862302b100be6388c7f18ee00bc60b408f9cfa15446f0402b8056096c655406180c2008c19a819f03a207ac2d985131cee17cc794406180c214b40d1819f0046144c2c185d503a21672030c44b00c214b427e406185e6008c7b88061090e160c0ab85130112069c2978e7713f2129473e854f0066022c0728c190fe1018622582ef01960cb432482db0486120c32784e30112018470681a70a5e14942bf808b067e03e43f880ab011e0a5a011c02304c204ec0a7428d9ae635bc1b38c70827709840c38261051a04ec0ab829104f6075c1528eb3004601e414e88b5120e23c414387e6807f00fc04542b788e2200c3fe87ed0fee1ffc3fd87eb0ff21884287822f03990a96130802305e60a7621b85f51e490a46130802303ee422c073824c84c3393c01185b9053a09841488023010a180214ec08704c10a4601185b900460984146829105da021c19685fd053a000c2e987f1067e0cc214ec03d0a4a19b4045428d851a008a148c22500450a362c0848684c32c5c011414f849a186c0a7416d8162096c68b8d20819b033462d412984b60cf2074c61f0a2a071a066cd4906b63532058ce4105221bf43478f9119960d6c66640ab80e604a412d84e8811f0a7437b86fb0d461b040b684d080470b740114073869a1422011c08f00e6008c21b825309323a7400c828d12c501ce011872f011e01cc32b80e9019a1ffa039c073011e008c39780b10b06069c0d18525094a0394199806d05ce18f4536808b019605d400186df0fc501ce011872f011e01cc32b81a301d22fec32b82e7056e0334444887710fe02ac1f440e9800e266a066c32d054902ae44385ad101901ce01180b10346023c2c18525094a15c419682e7056e03340018889110e21dc437887f106e203405586330b5a01ca066c5830a4a069c1a140b18896023e0118483065a023c21b824d04a63a7401b8333036209941c18026811f121c80384870a5a15fc27a848680c337fc118827701da15fc0dc40278ffe0a9c4b8402389520dc421b8371004619240ab8007090e098464181a7034614a42988a6f06720ccc07289af1bae0c9c0368f291a4a33d417e8cd7004e35fc074838d19ea023c16d824309fe13dc0308d39019a1b7c05843398046192424383710a6219a453781a704c20ac41ca809b073e0ce41a84395864e0f5c17e835086e329bc011864902ae001c243826106e20ac21c6cd8106a20e344274371990635cc1ad84991b010d1e00e80190185098601186490b06144424384a504c2094c74e8499003200fc19c837084c30d1c0ba834702be008c0d3847505ce19242c18511090e055c252832d0c42196431e808b00061fec15882610b4a10b4868434785e6008c0d3847505ce19242c1851100f60d1a1b8c03305610d1e0428649090e055c19680150faa0bbc06586df068718f4045433d8522390437b8c271c6630da162c2a107ad07163168a13000e19640088dc482530a4437e868f02521c4c4da84e482531bf434786fb0d821bdc35181c51c5a34cc4da8d2c804704a4011824d04a6186c74e803f0a6d008e0948023090e055c1968335034e279c254880314ae000c152824b0186007404c82c50666375c1a1833d068e415c5ba43438a2228641ca42c582ae1964162432d857208c424942c5933a25fc44e8967120e264c31182c521a10a3619c803282530b7401185710cb20a341268eb3030e094c30e8617046e126474e848702ae11d415c8019007e00dc4f3818f1e4a117c33381290232142c1c08a97010a22d41b8412984a6)))) (q (q (ReplayFast.packedGroup 6 0x187430b8057802a122c3788337034e0082020c011021601042c183d709160b8c4d7804d001a11d40f582e701c5010600a86430216004424582e3135e3fd42888097011636c401e80370de2187c0c380411cde046c598866705da039c06782c7116a015a011c80f046e008a085c01102160492096c33706190496127823704a604942c181299b5e240433388ba824f0cdc6d74125849e08dc1298015034e36bc1768e0d0047037c011410b8216092c11a8617016e004400a8387024a160c09382fd005d049e2c180b707c21bc4206802e824b186c30b83e1066e1bc420687ab02360bb41c1848f053627c2085c24d016e00541f0863f01d1004600881059756005207fc23109160b3a078c253049e08dc6d740cb9c3e122c22240b180e605ec12d80b10251009e26b88428023089400a80ff091600446ff805104623f0c05b8ebe802303fc245801108123bda008c01505da041406580ff09160bcc50f863f01e20f84227808700f2042c2158dcd061219cc7e58ae70ba208d40ac84711e5a15c40a98011004e049415385a7212e200a092c96f11f225d431885a91b89042e1f0844d0ce21d62082c0ff091627cc6fb40ff94de005431f80f101fe135c082845d049d041631f89af07c202dc0aa81ff05bd03fe00a82ed05e603c41ba863f010e03fc2658ef681ff0f8420884470cce19c42fe40f19c3e269c06f4041808214da077cae70de60a3a06bc3511d0e013602680d706d20d741b18c6e81c7259c4b0895912ca00440f140cd833e144404d408d94b630141a48125000202340938cde81371e4c1788020811f0d6c1a78d60811b33941a48ce680e32a4c038835b069e35846a881971a8501c6549884718c2065c0f040578fce23f447d888d11e2004409688f2809b035c026835f06ae3202026cc7306ca35c2020c61b043a387c12840398b7619a41cf8601011a17f2014c02907860f244b9402993220f144b640238c2e10bc19b8671075d005616e80230052005426180390cd214b480340398d9a05cc0c3824d1cce01ec5328c3309b6070200ac023002a0c842414029802a008c244817309861b3424380bd00f6052200ac44b0046023c00a831b08710056014808f0046015c14c81571bae01c402085311e2e399c1eb8395009a034c04d80e1002a059401c409b9bfe3d3c011404d8046023c14c8057005201c402081570a62399c1ca8dd701c60132038c08f00460a646eb81570052015c75980e302fa135c1ca804d85620f5c0384029811e008c014852f06360e92014c08f09ae008c02b8299064e0bf42978eb31bae038c0be83d70276026c3f880291a4235d402687eb10021fec3fb862d083e377204dc023011e14bc12982991bae3acc071852b1e9e0052047ca6f011e008c17c815700ae05f415c8439003a026c16280d7056201c6038885e811f29bc0118eb10406008c7fa843901de00cc18382f902d604e415c805705b6090c2c180f10aae15540478233019a063c0b782f3002a01ec0b6802918fd01c65ae8ab700e2062a077c02302fa008c02b8eb107ad035e14680d706b20d6c64140d798fe0d846c0407196ea2d141e38b6a80af008c02b80710b7216041908e670ad101c6011908f090d015e7938ef700ae008c26384bd0992289c03881a3044207dc442825f13ae0762038c05700e214bc06b82251e59035e112849680e3015c01184c7099229bc21c83011bae289c26b88a91d7e26ac07184c3097a199c126818704a6185c09e8305002a1fc400a82b680af3bdc01184c70986120c0118057201a145421c4057a0d20cfc01184af0346069c0cf83990a4a132425e8057049e1874187818303e20e0a02bc02314de039409e82f3002a17dc01987f0809b200c25189388073360442e884f078e215a017c057017e01c2011c4a9004500a60a78881078a218a011c02f00523b6c1298023091a046a017c023005e3bdc01c8041081e110c1274039805207ac0178023005216c47a080390912041405f80b70346147c0cf81f1133e074201cc581005f008c148802f03d600a2017c52f004603bc15c80290346042c289858301ae16cc0cf81a7011e0a8c187837906fa0dbc01c81b11e82160c047853d01ae122409d83d7020a00cc01780ff049611dc02641b1947241044fc410b889600a401180ef034615fc289819f034e0a8c06b85b30cd212fc19f830f06de3e744ee80391c1a192415c82db0486113c327840b08fa07441eb810b01fe010c4ac895f078e2592085c17b00e603f412d893112520f0c02140ff90ba213c42b88531d9e215207ec17b00e600ac12d82850a0503be01180ef063a0eda077c023005203bc0f582310b06035c50c40ef846237fc6fe863b08060972014c02301de093412983290051017e27780f301fe33f467c85871a0500a6014805f01ef05d4179405f804600a425f8ef701de3acc126807b0052008c044826505720f7c1c183cb0052008c0fc80ef1d66061c126861d1e7e03dc044826508fe0f7c1c1807b0142113c11a81d70572009c0a981c500be03f207bc0ef049a187430b8eb31fc1017e07b80f304b61f94433881100be141207bc0f711c62bcc4fb8b890386042c67b419b84b605ee38984e704dd054e0a987ea816313ac05840ef81de008c01484bf052d03be0118029097e21ec05b80ef083a3cfa077c17b0046) (q (ReplayFast.packedGroup 6 0x24c0a8408f80ba1904118884a80f7017403880b7046201ec1cb808e80f701c405b805d0c8208c403d861f07ca023e6d780859d66017203dc05d06a601c203ccdaf023501d630c823103720dca038cdff00b901be40083c70fe501b62968e6680c31db43cb806e80bf043c2eb8a8480bb001402bc1d30f31006600c8011000e20b200cc04d05ca0062029c47f1bf90136423808f09f1012627685e50bd1010632080e104e900e608680d8805f13ec06c402d85b20aba013c4870331009614a8cea80470c0c814401f84e20aaa00ec51f0042232440f4019987a34cc1ad832e802b140404f4007833601ca002c2dd14de001400a80070d9a130c0b98089082d001e0028007034617044bd4007800a0f9c00284390a2a006400e80151b620c84003823305e2187c31c8026800f001445b800508720074003807b010a0502003c023000a10e400f81d11d620054802857f1b6218e450485150c3e006400e8321000e02142eb8a130496029c10a8229002a40142b88f21089e18e400282db04860bbc1638e1f040a19cc03d8c33099a10ac01288f712be00b45b880f5168500961c185d71426007c0e8821507ae113c3248025097626644c5897d101225ca012c98f004a017c56a8abd059a2b1a013c48b0406160c16282a101ad008e0028439003a008c150801d058a006400283210916035c1014023800a10e400a8db10642160c00e864308ad001e030824b01dd00160028015000e191c11880511bfe3acc0118277030206e42888a9b0115008e00a8eb30462124c10c85291f85001e002800701ed0046275805c800f089400280f70022093c11b861b0c2e18740118df71ee2001400a800705360ba426c80891b8e1374111841701be199c2268dcd0b42049c2eb40118046001400a824b007a001c1748011066603347d08583135e07ac2034023849a186c30b861d04a6001400a8fa100460bcc70f854b004e14dc2c185511b8d008e126861b0c2e094c0028015000e0ba40448559082e00fc257401188f212fc7a34007800a3abc00a4005802a008c31c8e090ca200146ff8051046203b4045849308d209da002c023020a001c7808015004618e43288e09000a14bc21b4005804600547048475093200446d884230376001c2df86691e42113c31c86511e4a06540d385250c3e022c114823704660284407807514da0b1c06f80370bae19cc266842b0f560dbc1ce800502be00e4017804115e22bbc57683dd01210106016830b137227844f2821b114900e600a8e0912c600be039817b04b600ba002c2db04860bcc07c82150ffe02c4002403786f239da008c0150022008a017c92f112224c449587eb04d6248a011ca6f000e008c01b802f00720bcc0208f3107a601e41d14041800e008c01b802f007241a201bc225004700bc003802309323cc46da806d0745008e0178015066e03c40178023000e00540208643006d0106126802708bd00be0118007002a00bc02082ed0092032c22a824e809319c41694041844a00ba01bc24b1b6203a430f809309160872017c02f0b06001c0208037049d010601180151b62122c31f8154806f08dc150402f802a008c01b8041049e00f40cf802e8083008c00a8643089100de00a864308920932017c64301aa122c0aa4023800e014c0038023098a3a6c2c180b70541008e00a83df019e3072003c015000e3acc6ff80510462191c0118e091ff6022c24982770a9a1e6a011c015000e191c11880231d720cec00a80071bfe0144011802f0c8e08c40458493092100be11881c91f85008e00380511bfe005407f80071d6600546ff80b7076100361188434800f005400386391e423824328800d084e10ac011802f1e62069c292852d0116187c3348df7046e132c08c84b4805f004400a4023802a3c8421586390ca238241298e9d00324124339400d802a001c011800c8057149404540238c72194470481a71b621494296852f0c3e19a411b880f09961eac24e80df0899004631c8e52801b001c00a8e0900220f5c16d8243030e094c13d8e9d086e006401b81b71fea046c0eb8381001a387c1e5807302f601c412d88f0801b005470484371fea094c08d818704f6075c0db83d70486382474e801902360e0401b864905b6021470f83cb01fa00ac02e4007801a085400880150046010402482531bee093c0ca8f710c2e186c11b80071e62009c0d18e770bae02ac2c183d7009a10ac33940079ee201ec0ca8215034636bc02b809d1cee175c055858307ae00a40038cd51abe35f40178d8480af160c0f587ab0a660e0c3338206809301040088023009200f402b88290185015e1eb848b135e00cc10140498b06093430d89af0a6d010601180150c860104129824f0c3a08dc11a8056808300542888041007a092c0cf809a8083008c00a824d00821cd409689a880830054321824d0046004411a818707ae122c17189af1d3a11d41d3811b003200dc0e890490702080c0148d8319a635746bd802f8b0e0fea011c0110046160c0178253049e08dc094402f8022008c2c18015017e02dc75f88cb04960ca40174023801a129c020824f04a600540d380230091010600a8041019f092c21a4041849a02fc00a84a7004629b2006c10b002201041298df7019e068c0d3858307ae122c17180d7001a038a067c041049e094c0858237046a) (ReplayFast.packedGroup 6 0x212a00bc0a5003a191c328857f002e00747048f3d007600840708a6f0166083c09880c3018e0f2401181a50a4a393c01380cd07ae16ac1898c6f100a0b2c0d78f670472032c678860701f62052013c0171b5a00ea011c01d0076005c03880e10b8214e4020806701c500862bf8017003a382479e803b062214bc53780b3041e030c0638021019a16ac01181af0195008e303807101790086025806a803b29bc01d8017034202da00bca6f01a6008401d8a6f002e1ab4323823b10d6067428b85c10afe009c13b84330895005e01d802101c20c4443585710476067400d801714de17040118645036a017451e819304e6072c7b984a104ae015403a815d07fa0f2432c85a5055a0f6400e838b014500761fe807504ae128400e80688047008401d886b0b0618ec329803b004221ac0708023012a289a011c03b004221ac2c1863b01c208ec28b801b0b822a1c6f8802280eb095c2508075096501a64c28069099a133c4f8898c80d30154034865d128501a61e48dc30c4218944904055819e2672020c5c10236260a010c02114de05a4356402194de02ec05986ad0c7605dc10781310aea010410980c3016e008406685ab00e20302010c03b018e084c06280bb041e04c42ba83c901921ab431d85c100e2112c803805f07fa032c08e865b013606342d280e700d2270c29c82cb00aa00840ca861d045202bc0df891d09e602b47fc8248815f00dc1bc81f3061e30142188cd90fde1fb405787e880d317042898ebf0a4a01a44c140e786360c8c2918956816f4024356404194de02ec10781310aea02cc1e486ad0c7600ec70480bf016e0cac020833f07fa0e3c06683d70b562fbc5f6818c81c7186428a864710160eec01040e18b82145c0ce8538814721c479580a31ec60b9446c40a38202028c5d840958c82148c04a40dd863e120a01dc03b0c8229bc3568fa10ca23e8c79e80bf0ae215fc063820f026202ec19580dd01bf11bc06640dd866600ea069cf3d0d59026e11e809a819f2554145891e815f02bc7cb86b7153902e61f188ad073500ee01d80a594de1ab2050c5750141027e6e181ed13dd00ee537863b1e7a112c803844f0ae202cc10780cf0b5a04c401d8e090426027c0c6865b0196137c77280c0813f076c0c8823905ae0904772403b94de401c098857f019e02cc2258f3d013e120c01d8041041e0f242d690070ae2112c22790ab099a125405c821702c100ee803857f089618ec2d985130156034c01d811b014a13141ff84b91c1605e40d4818503a102e62d684951b86085c312890c807718ec06985390172382c30e803a814b144c055863b0236382c3cd80a5038e19f2061c13104d21194061403b8076202a06cc3cf0b5a169448140d586360c8c40540d38c7602561928401063a1e0200fc239012a3d3416886451efe007a067c7e711de0a2447a40cd928e1fcc144891081971fe44a68289122d03263ea888f05122252063c0c3122502ee05d89508187252414487f4817f02fc48a40c1817a063432e893b12160a243f640bf8fee0a244a540bd877e0acc15d890a81771ff4144891a81731e6c42540b79f9a02dc14487f708b21fc205bc7ef08e62512059c7fb12320a244a740b1837242e442540ab8c76006c0dc81de8003000414a81e719dd029631d86190c3a0dca050c0a10881028e58e8ba916a6096447340a18ef20d2a04fc6f5053e076a04ec9491f2e253204dc3ed01490256168823e80d701ac2648f4b012a051203bc5b507c6050c1bd88d114463c34089851f00ee19ac1824095812a031a02dc3c90831003e1bd800f0182186402d409987c6082c231405d8a3a0172049c5ab1f51024632d81cc80b702ec02d408f88b60e02042c6650ce501ee115822d1245011e34282e1026617142cd401d808e007432486ac80eb2c7c1458f2280e3190416b82fb026d00ce3a2803280c70f8418e83b9064a0c74233405d84760622023ca6f003a0a02019c2110f15009e7bf81fc803b1924006c05d0462003403a8027003a064409b81110066011c0e584f10136010632082d7047d00ce16b80c9020d007602e801d00820ec4042401d80ea017400686410462007403880b30172023c0da884a803b003400e805d099201d43208231006602cc05e80b901d60ab40118dbd029a16fc03183a88067003402e801d099201d41188a1901461324049401d8122003402e801d00ea08c450c83ef0871007600e80330083017403a823107da2862019c05d00ea08c400e8421001a0c8403880eb06aa08c421086411b5e06240f2807903a900760138075003a13847e5401d80ba08c4320800d0642009c09c848514de01d403880a7016602e407582ad00460f6408b83f31d72021400e8e4f142611c41eb8033022a05fc4ad402780ba0034118802705ae064412281110081009e03a800d1cce130c02e864104621b8c1908511085202140cf807b05ee121c013812102e2027c1234075810a017400680710166067c3208231076201d4074407b80f6024e0908146811f056c069401d8b66007203dcebf0591003602e8231011e01ec0068a1907da10f2006c00d00b9023e047879b010902460d18084811f01c403d805d0c8208c4042827701ba124c1f080e880f701c402e864100f6023c042803d0a22022a047c07100f603b40dc807100ba1904118808f0132))) (q (ReplayFast.packedGroup 6 0xdc44c83c901f2092c01d8ff5023614e408180d907d616fc1eb8bdf21a100860069007000a000c0de805700663ce4113806109060cfc031818704a20f7c018840d07ae008401b4063801a18d40cf81a70a4a0eb2030c00500663ce40018023001a401c2b8805900ae113c31a847b006a276c031825100620182031c52501dd01860bb8069000200dc44c80f90792029c279801b8eda1dc43a28685013a364c00d401da00e0074706818680b30164002894e80b30164001893080b30a0c000405788960032020c891124624ac135892e806b003431a877e80673bc40064023801a112c0118e1f1bed0086001844b004605dc00c4009821e0374004401f87ba09f41898465099a0fdc0d98672801711cc23689788003000401087e88003000400580050fde0afc15e801e8043000400582c30582007e3ea8f450fcd000601680210fee002c029802700661fcc00087fd006e0f14195857508d63e8c3fa400180661fcc00580010ff2196c31a80210fee014c013857f0256007a019c3330015007e3fa801f006d00860058559005a1fd4311800b00a6009c01085ab0b4a1fcc77c87fe8043002c01b8053004e00841e280410fe5008600589ad0ae2014c01380011b8e1fe42e2865b1f1d002e3fd802d006a1fd4005844f00ae01ac2b8864f006e00843ea806300b21fcc2d583130066018202cc02d001600d4035848300421f5403180570ff600dc1e4864f0afe15c422787f50c4601bc2d285ad0ffe1f9c28989c301160ddc02c87f915523e5c3a2876d077a13cc0af821f05e501be2ec818d004a196c3fc406385860afc038402180ae1fec016806b006e0f242bf87fd001600d42418571089e1fd401087ff062a171c287879f08761dcc1b784ed099a1dbc3fc88091d621fca010c05700c601ac0058035006e15c422787f50a2616cc75587f306263fdc3fc903500421d22035c0350ad200b202bc035005a015c013400b805a002c79380268017002c758806b0059002e016800b00d723ac2ec87fb00de00d43fa806b0fee11443fe833f006e0f5c1958d74801701ac3fb802d11d61ff401b80350fea00b43fd80a10ffe144c1e484511fe61334267908300161fe2038c0710fdd01ae790802c80c716ac2d687f31b5a1f9a01ac02d00ea00d43fb806300d500d623d88eb0069018e016905f005a01d40d083210c6a00dc3fd83c90fd218943f382c100fa04243fc80b90836176403187fd067e0cac05087ff00ee046c3f983d706222fbc04f4075805a018c01b87fb0faa01d423d87f700d601f404180050fde22640bb905f0ffa0cfc1958bdb17ba0962041c02d0ff61f5403a847b0fee01ac03e803707923bc403187e90c4a0b0c08487f901061fcc1eb80850ffe417c19f80b50ffa13341958bef0125021601680370ff61fdc050905f0ff9020e01680370ff616fc18f800920461ffc05087fc80fb16ac73d87f280eb112c0164071800a1fa2031cfaf005900d61c98063006901ae778802680d3083c0018937000a2554141880080cf15d422040658002048202ac00310c100ce3118032804f2004013895505060152013c801004e01560018936804f09fc002891e801f36b4007401b91fa3e5c47d40018036417c00180530002136c25b8027096212b430a867706823d4c73b85d6804f000426d80551572009a02ac053096e3bd200dc027000305d403284db01b612dc0338001010a19e408c81ef003601547a889f88003019c06d84db096e07bc000836b00aa0832000c4b700ce036c10384db03de01a41c48001090e0bac04c4001896e136c7de898900ce036c10380e503ba0f542eb8591067e32f400281ef041601f4041806904ca0f04032863502ce187c79480c507e212ac2b880f900d6289c50687e715520002035c071006e01ac04687dc80e31f84046885880d700dc04687df011a0cac23587da80d302244c44067835a2622032c4b71e5d017682f802c80af16042b44055811e3af2029cef1005901460018694805b009c002802c8097000c4934045808a012c8038802805b000c140802c808b000c02282808097012c8038003008a0a0449c4045800a0112025d007008a09fc14380051241011e00188f0808b401c0134041898204ba01dc61b0c2e103401f4025821e137c85540018002009201cc22d045e242201bc037000a243c3f88003055100de00189270742251201ac3e108f618e41c98413063a0cec0aa402d92721c4449040278006015a00ed0410039008e31a803880431ccc023401f87b6114c022400f801e144c13c81cf138600dc0f48aa31e2236643a3401d85b237b200bc6350059000e00e8003002e3acc028819f01c604d200bc017003b000c82f800c802f000c00680030c7608c46ff80b1033e3aca001c0030042005a001c01d002e00ec0118ffb0d5a1704808801f1df6000c36681f5119d000e00b80231ff60074322803b0b82144429982d52022069435683b503f6121c0628da11d6a099c131800305de021c06b87f0804700742bf80a4803b005c00e80219f42029200ec01d1ff6029200ec0a5002e3cf402985710076170453780bf0176083c09880c70656007406f84c107a201941d5401d817602fc195862f002e014c0638f3d041e18ec329844f0ae20c44291900314c209b43a484cd078a1dec55c80cd0b8a02ac06a80350356) (q (ReplayFast.packedGroup 5 0x16ac2d6891111de1314100800f1226245c135890a800700b400b844b000617ac2f182150b8a0bcc03f8087087e2ae40868042802300dc004827f111e002c0168015123a014c013800d0ee21a140338010802b002413f888f1dd223bc1d98ef7006e002413f802d002e002c0018027079200342d6876d0ee21c04342805d123615d42f185c50c6a267c33a890b058e27e401c804e8017002413f802d0016004682f891a8017002413f802d12323e8448a844b08fe244c1ed8037089e18cc068832b084a1d443aa87450ef63e5440d888f1222130c755891d1d360d2c0134009801200b4001905f126500260258019005a002c7d1801b00220b0c312804500060054491807b1262112c704865d02c611cc2c0892d004e02840488385001224d200ac50f0c120064016800b1f46006c00882c3015218940228003124624c449a844b1c12058c2398581125a009c1c2814b001324a4004892e8017006c008802d0a7a006402285710006012c0058fa10896113c491807b125624b4104801506563e541ed81950e921d0c394874f06fe109428780f3126a09541b6400b805a00642258483008a012c005801b00220b0c0918625000624c40b180410b02248c32e853d004e0e1402f8928803700644cf8054802300444cf8016802300b429e80450006006c7d0801711221b340b984c301ca020419f8669006e14ac04480108037000c00b8891124624c408f8019056a197401680450006011c75889290b5e112c22786350c4a15c42c08037031a009a00cc0031211005e0018782802b18bc3198932801b11cc02d4007804a0812002c003000a0034003900700da0074002803d000e003431a8fa30056401a002c007000a061c7a28016800b0034003801d0062001400d8033044e00dc2258635030e00bc7d080e5200e417c19f8021012e019400b8e670a56005400c4017803a003431a8021012e001c82f80051f4600cc1a3803f00f2005a010c00d20be00140198513002d0076129800d000e001422586351bee00bc7d080e51c9e03e40004007801a401c2bf8006803700740064007801a000c803857100b2015c2278033000a008c0108eb10642120c1e680070a5e14ac5138db509ae0c9c0c3824d04a619a417f9021014e04fc266801b14e2260c10a8de10b8a00dc03480290091006e03480370052006c2764007800a000c01080570642120c0198eb107ae12a401181bd1fea00d40038036806b0c2401a8f3100c216cc08d823310d1001e113804d02f6001c039806900a2085c478402180060014011805900ae00cc01d802080c300cc0068f55215500ee30d84a9046605dc22780690002) (ReplayFast.packedGroup 2 0x280010016138c004827f005a112c001803700a6009c0038483122a3aec82f85b31236028448e4007806e002c02980270006002413f802d002e18e47048651122615c482f8eb11222001c00f8916800700b47788011006e002413f888f001600b401383c9001a1dc4342905f123615d4009891d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24036 : (runProg 6 (evenMask 217) (s24036,get4 s24036 0) p24036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h72 h76 h84 h94 h100 h114 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z6714,Z2164,Z2164⟩,(R Z2930 u128 128)⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4886 u76 76),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R u28 Z1398 28),Z5393,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2289 u100 100),Z6876,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3326⟩,⟨⟨Z564,(R (R Z5068 u20 20) u84 84),Z564,Z564⟩,⟨(R u65 Z1694 65),(R Z5594 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z7199,Z2498,Z2498⟩,Z3591⟩,⟨⟨(R u65 Z840 65),(R (R Z5158 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5722,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u114 Z2703 114),Z7844,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3801⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4791 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1223,Z5318,Z1223,Z1223⟩,⟨Z2210,Z6744,Z2210,Z2210⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z430 65),Z4923,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,Z5436,Z1484,Z1484⟩,⟨Z2326,Z6899,Z2326,Z2326⟩,Z3413⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5086 u20 20) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1756,Z5621,Z1756,Z1756⟩,⟨(R u121 Z2551 121),Z7283,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨Z907,Z5194,Z907,Z907⟩,⟨Z1971,Z5764,Z1971,Z1971⟩,(R Z2770 u125 125),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4824 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1280 121),Z5350,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6789,Z2235,Z2235⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z487 u76 76),Z4964,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u62 Z1518 62),Z5460,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2388 126),Z6947,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3471⟩,⟨⟨(R Z699 u94 94),(R (R Z5112 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5658 u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2620,Z7518,Z2620,Z2620⟩,Z3696⟩,⟨⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,(R u126 (R u114 Z2816 114) 126),Z3878⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4850 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1359,Z5371,Z1359,Z1359⟩,⟨Z2251,Z6824,Z2251,Z2251⟩,(R u62 Z3183 62)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4999 u100 100),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1614,Z5501,Z1614,Z1614⟩,⟨(R (R Z2449 u79 79) u103 103),Z7061,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3531⟩,⟨⟨Z770,(R (R (R Z5133 u20 20) u84 84) u100 100),Z770,Z770⟩,⟨Z1834,(R Z5684 u100 100),Z1834,Z1834⟩,⟨Z2657,Z7705,Z2657,Z2657⟩,Z3739⟩,⟨⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6335,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2897,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4773 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),Z5288,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z6718,Z2173,Z2173⟩,(R u57 Z2942 57)⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4899 u76 76),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u28 Z1406 28),Z5399,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6886,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3351⟩,⟨⟨Z599,(R (R Z5073 u20 20) u84 84),Z599,Z599⟩,⟨(R u65 Z1701 65),Z5600,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z7222,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3609⟩,⟨⟨(R u65 Z849 65),(R (R Z5168 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,Z2740,Z3808⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4796 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,Z5323,Z1235,Z1235⟩,⟨Z2219,Z6756,Z2219,Z2219⟩,(R u57 Z3020 57)⟩,⟨⟨Z452,Z4937,Z452,Z452⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5443 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,Z3428⟩,⟨⟨Z655,(R (R Z5091 u20 20) u84 84),Z655,Z655⟩,⟨Z1765,Z5628,Z1765,Z1765⟩,⟨(R u114 Z2596 114),Z7299,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3656⟩,⟨⟨(R Z911 u84 84),Z5198,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1975,Z5772,Z1975,Z1975⟩,(R u62 Z2781 62),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4834 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1313,(R Z5355 u100 100),Z1313,Z1313⟩,⟨Z2239,Z6799,Z2239,Z2239⟩,Z3071⟩,⟨⟨Z491,Z4980,Z491,Z491⟩,⟨Z1574,Z5468,Z1574,Z1574⟩,⟨(R u126 Z2394 126),Z6966,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3493⟩,⟨⟨(R Z704 u94 94),(R (R Z5117 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1822,(R Z5664 u100 100),Z1822,Z1822⟩,⟨Z2638,Z7608,Z2638,Z2638⟩,Z3712⟩,⟨⟨Z1049,(R Z5223 u100 100),Z1049,Z1049⟩,⟨Z2047,Z5869,Z2047,Z2047⟩,(R Z2847 u63 63),(R Z4021 u76 76)⟩⟩,⟨⟨⟨Z292,(R Z4859 u76 76),Z292,Z292⟩,⟨Z1384,Z5377,Z1384,Z1384⟩,⟨Z2255,Z6834,Z2255,Z2255⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z548,Z5049,Z548,Z548⟩,⟨Z1640,(R Z5509 u100 100),Z1640,Z1640⟩,⟨Z2463,Z7078,Z2463,Z2463⟩,Z3547⟩,⟨⟨(R Z779 u8 8),(R (R Z5138 u20 20) u84 84),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1838,(R Z5690 u100 100),Z1838,Z1838⟩,⟨Z2662,Z7798,Z2662,Z2662⟩,Z3757⟩,⟨⟨Z1090,(R Z5255 u100 100),Z1090,Z1090⟩,⟨(R u121 Z2121 121),Z6515,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2903 u64 64),(R (R (R Z4752 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4782 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u122 122),Z6724,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4906 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5412,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2310,Z6890,Z2310,Z2310⟩,Z3357⟩,⟨⟨Z631,(R (R Z5077 u20 20) u84 84),Z631,Z631⟩,⟨Z1712,Z5608,Z1712,Z1712⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7265,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3615⟩,⟨⟨(R u65 Z856 65),(R (R Z5175 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,Z2748,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4802 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1265 121),Z5341,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z6760,Z2224,Z2224⟩,(R u57 Z3033 57)⟩,⟨⟨Z461,Z4942,Z461,Z461⟩,⟨(R Z1499 u125 125),(R Z5447 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),Z6924,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3446⟩,⟨⟨Z664,(R (R Z5095 u20 20) u84 84),Z664,Z664⟩,⟨Z1789,Z5635,Z1789,Z1789⟩,⟨(R u114 Z2605 114),Z7304,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3674⟩,⟨⟨(R Z942 u20 20),Z5204,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),Z5786,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2800 126),Z3863⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4839 u76 76) u100 100),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5361 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2243,Z6806,Z2243,Z2243⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z503,Z4984,Z503,Z503⟩,⟨Z1580,Z5474,Z1580,Z1580⟩,⟨Z2423,Z6988,Z2423,Z2423⟩,Z3501⟩,⟨⟨(R u7 Z714 7),(R (R Z5122 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,(R Z5669 u100 100),Z1826,Z1826⟩,⟨Z2645,Z7660,Z2645,Z2645⟩,Z3718⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5237,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u72 Z2071 72),Z6151,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u127 Z2853 127),(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4865 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1388 u92 92),Z5382,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2259,Z6859,Z2259,Z2259⟩,(R u127 Z3257 127)⟩,⟨⟨Z553,(R (R Z5058 u20 20) u84 84),Z553,Z553⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5525 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7147,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R u72 Z799 72),(R (R Z5144 u20 20) u84 84),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1879,(R Z5702 u100 100),Z1879,Z1879⟩,⟨Z2666,Z7810,Z2666,Z2666⟩,Z3761⟩,⟨⟨Z1106,Z5261,Z1106,Z1106⟩,⟨(R u121 Z2128 121),Z6639,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2911,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4787 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5314,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R Z2188 u122 122),Z6731,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4914 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z6895,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3385⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5081 u20 20) u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1743,Z5613,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z7273,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3641⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z5187 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1952,Z5754,Z1952,Z1952⟩,Z2764,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4811 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1274 121),Z5345,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z6780,Z2230,Z2230⟩,(R u121 Z3047 121)⟩,⟨⟨Z483,Z4949,Z483,Z483⟩,⟨(R u62 Z1510 62),Z5454,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2380 126),Z6939,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩,⟨⟨Z679,(R (R Z5100 u20 20) u84 84),Z679,Z679⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5648,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7484,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3689⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5210 u100 100),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1993 7),Z5819,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u114 Z2809 114) 126),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4844 u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1347 28),Z5366,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2247,Z6813,Z2247,Z2247⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z518,Z4989,Z518,Z518⟩,⟨(R (R Z1600 u79 79) u87 87),Z5485,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2428,Z7038,Z2428,Z2428⟩,Z3517⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R Z5676 u100 100),Z1830,Z1830⟩,⟨Z2651,Z7669,Z2651,Z2651⟩,Z3733⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5242,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2083,Z6219,Z2083,Z2083⟩,Z2878,(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),(R Z4874 u76 76),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R Z1392 u92 92),Z5387,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,Z6867,Z2269,Z2269⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u28 Z558 28),(R (R Z5062 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1666 1),(R Z5587 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z7190,Z2485,Z2485⟩,Z3582⟩,⟨⟨Z811,(R (R Z5150 u20 20) u84 84),Z811,Z811⟩,⟨Z1903,Z5710,Z1903,Z1903⟩,⟨Z2683,Z7828,Z2683,Z2683⟩,Z3784⟩,⟨⟨(R Z1124 u94 94),Z5269,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2159 u46 46),Z6691,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z2925 u128 128),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),Z5281,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,Z6715,Z2166,Z2166⟩,(R u57 Z2936 57)⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4887 u76 76),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R u28 Z1400 28),Z5394,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6879,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3328⟩,⟨⟨(R u28 Z565 28),(R (R Z5069 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1695 65),(R Z5595 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u128 128),Z7201,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3593⟩,⟨⟨(R u65 Z843 65),(R (R Z5162 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5727,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7845,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3803⟩⟩,⟨⟨⟨Z35,(R Z4792 u76 76),Z35,Z35⟩,⟨(R u72 Z1224 72),Z5319,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z2212,Z6748,Z2212,Z2212⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5439,Z1485,Z1485⟩,⟨Z2330,Z6900,Z2330,Z2330⟩,Z3422⟩,⟨⟨Z652,(R (R Z5088 u20 20) u84 84),Z652,Z652⟩,⟨(R u114 Z1757 114),Z5622,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2589 114),Z7286,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3649⟩,⟨⟨(R u114 Z908 114),Z5195,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1972,Z5766,Z1972,Z1972⟩,Z2772,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4826 u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1288,(R Z5352 u100 100),Z1288,Z1288⟩,⟨Z2236,Z6794,Z2236,Z2236⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z488 u76 76),Z4966,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1519 62),Z5461,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2390 126),Z6954,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3472⟩,⟨⟨(R Z701 u94 94),(R (R Z5113 u20 20) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1819,(R Z5659 u100 100),Z1819,Z1819⟩,⟨Z2623,Z7539,Z2623,Z2623⟩,Z3707⟩,⟨⟨Z1032,Z5218,Z1032,Z1032⟩,⟨Z2041,Z5848,Z2041,Z2041⟩,(R u126 Z2818 126),Z3879⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4852 u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1378,Z5373,Z1378,Z1378⟩,⟨Z2252,Z6825,Z2252,Z2252⟩,(R u62 Z3192 62)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5010,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1620,Z5503,Z1620,Z1620⟩,⟨Z2454,Z7064,Z2454,Z2454⟩,Z3534⟩,⟨⟨Z771,(R (R (R Z5134 u20 20) u84 84) u100 100),Z771,Z771⟩,⟨Z1835,(R Z5685 u100 100),Z1835,Z1835⟩,⟨Z2658,Z7707,Z2658,Z2658⟩,Z3750⟩,⟨⟨Z1080,(R Z5249 u100 100),Z1080,Z1080⟩,⟨(R u121 Z2115 121),Z6383,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2899 u64 64),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4775 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),Z5290,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,Z6719,Z2175,Z2175⟩,(R u57 Z2943 57)⟩,⟨⟨(R u72 Z386 72),(R Z4901 u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u28 Z1407 28),Z5400,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6887,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3352⟩,⟨⟨Z609,(R (R Z5074 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1703 65),Z5604,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u128 128),Z7223,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3610⟩,⟨⟨(R u65 Z851 65),(R (R Z5169 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5734,Z1925,Z1925⟩,Z2741,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4797 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1239 57),Z5324,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,Z6757,Z2220,Z2220⟩,(R u57 Z3021 57)⟩,⟨⟨Z453,Z4938,Z453,Z453⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5444 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2339,Z6909,Z2339,Z2339⟩,Z3430⟩,⟨⟨Z657,(R (R Z5092 u20 20) u84 84),Z657,Z657⟩,⟨Z1773,Z5629,Z1773,Z1773⟩,⟨(R u114 Z2598 114),Z7300,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3663⟩,⟨⟨Z917,Z5199,Z917,Z917⟩,⟨Z1976,Z5781,Z1976,Z1976⟩,(R u62 Z2786 62),Z3860⟩⟩,⟨⟨⟨Z156,(R Z4835 u76 76),Z156,Z156⟩,⟨Z1322,(R Z5356 u100 100),Z1322,Z1322⟩,⟨Z2240,Z6800,Z2240,Z2240⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z492 u76 76),Z4981,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1576 u63 63),Z5469,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2396,Z6974,Z2396,Z2396⟩,Z3496⟩,⟨⟨(R u7 Z707 7),(R (R Z5118 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,(R Z5665 u100 100),Z1823,Z1823⟩,⟨Z2640,Z7613,Z2640,Z2640⟩,Z3713⟩,⟨⟨Z1054,Z5231,Z1054,Z1054⟩,⟨(R Z2052 u8 8),Z6029,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z2848,(R Z4023 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4860 u76 76),Z293,Z293⟩,⟨Z1385,Z5378,Z1385,Z1385⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,(R u127 Z3254 127)⟩,⟨⟨(R u28 Z549 28),Z5052,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5517,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2472,Z7083,Z2472,Z2472⟩,Z3548⟩,⟨⟨(R Z780 u8 8),(R (R Z5139 u20 20) u84 84),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1839,(R Z5691 u100 100),Z1839,Z1839⟩,⟨Z2663,Z7799,Z2663,Z2663⟩,Z3758⟩,⟨⟨Z1098,(R Z5256 u100 100),Z1098,Z1098⟩,⟨(R u121 Z2123 121),Z6587,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2904 u64 64),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4784 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),Z5307,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u122 122),Z6725,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4907 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5413,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2313,Z6892,Z2313,Z2313⟩,Z3359⟩,⟨⟨Z632,(R (R Z5078 u20 20) u84 84),Z632,Z632⟩,⟨Z1723,Z5609,Z1723,Z1723⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7266,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3619⟩,⟨⟨Z859,(R (R Z5176 u20 20) u84 84),Z859,Z859⟩,⟨(R Z1945 u46 46),Z5747,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2757,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4805 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1268 121),Z5342,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z6763,Z2225,Z2225⟩,(R u57 Z3034 57)⟩,⟨⟨Z472,Z4945,Z472,Z472⟩,⟨(R u62 Z1504 62),(R Z5450 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2346 u125 125),Z6925,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3449⟩,⟨⟨(R Z675 u46 46),(R (R Z5097 u20 20) u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1790,Z5636,Z1790,Z1790⟩,⟨(R (R u114 Z2607 114) u122 122),Z7461,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3675⟩,⟨⟨Z943,Z5205,Z943,Z943⟩,⟨(R u7 Z1987 7),Z5794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u114 Z2803 114) 126),Z3866⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4840 u76 76) u100 100),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5363,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2244,Z6810,Z2244,Z2244⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z514,Z4986,Z514,Z514⟩,⟨(R u127 Z1583 127),Z5479,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2425 u63 63),Z7027,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R (R Z5123 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R Z5670 u100 100),Z1827,Z1827⟩,⟨Z2646,Z7662,Z2646,Z2646⟩,Z3719⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5238,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u72 Z2072 72),Z6155,(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u127 Z2856 127),(R Z4469 u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4866 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1389 u92 92),Z5383,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2260,Z6861,Z2260,Z2260⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u28 Z554 28),(R (R Z5059 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5540,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7158,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3569⟩,⟨⟨Z800,(R (R Z5145 u20 20) u84 84),Z800,Z800⟩,⟨Z1893,(R Z5703 u100 100),Z1893,Z1893⟩,⟨Z2671,Z7813,Z2671,Z2671⟩,Z3762⟩,⟨⟨Z1108,Z5264,Z1108,Z1108⟩,⟨Z2131,Z6653,Z2131,Z2131⟩,Z2916,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4788 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5315 u100 100),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2189,Z6732,Z2189,Z2189⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4917 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z5433,Z1461,Z1461⟩,⟨(R Z2320 u46 46),Z6896,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3386⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5083 u20 20) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u114 Z1744 114),Z5614,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 Z2547 121),Z7274,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5188 u20 20) u84 84),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1955,Z5757,Z1955,Z1955⟩,(R Z2766 u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4813 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),Z5347,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z6785,Z2232,Z2232⟩,(R u121 Z3048 121)⟩,⟨⟨Z484,Z4950,Z484,Z484⟩,⟨(R u62 Z1513 62),Z5456,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2382 126),Z6941,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩,⟨⟨Z685,(R (R Z5102 u20 20) u84 84),Z685,Z685⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5650,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7507,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3690⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5211,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2812 126),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4845 u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1349 28),Z5368,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2248,Z6814,Z2248,Z2248⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z519,(R Z4991 u100 100),Z519,Z519⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨(R u127 Z2430 127),Z7048,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5677 u100 100),Z1831,Z1831⟩,⟨Z2652,Z7674,Z2652,Z2652⟩,Z3735⟩,⟨⟨Z1076,Z5243,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6321,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2884,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4876 u76 76),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1393,Z5388,Z1393,Z1393⟩,⟨Z2271,Z6868,Z2271,Z2271⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u28 Z560 28),(R (R Z5063 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1672 1),(R Z5588 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z7194,Z2487,Z2487⟩,Z3583⟩,⟨⟨(R u1 Z814 1),(R (R Z5153 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,Z5713,Z1905,Z1905⟩,⟨(R (R Z2689 u20 20) u50 50),Z7833,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,Z3789⟩,⟨⟨(R Z1126 u94 94),Z5270,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2161 u46 46),Z6695,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z2926 u128 128),(R (R (R Z4761 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4769 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1137 7),Z5283,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2169,Z6716,Z2169,Z2169⟩,(R u57 Z2938 57)⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4896 u76 76),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R u28 Z1401 28),Z5395,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2291 u76 76),Z6884,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3335⟩,⟨⟨(R u28 Z566 28),(R (R Z5070 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1698 65),(R Z5596 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z7203,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3595⟩,⟨⟨(R u65 Z845 65),(R (R Z5163 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u69 69),Z5728,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2719,Z7848,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4794 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z1228 72),Z5320,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z2213,Z6749,Z2213,Z2213⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z436,(R Z4925 u100 100),Z436,Z436⟩,⟨Z1487,Z5440,Z1487,Z1487⟩,⟨Z2332,Z6903,Z2332,Z2332⟩,Z3425⟩,⟨⟨Z653,(R (R Z5089 u20 20) u84 84),Z653,Z653⟩,⟨(R u114 Z1758 114),Z5623,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2590 114),Z7288,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3651⟩,⟨⟨(R u114 Z909 114),(R Z5196 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1973,Z5770,Z1973,Z1973⟩,(R u62 Z2774 62),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4828 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1300 28),(R Z5353 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2237,Z6795,Z2237,Z2237⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z489 u76 76),Z4975,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u62 Z1520 62),Z5462,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),Z6955,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3473⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1820,(R Z5661 u100 100),Z1820,Z1820⟩,⟨Z2632,Z7605,Z2632,Z2632⟩,Z3708⟩,⟨⟨Z1044,Z5220,Z1044,Z1044⟩,⟨Z2042,Z5850,Z2042,Z2042⟩,Z2825,Z3881⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4856 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1379,Z5374,Z1379,Z1379⟩,⟨Z2253,Z6831,Z2253,Z2253⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5017,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1623 28),Z5504,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2459,Z7074,Z2459,Z2459⟩,Z3545⟩,⟨⟨Z774,(R (R (R Z5135 u20 20) u84 84) u100 100),Z774,Z774⟩,⟨Z1836,(R Z5688 u100 100),Z1836,Z1836⟩,⟨Z2659,Z7713,Z2659,Z2659⟩,Z3754⟩,⟨⟨Z1082,(R Z5250 u100 100),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6435,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2900 u64 64),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4780 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),Z5294,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6720,Z2177,Z2177⟩,(R u57 Z2945 57)⟩,⟨⟨Z387,(R (R Z4904 u20 20) u84 84),Z387,Z387⟩,⟨(R u28 Z1410 28),Z5401,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,Z3353⟩,⟨⟨Z620,(R (R Z5075 u20 20) u84 84),Z620,Z620⟩,⟨(R u65 Z1704 65),Z5605,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7227,Z2507,Z2507⟩,Z3611⟩,⟨⟨(R u65 Z853 65),(R (R Z5170 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,Z2743,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4800 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),Z5327,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z6758,Z2222,Z2222⟩,(R u57 Z3022 57)⟩,⟨⟨Z456,Z4939,Z456,Z456⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5445 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z6911,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3434⟩,⟨⟨Z658,(R (R Z5093 u20 20) u84 84),Z658,Z658⟩,⟨Z1787,Z5630,Z1787,Z1787⟩,⟨(R u114 Z2599 114),Z7302,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3670⟩,⟨⟨(R Z938 u20 20),Z5200,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),Z5783,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2787 62),Z3861⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4836 u76 76),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5359 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2241,Z6801,Z2241,Z2241⟩,(R Z3092 u64 64)⟩,⟨⟨Z493,Z4982,Z493,Z493⟩,⟨(R Z1578 u63 63),Z5470,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2401,Z6977,Z2401,Z2401⟩,Z3498⟩,⟨⟨(R u7 Z710 7),(R (R Z5119 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,(R Z5667 u100 100),Z1824,Z1824⟩,⟨Z2643,Z7623,Z2643,Z2643⟩,Z3715⟩,⟨⟨Z1056,(R Z5235 u100 100),Z1056,Z1056⟩,⟨(R Z2053 u8 8),Z6031,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R Z2850 u63 63),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4861 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1386,Z5379,Z1386,Z1386⟩,⟨Z2257,Z6857,Z2257,Z2257⟩,(R u127 Z3255 127)⟩,⟨⟨Z551,Z5054,Z551,Z551⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5522 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7084,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R Z783 u8 8),(R (R Z5141 u20 20) u84 84),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1842,(R Z5699 u100 100),Z1842,Z1842⟩,⟨Z2664,Z7801,Z2664,Z2664⟩,Z3759⟩,⟨⟨Z1102,Z5258,Z1102,Z1102⟩,⟨(R u121 Z2125 121),Z6633,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2905,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4785 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z5308,Z1182,Z1182⟩,⟨(R Z2186 u122 122),Z6726,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4908 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5415,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R Z2316 u46 46),Z6893,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3382⟩,⟨⟨Z635,(R (R Z5079 u20 20) u84 84),Z635,Z635⟩,⟨(R Z1735 u50 50),Z5610,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7267,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3620⟩,⟨⟨Z864,(R (R Z5184 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1948 u46 46),Z5748,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2758,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4806 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1270 121),Z5343,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z6764,Z2226,Z2226⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z473,Z4947,Z473,Z473⟩,⟨(R u62 Z1507 62),(R Z5451 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2347 u125 125),Z6928,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3452⟩,⟨⟨(R Z677 u46 46),(R (R Z5098 u20 20) u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨(R (R u114 Z2608 114) u122 122),Z7463,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3677⟩,⟨⟨Z958,Z5206,Z958,Z958⟩,⟨(R u7 Z1990 7),Z5800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2806 126),Z3868⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R Z4841 u76 76) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,⟨Z1341,Z5364,Z1341,Z1341⟩,⟨Z2245,Z6811,Z2245,Z2245⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z515,Z4987,Z515,Z515⟩,⟨(R u127 Z1586 127),Z5481,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2426 u63 63),Z7029,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5124 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z5673 u100 100),Z1828,Z1828⟩,⟨Z2647,Z7663,Z2647,Z2647⟩,Z3721⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5239,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u72 Z2076 72),Z6175,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u127 Z2862 127),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4869 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1390 u92 92),Z5385,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2261,Z6864,Z2261,Z2261⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z555,(R (R Z5060 u20 20) u84 84),Z555,Z555⟩,⟨Z1659,Z5547,Z1659,Z1659⟩,⟨Z2481,Z7168,Z2481,Z2481⟩,Z3570⟩,⟨⟨(R u72 Z804 72),(R (R Z5146 u20 20) u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1894,(R Z5705 u100 100),Z1894,Z1894⟩,⟨Z2672,Z7823,Z2672,Z2672⟩,Z3763⟩,⟨⟨Z1114,Z5265,Z1114,Z1114⟩,⟨Z2136,Z6659,Z2136,Z2136⟩,Z2917,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4789 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1207 u8 8) u20 20),Z5316,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2198,Z6733,Z2198,Z2198⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4919 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1469,Z5434,Z1469,Z1469⟩,⟨Z2323,Z6897,Z2323,Z2323⟩,Z3388⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5084 u20 20) u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u114 Z1746 114),Z5615,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 Z2548 121),Z7278,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R u114 Z897 114),(R (R Z5190 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1959,Z5758,Z1959,Z1959⟩,(R Z2767 u125 125),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4814 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),Z5348,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6786,Z2233,Z2233⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z485,Z4953,Z485,Z485⟩,⟨(R u62 Z1515 62),Z5457,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2384 126),Z6942,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3469⟩,⟨⟨Z691,(R (R (R Z5103 u20 20) u84 84) u100 100),Z691,Z691⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5653 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2613,Z7508,Z2613,Z2613⟩,Z3691⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5212,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1996 7),Z5832,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2813 126),Z3876⟩⟩,⟨⟨⟨Z247,(R (R Z4846 u76 76) u100 100),Z247,Z247⟩,⟨Z1352,Z5369,Z1352,Z1352⟩,⟨Z2249,Z6817,Z2249,Z2249⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z535,(R Z4995 u100 100),Z535,Z535⟩,⟨(R u28 Z1611 28),Z5490,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u127 Z2433 127),Z7049,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,(R Z5678 u100 100),Z1832,Z1832⟩,⟨Z2655,Z7678,Z2655,Z2655⟩,Z3737⟩,⟨⟨Z1077,Z5244,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6323,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2885,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4881 u76 76),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R u28 Z1395 28),Z5390,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2274,Z6869,Z2274,Z2274⟩,Z3318⟩,⟨⟨(R u28 Z562 28),(R (R Z5065 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1689 65),(R Z5589 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z7196,Z2493,Z2493⟩,Z3585⟩,⟨⟨(R u1 Z817 1),(R (R Z5154 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z5714,Z1914,Z1914⟩,⟨(R u114 Z2693 114),Z7835,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3795⟩,⟨⟨(R Z1127 u94 94),Z5273,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2162 u46 46),Z6699,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z2928 u128 128),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4772 u76 76) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1139 7),Z5287,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6717,Z2171,Z2171⟩,(R u57 Z2939 57)⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4898 u76 76),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R u28 Z1404 28),Z5398,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6885,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3337⟩,⟨⟨Z568,(R (R Z5071 u20 20) u84 84),Z568,Z568⟩,⟨(R u65 Z1700 65),Z5598,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u128 128),Z7204,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3606⟩,⟨⟨(R u65 Z847 65),(R (R Z5165 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5729,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z2735,Z3806⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4795 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5322,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2217,Z6752,Z2217,Z2217⟩,Z3018⟩,⟨⟨Z440,Z4933,Z440,Z440⟩,⟨Z1490,Z5441,Z1490,Z1490⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,Z3427⟩,⟨⟨Z654,(R (R (R Z5090 u20 20) u84 84) u100 100),Z654,Z654⟩,⟨(R Z1760 u100 100),Z5625,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u114 Z2592 114),Z7289,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3653⟩,⟨⟨(R u114 Z910 114),Z5197,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1974,Z5771,Z1974,Z1974⟩,(R u62 Z2780 62),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4831 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1302 28),(R Z5354 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2238,Z6798,Z2238,Z2238⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z490 u76 76),(R Z4979 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1553,Z5466,Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6963,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3489⟩,⟨⟨(R Z703 u94 94),(R (R Z5116 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1821,(R Z5663 u100 100),Z1821,Z1821⟩,⟨Z2634,Z7607,Z2634,Z2634⟩,Z3710⟩,⟨⟨Z1046,Z5222,Z1046,Z1046⟩,⟨Z2044,Z5866,Z2044,Z2044⟩,Z2826,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z290,(R Z4857 u76 76),Z290,Z290⟩,⟨Z1381,Z5375,Z1381,Z1381⟩,⟨Z2254,Z6832,Z2254,Z2254⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5019,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1630 u64 64),Z5506,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2461,Z7075,Z2461,Z2461⟩,Z3546⟩,⟨⟨Z777,(R (R (R Z5136 u20 20) u84 84) u100 100),Z777,Z777⟩,⟨Z1837,(R Z5689 u100 100),Z1837,Z1837⟩,⟨Z2660,Z7718,Z2660,Z2660⟩,Z3756⟩,⟨⟨Z1088,(R Z5254 u100 100),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6509,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2902 u64 64),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4781 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z5295,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,Z6723,Z2180,Z2180⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4905 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1413 28),Z5410,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2308,Z6889,Z2308,Z2308⟩,Z3355⟩,⟨⟨Z625,(R (R (R Z5076 u20 20) u84 84) u100 100),Z625,Z625⟩,⟨Z1706,Z5606,Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z7243,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u65 Z854 65),(R (R Z5174 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5744,Z1931,Z1931⟩,Z2744,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4801 u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1248 57),(R Z5340 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6759,Z2223,Z2223⟩,(R u57 Z3032 57)⟩,⟨⟨Z459,(R Z4940 u100 100),Z459,Z459⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5446 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z6912,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3443⟩,⟨⟨Z663,(R (R Z5094 u20 20) u84 84),Z663,Z663⟩,⟨Z1788,Z5634,Z1788,Z1788⟩,⟨(R u114 Z2602 114),Z7303,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3672⟩,⟨⟨(R Z940 u20 20),Z5201,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),Z5784,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2792 62),Z3862⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4838 u76 76) u100 100),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5360 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2242,Z6805,Z2242,Z2242⟩,Z3105⟩,⟨⟨Z500,Z4983,Z500,Z500⟩,⟨(R Z1579 u63 63),Z5471,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2402,Z6978,Z2402,Z2402⟩,Z3500⟩,⟨⟨(R u7 Z713 7),(R (R Z5120 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z5668 u100 100),Z1825,Z1825⟩,⟨Z2644,Z7639,Z2644,Z2644⟩,Z3716⟩,⟨⟨Z1058,Z5236,Z1058,Z1058⟩,⟨(R Z2055 u8 8),Z6087,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R Z2851 u63 63),(R (R Z4177 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4864 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1387,Z5380,Z1387,Z1387⟩,⟨Z2258,Z6858,Z2258,Z2258⟩,(R u127 Z3256 127)⟩,⟨⟨(R u28 Z552 28),(R (R Z5057 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5524 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7107,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3551⟩,⟨⟨(R u72 Z798 72),(R (R Z5143 u20 20) u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1871,(R Z5700 u100 100),Z1871,Z1871⟩,⟨Z2665,Z7808,Z2665,Z2665⟩,Z3760⟩,⟨⟨Z1103,Z5260,Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6635,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2910,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4786 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨(R Z2187 u122 122),Z6727,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5431 u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R Z2318 u46 46),Z6894,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3384⟩,⟨⟨Z644,(R (R Z5080 u20 20) u84 84),Z644,Z644⟩,⟨(R Z1737 u50 50),Z5612,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7268,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3632⟩,⟨⟨(R Z885 u20 20),(R (R Z5185 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1951,Z5750,Z1951,Z1951⟩,Z2761,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4809 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1271 121),Z5344,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z6767,Z2228,Z2228⟩,(R u121 Z3046 121)⟩,⟨⟨Z476,Z4948,Z476,Z476⟩,⟨(R u62 Z1509 62),(R Z5452 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2377 126),Z6938,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3454⟩,⟨⟨(R Z678 u46 46),(R (R Z5099 u20 20) u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1805,Z5647,Z1805,Z1805⟩,⟨(R (R u114 Z2610 114) u122 122),Z7469,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3679⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5209,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1992 7),Z5809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2807 126),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4842 u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1346 28),Z5365,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2246,Z6812,Z2246,Z2246⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z517,Z4988,Z517,Z517⟩,⟨(R u127 Z1592 127),Z5483,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2427 u63 63),Z7032,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3506⟩,⟨⟨(R u7 Z720 7),(R (R Z5125 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z5675 u100 100),Z1829,Z1829⟩,⟨Z2649,Z7668,Z2649,Z2649⟩,Z3722⟩,⟨⟨(R Z1074 u69 69),Z5240,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6213,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R (R Z2874 u87 87) u103 103),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z4872 u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1391 u92 92),Z5386,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2262,Z6865,Z2262,Z2262⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u28 Z556 28),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1663 1),Z5562,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z7176,Z2482,Z2482⟩,Z3581⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5148 u20 20) u84 84),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1897,Z5709,Z1897,Z1897⟩,⟨Z2674,Z7825,Z2674,Z2674⟩,Z3764⟩,⟨⟨(R Z1123 u94 94),Z5266,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2157 u46 46),Z6675,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z2923,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4790 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u72 Z1222 72),Z5317,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z2207,Z6743,Z2207,Z2207⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z428 65),Z4921,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1470,Z5435,Z1470,Z1470⟩,⟨Z2325,Z6898,Z2325,Z2325⟩,Z3390⟩,⟨⟨(R Z650 u69 69),(R (R Z5085 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u114 Z1755 114),Z5618,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 Z2550 121),Z7279,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨(R u114 Z899 114),Z5193,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1961,Z5759,Z1961,Z1961⟩,(R Z2769 u125 125),Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4822 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1279 121),Z5349,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,Z6788,Z2234,Z2234⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z486,Z4962,Z486,Z486⟩,⟨(R u62 Z1516 62),Z5459,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2386 126),Z6946,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩,⟨⟨Z696,(R (R Z5111 u20 20) u84 84),Z696,Z696⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5655 u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2619,Z7517,Z2619,Z2619⟩,Z3694⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5214,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u114 Z2815 114) 126),Z3877⟩⟩,⟨⟨⟨Z267,(R (R Z4847 u76 76) u100 100),Z267,Z267⟩,⟨Z1358,Z5370,Z1358,Z1358⟩,⟨Z2250,Z6818,Z2250,Z2250⟩,(R u62 Z3181 62)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4998 u100 100),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1612 28),Z5492,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u127 Z2439 127),Z7060,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3527⟩,⟨⟨Z758,(R (R (R Z5131 u20 20) u84 84) u100 100),Z758,Z758⟩,⟨Z1833,(R Z5683 u100 100),Z1833,Z1833⟩,⟨Z2656,Z7680,Z2656,Z2656⟩,Z3738⟩,⟨⟨Z1078,Z5245,Z1078,Z1078⟩,⟨(R u57 Z2095 57),Z6329,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2888,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4885 u76 76),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R u28 Z1397 28),Z5392,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,Z6874,Z2280,Z2280⟩,Z3322⟩,⟨⟨(R u28 Z563 28),(R (R Z5066 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1692 65),(R Z5591 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z7198,Z2495,Z2495⟩,Z3589⟩,⟨⟨(R u1 Z823 1),(R (R Z5155 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5715,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u114 Z2694 114),Z7838,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3799⟩,⟨⟨(R Z1128 u94 94),Z5274,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2163,Z6713,Z2163,Z2163⟩,(R Z2929 u128 128),(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24036 ok24036)
