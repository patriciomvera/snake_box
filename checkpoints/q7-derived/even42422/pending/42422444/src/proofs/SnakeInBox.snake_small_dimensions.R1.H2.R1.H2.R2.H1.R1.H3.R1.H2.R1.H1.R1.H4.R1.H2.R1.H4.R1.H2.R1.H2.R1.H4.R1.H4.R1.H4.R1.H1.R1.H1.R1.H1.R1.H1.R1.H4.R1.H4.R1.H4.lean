import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s11999 : Store4 := (node (node (node (node (node (lf 548883) (lf 6107619411) (lf 116558702215196) (lf 8486403096093294919738)) (node (lf 10478164982626875768844) (lf 107598678076773038304280644) (lf 126458065109076) (lf 74768535617544)) (node (lf 11068532859376786243596) (lf 991349) (lf 954848888681562140) (lf 891794094777647124)) (node (lf 12819316918) (lf 3522881) (lf 954857684774584364) (lf 104465953439806))) (node (node (lf 385041) (lf 5839167513) (lf 983080) (lf 116556286296128)) (node (lf 4362346525) (lf 66527500755045) (lf 7822194189957278826520) (lf 747672307753074696)) (node (lf 11215841098488869093392) (lf 7449862207) (lf 100063611633704) (lf 101165136691222)) (node (lf 98530627489893313900199942) (lf 3359067) (lf 5771886644) (lf 98530627489893313900199942))) (node (node (lf 46732801155093) (lf 6241869909) (lf 837769590141796359) (lf 8486529204579442917448)) (node (lf 15302230181) (lf 61030211084331) (lf 85767678656540) (lf 855758700957646856)) (node (lf 101717107957927) (lf 3244303) (lf 116554273030184) (lf 1044943972181000218)) (node (lf 114912455598217) (lf 3375481) (lf 126451891093556) (lf 114912455598217))) (node (node (lf 84122774184073) (lf 778273) (lf 15704342592) (lf 1053954471044661324)) (node (lf 57727112224777) (lf 7449960527) (lf 6863008536317934354460) (lf 4966268940)) (node (lf 12752216242) (lf 3178801) (lf 819749695953223724) (lf 891813892429758502)) (node (lf 1704141) (lf 3383707) (lf 918834385313693750) (lf 1704141)))) (node (node (node (lf 73735) (lf 5704818709) (lf 128653330300956) (lf 8412670162993851039802)) (node (lf 1286292) (lf 127558718603428) (lf 15435874390) (lf 675614712641273864)) (node (lf 1417380) (lf 991351) (lf 85767947468828) (lf 6125039689778361270292)) (node (lf 175926222913568) (lf 3260743) (lf 1026915279752052780) (lf 8560181067388035842110))) (node (node (lf 3288473613) (lf 696393) (lf 1053936877918584839) (lf 128649974693952)) (node (lf 2885984291) (lf 66527500754985) (lf 954846689523826712) (lf 8560036922513145774088)) (node (lf 3691421747) (lf 3187075) (lf 102262634922024) (lf 8560226081394077073430)) (node (lf 1638599) (lf 3514795) (lf 109956934729780) (lf 1638599))) (node (node (lf 14228324501) (lf 761933) (lf 109963645616186) (lf 954875276960628812)) (node (lf 56628540153895) (lf 15973834978) (lf 774704901304713244) (lf 747678904554258444)) (node (lf 105015642742935) (lf 3277079) (lf 1035953265466703912) (lf 8560226086891635212320)) (node (lf 58829979623499) (lf 3506553) (lf 7822257256844736544822) (lf 58829979623499))) (node (node (lf 101715094446217) (lf 6913040483) (lf 125357748158536) (lf 116556286312532)) (node (lf 58827831894059) (lf 1958065) (lf 819740900128636956) (lf 891800691847462924)) (node (lf 12752216242) (lf 3424565) (lf 7822257251347178405932) (lf 7305766428382346068006)) (node (lf 5436465223) (lf 85772107743256) (lf 954863182332723254) (lf 5436465223)))) (node (node (node (lf 1122313) (lf 14295908500) (lf 12482723880) (lf 109956934729792)) (node (lf 4228128799) (lf 61029942616135) (lf 126459138850916) (lf 720650709317664776)) (node (lf 7449485359) (lf 974951) (lf 85769960767516) (lf 720657309206052884)) (node (lf 55530505150531) (lf 3244363) (lf 8634112148975479734316) (lf 8560226107782356140102))) (node (node (lf 5436219409) (lf 991257) (lf 524340) (lf 918844280918343752)) (node (lf 55528357404707) (lf 57731139051561) (lf 83568655597592) (lf 74773099266056)) (node (lf 3959873587) (lf 3449251) (lf 8053588008) (lf 855771894291628058)) (node (lf 44535120453701) (lf 3228009) (lf 112158239719476) (lf 44535120453701))) (node (node (lf 84023517546404981246148614) (lf 6376087639) (lf 126456320278586) (lf 112156226535500)) (node (lf 15436529831) (lf 7315742821) (lf 8412490002516081475612) (lf 81368826675212)) (node (lf 1515702) (lf 3522845) (lf 837764092583641132) (lf 90164919877668)) (node (lf 44535388921925) (lf 3375485) (lf 954863182198341686) (lf 44535388921925))) (node (node (lf 10404224882845128286226) (lf 15504023779) (lf 116561923440716) (lf 125351037190230)) (node (lf 10994736881380318601250) (lf 811059) (lf 837755300651417628) (lf 855775192826560524)) (node (lf 4362592311) (lf 3359031) (lf 954857684640202796) (lf 1071947978161864742)) (node (lf 7449862223) (lf 10201284632) (lf 1026920777310191670) (lf 7449862223)))) (node (node (node (lf 42333143932933) (lf 6376054855) (lf 14227767336) (lf 112158239719488)) (node (lf 6375596059) (lf 8781695141208057757862) (lf 15704457322) (lf 855758700152045576)) (node (lf 1450033) (lf 16577781943) (lf 4295393320) (lf 1044916484390502420)) (node (lf 125907840344261) (lf 3178833) (lf 100061329932340) (lf 1071984262045827146))) (node (node (lf 1220629) (lf 12765570287955625001034) (lf 737332) (lf 1026930672914841672)) (node (lf 55528894308389) (lf 128108608659657) (lf 8634031073187070640152) (lf 855785093397463048)) (node (lf 1387172460461588500) (lf 3244301) (lf 112155958018088) (lf 855775192826560538)) (node (lf 57729796874311) (lf 3482023) (lf 116556286296116) (lf 57729796874311))) (node (node (lf 1491095) (lf 6376087639) (lf 14227767360) (lf 112158239801420)) (node (lf 26940786663433) (lf 7315693613) (lf 954848888547082268) (lf 91262015455244)) (node (lf 34638576050203) (lf 3195179) (lf 1026915279751774252) (lf 101166210170918)) (node (lf 100344827939109294114947084) (lf 3473789) (lf 7822320307239519846454) (lf 100344827939109294114947084))) (node (node (lf 18143888236557) (lf 59930162520101) (lf 126457528238156) (lf 126451891093590)) (node (lf 59926403964965) (lf 2023603) (lf 85769960554524) (lf 8559964871516177481748)) (node (lf 12819316918) (lf 3350935) (lf 8486403088396713525292) (lf 1044936280431722544)) (node (lf 14027432137) (lf 10469310492) (lf 102260353269818) (lf 14027432137))))) (node (node (node (node (lf 9518817198302440767492) (lf 1736915) (lf 10469687324) (lf 900822188109135930)) (node (lf 10738704532) (lf 107598678076773038304280612) (lf 128657088397396) (lf 720650709317550088)) (node (lf 11812577444) (lf 958565) (lf 954848888949997596) (lf 81368826724372)) (node (lf 35738356162593) (lf 3547567) (lf 8634031084182186917932) (lf 1044943977549987910))) (node (node (lf 647215) (lf 712777) (lf 954857684640038919) (lf 6040502336)) (node (lf 1319068) (lf 57731273498697) (lf 774702704563159064) (lf 6494001586253917896712)) (node (lf 11215908654132681310224) (lf 210014640652382) (lf 954865381221548072) (lf 1044936278686892054)) (node (lf 98531217785703672605851654) (lf 3391835) (lf 6040322100) (lf 98531217785703672605851654))) (node (node (lf 46732801187861) (lf 6241869901) (lf 954863182198259719) (lf 1026930674257133640)) (node (lf 15302230181) (lf 59930564976683) (lf 1026906483658653724) (lf 891787497976676360)) (node (lf 105015777091751) (lf 3260687) (lf 116556286296104) (lf 855785095008075808)) (node (lf 128106595131529) (lf 3408249) (lf 128650914381876) (lf 128106595131529))) (node (node (lf 88520954929289) (lf 761889) (lf 983104) (lf 1026937269984608340)) (node (lf 57727649128457) (lf 13503516619794991923246) (lf 819740898383806492) (lf 747685501624123404)) (node (lf 12752216242) (lf 3211569) (lf 8412535047308448284716) (lf 101166210433062)) (node (lf 1679556) (lf 3408255) (lf 918834385582129206) (lf 1679556)))) (node (node (node (lf 188423) (lf 102762974726246480931749908) (lf 10469965852) (lf 1026922976333447226)) (node (lf 10738704532) (lf 125909249589412) (lf 15704342614) (lf 7010438362724686807048)) (node (lf 11812577444) (lf 8121147495) (lf 1026906483659030556) (lf 720657307058569236)) (node (lf 4765294659) (lf 3293511) (lf 94566053756972) (lf 1044939574134685758))) (node (node (lf 5435957261) (lf 991317) (lf 128654404042796) (lf 8053768256)) (node (lf 2886000675) (lf 57731273269289) (lf 83568655499288) (lf 855758700152176648)) (node (lf 3959857203) (lf 3195139) (lf 5771886632) (lf 1044917583902130198)) (node (lf 15436677319) (lf 3391845) (lf 109959216431156) (lf 15436677319))) (node (node (lf 14228357269) (lf 761885) (lf 116560715481146) (lf 954875277229064268)) (node (lf 88859811120685952352403462) (lf 15973834978) (lf 6862963500321660567580) (lf 81366679191564)) (node (lf 9076653869361651925158) (lf 3326231) (lf 125352379449384) (lf 1044923081460269088)) (node (lf 12175256455500821782594) (lf 3539321) (lf 837769592020877366) (lf 12175256455500821782594))) (node (node (lf 101715631349897) (lf 7181475939) (lf 126457259802696) (lf 1026937269984641108)) (node (lf 58827831861283) (lf 1908913) (lf 8486322014807327686684) (lf 87965896540172)) (node (lf 1564735) (lf 3473717) (lf 837764094462738476) (lf 855775193632063526)) (node (lf 7449747535) (lf 10200973336) (lf 954863182601158710) (lf 7449747535)))) (node (node (node (lf 40134926016521) (lf 117112082825364) (lf 524328) (lf 1035937872303685696)) (node (lf 6375612447) (lf 61029942616103) (lf 15301804132) (lf 738665108095582216)) (node (lf 3154468903) (lf 974935) (lf 8634103132980131954716) (lf 8560009907512451268628)) (node (lf 55530505183301) (lf 3342667) (lf 1035922480349102124) (lf 1044943972181196870))) (node (node (lf 1543675923) (lf 51133398212635) (lf 13422362676) (lf 954873077937373256)) (node (lf 55528894275619) (lf 66527500509225) (lf 7822320290746845429784) (lf 828759097586614280)) (node (lf 12550856883) (lf 3383707) (lf 1026930672914726952) (lf 891800691847462938)) (node (lf 4899528773) (lf 3359083) (lf 116554004594740) (lf 4899528773))) (node (node (lf 84023517546408279848181766) (lf 778331) (lf 12483231802) (lf 1026932871938097228)) (node (lf 15436529831) (lf 7315742797) (lf 774704905868115996) (lf 1071938082556772364)) (node (lf 12416630936) (lf 3309863) (lf 94562295382060) (lf 828759099465662500)) (node (lf 44535388921869) (lf 3391869) (lf 100061330014262) (lf 44535388921869))) (node (node (lf 10404368998033204142098) (lf 15772459235) (lf 13690912844) (lf 8053801046)) (node (lf 1417261) (lf 679987) (lf 85767947288604) (lf 104465953177612)) (node (lf 4362592303) (lf 3359035) (lf 1026915279751872556) (lf 108863999754282)) (node (lf 5436465229) (lf 125354526933016) (lf 1053942375477067830) (lf 5436465229)))) (node (node (node (lf 42334217805837) (lf 5839052823) (lf 15301640232) (lf 116554004594752)) (node (lf 4228112407) (lf 9076843046387410583718) (lf 7822122132363240767512) (lf 891787497707880456)) (node (lf 35737416622121) (lf 1693419988264583272) (lf 5771788328) (lf 720658405899059222)) (node (lf 125908377215173) (lf 3342673) (lf 954865381221548084) (lf 1044949469739335760))) (node (node (lf 29139004465171) (lf 12765570287955625000986) (lf 15301640244) (lf 1053952271081717832)) (node (lf 55528894341157) (lf 15638241481) (lf 83568924213272) (lf 101164197167112)) (node (lf 1499191) (lf 3326221) (lf 112156226453544) (lf 104465953177626)) (node (lf 7047028807) (lf 3359091) (lf 125351037157428) (lf 7047028807))) (node (node (lf 1253401) (lf 6376087631) (lf 704576) (lf 1026932871938129996)) (node (lf 57727649128487) (lf 7315497005) (lf 85767678754844) (lf 2818785292)) (node (lf 1414164371814629418) (lf 3260715) (lf 94566053478444) (lf 855775192826593318)) (node (lf 100344827939107644646129676) (lf 3506557) (lf 900819986804178998) (lf 100344827939107644646129676))) (node (node (lf 15944730714125) (lf 59930430971941) (lf 13691191372) (lf 126451891093594)) (node (lf 26941055082509) (lf 1859795) (lf 900805695434719260) (lf 747678904554307604)) (node (lf 12819316918) (lf 3408193) (lf 7822338316140471222316) (lf 891817192172601406)) (node (lf 14027423944) (lf 10469408796) (lf 1026922976333267002) (lf 14027423944))))) (node (node (node (node (lf 872488965) (lf 51132995625029) (lf 10469720092) (lf 8412634134196832010298)) (node (lf 10738704532) (lf 107598678076771388835266596) (lf 14228062292) (lf 855758700151930888)) (node (lf 11812577444) (lf 958549) (lf 8412670146501176623132) (lf 1044916484389945364)) (node (lf 175926223028272) (lf 3211591) (lf 954857687056285740) (lf 1044949475108126800))) (node (node (lf 9961593105864873607174) (lf 991319) (lf 125355869110316) (lf 125351037157440)) (node (lf 1319064) (lf 57731273498665) (lf 774702706844860440) (lf 828753600028393480)) (node (lf 1450156) (lf 210014640652350) (lf 1026922976333217832) (lf 855766397539041302)) (node (lf 98531217821735768226848774) (lf 3408225) (lf 125351036977204) (lf 98531217821735768226848774))) (node (node (lf 117108525703317) (lf 6241869853) (lf 116560447045686) (lf 8634112164368642523208)) (node (lf 1867941) (lf 61030076604459) (lf 1053928081825529884) (lf 891787499318853640)) (node (lf 105015777091735) (lf 3326223) (lf 125351037157416) (lf 1044936279357980704)) (node (lf 8560226109437932765320) (lf 3424633) (lf 837769590544482358) (lf 8560226109437932765320))) (node (node (lf 101715094462601) (lf 663585) (lf 13422477384) (lf 1035944469373567060)) (node (lf 10920688686960707141640) (lf 16040935654) (lf 7527091322972686172188) (lf 87963749056524)) (node (lf 1556667) (lf 3375413) (lf 837764092986343468) (lf 1044936279760633894)) (node (lf 13960323268) (lf 3539327) (lf 8412634131997808754742) (lf 13960323268)))) (node (node (node (lf 319495) (lf 117112149942421) (lf 11543085096) (lf 102262635151418)) (node (lf 2214846491) (lf 127558718357668) (lf 983126) (lf 675614715862499336)) (node (lf 3288719403) (lf 8121147479) (lf 85769960734748) (lf 7010483405318030360596)) (node (lf 5033746499) (lf 3342663) (lf 1026915279752085548) (lf 1044943972181033030))) (node (node (lf 3288604689) (lf 8120868889) (lf 11543707692) (lf 1053967664244621376)) (node (lf 1351717) (lf 66527500738633) (lf 819738700836945944) (lf 891787497708011528)) (node (lf 3557187619) (lf 3227907) (lf 125351036977192) (lf 747685501624123418)) (node (lf 1884359) (lf 3424613) (lf 112155958018100) (lf 1884359))) (node (node (lf 84022336846697872777953286) (lf 6241820701) (lf 12482953274) (lf 8634031101774372962380)) (node (lf 1491111) (lf 1949931) (lf 774704902110019612) (lf 855765297221763084)) (node (lf 9076626847213796245654) (lf 3162395) (lf 126451891093544) (lf 828753601907441700)) (node (lf 12175328519692063694914) (lf 3187075) (lf 837769592289312822) (lf 12175328519692063694914))) (node (node (lf 50031738724379) (lf 6778806307) (lf 128656283091016) (lf 116556286345300)) (node (lf 10994520702001000833058) (lf 974947) (lf 837755296893321244) (lf 1044923081459761164)) (node (lf 35738356244535) (lf 3506485) (lf 8633913990591875072044) (lf 891803990651093030)) (node (lf 5302214727) (lf 112160387203096) (lf 8412670160794827784246) (lf 5302214727)))) (node (node (node (lf 1245321) (lf 117112082825364) (lf 13422362664) (lf 109959216431168)) (node (lf 2080595991) (lf 57731273252903) (lf 128658296356966) (lf 747672307484540936)) (node (lf 4228243499) (lf 974903) (lf 94562295316520) (lf 8781370836397368541204)) (node (lf 55530505150469) (lf 3457357) (lf 100059853537332) (lf 1044949469739221066))) (node (node (lf 1812111379) (lf 52232909840411) (lf 13690830900) (lf 954873080219074632)) (node (lf 29140078370853) (lf 13282196222757367775272) (lf 900803494129762328) (lf 7010555456314998652936)) (node (lf 1387172460461703204) (lf 3178765) (lf 1035937872303685672) (lf 87965896540186)) (node (lf 57729259987013) (lf 3285391) (lf 116554273030196) (lf 57729259987013))) (node (node (lf 84023517546408279781031942) (lf 778327) (lf 13422362688) (lf 1035940071327055948)) (node (lf 26940786663461) (lf 7315742765) (lf 819740897712701468) (lf 82465117093900)) (node (lf 1515672) (lf 3408169) (lf 918828887084269612) (lf 792723699337134116)) (node (lf 42336231399437) (lf 3416479) (lf 100061598449718) (lf 42336231399437))) (node (node (lf 1286173) (lf 15772475619) (lf 13690945612) (lf 1035953265466703958)) (node (lf 26941055131685) (lf 13651122103079349665842) (lf 1026906483658850332) (lf 1044943972181000204)) (node (lf 4362592287) (lf 3391803) (lf 1053936877918748716) (lf 1044943972181000234)) (node (lf 5436448785) (lf 126454038577176) (lf 100063611895862) (lf 5436448785)))) (node (node (node (lf 9887652997286160605188) (lf 712789) (lf 15435874344) (lf 116554273030208)) (node (lf 1318945) (lf 9076870068535266164902) (lf 702645112806801432) (lf 738665108498317320)) (node (lf 35737416605737) (lf 893021) (lf 954863182198259752) (lf 1044917583901573142)) (node (lf 125908377247941) (lf 3391829) (lf 102260353220660) (lf 125908377247941))) (node (node (lf 29139004497941) (lf 12765561280206010400794) (lf 15704342580) (lf 109959216545864)) (node (lf 55528357404677) (lf 128108541542600) (lf 1026904284635775000) (lf 101164197330952)) (node (lf 34638307581975) (lf 3162383) (lf 112158239719464) (lf 108863999754266)) (node (lf 114912455614661) (lf 3391859) (lf 128649974693940) (lf 114912455614661))) (node (node (lf 1677910037) (lf 778333) (lf 15301640256) (lf 1026932873280389196)) (node (lf 57727112241161) (lf 1957999) (lf 85767947190300) (lf 104457765601292)) (node (lf 1414164371814629402) (lf 3326251) (lf 7379517379178834346028) (lf 828759099599880230)) (node (lf 100344827939109294114897932) (lf 3539325) (lf 900819989085880374) (lf 100344827939109294114897932))) (node (node (lf 18143888187405) (lf 57731139018789) (lf 14227783764) (lf 1035953266674679908)) (node (lf 11068532859376786292748) (lf 1859763) (lf 8412634117704157593628) (lf 81366679240724)) (node (lf 1564858) (lf 3440961) (lf 918828887755554860) (lf 104465953275966)) (node (lf 1728595) (lf 109961632350236) (lf 102262634971194) (lf 1728595))))) (node (node (node (node (lf 1409392645) (lf 6241820693) (lf 1026906483658555399) (lf 918836586618650682)) (node (lf 1310877) (lf 127558718603460) (lf 737366) (lf 6124985639985762959368)) (node (lf 1441965) (lf 958517) (lf 8634031075386093895708) (lf 1071938082556821524)) (node (lf 175926223028256) (lf 3227975) (lf 94564040491052) (lf 127555697705054))) (node (node (lf 1140957193) (lf 8120885273) (lf 126455380754476) (lf 126450683002944)) (node (lf 10805805208) (lf 66527500755017) (lf 83567179104280) (lf 747672311242735624)) (node (lf 1466419) (lf 210014640521278) (lf 1053944574500093992) (lf 1044917583901966358)) (node (lf 98531217821735768159698950) (lf 3490145) (lf 8053588020) (lf 98531217821735768159698950))) (node (node (lf 10470228117) (lf 761941) (lf 12214796342) (lf 1035937873511891016)) (node (lf 1368103) (lf 13355938164705535475786) (lf 85769960357916) (lf 1044909887320735752)) (node (lf 101717107859607) (lf 3227927) (lf 8053768232) (lf 1044923081460105248)) (node (lf 1044945627757707400) (lf 3449251) (lf 7527109351664846848054) (lf 1044945627757707400))) (node (node (lf 88520954912905) (lf 1585318752055590944) (lf 13422510152) (lf 1053958868151484500)) (node (lf 58827831877675) (lf 16040927409) (lf 7822239228152575868956) (lf 855771894291628044)) (node (lf 1532082) (lf 3391797) (lf 7527109346167288709164) (lf 1071957877524906022)) (node (lf 5436465227) (lf 983047) (lf 8486421108292781178934) (lf 5436465227)))) (node (node (node (lf 581639) (lf 14295908548) (lf 426024) (lf 1035930176930496570)) (node (lf 2214846487) (lf 1892455) (lf 983130) (lf 675614717204676616)) (node (lf 4228259887) (lf 8121147447) (lf 1026906483659063324) (lf 7305631310497920057364)) (node (lf 1613893) (lf 3195211) (lf 1026915281094344748) (lf 1071965570347909190))) (node (node (lf 5436088337) (lf 991305) (lf 12482723892) (lf 126451891093568)) (node (lf 29139809902627) (lf 66527500738601) (lf 954846689523925016) (lf 74771757088776)) (node (lf 3557187603) (lf 3318163) (lf 128649974513704) (lf 87963749056538)) (node (lf 1646665) (lf 3457381) (lf 112156226453556) (lf 1646665))) (node (node (lf 84023517438318590189256710) (lf 6241755165) (lf 125356808634426) (lf 954875279242330188)) (node (lf 1884327) (lf 1925346) (lf 774704903854850076) (lf 891794094777597964)) (node (lf 9076653868811560468630) (lf 3277083) (lf 819749693805723692) (lf 792723697592254500)) (node (lf 1679437) (lf 3219847) (lf 837769594302578742) (lf 1679437))) (node (node (lf 50031738707987) (lf 7181492323) (lf 13422755912) (lf 1035944470581657684)) (node (lf 10994736874783114616866) (lf 974899) (lf 8412553052910864777244) (lf 90164919828492)) (node (lf 4362592315) (lf 3522869) (lf 918828887084367916) (lf 1044926379994988582)) (node (lf 6375989319) (lf 116558433779736) (lf 954863184614424630) (lf 6375989319)))) (node (node (node (lf 1638537) (lf 14295793812) (lf 13690830888) (lf 1026932871938015296)) (node (lf 4228112411) (lf 61029808136231) (lf 15436021862) (lf 74769609474056)) (node (lf 7449468971) (lf 7986798647) (lf 1053936877918584872) (lf 8560226080294565445652)) (node (lf 117111747322053) (lf 3490125) (lf 954863182198259764) (lf 127550328913994))) (node (node (lf 1812127763) (lf 50033349713947) (lf 14227767348) (lf 109957203279944)) (node (lf 55528357437477) (lf 15638257893) (lf 8412670144302153367576) (lf 7305703361494888349704)) (node (lf 1387172460461703188) (lf 3195149) (lf 109959216431144) (lf 1044923081459761178)) (node (lf 5436416071) (lf 3342703) (lf 1026937269984591924) (lf 5436416071))) (node (node (lf 1245335) (lf 778319) (lf 13690830912) (lf 1053954470104973388)) (node (lf 57727112241189) (lf 7315693645) (lf 918820090991247388) (lf 1044917583901540364)) (node (lf 1531963) (lf 3457321) (lf 954857684640104492) (lf 1044936279626416164)) (node (lf 100344827939109294114947140) (lf 3441021) (lf 100063611715638) (lf 100344827939109294114947140))) (node (node (lf 18143888236565) (lf 1876069) (lf 125358016593996) (lf 1053967664244621398)) (node (lf 26941055131661) (lf 2023651) (lf 1053928081825726492) (lf 675621309711040532)) (node (lf 4228341815) (lf 3522875) (lf 94566053576748) (lf 127550328913962)) (node (lf 12396576851988690042896) (lf 128653061865496) (lf 954865381221597242) (lf 12396576851988690042896)))) (node (node (node (lf 9887797121271134814221) (lf 8120885333) (lf 15704342568) (lf 1053958868151468096)) (node (lf 2214830097) (lf 1908841) (lf 954846689523728408) (lf 7010501413119470108680)) (node (lf 35737416605713) (lf 208914994790492) (lf 100061329932328) (lf 7010510428015306260502)) (node (lf 56630687899719) (lf 3490133) (lf 116553870213172) (lf 56630687899719))) (node (node (lf 46731190542357) (lf 761947) (lf 983092) (lf 109959216578632)) (node (lf 1409189) (lf 1925227) (lf 918820090991149084) (lf 7305766411889671651336)) (node (lf 11437512784544503578662) (lf 3211535) (lf 116554004594728) (lf 104458571202586)) (node (lf 110514274869385) (lf 3252619) (lf 8053768244) (lf 110514274869385))) (node (node (lf 2214797335) (lf 778321) (lf 15435874368) (lf 1035940072535146572)) (node (lf 57727649128485) (lf 7449960551) (lf 85769960456220) (lf 108856348983308)) (node (lf 1414164371814563866) (lf 3457325) (lf 7822239236948668891180) (lf 855785095410728998)) (node (lf 13960323268) (lf 3359103) (lf 7822338321638029361206) (lf 13960323268))) (node (node (lf 10478164982626875817996) (lf 59930162274341) (lf 125358553464916) (lf 1053967665184194660)) (node (lf 11068532857727317475340) (lf 135255098540210) (lf 918820093944234012) (lf 855765297221812244)) (node (lf 1564854) (lf 3473729) (lf 918828890037256236) (lf 936853188446388286)) (node (lf 6107603027) (lf 112160655638556) (lf 900822185827434554) (lf 6107603027))))))
set_option maxRecDepth 524288 in
private def p11999 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8941178632853b0a741e145c38c6a088c33445bd8b8608942de432980620ca2331c2250cc51fa60c487e906351fc611285ba8fdf1fa43e241c583f20aec0cc81c48fdb0f143f247df87520f0c3f247db82de1f6a31ec2290456087431e47d585e604da3dbc22b043a16fa373c24f0dcd08de04b8236824700b409147a586021e923dac23f0f6918ae168862a8f5f05c43e447ab817603fa07ec7a901f91d8e18983228e670a9405b82d909c11cc617e829a815709cc144400d81560032310c21d044a1882397c31b03060f0a396c08f005a013a390c20305fd085617d82148e37039c3d0471186361f2c09b43df87be1f9207dc0fb0f9d1c3617781368dd30e1c1a0428184d20a0214ec36702710a6614e82f705311b7e36f873300f61ba236fc07d00ee1b7a385c30906450e161c281ca8dff05bc3e6469187861a1e1b381348d0702e41af46818d021a0c03d86908d0301f403b868086f308fc3ec436b86d604d21aec38107c90b8e14a8686822708942854055812a00dc02a400d82260032077c0ef06ba0de417146fd835a071a37bc26b05010ae613882b88dcf0b6c00d86e587260e540ee4239847e094c11c46db82e2061a36ac30707dd084e0c782128d9b066c0e342b985720a1a365c18d065512460628108827b0104366815902790dae1d7836a886f04a409b43fb87f6106c150841c87f70aa41578490827b04f436643ef8f6e0d7a1f5c26b0505010636d804100f201ec38540418db61b2c03b86e4807f072411c403d808200f41f5804307dd00f601f803d086d01061f483fb0082100209ec6d9027a1bdc38d807d0da91b6639686fb00fa1b6236ec393075e0a0236dc6db0e5e01f437e46cd8dba1b34386807b0dcd1b7636e873088e308ac23846dd8dfe01f436e46cd80ee01e436646eb85aa039c1e8837302b50f7e1ef83c08da31eac18d462b84d6069a2c3c37b030d013e005804e89db1eec1be42e18266058212dc25b05c20c8a270c26905050f8617d828687bb0c1c1c943db86020ea20afc16f02bd0f6615d828687af0b7419143d58336085a1e9c19d05150b2613982c882c705ac0b1423d848208f21e7c045042108f60ff823c879b09d41644237822a056411b438f871e1df21e3c3bb02f90efe11f832c877705fc1dcc13302cd0ede13a82ce8317062c0d0434784e60b3a1a1c12b02b50ce61b3837b03090cd60348014811b0e0418f40718f72069a026c037011a0ce419a834706860134038813b02ae05e21d8c31f0702061a090c37106c902a608680f501520484077406780ce0052078c11501e1048e0878122850b184431541a786060a120d1c00f0345068600781a0834b003c0d340cb801e0692006c00d01950156005805480a3002c02840538016014a026c00b009904de183813682730c1c09c420b860a082a09ac30702690c6e180831a85030c0c140428386060a0a1d6c3c707590ea61ea83ba80070efc0014383877e0ec21a9c3cd06a50e061c1838086ef0e0c1bb436f87060dba1a8c38306a10e9e1d483a6873f0ea41cf439787520e5a1cac3b907290ebe1dc83ae85eb0f8417a43b387c20eca1bcc379076d0c7e1ee831e877b0f6c18f43bb87a60c7a1c9c3d9063d0cb61eb831e85eb0eec17a4003865a000a1afc3070fbd0d6e1dc835e869f0d3c03c80770da10d3e375807b0e2103c604b815900e203c41ad834e871f1d8c09e872086b309542c3434d86f20e4a0efc1f903bd0d0e1e6834c846f0d640784233846e08cc3d740258686009219ec4e102e213b2030c06100290ca6012832906790e161c283cf071d013e01287d5009d0d161a2802486a70cf4012418387aa0ef417a41238306048a195c003004a0d4c195438d86f20e3219fc33f00491fae11f820104a208ea3f2c3010fc90ed608e8188873705bc0c2437587aa0dd21adc3b506b50cee1cd837906751fa61e2837c8fcf0c6c18f83c307aa0f4a1abc3b906ad1f96184831a87470f541d143c5878e0f121cec3d507391f8e183812b026d1f861898255064d1f7e095813487bf0f841ef87cc80c7018c00a47db860e04ac3ed47dd81de0d66012835306b11f6e09a87c102b90dce1f0837286c70c1c09a87cb063504861ac836302410cde1e783368f9f1f3c09047af85ea0c7c3d783ba8fb30ccc19347d7879e0d621a0c34100490e1e1df838686c70f3c1b147d38fa600921a3c3bf068d1f561a383bf06811f4e1a1834900991f461da834e86a70f3c19f432f865e0d4a3e7c02506c20f3419e433387be0ccc1e8c3d1063d1e9618487a48f831f041b947cd86120c9a3dec7bd06e51f2e1e1836787aa0d9a198c3c506620df40c2439982320612194c329073207da3e3c31f04ce1f1c1e947c9862a0c9a1b8c3e106e11f1e1ea83a48f8b02840c3436986d2061c198837c8f870f7c3e0c3e106c91efe09b87b7863e1edc1b443a187c20e823dec3e107811eee1e3836886930ed41a447b9863e0eb43dbc3c707ad1ed6129826680d701ac00a41c18382005a3d9c31f030a0f4c1ea837a8f63090c0e482d304720c7c1d087af87c20f423d6c30106360a0c3d5c3c307570f541d547a9863e0d7c1dc83d88f4f090c0e4823c8f4b0c6c19283c10f470f841ef47a1826205b40ad479f847e1e76128820104711846112822f0c21176e112822f0bb518ae31582230c29) (ReplayFast.packedGroup 6 0x4762238315030201642298463026e0274041813d081504162498421054a125c1db8105077205f2082c4990842124c170845308c603140a48105085a047405b80e70e9d05260848124801b00343858496801b003419f821b091905160c681ed036a07541c281a2801b003434b86af0d6208d4247400d83961a4c0068059028a1aea006c48f0d260a3c19f814907160cbc0068058829306340f6828f034a01640a282550d79003609d8149001a1a5411a86a683970cfc347868d031a1a240f78235051e08640e68701039508660f78391070e08640d246938d3a0b84229849308421a4c21f469d82a210fc24986b905c2114c2108693818a02e434f869302b21a7235cc44708c605c435c46bf82b21afa19fc33f0d351c2e2498709854a1082380c1c9091d0cfe19f848e853b0a743f24215833a08541e946fb85a6093c1d446db863a088615782208d9f092c4104663842e065c25a413782de198c319403b825e00ec09b415d82de0574319405180660142178c2f102691b2613486dc8d8b0b443dc46a981721292110c0b90441037e06f80d50d511b0e18482d9107919fe129870a807f080401f46618ef60a543af44a389461d5c3bc80d50ec9128e25180df01ae1d72251c75301b61d321aec35d0db50a5e182824d07510a4e149876f0f1a0a5c3cc429385261db4148877085270a54149878e89431284367434d869a1b22250c70f00f21c021a6c6fb00f21c221a2c07d00f61cda19fc6c5046a1b0a141c287018908863d682ed05050486090839681b3128411040118022128c06c43378cfe0b5c33040ed831a07b40078095068a0cfc1a687d7066e072c076806d003d09d613a81ac906b07b40c681a082bb05741bd481f84920ea20aec37502b91fae03687ea901b010c21b415d825605721ecc19b07b10a2e10a828a8597207c16542b983360ae23e9c24710191bde16886f68017002c3e9482f80161ba2404c30310111f2602187e28e5f094c3e445ef86121cba14dc319053517662ec85ee808b011441747ed8b861f2e41a882e8f8705bc3e1835e8f83170c3aac19d03c51d46095874289db02d427646ef81ea0612327c2470492193a07bc6ef0eaa03dc3a8477f80720274041474382de05722ecc22f0bb10da61b481348e5f0c4c41d45cd84a61732319c16f030d13b631984ed06bd177612985d48bb3176411585dc8d67039c2c045d78b9e175a352c3010e5d12ce11582310965175e2fe81770bad19ce3bf82650e85173612a867281b31de406c876486470c9419187f302de094c2e645cb82de05c42e545f7845617220adc16f02b517d62fb81770ba1173e0b8816f0b9d17be3f685ee8b0b0c242fa44a389461d7406e86b28b030d7c0b787c0894b1f2c1af44a381b6038c35244a18942087c11684a28943160411384a0844316142c58221094920f605d87ac90770c4433c48398b2602ec2e047f586de1fd211dc23b07a117d618983150be9198e1ae8324897b089411884bc8ca308ac33143ad84620fda177c22b09050a0e177828284130b4418180bb065a1eec1d682088a83091c2a04637844a1edc2d944bb844a08bc25d86510c9a18da41bc225045616020efc19703bd12ee112823109751fee0c78216841318ac10481388cd707243ce435984a60d62311c2530c4516d6123823f0cd50fae123823f0b690dae1b583ea8c9b065c416464b86061fea11dc3a10475160e123864a8af715ec16d82d30b0515ee32682d50af51e9e0ff87a68c97092411f864a8fdb08a42ee463d82520c3c09f437d830e1fb41be4633823a06122e1c63d0c66170a336c23f0cd920d60228088906720cc11782230b7d20ce2d585a9844a16a2418c231044a12aa2d7c249047e16ba25ac231044a08bc25a482f814a021a3dfc3070f7d178e124823f0bc518c6112822f0c6119461128650905b011410b462384aa188a3b1c2590ec520ae0d4829a905302d41cb47ad8fca1eb41e182f10d0d0bbe177836a8c770894117863a8ce3094c338482782e21f82412c2530f5d144611f824b0a21208e11f824b09b9189e11286268c7308941178638904308fc27947e981421fa240fc2fd02c116261128588903b09c415b828690070b44401481b82e2098c12e818706ba1f2240cc249049613f240bc2d30ca5205605086da8b0f0ea405081710b0d204e124824b09ad204611285a0901f04743d9480d847e092c281433186620c6a405c16b02c91b4616886d10ded200608c880090130b641d44515817602e428a47b98f721bda402c36f1009201e0b582e0900b0bbc09a480385aa15ca1ddc3bb02c9156612a832287330b4416a855885e705ac1cc427d827204dc17982ef041609f418d4801813a06221cbc129026903fe3d480fe83b7006c1de839703b50ec605083b08fff089428046218c42186a3fec2250c911c5608c81028e0f0b4c168865c8da71c1c38a80790da50a2613882b70511138605c84e08fab1f5410545e9844a17a22f5c1710bd51a4634887e48ff709ac16887f98f720a0a348c1290d21152615982a70a911fde1d483e30fc119c612a8670841f067410741e5833207923fac2f302691fce18a817106491cbe137830b0e5d1f063e083428f7b05bc3f287bd06851f2e3e587e48f871f0c192470d83320ae2334c3c3063518d61d4832d07861eec386831a8c67)) (q (ReplayFast.packedGroup 6 0x23e112822b0c3500060f4808f00be06dc10d8000814b06c40c540838122043c1a94075822a0d02035c53100a70894295404f822e03ba025c22f0965011e24d822b093900de01b816f02e217da01bc22b0be900ae01680a8803b00ac0e981e7006e007201ec08f0436014a01bc33b03ed0006027882f00020682013c5190a2a14b2002c005004e00dc13b8083007a011c20e8413051202b420783bb061210440b785810fb60d7c036836507f21e8c3f68325009201cc160806a807b00140138037056600f41dd844908a220740cd8094807b00141598037004e020c01e804b05a6031c0528075086a012421940a588d6012423c407582560a24056835f06ca0dcc03a80a500da1d0a03ac7ed0f9601be0248470809708fc1a3846108da1254144881d087a02b40c7819b02561f6c1af807502de01b41b681ff06d210241cf877f041500f60138083000a08fc01b8347060200f424a8289023a10f201ec15702fa020c00282b3047e0c041e8837307420ea41f18037004e0c2412d804b01a607fc01e80c7039208e201ec005007a016c0418027006e0acc11f80d300de0c041d483e306f605bc3d98633043e1f3406d811b0e5a08d4392877d0ed601660a3805881a70c041d483e306f6034c061c16f0c6609843e6404b8096030c069c45f08aa0ae422c40c382de057c19282c50e7d012e3d3823d018e05bc0af82c5064900de00282a9004e09dc0238083054e1054024841703920b4c137823f051e033c180829f07a20ecc16382dd035a0a4a013c00501a60abc207800501a60abc01383b7083e124409280c3081a0ab401b8083047e02ec10480f7083207240ef804a81bb02ec35940d785a20b6421583b7084d034e22e80d301ae0ee422740d78876106c062816f09da042421240d38836031414f80cd02a2052425140c788ae117c3868454814b0ff438683fe812b112c10f844c810f08ac112847c8107001403ec225090d01d624183b7090100f601e8831000901260fc81e4808308fc21c403d814a00f40208075010601240ef807280eb092c20287d30486077c1ff4041807a010411f8466808300f4052800505660104041824b07f1011e20f8347083500f6043803d00ea011c052807d000a198c118800507e20fb40e483f7068e037a03ec34f018e1cd403e86e0810f0294002808707d2089c2014041810e011a01ec0a5000a012404180dd0092034c0528083007a00141808041018e025415080e1076e035c16183a9077a1efc19683c3073e04ac09487bb04fa112c1dc844481c30fd4116848081bf0fcc1db82a107e9034e00280a500920d1c041803d0602035c06980dd87d208b420040d7890608b41fb40d3818e01041a382c505861b4c19687bb027202b414482e4818f0d3c381409587e608b423f4073849208fc23a406b86020fbc208404b800a11dc1578416806f001423482af0829009e1fd800480330d743d74005800a06a424780270032001401b847b091e08fc247804b0926066c40e81ac80970b5c18183a907a20f8c1d0804b09320edc24b82cd06220f5a025c03f091900de0f0800503f206a2013c25109190066002801904ea0b3a00cc00509321214182848f04a607fc00c87b108f5006624281e103c606f4114846e802308fc3fb400d80360772004c24b0761001621080190932003406e800908c6012c06684470022114c02c817902da1d6c39c86f10ed61c7c3b480eb01d2009c0028095006e07b43654011853e00340258011019a059c09b80d280230334210812502a20042025c00d078e0b84229842101c2038c231843f004b0d7c1b3837b073500661a38493054a0edc24b400d853e031c02580cf092e1084006806b01da128a006c00d0032031c025849708420aac237829f068e0ee42298499019e041401281c501ce037c23d842d05a604c4090404b8032012c1dc84528097012c0068347084204640638463087e039424b80cf00e61d8439e80d702b20ce41af407385220a54172876680971084063800d024a125c155846f068e1264067829f00d6071423d82d3026201cc366804a826310fc18387cb0212193c08ec0ad07dd01ce06384970816028c34082e300e501ae03583350106102c03982950db20d3403b807b0dc503960638497019e0414072806b066a0104041840a81cb1d6414a8772818f003414480ad00320a7c138829b023a04640638421087e118c072835506ae0d9c1bf835f030a201c229412182fa114c21f8463081604ac0b787db0d0a01e41b4411d851203b608380be80330a7c00c80ed019a0ba414c40ed81da0062082c6ad052a1a82076c12501a7111c24b842102a210fc18b80c901a604a40b2816b021204fc056812081a705e4069844708c6114c24b816d0cc101ce36f84a0804b1adc14a86a2803305fc0068347020a0f9c223849908c6059402c8453023a05b434c86ab0d0a1b0435a868b01d2039c075802903da063404a803701da009419581c90fa20064039411d8d5a1afc34d410588c6111c0b2845302da033414f8157020a125c0a88660820b033414c82dd023a207419a8067038219ca006c00d020a124c38484970606111c14f80cd08420a6416e83b709320c54168826b026e05fc0b4846300b2114c08e85cf0fe604c419a83e3071e1dec3af873b0de60eac06b8233028a069a09bc2f90e61) (q (ReplayFast.packedGroup 6 0x8403d806900ee1d54068405d804201a42de807b00ee1d54094830f000a017427b4077804201ec03b85bd01b205c418780050fde0c6a06cc005061e0c6c1e183670a26077426240778b7a01dc316405d80ba187a03bc30f000a0c6c1e1836703ba14ba034c069000a00842de8691015a0c3c03b80d58e2a1fa203bc02100f601dc068c22b0a0d01de03b830f000a0c6c1e18367004216f421b80390d2202b431d819b051502561128656803f064400f407b84560c3c034800506360f043d180210f96209c3334077804201a4187800506360f043d18077104e195a03bc06900420c3c002831b07821e8c124811b05ae209c33b406980420894314402180ee00840348637045e040415d85a880d3008403b8047000a18dc11785a9029e0c3c18d83c3060201ec37d8434804301dc00280210d2202b40bc804b0b850086002807700d20c3c18d83c306ce10dc01c83010042072437d880d0ff9008601083d50c6101a603480050d2202b403b804702120eec0028691015a0a24187831b07860d9c21b803906ea034441b871b012903461dd8129000a0f3c1ea81fd0d4a08bc07340c98fda029e0fc81da80f7204c0f284d680ef0c3c034800506360f043d1807703a60c3c002831b07820dc41e1836700f607842a2407b861e001418d83c10f46209a03bc00500d2206c16880f680d31844023800500ee023c15d819b07aa0ae403480d10eca189c064841280ef001403b808f061e0c040338811025219a413583ab03061bdc0fe821280ef00e400280171021011e1d68231008e0894256404d8b0a03ba023c30f000a0c6c1e183670396011c06c82d501ee0134103843700f501360e58005008e0364118807b061e0c6c1e183671052127a025c2bb01d5011e1188153009a0c3c00280a706360f0c1b3816d0096011c06a822b000a0284125874501ee0aec03b40d5894e2034257404d800a035411881cb0099079616980f6809b013411584a8809b0c3c18d83cb07020f0c1b3804c80430b4c01041cb800a05b6418830f06360f0c1b383ab086e00e410b84b50396066c25e40d584620894258401d872e001400e80d5105205b200ec517003a149a0f0c17101a9077605c839683b707943f640d5861e0e5c19880d50c79074e41385ba839b145401380b70aa5008612480f6802b008400a41bf857606fa088c3030659038615780e081b7093c06d40ff822203fa041c02d010505b60b6856c83971fec37b41c984561ffa0e2c30104d61b4410282f48387091c2f6411d8402096408e41c1845617a20dfc19b051906f612482470bbd069e12581a6836f091c12584e6836b092412584be83630414401862c834f092427241a58abe087c2b0419d8b2e087c2cc4187844a146a073c6010c8a15e430980e702520c043d0816d06ea1bac1bd8263030d0666138882a82b3091c12584d8827b0924199813c817f08ac05f414f833620b20a5c4db0b4204fc2ce406980d21bf2085c22b0af504060ce83e1041d03ee0b787f6819b0b64168859080b30b5c40f402181f6008407d80590a65032e08c810680cb052c032814e817f089429f408b873216f203dc07b0952089c2d9407b843e08b4255407985b60402033c2250c4901861298129061e0c04397806107be0f8c13d868680c707c43e7406184a60de202ec0430e210166154864080ab063c01c821680a309443e3404d872e10dc0568039007b022c400810a80470c340774021855e0a8429a401f83ea0caa00ec16d0dde1e8200bc12902b1005600a80170cfa0ac4323401785560a9432140158a6e152c151854c800f1d2c132879a8003005c00a8001000e033a00ac2bb0189001e0628271050500060e18005038200540008729038201643c24001802a099400080bf01e606bc00f80630df21b5c39380070e3a01ec00e401f835e1c4c3768747000e0d1400e4015819a00040df81c1035e04ec00a87170f22017410d801f00a1005606781af051e008c00a834b071a008200ac13b000200f400a805b0e0a086c028403d84360152011c1bf04be1e4a010c1e90041007e1a5838d106a1e52000c061019a04ec03381bf038206bc067828f00021e443ca81ed0079000600f833500c2019c0df80010f05007e067828f002a016c03080cd0276019c0df81c1035e008c01e8791003e03cc05f403d80420e241a4803c8043086c065401f80421dd437a878d0e8204540e980790f12013400f406180c20cd4391406780ce00540348744832f0834101418b84c2097c3a4410d821a0d020c0c521045614720bfc17f0cba0b6c2c7417f85b20b5c2bf4179841e0bec1e941698622094c193415f86061b120acc30f0e21055e1808634829305bc1be4145867a05bc0bb84e2827f02843194131825602e40984077896e0b4425c405f80ee18ca000c02f000100f602f803c827b0c4c2ac403f848600fa09bc2af0d5102960f480a482630b441b5412585b21eaa07dc2ad0a9100a601480fa8243095400cc0a100310476122806d0475021601c808482370c043ef410585a20b642ba41018036093c3d4810081ff07ac19440f7861e03be18087e681db05bc3f040eb83320a32074c2a106160d8a055c2bb015503962e585d281c70b6c16b858c81c302e4095836281bf0c1c3d940db85b6076a069c2db0036093c07f40c7832e085a054c2470cd9) (ReplayFast.packedGroup 6 0xc7c03880ff86de0bc2006c24f0019007e0f9801e801b0b6c00640e78602039a07cc0050fc903de112846481eb0b7c3e1404782aa011a06fc26b00e1032e02c83c2819309cc1ec40a98a1a067c27d40a782de03da011c0050045001e0c580068107048c041836080ef18dc03b409d8b0602a404e831d07d60884065409d8fa603242da4025804a0eec30740858daa02b438a80de804b00942e0404f84ae013a012c02506be0dbc07f40258c5e05bc012834306ee03fa012c0ad004a046407a81030b250096317816f030a0e040124055813a0152012c3070c5e05bc0c2802506f602b41b383750fc60d0c01c8085063e03e40848592810b02b40428109107219f410a80a70cdd03fe31783e501da19e2073c31f100a03ba070c39d06ce0a5c049c24d0271018e0b780e1054205243de86c30f4a0f7c198802d0126045c03140d7800a1b0a062c0a102b900861c0836f06ee008204ac6150c7e16ac27d860300da1f6a034c2c905ce041a02fc53102de14a2022c00f03da0d02013c05f004e169405a8572808300141db8041008a039c03482d105ae0252034c7fb00d1010613b828f03c6063c062810901ae01a402086c304421032073c5af0db6039a07bc0050f4903a618685ba80b30c0c02c40cb847e150205fc5ef064d029e120867a810b092432f40778f6e16e2030c24b047e0894284405f84ee073202ec0bf044218da02ac0850fc5014e3618568806f0b6402e4017800a042c00e805f002e0edc184831b07820f2c3d1838102ca05ac01b87c50662046408180ad0d2213a40b484ea806f005c0b2816b0c460f7a00bc05f006e014c0e783090fca0f0c1e083c907960d9c1ba87a3074e0e0400b832300aa092c01080e901421fa40b881750642099c22080fe80ab05141ef822504a6142200bc7e507821e8c1e1830906061b3c02a806100ee005c3488129007209e40ac818280ef1f941e183a30bba17542e283df0fd601da030c14509e61cbc271405f86120c6c1e087a300c2017c099880b01d1017e00e85a30202165201bc10b006e0c2418d83c107961e8c02f830906360f241d383c10f460f0c1b38053039e032c07b80e9045602843f4817102ea029c3da844301fe19fa07bc3c10f4608ac281882509cd032e00e812704a619fc07b83de80bf0e0402f81330142032c0c4413389aa209426e405f8456167a01bc0610b0a0c6c1e5838100be00dc3e281c880c3161418d83cb070208940a5405f8fca0f0c1b381270456017c03085d0824f18742ea880d09e5042e029812706120c6c1e1814f03be0c6c1e583810266042c08d83c10606054c00b8691025200e413c82f502b307f41084153845e1572099c54f026613220a7c6c310462022093c30906360f2c1c083c306ce049c0d2814f0266203440a8570829f133426784c902e20182099c8150aa5049e16c86c302b2046a085c23f0496133a074c0a106f9014e029814f01d20a84099810a81d301ec056869100f602b400e80e9076e179a074c0e9024e04ac0b385c6829f014c0a74133876e007203dc133000a02ac0b6807b0c2e13f4050814902c61812099c07b015605b430b84fd0bca0064129865a80f702ac0b6807b1032054a03dc07b05b6069c055816d000a04cc03387e507960e040b0816d015616220d3c0ab02da001403387e507821e8c06c87f102ef05e40ce40d98a1603b4277407b82ee0b6c0b680ab0212036403d419d844a182a0c0c2250be105e61e183cb06ce0dd41c0802082ef02ac0b6806682c704cc0b140d98ac6006412980d882db05b40c08177044206d4110817882ef06040028176811b0c0404641638142058c1be418185b205b408482250af905e600280ef061a14e207fc22f01fd0156034805502ad05860b082f3020504e6021813904fe1f520bbc813023505b612482d702a7001408d405382a60b5c02982211025054e16b8053055e046a029c053044a14e2029c2d702da014c0da81530602161a0b6c2250981054e112851e829f08942d64069860201a417686dc80f701ec268414d85b20b5c2aa41118086055a080c72f0cfe03de0b582dd059502ae08480f7037e03dc00280ab0b06040207bc7ed01ed042e112865481ef042c061c0f7000a06fc184831b07820f2c3d18381050a0ee411280c3045e17fa085c309000a0c0418d83c30b8602ac11582250a02192437d866682030c2408580ee81fb08bc2d440f7868e0072075c707066d017605b805c81cf08fc124853a81cb02fc2a3821d0a8501c6181807081c70b5c18f40d981c6196a06ac3030d910346127801b01f9029e2f5861c80f70b6c27e407781ca05dc2e585f880bf17d40b781710b91017618187f8809b021c242821d0919011e067814c80431d4402f87e2803b007401082250be5008603b804d00420074023805d036e029c2ec4077809a0c74010801d008e01740e1819d0442060202ec23f049613a432685da809b01ec00e8021009a176c15d8100809b00740028225009a0b442f84021803a011c0108077037a01740d3407b803a070203bc005003a01dc11285e080ef0b4c026405d829e176a010c01d0bc6007401080050099008616882d30bc900761dd802100ba16f4187800506360f0c1b383cb07020f041b88375003a15d4414852e80d30c6c1e2811080bb0c3c010800500ba16f434880ad01aa)))) (q (q (ReplayFast.packedGroup 6 0x77c061805a80af015c03e405b80f60eec026805b00f901ee03d80b5011a0264002809d00d502661dd807b016a023404c805f000a027609880ca8133024c03d80b5011a001404282d1019501ee1dd804d03be02bc04e807d00f6116c0b7828f00420f9404c80be806f02dc01b80ab0199028e04783470145033606f805881970edc02c40a9860e0c7c3fa823a80d31e7c22d400d81260e4c006839503ae02a2006c09306060e4c064839500d2008c006801881930c0c08040c7835e068a062c1af034101560d78054802706e400940c38376004a060c1b3002502be0cf8012803f065400f4051847e0142019c3b50065028603080a100a502b60c9801281570edc05a40a980d202ec03640a78fc2116a051c2d70009000624887cb0001001600284928073001401c403d800a00f204ec0050151017e002805e813700140754099800a173204ac00502fd024e0028510811f001423d408d800a10fa045c0050919021e002846280fb0014306407b800a16fa03bc0050bf901b6002857e80d300142d84067800a1962032c0050c31018e00284fe80c30014269405d800a169a02cc0050931015600282b480a700142bb404f800a181a025c00508a5012600284f8808700142784041800a14a2019c0050a7900b6002858a804f00142a34023800a156a00cc00509bd005e286800580460d1c00b805300321fc402a802d0009005e00c83bb033900160468027002e03e400c8033000a087c305400581f200cc1e18367008600643e4800509e9009e07c83c306ce00640218017004e17ec1af80ad00f600ae0ef8284804f03e40248042800b03e41e18367000a010c02080f300460afc0138019080e13bc1af80af005501261e087a30032036400c8176802f005c02082e102d603e41e583810032041c08c818500cd005e00c80168087006404687f08083021c04680c100c900ce00c86210b6e14140bc8608804f0eec00c80270a4a03e41e087a30a8a03b42964027845e004c03b822b030e148c002822f00261294056804b015500961db81aa8033006413b849080330094030802501f20f0c1ce8367009200141dd8301013a0ea416880330032132c03185508033009402483bb01f20f0c180809d07520b4401983cb070200642a9813f0991006601280f907860d9c024812b06be04dc0708019099900961dd827700aa0d9c00280f90782009c01280490082010c168808b00da15b2021c02500b901061dd8301020a15942a985750c420ea4184804e804b0124020802701f20f043d183c500aa0eec13b80250aa2154c045804307b500961808025077e011a012c3bb04ee0b4406681b1085200942b64027804e012402a83bb00d201642b34069804e01a415f80f907821e8c02a807d0602053402183a8804f009c0ef83bb00920afc1158032804f01241dd8027044a15aa013c0fd04ee0afc07c805506ce04ac1af81370032009a03ec36700db04ac1af8683003101a602480f9019615ba030c06100cb01ec0ef80c880c7024c126811080a7089422d40338c4200142ab84230066014a02dc1df00af088c0094055878603e200bc0170301011e03e848e805b0d9c002804680571f941e5838107821e8c1e183750ea21ef40a486ff0736029c04c8117005a07c43ee401d85ae01c407f806e80330f2c1c083c306ea18cc1cd802b02b5005e09d801700ce04ec00e80190276015c00b83b700a9015e00b8112803304ec00b8057055200642614057802e05c4187831b07be0f2c1c0881504a6143a00cc671003101560908674809f04ac0e2404780aa0522019c30901f20f043d183c306ce00141af86ff0f7a029c03180b3009d00961848062802703dc1dd86030c7e16ac30a87ed09f601b4062400b80621f3a003c16f010900060128005014600043e081fb000d000600081ad004a033c03483bb00160a1c17e82f70026071c0be806480270bdc17e8057008d002e0cd804c800301a401283190002066415c804c800300941dd806901860c64138814100020ae439040018186051c0a18141051200040aa805b04e202b440e8319011e04ec3f685cd012a001417f81970f161ddc39586c70e32017c08a809b0066004c00581a90f2607b43cb40c3811e00142e6878680d30eec0a8801d02f6175c2e68780804b0eec03480c3015a0adc046802508a6126421f80c708c5032611780f6818f0c4407a40c385d6040a05ac489044a0092047c3b70045014e029859a811b0d1c0114089854a138203bc0c9004501be18180e280c309dc06040498092035c2184049800a0c2418d83c10f460b6407786c3077610bc021c25d0dfd00f627f80a10c3100e629880a1098d00de13482a5006d008e02482ef0112194402180770b860184002808f004602340ab80e7039200e405680e5007a02d441b40438b860b4c0374023800a03bc073802302ae0c2c056804302121992044c04905de0b4402e404980920894245404980c2001402482d10235012602480c3011200e40308005018e0b4c11281df0ca5031e077815701d101260618061000a089408d82d3009211ca061c08900720184002863b01fa055c1688639018602b414e408980c20014044822f044a1194063807b015a0f5409180e70216192c40b41238b7a192c2dd410b8cee0b5c32b41098e1a02aa030c061013a092411f84ba8203) (q (ReplayFast.packedGroup 4 0xd64050801f0f8d004e181809307a20e8401680c9008e1e740e880a100a1000e013805b012a024c00283030006005c0318393065a0f441ad87bb0742006405d8047026a004c3ce82590cd604bc09681d5015203c4092401381760072001c05b012a024c00283030006019418f8381007a00ca001c02700b60254049800f000a0c0c00d8003015a06441c9831f07a20ebc1ca838106a20e8401781d903d2004c03f8097008e1e7403480a502e6062408f86e8805f0014181809300b6025400183a9074a0e4c1d78191015a009c0f681d100261ed40234013801e0c0c04880390e6602dc06380d300f2027c1c3810c8007009c02d80950126003c0028303000602441c980370dce036c1d781e9005e063404180d100ea0e1c1c1801302be0a040558058802707a400980c500aa0a4409e4003804e016c04a8093000a006c0078303063e00dc37380db07020d440f4818d00fe020404b803500e202f40588003006206240354031821e00c4022407186060e4c1d786e701a601e4038862b006209b411b402780b6002600480950126001418183d10f46029c0498095000a0c0c40780270126001418187f680130254002830300a60024030405b80f6016c02681df0182024c002815f00b20edc05a80af01aa0b64016407b809a077c061405b809a) (ReplayFast.packedGroup 3 0xedc00a82bd0f250006003804d03be016400080050776015c168830302de011c06e80110059001e015804c800701343e583bb00b6001418180030092019403b82d708b604740234003800602341dd805b01260014005806300860b5c003400b811a016c049800b000a003601083e500de03b4033400b811a0eec02d8093000a0c0c03e804f05ae0f741e883af0742010404480b5008e19ac0654003804e016c04a80050006014c0b981750606024c18f8381065a1eec030806d00a6003c011803b002602cc00b800b01420622005c023017201b4049800f0606002c372800d03da00a2005c00f03d2002a00bc0930606))) (q (ReplayFast.packedGroup 2 0x9643b1803f05ba01641e680b50112017a006c7cb0099000600080a30135002e003800102de013a004c093000e0004002800d0012018c16b8084800f116c12a800100ca09241dd8077000a0b5c189830300ba01bc3ec836f06be02e402f400382de01f2000c04d03be20cc023804d03be0004012800304a6) (q (ReplayFast.packedGroup 1 0xc1c02c82d301f5000604683bb001a024c00080050606000c3fb800900f9000e002830307760034000800701260e4c1d783d107421e8c02380030016) (ReplayFast.packedGroup 0 0x1dd8001009a1d54043808d068e022c039808f0096)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11999 : (runProg 6 (evenMask 217) (s11999,get4 s11999 0) p11999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h63 h64 h69 h84 h90 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u111 := (R (R (R (R (R Z2452 u79 79) u103 103) u107 107) u112 112) u127 127)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u109 := (R (R (R (R (R Z2345 u77 77) u101 101) u110 110) u111 111) u125 125)
  have good : Claims4 f s11999 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2095 57),(R u69 Z4084 69),Z5527⟩,⟨(R Z678 u30 30),Z2581,(R u69 Z4572 69),(R (R Z6715 u70 70) u77 77)⟩,⟨(R Z1102 u30 30),(R u62 (R u57 Z2966 57) 62),(R Z5012 u107 107),(R Z7061 u77 77)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z3619,(R Z5268 u107 107),(R (R Z7738 u28 28) u111 111)⟩⟩,⟨⟨(R u7 Z305 7),(R u44 Z2246 44),(R (R (R u69 Z4184 69) u84 84) u124 124),(R (R Z5615 u96 96) u124 124)⟩,⟨(R u48 Z774 48),Z2668,Z4774,(R Z6806 u85 85)⟩,⟨(R Z1205 u56 56),(R u63 Z3231 63),(R (R Z5100 u84 84) u124 124),(R (R Z7251 u28 28) u101 101)⟩,⟨Z1787,Z3733,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1787⟩⟩,⟨⟨Z456,(R u62 Z2354 62),Z4313,Z5693⟩,⟨(R (R (R Z912 u81 81) u84 84) u90 90),Z2723,(R (R Z4912 u84 84) u107 107),(R Z6850 u101 101)⟩,⟨Z1369,Z3385,(R (R Z5149 u84 84) u109 109),(R Z7381 u77 77)⟩,⟨Z1857,Z3858,(R (R Z5410 u90 90) u124 124),Z1857⟩⟩,⟨⟨Z574,(R u48 (R u44 Z2461 44) 48),(R (R u69 Z4456 69) u96 96),(R Z5748 u124 124)⟩,⟨Z986,(R u63 Z2839 63),Z4952,(R (R (R Z6926 u70 70) u77 77) u101 101)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z3545,(R Z5213 u107 107),(R Z7590 u28 28)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),Z3881,(R Z5455 u107 107),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u44 Z2151 44),(R u69 Z4108 69),Z5545⟩,⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R Z2608 u118 118) u122 122),(R (R u69 Z4604 69) u107 107),(R Z6748 u77 77)⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R u63 (R u57 Z3019 57) 63),(R (R Z5021 u107 107) u109 109),Z7069⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3647,(R Z5279 u107 107),Z7780⟩⟩,⟨⟨(R u7 Z337 7),(R u48 (R u44 Z2253 44) 48),Z4237,(R (R Z5621 u96 96) u107 107)⟩,⟨(R u1 Z817 1),Z2675,(R Z4789 u90 90),Z6816⟩,⟨(R u57 Z1239 57),Z3318,(R (R Z5113 u84 84) u124 124),Z7285⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3763,(R (R Z5354 u90 90) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u62 (R u48 Z2362 48) 62),(R u69 Z4376 69),(R Z5708 u107 107)⟩,⟨Z926,(R (R (R Z2766 u101 101) u118 118) u125 125),(R Z4921 u90 90),(R Z6888 u70 70)⟩,⟨Z1384,Z3427,(R Z5178 u84 84),Z7481⟩,⟨Z1879,Z3863,Z5421,Z1879⟩⟩,⟨⟨Z586,(R u57 Z2509 57),(R u69 Z4492 69),(R (R Z5759 u107 107) u124 124)⟩,⟨Z1038,(R u128 (R u120 Z2913 120) 128),(R Z4958 u109 109),(R Z6939 u70 70)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z3566,Z5225,Z7598⟩,⟨(R u7 Z1984 7),(R u69 Z3976 69),(R Z5464 u107 107),(R u7 Z1984 7)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R u69 Z4136 69) u84 84),(R (R Z5589 u96 96) u107 107)⟩,⟨(R u7 Z713 7),Z2619,(R u69 Z4676 69),(R Z6764 u77 77)⟩,⟨(R u7 Z1139 7),(R u63 (R u57 Z3029 57) 63),(R (R Z5034 u109 109) u124 124),(R Z7076 u101 101)⟩,⟨Z1718,Z3665,Z5303,Z7825⟩⟩,⟨⟨(R u7 Z344 7),(R u48 (R u44 Z2261 44) 48),(R (R (R u69 Z4264 69) u90 90) u96 96),(R Z5654 u107 107)⟩,⟨Z871,Z2682,(R (R Z4829 u96 96) u107 107),(R (R Z6826 u85 85) u111 111)⟩,⟨(R u57 Z1248 57),Z3333,(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z7298 u77 77)⟩,⟨Z1819,Z3795,(R (R Z5371 u90 90) u124 124),Z1819⟩⟩,⟨⟨Z517,(R u48 Z2402 48),(R u69 Z4404 69),(R (R Z5717 u107 107) u109 109)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u62 Z2777 62),Z4931,(R (R Z6895 u70 70) u101 101)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z3458,(R Z5194 u90 90),(R (R Z7506 u85 85) u101 101)⟩,⟨Z1925,Z3873,(R Z5433 u96 96),Z1925⟩⟩,⟨⟨(R Z620 u5 5),(R u121 Z2535 121),(R u69 Z4516 69),(R (R Z5790 u107 107) u109 109)⟩,⟨(R Z1049 u5 5),(R u57 Z2946 57),(R Z4977 u124 124),(R Z6962 u70 70)⟩,⟨(R u63 Z1560 63),Z3572,(R Z5237 u96 96),(R Z7622 u101 101)⟩,⟨(R u7 Z1997 7),(R (R u69 Z4020 69) u109 109),(R Z5475 u107 107),(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨Z265,(R u44 Z2194 44),(R (R u69 Z4152 69) u84 84),(R (R Z5606 u96 96) u124 124)⟩,⟨(R u7 Z720 7),Z2662,(R (R u69 Z4716 69) u124 124),(R Z6770 u77 77)⟩,⟨Z1182,(R u121 Z3059 121),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z7170 u111 111)⟩,⟨Z1750,Z3689,(R (R Z5318 u90 90) u107 107),(R Z7842 u101 101)⟩⟩,⟨⟨Z440,(R Z2316 u61 61),(R (R (R u69 Z4284 69) u90 90) u109 109),(R Z5674 u107 107)⟩,⟨Z879,Z2695,Z4864,(R Z6839 u28 28)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3375,(R (R Z5139 u84 84) u107 107),(R Z7323 u77 77)⟩,⟨Z1824,Z3830,(R (R Z5380 u90 90) u124 124),Z1824⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u107 107),(R u63 Z2413 63),(R (R u69 Z4432 69) u96 96),(R (R Z5723 u107 107) u124 124)⟩,⟨Z976,(R u62 Z2790 62),(R Z4942 u90 90),(R (R Z6919 u70 70) u77 77)⟩,⟨Z1461,Z3519,(R Z5202 u90 90),(R (R Z7568 u28 28) u85 85)⟩,⟨Z1948,Z3877,Z5444,Z1948⟩⟩,⟨⟨Z654,Z2567,(R u69 Z4536 69),(R (R Z5809 u107 107) u124 124)⟩,⟨Z1083,(R u121 Z2957 121),(R (R Z4989 u96 96) u124 124),Z7051⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z3613,Z5253,(R Z7695 u28 28)⟩,⟨(R u120 Z2068 120),(R (R u69 Z4052 69) u84 84),(R (R Z5512 u96 96) u107 107),(R u120 Z2068 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z2131 u73 73) u97 97) u107 107) u109 109),(R (R u69 Z4088 69) u107 107),(R Z5530 u124 124)⟩,⟨(R (R (R Z700 u70 70) u77 77) u110 110),Z2582,(R u69 Z4576 69),(R Z6716 u70 70)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R u62 (R u57 Z2970 57) 62),(R Z5013 u109 109),(R (R Z7062 u77 77) u101 101)⟩,⟨Z1614,Z3620,Z5273,(R Z7752 u28 28)⟩⟩,⟨⟨(R u7 Z316 7),(R u48 (R u44 Z2247 44) 48),Z4213,(R (R (R Z5617 u96 96) u107 107) u109 109)⟩,⟨(R (R (R (R Z808 u72 72) u79 79) u96 96) u112 112),Z2669,(R Z4775 u107 107),Z6807⟩,⟨(R Z1207 u56 56),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5105 u84 84),(R Z7255 u28 28)⟩,⟨Z1788,Z3735,(R (R (R Z5344 u90 90) u96 96) u109 109),Z1788⟩⟩,⟨⟨Z459,(R u62 Z2356 62),Z4329,(R Z5696 u124 124)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2729,(R Z4915 u84 84),(R Z6863 u101 101)⟩,⟨Z1372,Z3386,(R (R Z5155 u84 84) u124 124),(R Z7444 u28 28)⟩,⟨Z1860,Z3859,(R (R Z5413 u90 90) u124 124),Z1860⟩⟩,⟨⟨Z577,(R u48 (R u44 Z2467 44) 48),(R (R (R u69 Z4464 69) u96 96) u124 124),(R Z5755 u107 107)⟩,⟨Z989,(R Z2848 u56 56),(R Z4953 u96 96),(R Z6933 u70 70)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),Z3546,Z5216,(R (R Z7591 u28 28) u101 101)⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),Z3882,(R Z5456 u109 109),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2161,(R (R u69 Z4116 69) u124 124),(R Z5553 u107 107)⟩,⟨(R (R (R Z704 u70 70) u94 94) u110 110),(R (R Z2611 u118 118) u122 122),(R (R u69 Z4608 69) u107 107),Z6755⟩,⟨(R (R (R Z1128 u70 70) u94 94) u118 118),(R u57 Z3020 57),(R Z5023 u107 107),(R Z7070 u85 85)⟩,⟨(R u1 Z1663 1),Z3649,(R (R Z5283 u107 107) u124 124),(R Z7794 u111 111)⟩⟩,⟨⟨(R u7 Z338 7),(R u48 (R u44 Z2254 44) 48),(R u69 Z4240 69),(R (R (R Z5623 u96 96) u107 107) u124 124)⟩,⟨(R u1 Z823 1),Z2676,(R (R Z4790 u90 90) u107 107),(R Z6820 u85 85)⟩,⟨(R u57 Z1242 57),Z3319,(R (R (R Z5118 u84 84) u96 96) u107 107),(R Z7290 u111 111)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u107 107),Z3776,(R (R Z5361 u90 90) u124 124),(R (R (R Z1815 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R u62 (R u48 Z2364 48) 62),(R u69 Z4384 69),(R Z5709 u109 109)⟩,⟨Z943,(R (R (R Z2767 u85 85) u118 118) u125 125),Z4923,(R (R Z6889 u70 70) u85 85)⟩,⟨Z1389,Z3430,(R (R Z5181 u84 84) u124 124),(R Z7486 u111 111)⟩,⟨(R Z1893 u5 5),Z3864,(R Z5422 u107 107),(R Z1893 u5 5)⟩⟩,⟨⟨Z589,(R u57 Z2512 57),(R u69 Z4496 69),(R Z5762 u109 109)⟩,⟨Z1041,(R u128 (R u120 Z2922 120) 128),Z4961,(R (R Z6940 u70 70) u101 101)⟩,⟨Z1553,Z3568,(R Z5226 u107 107),(R Z7599 u101 101)⟩,⟨(R u7 Z1987 7),(R (R u69 Z3988 69) u90 90),(R Z5465 u109 109),(R u7 Z1987 7)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z2186 u108 108) u122 122),(R (R (R u69 Z4140 69) u84 84) u96 96),(R Z5593 u96 96)⟩,⟨(R u7 Z714 7),Z2620,(R (R u69 Z4688 69) u124 124),(R Z6765 u77 77)⟩,⟨(R u7 Z1141 7),(R u63 (R u57 Z3030 57) 63),Z5043,Z7080⟩,⟨Z1724,Z3670,(R Z5305 u124 124),(R Z7830 u111 111)⟩⟩,⟨⟨(R u1 Z389 1),Z2304,(R (R u69 Z4268 69) u90 90),(R Z5663 u107 107)⟩,⟨Z873,Z2686,Z4839,(R Z6829 u28 28)⟩,⟨(R u121 Z1274 121),Z3341,(R Z5132 u84 84),(R Z7300 u77 77)⟩,⟨(R u44 Z1820 44),Z3801,(R (R Z5373 u90 90) u107 107),(R u44 Z1820 44)⟩⟩,⟨⟨Z518,(R u63 (R u48 Z2404 48) 63),(R (R u69 Z4416 69) u124 124),(R Z5719 u107 107)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u62 Z2780 62),(R Z4935 u124 124),(R Z6900 u70 70)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z3505,(R (R Z5195 u90 90) u96 96),(R Z7512 u28 28)⟩,⟨Z1928,Z3874,(R (R Z5434 u96 96) u107 107),Z1928⟩⟩,⟨⟨(R Z621 u5 5),(R u121 Z2538 121),(R (R u69 Z4520 69) u107 107),(R (R (R Z5794 u107 107) u109 109) u124 124)⟩,⟨Z1076,(R u57 Z2947 57),(R (R Z4983 u96 96) u109 109),(R (R Z6992 u28 28) u70 70)⟩,⟨(R u63 Z1562 63),Z3589,(R Z5241 u96 96),(R (R Z7645 u28 28) u85 85)⟩,⟨(R u48 Z2032 48),(R u69 Z4028 69),(R Z5477 u107 107),(R u48 Z2032 48)⟩⟩⟩,⟨⟨⟨Z267,(R u44 Z2198 44),(R (R u69 Z4168 69) u84 84),(R (R Z5608 u96 96) u107 107)⟩,⟨(R u7 Z722 7),Z2663,Z4741,(R Z6772 u77 77)⟩,⟨Z1187,(R (R Z3093 u28 28) u64 64),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7173 u77 77)⟩,⟨Z1752,Z3696,(R Z5330 u90 90),(R Z7846 u111 111)⟩⟩,⟨⟨Z446,(R Z2318 u61 61),(R (R u69 Z4292 69) u90 90),(R Z5676 u107 107)⟩,⟨Z882,(R u120 Z2704 120),(R (R Z4868 u107 107) u109 109),(R (R Z6842 u28 28) u101 101)⟩,⟨Z1341,Z3380,(R (R Z5140 u84 84) u109 109),(R (R Z7353 u28 28) u77 77)⟩,⟨(R u44 Z1826 44),Z3833,(R (R Z5384 u90 90) u107 107),(R u44 Z1826 44)⟩⟩,⟨⟨Z546,(R u63 Z2415 63),(R (R (R u69 Z4436 69) u96 96) u107 107),(R Z5726 u109 109)⟩,⟨Z977,(R u62 Z2792 62),(R (R Z4943 u90 90) u107 107),(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3522,(R (R Z5206 u90 90) u124 124),(R Z7569 u85 85)⟩,⟨Z1949,Z3878,(R Z5445 u107 107),Z1949⟩⟩,⟨⟨Z657,Z2573,(R (R u69 Z4548 69) u124 124),(R (R Z5830 u109 109) u124 124)⟩,⟨Z1088,(R u121 Z2961 121),(R Z5000 u124 124),(R Z7055 u77 77)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z3615,Z5258,(R Z7734 u28 28)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R u69 Z4060 69) u90 90),(R Z5515 u96 96),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2141,(R (R u69 Z4092 69) u109 109),Z5536⟩,⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z2585,(R (R u69 Z4584 69) u124 124),(R Z6722 u70 70)⟩,⟨(R (R (R Z1125 u70 70) u85 85) u118 118),(R u62 (R u57 Z2971 57) 62),Z5015,(R Z7066 u77 77)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3644,(R Z5275 u124 124),(R Z7761 u28 28)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u48 (R u44 Z2248 44) 48),(R u69 Z4232 69),(R (R Z5619 u96 96) u107 107)⟩,⟨(R (R (R (R Z809 u72 72) u79 79) u96 96) u112 112),Z2670,(R Z4782 u124 124),(R Z6808 u28 28)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5109 u84 84),(R Z7259 u101 101)⟩,⟨Z1790,Z3759,(R (R Z5346 u90 90) u96 96),Z1790⟩⟩,⟨⟨Z479,(R u62 Z2358 62),(R u69 Z4332 69),Z5698⟩,⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),Z2735,(R Z4917 u84 84),(R Z6866 u111 111)⟩,⟨Z1373,Z3390,(R (R Z5159 u84 84) u107 107),(R Z7451 u28 28)⟩,⟨Z1867,Z3860,(R Z5418 u96 96),Z1867⟩⟩,⟨⟨Z580,(R u48 (R u44 Z2472 44) 48),(R (R u69 Z4480 69) u107 107),(R Z5756 u107 107)⟩,⟨(R Z991 u28 28),(R (R (R Z2877 u87 87) u103 103) u127 127),Z4955,(R (R Z6934 u70 70) u85 85)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),Z3563,(R Z5222 u96 96),(R Z7595 u28 28)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),Z3886,Z5458,(R (R (R Z1976 u70 70) u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2171,(R (R u69 Z4124 69) u84 84),(R (R Z5557 u107 107) u124 124)⟩,⟨(R u7 Z707 7),(R (R Z2612 u118 118) u122 122),(R (R (R u69 Z4616 69) u107 107) u124 124),(R Z6758 u101 101)⟩,⟨(R u7 Z1132 7),(R u57 Z3021 57),(R (R Z5027 u107 107) u124 124),Z7073⟩,⟨(R u1 Z1672 1),Z3651,(R Z5286 u109 109),(R Z7821 u101 101)⟩⟩,⟨⟨(R u7 Z342 7),(R u44 Z2258 44),(R (R u69 Z4248 69) u124 124),(R Z5639 u96 96)⟩,⟨Z864,Z2680,(R Z4804 u107 107),(R Z6822 u85 85)⟩,⟨(R u57 Z1244 57),Z3321,(R (R Z5121 u84 84) u96 96),(R Z7294 u77 77)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3778,(R (R Z5364 u90 90) u107 107),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107)⟩⟩,⟨⟨Z514,(R u62 Z2367 62),(R (R u69 Z4388 69) u107 107),Z5713⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R Z4924 u96 96),(R Z6892 u70 70)⟩,⟨Z1391,Z3441,(R (R Z5185 u84 84) u124 124),(R Z7491 u28 28)⟩,⟨(R Z1897 u5 5),Z3866,(R Z5423 u109 109),(R Z1897 u5 5)⟩⟩,⟨⟨Z609,(R u57 Z2516 57),(R u69 Z4500 69),(R (R Z5766 u109 109) u124 124)⟩,⟨(R Z1044 u5 5),(R u57 Z2939 57),(R Z4966 u96 96),(R Z6944 u70 70)⟩,⟨Z1554,Z3569,Z5231,(R Z7612 u101 101)⟩,⟨(R u7 Z1990 7),(R u69 Z4008 69),Z5467,(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R Z2187 u110 110) u122 122),(R (R u69 Z4144 69) u84 84),(R (R Z5596 u96 96) u124 124)⟩,⟨(R u7 Z716 7),Z2623,(R u69 Z4696 69),(R Z6766 u77 77)⟩,⟨(R u7 Z1143 7),(R u63 (R u57 Z3031 57) 63),(R (R Z5060 u84 84) u96 96),Z7081⟩,⟨Z1731,Z3675,(R (R Z5314 u90 90) u96 96),(R Z7835 u101 101)⟩⟩,⟨⟨(R u1 Z392 1),Z2310,(R (R u69 Z4272 69) u90 90),(R Z5670 u124 124)⟩,⟨Z875,(R Z2691 u56 56),(R Z4840 u107 107),Z6830⟩,⟨(R (R Z1310 u28 28) u30 30),Z3372,(R Z5133 u84 84),(R (R Z7301 u77 77) u101 101)⟩,⟨Z1821,Z3823,(R (R Z5374 u90 90) u109 109),Z1821⟩⟩,⟨⟨Z519,(R u63 (R u48 Z2407 48) 63),(R (R u69 Z4424 69) u96 96),(R Z5720 u107 107)⟩,⟨Z971,(R u62 Z2781 62),(R Z4937 u90 90),(R (R Z6901 u70 70) u77 77)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z3509,(R Z5197 u90 90),(R Z7516 u101 101)⟩,⟨Z1931,Z3875,(R (R Z5435 u96 96) u109 109),Z1931⟩⟩,⟨⟨Z652,(R u121 Z2544 121),(R (R u69 Z4524 69) u109 109),(R Z5802 u107 107)⟩,⟨Z1077,(R (R u57 Z2948 57) u61 61),(R Z4985 u96 96),(R Z7020 u70 70)⟩,⟨(R u63 Z1563 63),Z3591,(R Z5243 u96 96),(R Z7671 u85 85)⟩,⟨(R u48 Z2045 48),(R u69 Z4032 69),(R (R Z5479 u107 107) u124 124),(R u48 Z2045 48)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u48 (R u44 Z2243 44) 48),(R (R u69 Z4172 69) u84 84),(R (R Z5609 u96 96) u109 109)⟩,⟨Z758,Z2664,(R Z4749 u124 124),(R Z6794 u85 85)⟩,⟨Z1193,(R u62 Z3191 62),(R Z5092 u84 84),(R Z7186 u77 77)⟩,⟨Z1755,Z3708,(R (R Z5331 u90 90) u107 107),Z1755⟩⟩,⟨⟨Z452,(R Z2320 u61 61),(R (R u69 Z4300 69) u90 90),(R (R Z5678 u107 107) u124 124)⟩,⟨Z883,(R (R Z2716 u84 84) u124 124),(R Z4870 u107 107),(R (R Z6845 u28 28) u111 111)⟩,⟨Z1358,Z3382,(R (R Z5146 u84 84) u124 124),(R (R Z7355 u28 28) u77 77)⟩,⟨Z1845,Z3835,(R (R Z5386 u90 90) u107 107),Z1845⟩⟩,⟨⟨(R u44 Z550 44),(R u48 (R u44 Z2455 44) 48),(R (R u69 Z4448 69) u96 96),(R Z5741 u124 124)⟩,⟨Z980,Z2825,(R (R Z4944 u90 90) u109 109),(R (R Z6923 u70 70) u77 77)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3525,Z5210,(R Z7578 u28 28)⟩,⟨Z1950,Z3879,(R Z5452 u124 124),Z1950⟩⟩,⟨⟨Z663,Z2576,(R (R u69 Z4556 69) u107 107),(R Z5855 u124 124)⟩,⟨(R Z1100 u30 30),(R u121 Z2962 121),Z5006,(R (R Z7056 u77 77) u85 85)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z3616,(R Z5259 u107 107),(R (R Z7735 u28 28) u101 101)⟩,⟨Z2083,(R u69 Z4076 69),(R (R Z5519 u96 96) u124 124),Z2083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u44 Z2149 44),Z4097,(R Z5540 u124 124)⟩,⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R Z2607 u118 118) u122 122),(R (R (R u69 Z4592 69) u107 107) u109 109),Z6735⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R u62 (R u57 Z2972 57) 62),Z5017,(R Z7067 u77 77)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3645,(R (R Z5277 u107 107) u109 109),(R (R Z7766 u28 28) u111 111)⟩⟩,⟨⟨(R u7 Z335 7),(R u44 Z2252 44),(R u69 Z4236 69),(R (R Z5620 u96 96) u107 107)⟩,⟨(R (R (R Z810 u72 72) u96 96) u112 112),Z2674,(R (R Z4786 u90 90) u96 96),(R Z6815 u111 111)⟩,⟨Z1235,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5111 u84 84),(R Z7281 u101 101)⟩,⟨Z1791,Z3762,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1791⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u62 (R u48 Z2360 48) 62),(R (R u69 Z4364 69) u124 124),(R Z5700 u124 124)⟩,⟨Z917,(R Z2740 u61 61),(R (R Z4919 u84 84) u124 124),(R Z6881 u111 111)⟩,⟨Z1375,Z3425,(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z7477 u101 101)⟩,⟨(R Z1868 u108 108),Z3861,Z5420,(R Z1868 u108 108)⟩⟩,⟨⟨Z583,(R (R u48 Z2478 48) u64 64),(R (R u69 Z4484 69) u109 109),(R Z5757 u107 107)⟩,⟨Z1032,(R u120 Z2911 120),Z4956,(R Z6937 u70 70)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z3564,Z5224,(R Z7596 u28 28)⟩,⟨(R u7 Z1981 7),(R (R u69 Z3966 69) u124 124),Z5459,(R u7 Z1981 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R u69 Z4128 69) u84 84) u90 90),(R Z5579 u124 124)⟩,⟨(R u7 Z710 7),Z2613,(R (R (R u69 Z4644 69) u109 109) u124 124),(R Z6761 u111 111)⟩,⟨(R u7 Z1137 7),(R u57 Z3022 57),(R Z5030 u109 109),Z7075⟩,⟨Z1712,Z3663,(R Z5301 u124 124),(R Z7822 u101 101)⟩⟩,⟨⟨(R u7 Z343 7),(R u48 (R u44 Z2259 44) 48),(R (R u69 Z4260 69) u90 90),(R (R Z5645 u96 96) u124 124)⟩,⟨Z866,Z2681,(R Z4828 u96 96),(R (R Z6823 u85 85) u101 101)⟩,⟨(R u57 Z1245 57),Z3326,(R (R Z5123 u84 84) u96 96),(R (R Z7295 u77 77) u85 85)⟩,⟨Z1818,Z3780,(R (R Z5365 u90 90) u109 109),Z1818⟩⟩,⟨⟨Z515,(R u62 Z2368 62),(R u69 Z4400 69),(R Z5715 u124 124)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R Z4929 u109 109),(R Z6894 u70 70)⟩,⟨Z1393,Z3446,(R Z5193 u90 90),(R Z7501 u85 85)⟩,⟨Z1924,Z3868,(R Z5429 u124 124),Z1924⟩⟩,⟨⟨Z618,(R u57 Z2518 57),(R (R u69 Z4508 69) u124 124),(R Z5781 u124 124)⟩,⟨(R Z1046 u5 5),(R u57 Z2941 57),Z4973,(R (R Z6953 u70 70) u101 101)⟩,⟨(R u63 Z1557 63),Z3570,(R Z5236 u96 96),(R Z7621 u101 101)⟩,⟨(R u7 Z1995 7),(R u69 Z4012 69),(R Z5471 u124 124),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R u69 Z4148 69) u84 84),(R Z5602 u96 96)⟩,⟨(R u7 Z719 7),Z2632,(R (R u69 Z4704 69) u124 124),(R (R Z6767 u77 77) u85 85)⟩,⟨(R u7 Z1145 7),(R u57 Z3033 57),(R Z5069 u84 84),Z7165⟩,⟨Z1749,Z3677,(R Z5317 u90 90),(R (R Z7840 u101 101) u111 111)⟩⟩,⟨⟨(R u1 Z398 1),Z2313,(R (R u69 Z4276 69) u90 90),(R (R Z5672 u107 107) u109 109)⟩,⟨Z877,(R u120 Z2693 120),Z4862,Z6832⟩,⟨(R (R Z1311 u28 28) u30 30),Z3373,(R (R Z5136 u84 84) u124 124),(R Z7305 u77 77)⟩,⟨(R u44 Z1823 44),Z3825,(R Z5376 u90 90),(R u44 Z1823 44)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u79 79) u107 107),(R u63 (R u48 Z2409 48) 63),(R (R u69 Z4428 69) u96 96),(R Z5721 u107 107)⟩,⟨Z974,(R u62 Z2789 62),(R Z4941 u90 90),(R Z6915 u70 70)⟩,⟨Z1447,Z3512,(R Z5198 u90 90),(R Z7529 u28 28)⟩,⟨Z1945,Z3876,(R (R Z5441 u96 96) u124 124),Z1945⟩⟩,⟨⟨Z653,Z2560,(R u69 Z4532 69),(R Z5803 u107 107)⟩,⟨Z1079,(R u121 Z2955 121),(R Z4987 u96 96),(R Z7037 u77 77)⟩,⟨(R u63 Z1566 63),Z3596,(R (R Z5245 u96 96) u124 124),(R (R Z7685 u85 85) u111 111)⟩,⟨(R Z2053 u56 56),(R u69 Z4036 69),(R Z5511 u96 96),(R Z2053 u56 56)⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R u44 Z2245 44),(R (R u69 Z4176 69) u84 84),(R Z5613 u96 96)⟩,⟨(R u48 Z773 48),Z2666,(R Z4758 u84 84),Z6797⟩,⟨Z1196,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5093 u84 84) u107 107),Z7218⟩,⟨Z1773,Z3713,(R (R Z5342 u90 90) u96 96),Z1773⟩⟩,⟨⟨Z453,(R u62 (R u48 Z2351 48) 62),(R (R (R u69 Z4308 69) u90 90) u124 124),(R (R Z5685 u109 109) u124 124)⟩,⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),Z2719,(R Z4910 u84 84),Z6849⟩,⟨(R Z1363 u28 28),Z3384,(R (R Z5148 u84 84) u107 107),(R (R Z7364 u77 77) u101 101)⟩,⟨Z1848,Z3854,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1848⟩⟩,⟨⟨(R u44 Z553 44),(R u48 (R u44 Z2459 44) 48),(R (R u69 Z4452 69) u96 96),(R Z5745 u124 124)⟩,⟨Z983,(R u63 Z2836 63),(R (R Z4950 u90 90) u124 124),(R (R Z6925 u70 70) u77 77)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3531,Z5212,(R Z7588 u28 28)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),Z3880,Z5454,(R (R (R Z1971 u101 101) u110 110) u118 118)⟩⟩,⟨⟨(R Z676 u30 30),Z2579,(R u69 Z4568 69),(R Z5858 u124 124)⟩,⟨(R Z1101 u30 30),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5010 u124 124),(R Z7059 u77 77)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z3617,(R Z5266 u124 124),(R Z7736 u28 28)⟩,⟨(R u57 Z2089 57),(R u69 Z4080 69),(R Z5523 u107 107),(R u57 Z2089 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11999 ok11999)
