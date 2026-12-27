import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s38149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 855775195645329446) (lf 90117)) (node (lf 15235080355) (lf 918833285130944564) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 1130484879725854732) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040960209) (lf 6789122469836043321352) (lf 16040960209) (lf 16040960209))) (node (node (lf 112711552835717) (lf 98966247473176) (lf 7674755370644922777670) (lf 112711552835717)) (node (lf 102815948431523) (lf 9371927874227233570870) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 1130517865746268182) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 7305604284502109274124) (lf 2056411) (lf 2056411))) (node (node (lf 7822230220957683957892) (lf 1026904285038542872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 14227947604) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040021) (lf 1130504672680280102) (lf 2040021) (lf 2040021)) (node (lf 3522841) (lf 7305631310497920057364) (lf 3522841) (lf 3522841))) (node (node (lf 12550627475) (lf 9371909845535072895004) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424628740248) (lf 9150548947436481200212) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15369789603) (lf 134703731998794) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 8191246163922941165590) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597603) (lf 1116976278524854279) (lf 7305739412282139934768) (lf 1597603)) (node (lf 11611185285) (lf 9150539922645040398388) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 1103496267310956556) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056437) (lf 7010591485112017682440) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 9150404799263056248856) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 918836583665827898) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 1130512368456482842) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 7453232280287582666764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782145171) (lf 7822230220953321111580) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 1130504672948715562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 7010591491709087449108) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638235) (lf 6863008545114027376684) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150619963546) (lf 9371981935014948159574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7674674281662374150170) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 1071964475802632248) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 7527109351664846848054) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 1103478675661520916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 999906878543347720) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 918817891968155672) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 9371909862027747311674) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 186922681647124) (lf 134703329050656) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293443) (lf 882809989965004812) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462613) (lf 837755297430192156) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 981901273039798344) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364418639) (lf 134703329181744) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 7674737328758622568468) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 126455380754476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719070832541742) (lf 1144050653250650218) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1108016365720846534) (lf 5682227753418909384712) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3514795) (lf 882809991307182112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 8486204919017992585240) (lf 7674737351848366751806) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 918834384642572342) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323589) (lf 1130491477466808342) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130775) (lf 7010429357724455305228) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 8043735262827291246616) (lf 99516339626131) (lf 99516339626131)) (node (lf 167129056116752) (lf 15301640264) (lf 167129056116752) (lf 167129056116752)) (node (lf 103367511432038389123694614) (lf 1103486373316771876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293453) (lf 6789077440436839301140) (lf 3293453) (lf 3293453))) (node (node (lf 6789122479188201341064) (lf 136349911810076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 954875278302806092) (lf 1515577) (lf 1515577)) (node (lf 14967087313) (lf 1103503966845255736) (lf 14967087313) (lf 14967087313)) (node (lf 3391803) (lf 7305658333195195957270) (lf 3391803) (lf 3391803))) (node (node (lf 158331889221648) (lf 100067638165556) (lf 158331889221648) (lf 158331889221648)) (node (lf 15235375299) (lf 1103483072902791176) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 7674512142180183867400) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391851) (lf 999906880422395940) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 891803992664358950) (lf 155659)) (node (lf 1351717) (lf 1116991671688036404) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 1130493675819008012) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973843152) (lf 7674566185375712411656) (lf 15973843152) (lf 15973843152))) (node (node (lf 112161729912964) (lf 8043591147639215128600) (lf 999907975907491910) (lf 112161729912964)) (node (lf 102266125508770) (lf 1116992771199942710) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 7010483400919983849484) (lf 2056381) (lf 2056381))) (node (node (lf 47832446984211) (lf 9150620972045170425880) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638464533) (lf 125358687682646) (lf 31339638464533) (lf 31339638464533)) (node (lf 136353804877976) (lf 138001863983142) (lf 136353804877976) (lf 136353804877976)) (node (lf 3277083) (lf 6272631656766815633428) (lf 3277083) (lf 3277083))) (node (node (lf 981886983818403986) (lf 8486529180390187106332) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814629402) (lf 9150611997831264501844) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 134705074176094) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 909809595080851478) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 11543085063) (lf 855780693203468336) (lf 1409359877)) (node (lf 15369281669) (lf 8486529193584326639668) (lf 15369281669) (lf 15369281669)) (node (lf 1477237857751474246) (lf 137998105378828) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 2056439) (lf 7674674271766769500168) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 9150422813661565763608) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059277) (lf 102261695512634) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 134700510019610) (lf 14698586323) (lf 14698586323)) (node (lf 1148555360443678942) (lf 7453250294686092181516) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18143619768341) (lf 8486313007608072929308) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 139653412798566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853205) (lf 1103490771766001706) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 7674674278363839266836) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230797) (lf 9150404810258172526636) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107373) (lf 1035947768177016922) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 138002266128458) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 7453376403172240179226) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73735) (lf 17046683659) (lf 8781541992974418231352) (lf 73735)) (node (lf 15503646887) (lf 9150422830154240180278) (lf 15503646887) (lf 15503646887)) (node (lf 119860459299010) (lf 1130507970007253012) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523817079) (lf 891787499989942280) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1035911484024619032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 9371927876426256826426) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 1103496268653133856) (lf 14295916693) (lf 14295916693)) (node (lf 3514795) (lf 891820487754694668) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 8486340029205837201436) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 1117009263874179144) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382577635406) (lf 1130525564072607792) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3473717) (lf 8191264177221939052564) (lf 3473717) (lf 3473717))) (node (node (lf 1564833) (lf 1035922479140896812) (lf 1564833) (lf 1564833)) (node (lf 17114325175) (lf 1103464381204840456) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720617126) (lf 882782501905465352) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457381) (lf 8191246169420499304480) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 94568200896536) (lf 8191291221909447508030) (lf 221195)) (node (lf 101166882275464) (lf 100062672257078) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783927) (lf 7674512144379207122956) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339658901) (lf 9150539907251877609496) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 17046683720) (lf 3959857203) (lf 3959857203)) (node (lf 14967038103) (lf 1103490771363348516) (lf 14967038103) (lf 14967038103)) (node (lf 3244303) (lf 7453160227091591118868) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1116978477548503068) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119897) (lf 9150548943038434689100) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810593) (lf 1103512762938409016) (lf 1810593) (lf 1810593)) (node (lf 3162431) (lf 7453313350578433622038) (lf 3162431) (lf 3162431))) (node (node (lf 1319065) (lf 102266661453876) (lf 1319065) (lf 1319065)) (node (lf 125908377182403) (lf 138001863737352) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941677) (lf 6124994647185017716744) (lf 1941677) (lf 1941677)) (node (lf 3162479) (lf 7453250308979743342630) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 7305739408983605051434) (lf 548883)) (node (lf 55528894341157) (lf 8486421107193269551156) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1103483073171226636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15839396016) (lf 7010510420318724866056) (lf 15839396016) (lf 15839396016))) (node (node (lf 385041) (lf 9150395792063801491480) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 116560715481146) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010252525584) (lf 1130493676758532122) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1941725) (lf 7674566187574735667212) (lf 1941725) (lf 1941725))) (node (node (lf 10256777044238889312262) (lf 9372062965723380514840) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1387137825643986964) (lf 139652339056726) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 1103496269055787046) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 7305649324896429572116) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 9371981903129110954012) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 1144030862041235540) (lf 105016045559979) (lf 105016045559979)) (node (lf 195720049893412) (lf 138004682801262) (lf 195720049893412) (lf 195720049893412)) (node (lf 3490125) (lf 7010483408616565243930) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 918833285130780683) (lf 882809992917794872) (lf 2483200005)) (node (lf 1368103) (lf 1035926877456089140) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1130488178797658132) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056419) (lf 882809989696569352) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 8043699252721969889338) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1130493677161185312) (lf 14430134467) (lf 14430134467)) (node (lf 9408965512754617893054) (lf 7674638245168773726220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338296188951) (lf 6863008536317934354460) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930791) (lf 954875276826345544) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810637) (lf 1130517867088445482) (lf 1810637) (lf 1810637)) (node (lf 3375405) (lf 7453340371076686266388) (lf 3375405) (lf 3375405))) (node (node (lf 103914654638221) (lf 8043618180232095678508) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 1144034160576118874) (lf 12684992669) (lf 12684992669)) (node (lf 108203214755541699262988326) (lf 138002668781648) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391835) (lf 7305658338692754096160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 6715317487938654404632) (lf 936849884542795832) (lf 1122313)) (node (lf 11208532105) (lf 116560447045686) (lf 11208532105) (lf 11208532105)) (node (lf 182524299550794) (lf 1130514567077117972) (lf 182524299550794) (lf 182524299550794)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004497941) (lf 7896125281440327368728) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 9371981919621785370682) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 137999447556128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 1071964472849842188) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 10469572636) (lf 10805780629) (lf 10805780629)) (node (lf 105015642742935) (lf 1117012562409111624) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587351) (lf 1103486374658949176) (lf 17114587351) (lf 17114587351)) (node (lf 3408183) (lf 6272586621870053474326) (lf 3408183) (lf 3408183))) (node (node (lf 1826971) (lf 9150539918246993887276) (lf 1826971) (lf 1826971)) (node (lf 13356277955) (lf 1130491476527284232) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 5534689829625983565832) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408231) (lf 999887085186564128) (lf 3408231) (lf 3408231)))) (node (node (node (lf 42333143965709) (lf 7895981166252251250712) (lf 936857587298205766) (lf 42333143965709)) (node (lf 58827026571307) (lf 9150539923744552026166) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132620) (lf 1130504671606538262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9372063017957162926262) (lf 5903633720499123699724) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99516339626117) (lf 8486466127796380549144) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 126457528238156) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 1103503965503078436) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426366930954) (lf 8486457122796149047324) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12416639157) (lf 9150611993433217990732) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 1130512370872401982) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7674701301061115166742) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1103496267042521096) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 7453160220494521352200) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 7305739406784581795878) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 7453340383171314171946) (lf 1335429)) (node (lf 15369281699) (lf 8043735278220454035508) (lf 15369281699) (lf 15369281699)) (node (lf 15436669122) (lf 138001863770124) (lf 15436669122) (lf 15436669122)) (node (lf 811059) (lf 7305676339897124077576) (lf 811059) (lf 811059))) (node (node (lf 9961593105863934033926) (lf 819738699897421848) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1351104630041640972) (lf 126456320278586) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 1130504671874973722) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 7453223273088327909388) (lf 2089087) (lf 2089087))) (node (node (lf 12282175639) (lf 9150359765465805717532) (lf 12282175639) (lf 12282175639)) (node (lf 103915996995749) (lf 136354072559706) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066955) (lf 137999850209318) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 6789167512429386874900) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 7822230229749414133804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 9150566962934502342742) (lf 105015911276699) (lf 105015911276699)) (node (lf 1099008066820260004) (lf 1130525565549002822) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342673) (lf 6789149501329412243482) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 891820490707484728) (lf 13221568645)) (node (lf 56628540203047) (lf 1144013269855191092) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979607107) (lf 1130493676355878932) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 8781505937789120135176) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 9150539925943575281722) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043744303020015894674) (lf 1130496975696117792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 7453313345080875483148) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 7822239228152575868956) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307581975) (lf 112157300195400) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1130534359763107882) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 936856484565352468) (lf 3178801) (lf 3178801))) (node (node (lf 6936696433977169445004) (lf 116559775957036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216705591) (lf 1144039658134257764) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941383) (lf 1130534363252768862) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244383) (lf 7305739403486046912544) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9739988966106397196292) (lf 7822122132363240767512) (lf 909834889619652670) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 126456051843126) (lf 12416589989) (lf 12416589989)) (node (lf 130306155323595) (lf 137998642249748) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 918817893981454360) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369121227842879504) (lf 13690830920) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104422856248672326) (lf 1130496975964553252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178765) (lf 909804097522712588) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349897) (lf 119857237147676) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 126450951569480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070935) (lf 1103490772705525816) (lf 14967070935) (lf 14967070935)) (node (lf 3227961) (lf 7674566193072293806102) (lf 3227961) (lf 3227961))) (node (node (lf 999903581619568790) (lf 9150566939844758159404) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13624729795) (lf 1130494775062216712) (lf 13624729795) (lf 13624729795)) (node (lf 1621361843598295112) (lf 6789068426640514777096) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3178857) (lf 7674674287159932289060) (lf 3178857) (lf 3178857)))) (node (node (node (lf 81000833945388945089052676) (lf 774702705905336344) (lf 111063828594762) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 9371909859828724056118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 138001863852054) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264484920) (lf 675616916899020812) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6641530511650192507012) (lf 8486484142194890063896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 117661971955796) (lf 12282388643) (lf 12282388643)) (node (lf 14430150809) (lf 1130534359360454692) (lf 14430150809) (lf 14430150809)) (node (lf 3227927) (lf 6125039689778361270292) (lf 3227927) (lf 3227927))) (node (node (lf 14698127515) (lf 8043744272225569259548) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 1144026463994724428) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 138001460822078) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 909834886935298070) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 137997836943368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324271) (lf 6789095448238279049224) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506547) (lf 828753597881057318) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 891820489499525158) (lf 155653)) (node (lf 12013887651) (lf 954862082686779444) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 1130485979237498892) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960177) (lf 7010483398720960593928) (lf 16040960177) (lf 16040960177))) (node (node (lf 112711552966797) (lf 810731500642664472) (lf 8191264204709729747014) (lf 112711552966797)) (node (lf 102266125508770) (lf 9150611981338590085174) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731147) (lf 1103503964563554326) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 7453178237092054122508) (lf 2056379) (lf 2056379))) (node (node (lf 7822230220957885309060) (lf 9150611964845915668504) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 1745049) (lf 1103486373450989606) (lf 1745049) (lf 1745049)) (node (lf 3162395) (lf 7453205263087864905748) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 8486484144393913319452) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 8412697198885266473044) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 138002266882122) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 891795196571336726) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106663500726404) (lf 1116976278524854283) (lf 7453313364872084783152) (lf 106663500726404)) (node (lf 15369347237) (lf 9371900851529957670964) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 1103503963892465676) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 882806691161636872) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 954865381221662778) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586627) (lf 1130514567479771162) (lf 6107586627) (lf 6107586627)) (node (lf 14093884494345342271550) (lf 6789167508031340363788) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14429905047) (lf 7896017197248293535772) (lf 14429905047) (lf 14429905047)) (node (lf 103915996881045) (lf 139653278580836) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224362949183415074970) (lf 1130507971483648042) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 882806691966943252) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 100067101294636) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224218816401005428890) (lf 1117010363385987158) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273482279) (lf 1130517869235929162) (lf 57731273482279) (lf 57731273482279)) (node (lf 3490133) (lf 882809990904528922) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 868359) (lf 7453376419664914595896) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 8043618185729653817398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860459299010) (lf 1130500273425743892) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007253) (lf 107761267179528) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 954846689523990552) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 8486484160886587736122) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647124) (lf 138001863933984) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))) (node (node (lf 10268893333) (lf 7527109337371195686940) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 1026937269984591944) (lf 101717107957927) (lf 101717107957927)) (node (lf 1576312102422495310) (lf 1130512369932877872) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3375413) (lf 8191246162823429537812) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615890572) (lf 11543593004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325111) (lf 1103458883646619656) (lf 12819325111) (lf 12819325111)) (node (lf 1108016365720846502) (lf 5903588682303826657288) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 7674701306558673305632) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10268778629) (lf 702645111867277336) (lf 891817186803892286) (lf 10268778629)) (node (lf 101166882275492) (lf 954863182198407222) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724033677) (lf 1103472078725873686) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 882786900220477452) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 8412670144302153367576) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450157) (lf 15435874376) (lf 1450157) (lf 1450157)) (node (lf 14430134471) (lf 1130507971080994852) (lf 14430134471) (lf 14430134471)) (node (lf 3326221) (lf 7010438369321756573716) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 9150539935839179931724) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827025) (lf 1130525564609478712) (lf 1827025) (lf 1827025)) (node (lf 3440955) (lf 7453250300183650320406) (lf 3440955) (lf 3440955))) (node (node (lf 158331889188880) (lf 819754093060210740) (lf 158331889188880) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 1130504670667014152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 8191020976244990836744) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441003) (lf 891802893152731172) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 909818391173873702) (lf 286731)) (node (lf 29140078338083) (lf 1144013269854912564) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 1130494775330652172) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973843120) (lf 720650714149552136) (lf 15973843120) (lf 15973843120))) (node (node (lf 112161730035853) (lf 8412526029114077249560) (lf 8191291228506517274698) (lf 112161730035853)) (node (lf 12483649698) (lf 1144014369366818870) (lf 12483649698) (lf 12483649698)) (node (lf 1712209) (lf 1103512760656707606) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 882793497290342412) (lf 2007277) (lf 2007277))) (node (node (lf 10256632912558071889926) (lf 9371981900930087698456) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1387139475112869924) (lf 126458199326806) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1794139) (lf 1103490771497566246) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 6493992585651732906004) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 9371972926716181774420) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 195720049893474) (lf 138003609059422) (lf 195720049893474) (lf 195720049893474)) (node (lf 3391821) (lf 8191291199919214952470) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 11543085067) (lf 891820490170613808) (lf 2483101701)) (node (lf 125906229502117) (lf 1026919678201331764) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857281687560) (lf 1130534357749841932) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2023651) (lf 8191183105831576469512) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 9371783742546483036184) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511141) (lf 1116994970222919738) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 137999044902938) (lf 14295916739) (lf 14295916739)) (node (lf 1148555360443678910) (lf 765688909446594572) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 13745439023113) (lf 810733701947621404) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 16643981418) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853197) (lf 1130512369530224682) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 828743702276407316) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 9371765739143089799212) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 9150621008329054142554) (lf 12685107357) (lf 12685107357)) (node (lf 61029808136231) (lf 1130534361910591562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7674755346455666966554) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 136347495497735) (lf 7674755362948341383224) (lf 188423)) (node (lf 126456052375714) (lf 9371783759039157452854) (lf 126456052375714) (lf 126456052375714)) (node (lf 14631395522) (lf 134703328952340) (lf 14631395522) (lf 14631395522)) (node (lf 8121147495) (lf 8191264170624869285896) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 83569997840408) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 9150611983537613340730) (lf 3154468903) (lf 3154468903)) (node (lf 14832803989) (lf 1130517866417356832) (lf 14832803989) (lf 14832803989)) (node (lf 3547567) (lf 909834886264209420) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 837755299711893532) (lf 10268893321) (lf 10268893321)) (node (lf 101717107859607) (lf 981902372551442504) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070935) (lf 134701986414640) (lf 14967070935) (lf 14967070935)) (node (lf 3506485) (lf 909808495569223700) (lf 3506485) (lf 3506485))) (node (node (lf 1826977) (lf 9150503889449974857772) (lf 1826977) (lf 1826977)) (node (lf 139650796044470) (lf 1130485978969063432) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870067985174806694) (lf 7305541231908302716936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 891800694129475616) (lf 3506533) (lf 3506533)))) (node (node (node (lf 352267) (lf 774702703623634968) (lf 936853183077679166) (lf 352267)) (node (lf 101166882259080) (lf 8043699250522946633782) (lf 101166882259080) (lf 101166882259080)) (node (lf 8707854109071898132676) (lf 1130496975025029142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781975) (lf 8191020978444014092300) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 9371900836136794882072) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 116561923440716) (lf 3959873587) (lf 3959873587)) (node (lf 16577650887) (lf 1130512369127571492) (lf 16577650887) (lf 16577650887)) (node (lf 3260687) (lf 7674521155976508391444) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 9150503880653881835548) (lf 50031738707987) (lf 50031738707987)) (node (lf 1405154423445291032) (lf 9150566957436944203852) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1712289) (lf 1130534360702631992) (lf 1712289) (lf 1712289)) (node (lf 3244351) (lf 7674674279463350894614) (lf 3244351) (lf 3244351))) (node (node (lf 10805813401) (lf 9150422829054728552500) (lf 10805813401) (lf 10805813401)) (node (lf 125908377247941) (lf 1103490769484300296) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 6789077433839769534472) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 6789194543922755797030) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 7453313361573549899818) (lf 548899)) (node (lf 55528894275589) (lf 918833287144243252) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 1130504670935449612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 882796795556839432) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 9371756720948718764056) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 117660227125306) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 1130494776270176282) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941693) (lf 8191075021639542636556) (lf 1941693) (lf 1941693))) (node (node (lf 10256777044238822162438) (lf 94568469331996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387139475112755220) (lf 125358956118106) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558297154224209946) (lf 1130517866820010022) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 8191093040436098662420) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 1116978477548781596) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 9372062998708729348180) (lf 105016045559963) (lf 105016045559963)) (node (lf 125909316706469) (lf 1130514570432561222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539277) (lf 882793498229866522) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9463472261) (lf 1026919677798285323) (lf 7305766438277950718008) (lf 9463472261)) (node (lf 30239724199971) (lf 9150620987438333214772) (lf 30239724199971) (lf 30239724199971)) (node (lf 50032947060803) (lf 1103469879568367636) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 7305766411889671651336) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (node (lf 103915460010125) (lf 918836585679126586) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 1103473178908606496) (lf 14430134419) (lf 14430134419)) (node (lf 1040505) (lf 792710507210866700) (lf 1040505) (lf 1040505))) (node (node (lf 31337759301641) (lf 100066027552796) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930775) (lf 963882476215304264) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810589) (lf 1130525563669954602) (lf 1810589) (lf 1810589)) (node (lf 3440941) (lf 7674701299961603538964) (lf 3440941) (lf 3440941))) (node (node (lf 121506840682637) (lf 837764095804915756) (lf 121506840682637) (lf 121506840682637)) (node (lf 851282596235411612) (lf 9150621013826612281444) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 131407143526599) (lf 1130534362313244752) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 6789167519026456641568) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 999900279326097464) (lf 13745036271621)) (node (lf 12416589991) (lf 117659958689846) (lf 12416589991) (lf 12416589991)) (node (lf 1495239061920104460) (lf 1130517865612050452) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 8043699234030272217112) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 1116994970223198266) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1103512761327796256) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 7453376395475658784780) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 112160655638556) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 1144034160575987784) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 1130507972423172152) (lf 1827031) (lf 1827031)) (node (lf 3424567) (lf 6789122477532624715798) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 9371900847131911159852) (lf 1564823) (lf 1564823)) (node (lf 13624713411) (lf 1103472077786349576) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 5682263782215928414216) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424615) (lf 6789149506826970382372) (lf 3424615) (lf 3424615)))) (node (node (node (lf 42333143932933) (lf 8043555118842196099096) (lf 999907982081507398) (lf 42333143932933)) (node (lf 58827831877675) (lf 8043744286519220420662) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1103486372377247766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 6789077436038792790028) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 963853890255241240) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 13691076684) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1130525563267301412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 882790199292280852) (lf 3195157) (lf 3195157))) (node (node (lf 10404369013426299748362) (lf 954848890023739420) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 101717107974297) (lf 9371972922318135263308) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 8191210135125922136086) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 117659824472116) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 1130517864806744072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438324327) (lf 7674521149379438624776) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359091) (lf 7453313359374526644262) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 10200743947) (lf 855777394668585002) (lf 1597573)) (node (lf 125905692565667) (lf 8412670159695316156468) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200121538) (lf 1103490769752735756) (lf 126458200121538) (lf 126458200121538)) (node (lf 679987) (lf 7453250292487068925960) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 7822239225953552613400) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 12483117114) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 8523735135) (lf 8191093036038052151308) (lf 8523735135) (lf 8523735135))) (node (node (lf 14429659287) (lf 6715425576528734748700) (lf 14429659287) (lf 14429659287)) (node (lf 103915996995733) (lf 139652607492186) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610245001371) (lf 1103512761730449446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7305676346494193844244) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 810742498040643628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 9371927891819419615318) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099004218327990436) (lf 134703462809670) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375445) (lf 7453250302382673575962) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 12482723851) (lf 909834889216999480) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 9372062981116543303732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 891820487486259208) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 10201415704) (lf 10403094675) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 8043744288718243676218) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1130500274231050272) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 7674674273965792755724) (lf 3227907) (lf 3227907))) (node (node (lf 31338296188937) (lf 8486322014807327686684) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123407855654) (lf 1117004865827602504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 1103483075587145776) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 999906879348654100) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 117659287601196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1432179320012849198) (lf 9372063007504822370404) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 135805726941351) (lf 134706147213416) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 7453313356075991760928) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760533807327459983364) (lf 7895909108658213191704) (lf 936856487383924798) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 12214681654) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 1130534358286712852) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 9150503878454858579992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369121227842879504) (lf 14227767368) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104422856248672278) (lf 1130500274499485732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 999876090070286348) (lf 3195149) (lf 3195149))) (node (node (lf 10805780617) (lf 125354795368476) (lf 10805780617) (lf 10805780617)) (node (lf 9076626847213796245654) (lf 1144040757645852744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587355) (lf 1130512370469748792) (lf 17114587355) (lf 17114587355)) (node (lf 3277113) (lf 720658410730946582) (lf 3277113) (lf 3277113))) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1103475376321282056) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 7010429355525432049672) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 828752498369429540) (lf 3309929) (lf 3309929)))) (node (node (node (lf 81000834017446539126980612) (lf 9150359763266782461976) (lf 999913479639646288) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 8486484158687564480566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130512368188047382) (lf 6376005711) (lf 6376005711)) (node (lf 16712130745) (lf 6789095450437302304780) (lf 16712130745) (lf 16712130745))) (node (node (lf 7822122132367603810436) (lf 981868288764755992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 119860995244116) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 1130496976098770982) (lf 2040023) (lf 2040023)) (node (lf 3277079) (lf 6789122476433113088020) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 8412679153700431380508) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 9372062994310682837068) (lf 12416622745) (lf 12416622745)) (node (lf 7181459523) (lf 1130534361105285182) (lf 7181459523) (lf 7181459523)) (node (lf 3260743) (lf 936856484699570198) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 12080463924) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1103512759717183496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538181550126) (lf 882790198486974472) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3252619) (lf 8781478932684030279718) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 936856485773312038) (lf 286725)) (node (lf 15235113123) (lf 1035926877187407924) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1130488178260787212) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040730801) (lf 7305631303900850290696) (lf 16040730801) (lf 16040730801))) (node (node (lf 94568470126724) (lf 7527082313574408159256) (lf 909835983359918150) (lf 94568470126724)) (node (lf 11544125602) (lf 1035927976967716918) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 1130525562327777302) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 7674539165976971395084) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 9371972893730832941080) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 139652204838996) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711852185) (lf 1130507971215212582) (lf 16711852185) (lf 16711852185)) (node (lf 3195163) (lf 7674566191972782178324) (lf 3195163) (lf 3195163))) (node (node (lf 14698373275) (lf 9150566931048665137180) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 134704134651984) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 8781541974282720559126) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 10469212171) (lf 7674674293757002055728) (lf 1089541)) (node (lf 12148056197) (lf 9150548929844295155764) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 1130525561656688652) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 7305739390291907379208) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 7527109335172172431384) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 963872580610621498) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1130517866014703642) (lf 6107586579) (lf 6107586579)) (node (lf 140204310388959) (lf 882798994848563212) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 963870386017198226) (lf 8043591149838238384156) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9002857885867424759972) (lf 15435907174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 134703329132586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 7305739396888977145876) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186389) (lf 819749695013699628) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 9372062999808240975958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616135) (lf 1130525565817438282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 936856484968005658) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 868363) (lf 7674737348549831868472) (lf 13221798021)) (node (lf 12282290339) (lf 8486340043499488362550) (lf 12282290339) (lf 12282290339)) (node (lf 13691871426) (lf 1103483073708097556) (lf 13691871426) (lf 13691871426)) (node (lf 2007221) (lf 1071964472581406728) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 981868287690866712) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 981886980462428218) (lf 3288719399) (lf 3288719399)) (node (lf 22817710100) (lf 1130512368859136032) (lf 22817710100) (lf 22817710100)) (node (lf 3350935) (lf 855760901994168332) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929289) (lf 8043618171436002656284) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 1035944469373550664) (lf 101717107957911) (lf 101717107957911)) (node (lf 1576329145188302926) (lf 1130514568956166192) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3391797) (lf 891794097059708948) (lf 3391797) (lf 3391797))) (node (node (lf 1319067) (lf 136350985551916) (lf 1319067) (lf 1319067)) (node (lf 140200551866551) (lf 1130480481410842632) (lf 140200551866551) (lf 140200551866551)) (node (lf 1071983720075411622) (lf 6789032397843495747592) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391845) (lf 107762877792288) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10201669764) (lf 9150287705672744402968) (lf 8781541996272953114686) (lf 10201669764)) (node (lf 96768164659336) (lf 981884780365283382) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323533) (lf 1130493676490096662) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783975) (lf 7305577262904345001996) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 8486457120597125791768) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 868424) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 134703329083428) (lf 14430134423) (lf 14430134423)) (node (lf 3162383) (lf 882788000268992532) (lf 3162383) (lf 3162383))) (node (node (lf 32437539397651) (lf 954848888547246108) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136309) (lf 9371900864724097204300) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826977) (lf 134702523285560) (lf 1826977) (lf 1826977)) (node (lf 3473723) (lf 7010591492808599076886) (lf 3473723) (lf 3473723))) (node (node (lf 10805813401) (lf 7822239241346715402292) (lf 10805813401) (lf 10805813401)) (node (lf 117111747289283) (lf 1130507969201946632) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941733) (lf 666607518621007880) (lf 1941733) (lf 1941733)) (node (lf 3457387) (lf 999889284209819684) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 8781559997477323096102) (lf 548875)) (node (lf 55528894275619) (lf 7822338320538517733428) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 1130496974353940492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857723101360) (lf 7305649318299359805448) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 918828892453707908) (lf 8486313005409049673752) (lf 999910174930747466) (lf 918828892453707908)) (node (lf 1417261) (lf 12482838586) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 1130534358420930582) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 7305631306099873546252) (lf 2007261) (lf 2007261))) (node (node (lf 10256777027746147745798) (lf 1116976278525526040) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1387139475112869908) (lf 14362165334) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232909840411) (lf 1130512369261789222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 7010501419716539875348) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236565) (lf 9371972895929856196636) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 9150621005030519259220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727339044) (lf 16443277416) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440973) (lf 999881587628425238) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409392645) (lf 918828887084204043) (lf 936856486444400688) (lf 1409392645)) (node (lf 125906229436549) (lf 9150611980239078457396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 828737105206640648) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 10201137176) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 7822338323837052616762) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130534358689366042) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443547838) (lf 6789194529629104635916) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31337759301653) (lf 9150395794262824747036) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 17046683754) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 882809990501875732) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 102266124582956) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058221) (lf 9371981937213971415130) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798918) (lf 1130525566220091472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 7305649331493499338784) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 909828286778523704) (lf 319495)) (node (lf 11879637157) (lf 12214403126) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 909801898499457032) (lf 8121147479) (lf 8121147479))) (node (node (lf 29138736029715) (lf 1116976278525247512) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 9371972912422530613306) (lf 4228243499) (lf 4228243499)) (node (lf 14295802005) (lf 1130525562998865952) (lf 14295802005) (lf 14295802005)) (node (lf 3178761) (lf 999906878811783180) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 9150422815860589019164) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669463) (lf 1035947767908483144) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587355) (lf 138000521297968) (lf 17114587355) (lf 17114587355)) (node (lf 3522869) (lf 8781559987581718446100) (lf 3522869) (lf 3522869))) (node (node (lf 1269911) (lf 8043735273822407524396) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 1130488177992351752) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 7453115184498247565320) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 8191264183819008819232) (lf 3539301) (lf 3539301)))) (node (node (node (lf 614411) (lf 7527046284777389129752) (lf 1071961172301643838) (lf 614411)) (node (lf 1400875) (lf 9150503894947532996662) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1130500273559961622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781943) (lf 666609717644263436) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 8043744270026546003992) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959840787) (lf 117661435084876) (lf 3959840787) (lf 3959840787)) (node (lf 14430036119) (lf 1130514568150859812) (lf 14430036119) (lf 14430036119)) (node (lf 3293455) (lf 675621314945531924) (lf 3293455) (lf 3293455))) (node (node (lf 10404224881745549475850) (lf 8043735265026314502172) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11511308765289750364184) (lf 9371927886321861476428) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 122060556337312) (lf 134703329296446) (lf 122060556337312) (lf 122060556337312)) (node (lf 3277119) (lf 828744801788035094) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 12080185396) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 7010438362724686807048) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 7010591501604692099110) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702701744422923) (lf 828755796904312874) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 9150503893848021368884) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 1130507969470382092) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 7453232278088559411208) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 6863008534118911098904) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 119859250413626) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712333) (lf 1130496975293464602) (lf 1712333) (lf 1712333)) (node (lf 1810621) (lf 7010501415318493364236) (lf 1810621) (lf 1810621))) (node (node (lf 10268893331) (lf 7895981168451274506268) (lf 10268893331) (lf 10268893331)) (node (lf 101716973740197) (lf 126458467762266) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558295504352788506) (lf 1130525563401519142) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 6789149498030877360148) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635348) (lf 9372062967922403770396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916399648923) (lf 8486484176279750525014) (lf 103916399648923) (lf 103916399648923)) (node (lf 130307497435301) (lf 1103496271203270726) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 7305631313796454940698) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 98963160465419) (lf 7674701319752812838968) (lf 10000343173)) (node (lf 56628003266595) (lf 9371981916323250487348) (lf 56628003266595) (lf 56628003266595)) (node (lf 58829979623499) (lf 1130491477332590612) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 7674701293364533772296) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 9150503897146556252218) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1130494776672829472) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 882806691430072332) (lf 3162371) (lf 3162371))) (node (node (lf 18143619751945) (lf 819740898920677404) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772698647) (lf 981896874993221704) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 134701583761450) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 855765300040679444) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 11543314476) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 9371981942711529554020) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 134705073422430) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 7453250305681208459296) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40133852209157) (lf 702645109585575960) (lf 1071957873766760504) (lf 40133852209157)) (node (lf 11879637129) (lf 119858981978166) (lf 11879637129) (lf 11879637129)) (node (lf 182524098199564) (lf 1130525562193559572) (lf 182524098199564) (lf 182524098199564)) (node (lf 8523800631) (lf 5903624713299868942348) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 8412634115505134338072) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 1144016568390074426) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 1130534359092019232) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 891789699013197836) (lf 3293449) (lf 3293449))) (node (node (lf 10268876937) (lf 116558702215196) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 1117018059967332424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2089183) (lf 134703329247288) (lf 2089183) (lf 2089183)) (node (lf 3522871) (lf 7010483406417541988374) (lf 3522871) (lf 3522871))) (node (node (lf 1826967) (lf 9150548925446248644652) (lf 1826967) (lf 1826967)) (node (lf 14161584323) (lf 1130493675550572552) (lf 14161584323) (lf 14161584323)) (node (lf 1621361843598311524) (lf 5903624711100845686792) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457383) (lf 765702103586127908) (lf 3457383) (lf 3457383)))) (node (node (node (lf 42334217805837) (lf 8412490000317058220056) (lf 108864805339206) (lf 42334217805837)) (node (lf 58827831894059) (lf 8486466144289054965814) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898083468) (lf 1130507970141470742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147449) (lf 882787999732121612) (lf 8121147449) (lf 8121147449))) (node (node (lf 117110136348821) (lf 9150548914451132366872) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 136353133035596) (lf 12148170899) (lf 12148170899)) (node (lf 1761493) (lf 134701181108260) (lf 1761493) (lf 1761493)) (node (lf 3162391) (lf 7305604288900155785236) (lf 3162391) (lf 3162391))) (node (node (lf 10537361555) (lf 9150539909450900865052) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297269) (lf 9150621000632472748108) (lf 136901614297269) (lf 136901614297269)) (node (lf 6778806339) (lf 1130517868430622782) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 855766399552307222) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 1130525561388253192) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833871) (lf 675614717875765256) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391859) (lf 7674674288259443916838) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335443) (lf 963853888912556043) (lf 891820489767960618) (lf 1335443)) (node (lf 125906229436579) (lf 8486457135990288580660) (lf 125906229436579) (lf 125906229436579)) (node (lf 15436792007) (lf 1130512367516958732) (lf 15436792007) (lf 15436792007)) (node (lf 1666396739890462770) (lf 882802293115060232) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 8412535036313332006936) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 136351925076026) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 134703329001498) (lf 5704933443) (lf 5704933443)) (node (lf 8523735103) (lf 738667311682322444) (lf 8523735103) (lf 8523735103))) (node (node (lf 118209782161559) (lf 98966515908636) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 126459138850916) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 1130534359494672422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293473) (lf 7453250299084138692628) (lf 3293473) (lf 3293473))) (node (node (lf 88521223397525) (lf 9150395803058917769260) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227824150620029098) (lf 9150611998930776129622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074083391570215076) (lf 138001997692998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391829) (lf 7305739400187512029210) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 14227767307) (lf 936856486981271608) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 102266795671606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 1130494775867523092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 909834885995773960) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 963872581952913466) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 22817710162) (lf 1130504672277626912) (lf 22817710162) (lf 22817710162)) (node (lf 3252619) (lf 8191183108030599725068) (lf 3252619) (lf 3252619))) (node (node (lf 10330428900450345598996) (lf 9150404801462079504412) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 1144026463994478664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 1130504673351368752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 107762072485908) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939732) (lf 119858310889516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1432213954964701230) (lf 1117019159479009382) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 131407143297191) (lf 138004682096744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 7674674284960909033504) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 8043483061248158040088) (lf 999906882167226430) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 136351656640566) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1130488178931875862) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114800375) (lf 6493920523659648335884) (lf 17114800375) (lf 17114800375))) (node (node (lf 86321931657363) (lf 9371864807339775852568) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369121227842879504) (lf 14362001480) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104419007622332438) (lf 1103483074781839396) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 5903633724897170210836) (lf 3244301) (lf 3244301))) (node (node (lf 12416458905) (lf 126454307012636) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 136347495776328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587351) (lf 1130514569493037112) (lf 17114587351) (lf 17114587351)) (node (lf 3309881) (lf 738672809240461334) (lf 3309881) (lf 3309881))) (node (node (lf 1297054836503805968) (lf 9150620983040286703660) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15235342531) (lf 1130496974085505032) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 7305577260705321746440) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342697) (lf 882809991575617572) (lf 3342697) (lf 3342697)))) (node (node (node (lf 95118293049477) (lf 9371720692151699734552) (lf 114362363478096) (lf 95118293049477)) (node (lf 90068884532267570048622602) (lf 981884781439172662) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1130514567211335702) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437688) (lf 7010456379322219577356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7822230220957885309074) (lf 9150566928849641881624) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (node (lf 1761433) (lf 1130500274633703462) (lf 1761433) (lf 1761433)) (node (lf 3293463) (lf 7010483405318030360596) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 963856089278496796) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 8412679184486756958292) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 134703463563334) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 107762206703638) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 136351522422836) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1130534357481406472) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114718439) (lf 7453178234893030866952) (lf 17114718439) (lf 17114718439)) (node (lf 3375481) (lf 7305766428382346068006) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 7453376409769309945894) (lf 548869)) (node (lf 8338730055520019054755) (lf 98963160629300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1130491476795719692) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906513073) (lf 7453205256490795139080) (lf 15906513073) (lf 15906513073))) (node (node (lf 112160656171140) (lf 7896017195049270280216) (lf 8781560015069509140550) (lf 112160656171140)) (node (lf 12483657899) (lf 9371981917422762115126) (lf 12483657899) (lf 12483657899)) (node (lf 7449731143) (lf 134700241584150) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 6789122472035066576908) (lf 2056413) (lf 2056413))) (node (node (lf 47832447000599) (lf 1035911484293300248) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579221) (lf 119861129461846) (lf 31339638579221) (lf 31339638579221)) (node (lf 2039961) (lf 134703329099814) (lf 2039961) (lf 2039961)) (node (lf 3244315) (lf 720657311219318804) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 9371927859933582409756) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 8486529211176512684116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1035953273856082082) (lf 138002669535312) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 8191264178321450680342) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 837764092583575559) (lf 828759095439196208) (lf 872488965)) (node (lf 15369412773) (lf 9150566944242804670516) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 134699570495500) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007219) (lf 7453313342881852227592) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 837753100688637976) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125925) (lf 981886979388538938) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 1130525562596212762) (lf 14430150867) (lf 14430150867)) (node (lf 140204310388927) (lf 7305676342096147333132) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1253401) (lf 8412526031313100505116) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 136354877866086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810651) (lf 138001864015914) (lf 1810651) (lf 1810651)) (node (lf 3309863) (lf 7453313349478921994260) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 8043600165833586163756) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107381) (lf 1026940568922259546) (lf 12685107381) (lf 12685107381)) (node (lf 61029942616103) (lf 134703731245130) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 107762475139098) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7231862348606289805445) (lf 16643981323) (lf 891813888269008952) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 837769593363054646) (lf 15503515811) (lf 15503515811)) (node (lf 14631403723) (lf 1130504671472320532) (lf 14631403723) (lf 14631403723)) (node (lf 2023543) (lf 7453376393276635529224) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1026904284635660312) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 9150566947541339553850) (lf 4228259887) (lf 4228259887)) (node (lf 14295916741) (lf 1130514567882424352) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 8781505939988143390732) (lf 3449251) (lf 3449251))) (node (node (lf 10805780631) (lf 8412553052910864777244) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091751) (lf 116555346772040) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576329145188270158) (lf 1103503966308384816) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3424565) (lf 7674755343157132083220) (lf 3424565) (lf 3424565))) (node (node (lf 1319063) (lf 139649520484396) (lf 1319063) (lf 1319063)) (node (lf 17114325179) (lf 1130484879457419272) (lf 17114325179) (lf 17114325179)) (node (lf 1108012517094375590) (lf 7010393326728413020168) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424613) (lf 7453376406470775062560) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 9371648634557661675544) (lf 909831585313407038) (lf 106507)) (node (lf 101166211170440) (lf 1035927976699035702) (lf 101166211170440) (lf 101166211170440)) (node (lf 121509793800333) (lf 1103473178237517846) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783959) (lf 7453151215494289850380) (lf 17114783959) (lf 17114783959))) (node (node (lf 86321931657349) (lf 954846691000483864) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 16643981384) (lf 3691421747) (lf 3691421747)) (node (lf 14967038151) (lf 138001863966756) (lf 14967038151) (lf 14967038151)) (node (lf 3211535) (lf 7305586274501646270484) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 1035913683047874588) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524279136281) (lf 8486466156383682871372) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810641) (lf 138001058168888) (lf 1810641) (lf 1810641)) (node (lf 3506491) (lf 7305739397988488773654) (lf 3506491) (lf 3506491))) (node (node (lf 1319069) (lf 9150404814656219037748) (lf 1319069) (lf 1319069)) (node (lf 125907840311491) (lf 134703328854024) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941709) (lf 5903633718300100444168) (lf 1941709) (lf 1941709)) (node (lf 3506539) (lf 6789167522324991524902) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 792726999885283370) (lf 286739)) (node (lf 29140078338053) (lf 8412634130898297126964) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 1130500272888872972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973613744) (lf 6789149491433807593480) (lf 15973613744) (lf 15973613744))) (node (node (lf 139275) (lf 810731502924365848) (lf 1071967769371410506) (lf 139275)) (node (lf 26941055131685) (lf 112162668904506) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 1130491477735243802) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 7453205258689818394636) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546404981246148614) (lf 1143997876692402200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363446580124630417428) (lf 136353804124246) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558297154224275530) (lf 1130514568285077542) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 882795696850501652) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 9150620974244193681436) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559987) (lf 1117009263874359380) (lf 105016045559987) (lf 105016045559987)) (node (lf 195719848542244) (lf 134706147917934) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457357) (lf 6789122479731647971354) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 12080021515) (lf 107763951534128) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9371972909123995729972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 1130485979774369812) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 8781478916191355863048) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 7896125300132025040954) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 1103472079396962336) (lf 14698602707) (lf 14698602707)) (node (lf 1148555359906676926) (lf 7453277316283856453644) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 18143619768329) (lf 9371756723147742019612) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 1103496269324222506) (lf 1810645) (lf 1810645)) (node (lf 3309867) (lf 7305766418486741418004) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682645) (lf 837764093523214380) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685058205) (lf 1117012562409242714) (lf 12685058205) (lf 12685058205)) (node (lf 108203214782563847118798886) (lf 134704133898320) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 6789149504627947126816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 112157300195339) (lf 8191291218610912624696) (lf 581639)) (node (lf 12416508069) (lf 112162400469046) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 1130512368053829652) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 999873891047030792) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 7822338305145354944536) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 1035930175990972474) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 134700912672800) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 107761535614988) (lf 3211529) (lf 3211529))) (node (node (lf 88520954912905) (lf 9371783744745506291740) (lf 88520954912905) (lf 88520954912905)) (node (lf 100617327796375) (lf 119853881704520) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 1130534360165761072) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 999880488116797460) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 954857686116761644) (lf 1564827) (lf 1564827)) (node (lf 5033746499) (lf 1103469878763061256) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 7674476113383164837896) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359079) (lf 909815092638990368) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155085) (lf 7822194189957278826520) (lf 909835989533933638) (lf 1155085)) (node (lf 32438747504683) (lf 8412670160794827784246) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707800064226900869260) (lf 1103483073842315286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577650871) (lf 8781316788803793485836) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136316053) (lf 8412679151501408124952) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 125358016593996) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631495) (lf 1103496268921569316) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 6789095454835348815892) (lf 3326223) (lf 3326223))) (node (node (lf 10404368996933625331722) (lf 8412670146501176623132) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1405189058262908952) (lf 1026932872340865100) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1859683) (lf 138001864179774) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 882809990636093462) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 112162266251316) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1130514566271811592) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 7305586267904576503816) (lf 15906480301) (lf 15906480301)) (node (lf 3342703) (lf 882806693174902822) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 837753097467133963) (lf 882809991978270762) (lf 1204357)) (node (lf 12148056227) (lf 9371864822732938641460) (lf 12148056227) (lf 12148056227)) (node (lf 14362927298) (lf 134703328886796) (lf 14362927298) (lf 14362927298)) (node (lf 811091) (lf 7010528434717234380808) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 100065759117336) (lf 647215) (lf 647215)) (node (lf 1351106279510458404) (lf 125356808634426) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 1130500273828397082) (lf 1728595) (lf 1728595)) (node (lf 1126034063100707004) (lf 882795696313630732) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 100615582834835) (lf 8486276978811053899804) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 14630600794) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 134701315325990) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 6494019607249497178132) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635340) (lf 98967589650476) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916399583387) (lf 981902373625217110) (lf 103916399583387) (lf 103916399583387)) (node (lf 1099008066820260036) (lf 1130517868967493702) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244369) (lf 7674566195271317061658) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 12214255627) (lf 8191210153817619808312) (lf 11074084997)) (node (lf 56628540137507) (lf 1116991671688314932) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979639883) (lf 1103472078591655956) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 855758702970912776) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 125354526933016) (lf 5570224147) (lf 5570224147)) (node (lf 6936768500368374268044) (lf 8043735281518988918842) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 1103475377931894816) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7305739392490930634764) (lf 3187075) (lf 3187075))) (node (node (lf 31338296188949) (lf 7527091322972686172188) (lf 31338296188949) (lf 31338296188949)) (node (lf 65424767508503) (lf 1035940071326974024) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832803997) (lf 138000118644778) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 909834886801080340) (lf 3522861) (lf 3522861))) (node (node (lf 121506572181645) (lf 112161729380396) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148527) (lf 1117018059967381604) (lf 34638576148527) (lf 34638576148527)) (node (lf 127008828350631) (lf 138003608305758) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 7010591498306157215776) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852274697) (lf 7526974227183351070744) (lf 891820491110137918) (lf 40133852274697)) (node (lf 12416508041) (lf 125356540198966) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 134700107366420) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 8486421091800106762264) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 9372062984415078187066) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1130494776941264932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 8191264172823892541452) (lf 3326217) (lf 3326217))) (node (node (lf 12416393365) (lf 117658213859356) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 1144039658134208584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612375) (lf 138001864130616) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178809) (lf 7305631311597431685142) (lf 3178809) (lf 3178809))) (node (node (lf 1827007) (lf 9371909854331165917228) (lf 1827007) (lf 1827007)) (node (lf 15235326147) (lf 1103473177297993736) (lf 15235326147) (lf 15235326147)) (node (lf 1621353597059760200) (lf 6124985639985762959368) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539303) (lf 792723701350400036) (lf 3539303) (lf 3539303)))) (node (node (node (lf 80999653353768227677749252) (lf 8486276976612030644248) (lf 936859786321461322) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 9150548930943806783542) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 134703328968726) (lf 5436465227) (lf 5436465227)) (node (lf 8121032761) (lf 7453160222693544607756) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136283269) (lf 8412697165899917639704) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 139651667968076) (lf 12550856883) (lf 12550856883)) (node (lf 16711868629) (lf 137999715991588) (lf 16711868629) (lf 16711868629)) (node (lf 3211543) (lf 7674539170375017906196) (lf 3211543) (lf 3211543))) (node (node (lf 12550643867) (lf 9371900838335818137628) (lf 12550643867) (lf 12550643867)) (node (lf 12416639129) (lf 1117004865827848268) (lf 12416639129) (lf 12416639129)) (node (lf 6778806307) (lf 1130525565012131902) (lf 6778806307) (lf 6778806307)) (node (lf 3211591) (lf 891820488425783318) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 134699302060040) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324303) (lf 5903651732698609958920) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424627) (lf 8191183122324250886182) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597587) (lf 1026904284635267083) (lf 7453376411968333201450) (lf 1597587)) (node (lf 12148121765) (lf 954862084163272756) (lf 12148121765) (lf 12148121765)) (node (lf 126458200121538) (lf 1130514566540247052) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023669) (lf 7453277314084833198088) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 819738702179123224) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511147) (lf 139650460008506) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 138001863884826) (lf 6107619411) (lf 6107619411)) (node (lf 8523604031) (lf 6789149493632830849036) (lf 8523604031) (lf 8523604031))) (node (node (lf 12282159251) (lf 810733699665920028) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447573) (lf 15301689444) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675162) (lf 1130500274902138922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 6789194534027151147028) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 9371756731943835041836) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 1035945569153761366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820014244) (lf 1103512763877933126) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424597) (lf 7453313352777456877594) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 107764488405048) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 837769591081353270) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 1130496974890811412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040053) (lf 936856483760046088) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 9150548933142830039098) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 186922681647124) (lf 1130507970812559392) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260675) (lf 828739304229896204) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 102265050841116) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104703966975552176150) (lf 963886874261880904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825364451407) (lf 1130507971886301232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 7453376399873705295892) (lf 3260721) (lf 3260721))) (node (node (lf 8117414157133615939724) (lf 125355869110316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1432213954964668462) (lf 9372063008604333998182) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 135805189808295) (lf 5460866824533992112136) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342687) (lf 828750299346173984) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205143286557491204) (lf 8412417942723020161048) (lf 107764891058238) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 139650191573046) (lf 12416589961) (lf 12416589961)) (node (lf 121509793849485) (lf 1103469879702585366) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130791) (lf 6789068428839538032652) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190675) (lf 7896161310237346398232) (lf 99516071190675) (lf 99516071190675)) (node (lf 167129056133136) (lf 14630469704) (lf 167129056133136) (lf 167129056133136)) (node (lf 12618104422856248573974) (lf 1130504672546062372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260685) (lf 6124994653782087483412) (lf 3260685) (lf 3260685))) (node (node (lf 12416393353) (lf 10469851164) (lf 12416393353) (lf 12416393353)) (node (lf 9076653868811560468630) (lf 1144050653250650184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1103496270263746616) (lf 1827037) (lf 1827037)) (node (lf 3359035) (lf 6789149499130388987926) (lf 3359035) (lf 3359035))) (node (node (lf 1297054836503805968) (lf 9372062976718496792620) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14161633475) (lf 1130500272620437512) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 7453151213295266594824) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359083) (lf 855774096133701668) (lf 3359083) (lf 3359083)))) (node (node (node (lf 112710479093893) (lf 6715425574329711493144) (lf 122058944872542) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 9150566945342316298294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1103496267982045206) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 882790198755409932) (lf 2089211) (lf 2089211))) (node (node (lf 7822230218758660702340) (lf 8486529178191163850776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 126458065109076) (lf 12550824083) (lf 12550824083)) (node (lf 16711868569) (lf 1103483074916057126) (lf 16711868569) (lf 16711868569)) (node (lf 3326231) (lf 882793497827213332) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 9150548916650155622428) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 963886875604074580) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 138001998446662) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7453376400973216923670) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 17047609574) (lf 6125039683181291503624) (lf 17047609574) (lf 17047609574)) (node (lf 3408249) (lf 8191210143922015158310) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p38149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd40a751c7805201628e2cd0f0b56364a8e1c80d0db5470605481cb196946fe68685a51a3146f63728098a253187489487c297631a6c5d851bb807a02128dcc06b009a07cc8ce827b0e42203439551b7806601928bcd1790e4546d6026919ca367063c04c807923631b9440586d89313027c14a82da922f00cc0424145922e24a41088988827f1a2434391af00ca051409f81bca35f1a2434391ad806600d40e051ab8906121c6c946c58efe026436286eea3531ba404c46bd81321b9437486b70d7a1b343bc9175a2ea01728d3c099081e1ba48d2c7fb0ef1468e39387bd0ef94686026804f1a19467e0f6828aa33b07cc11e51238d02448a8cdc6830cfe18d4314835b079546661e784d70825465e341867f22bd46563408483090e35148678d42a327176c1e7850d088146468678d98a31f1be4085518d816a073c64a518b9942433c6515189816a45da8c3c0590006042a8c2c6db2307203439d5181a2f602628bbd177013145fe3fd86f8a2fb02a4889517b8df245e63fd86e8a2ef1bac862810a8d871b0c3a05175800e103a8b9c5db18f945c6034806b192945be0d5910ca2db012c184812d0eaf0dac085875722d7202c37a516983160634042803b18714586025913ca2b7012c01580a3025e444602c809922221b32384c7eb0e1144ee341916486931a2434286830692456c89d916122cf0ae48b2c1fd05154586341867f079644ec1a38d6b039233548ad8cf9065e0d44646804b0262458408586f50d6e1b3412a8bfd0056028c02c51638b42104a8b0c0b5039e32b21a3c6830cfe0d1c1e5513b9a3a458c6a79165069244ec1508d39059601ac02686830cfe075c6dc910b01321ba435e872322c145968b18d4f03923354341867f01462ff40e983cb0c6a18a412f835aa2c7456c67c8d1d03de0d2434486850d060b5c15c828b0032073c656806922ca458c05480a519aa42ec5fe5165a216075c6dc5163858a0134341867f01321ba435e83cb0e460cbc11d5161a22a457e19783caa2bb04c46b5512ba2561c7a88cd113221644628add13b06920ab448a515790161c7a89dcc2b069245540e48cd5013a019c344868522ae34e415f81d703a6073c6dc8c8d195a063c89d812f22b544ee025910b22760264165824d1a39456e12d8bfca2b32034382515798560d248aa81c919aa0274033828d0d061a0414e828b19f2008401781cf195a063c03b86d90d6e1c0c0eb81d3089636e46468dab016a14340b751558d121a1434182bd22a70b048a8c1f70515453e4058774a29b026437286b70f2a12328a5c705228f2034373434983920d2248ac6850c150d261a48d6b122a449c69c8cd503ae074c0e78db9191a32b48858131221e451c04e80a3015630ac5fe8db3006602248a4c4631b21451e05a804b00d644ec04c826f228b05b489cd1390e05450e8888714a27f1a0c33f83ca8693449c69c86830cfe072466a913f1a9e0f2c1978349068e323468e804b03e60b2c12c825f047633e45fe871f0056028c09791418d6e1b3402c513fa24e34e448a828f19f20a44615803d19aa09745fe913f0316021289fc04901520b0c03581d703a636e4646910b025e44f604c913b8dca44e635b91378e2a077a89ac23b22671bec898c7eb0e4944be0858059225b1bd4895c80b0d99245634089151379275e01990ba922b24544eb512990261fca4ebc6810cfe18cc31481d703a6073c6dc8c8d195a14346d590cf1b4213cc26b89d6a24f1a0c1435125815636ca891c45b088d44863618726922b1a2434386810c6618a40eb81d3039e07246dc8cad19aa14f4286910f1b56433c22384f3122a06fc22d856ca23f433c27947e1901e1f8288ec7272237026436186eca233072c6dc51178d0619fc1a483caa22b07cc11d511385b2026439c911190161b92887c18b031a063c62d8c2b221b00ec042510b8d02121424091099b42433c6d551078cfe17fa3aac5fd0d551b2e3658754a1f743ec3af41ff83fe080431e5105823a0d6a881c16903291d164078744a1ff191487f51018cae101c26c50ff85de0c9a87ec1f900451d3e409874ea1f7204c3a150f9893612fa87bc10706791fde3fb861ca1eb1c3c3cfc8030f3d1ebe3d788130e1943ce32e87b78c7e19f23b3c7b70f821d9a878c79b21df204c3d750ed89b210d4363c7ab0a1e1b1c3d950eb89b243a63cd87a790261e9a873c683073e0e8417e8284a1cb0c34364c74b0d921e8c25f50e38e1e1d1e4018746a1c3007400f8586a1bf081414250dd820e136a86dc4990979436600b801f07e9435e86590d583ee0a12869c1f705460a0a868c3d90885433e1ec844aa19b0b6c38f880b0e710e8e34183a90745432e34183a28ed3202c3b450c9883219ac20b414f829e0192863c77b218b1fac37d50c3874e0bc419241f983f207ec31e50c1817e12e285fc53108e142f623b8490a177056c03250b9839642b285bc0b901f542d62988474a167271c1d48a9ea16327141d48a9ca15f202c3ca45618ac21a5a856cbef0a1a2fd2855c645044e167a853c3d3214d42a61e88418a14f115c22150a5896212cc31d8625064a08b410e8022a14714e41d88696a14314e434b509f83fa0a0a84ec7ff0f8b203c3e2509b8a621a5a84cc4350a29425e2de90929023204c4085095895612b4011509383fa092a848c4070851) (ReplayFast.packedGroup 6 0x444c1af853f03aa329a38ec33701b619fc3418915039e325c9028c93009a0b141e59107065e07242d08c8f048202a4866433781b60cda379c67f2442296a19bc2e31385036e06d82ed8d062a6a06dc337039e1bcc33f80db15160cdc17686350c52482c34486210c6a18c433f8685240609345dc8c908de70a3419b9127192a09bc1768c9922e2036c379828f0526325c60281c9191e074c62e804b02621c743de8727222a324c12a8bcd014600ac8ad80590d9a202c0eb86f5194e1504088471d993207246478c5d0262012c31a86290cfe1a0c37e871d23d200ec042818b03be028c1e58bcd04aa0d6a379c28d066e449c64a826f05da45c406d8c9103a6317464c86810c6a18a40eb81c9194e323c09886f30eae29f2379c04b0a7a14fc08886fb0fd61bac3928099222a028c649825117990bb619b828d224e036c176875f10261d0c340867f06c2472c0e481d3039e075c6478c5d192a45c4653826f243a2f34097890f113e23ec1b8853f111e456c378c2e906150cde06d91f3066e34fc37882592452338a378d1f301b6487c64d433781b647cc64d81cd18ea012c14691271a4609bc19b8d05222a1c9c3de86fd05da1d7c4098743051e0a4460a81a3189202c437882e9061604b40854337851a449c69181cd0c6a18a491191fa81b747cc176876310061d4c3af88130e860a341759219039a073c63a91271a4609bc06d8d052446354c19b86f2a447093c1298ce3051e34fa06dc1cf051a449c691806b039a31d419a8d5301b60a3c1498d3f04be2f940e881c51aee32fc8ad8481090a11ec8e98d72a41f35cc2418d7a81b7354c146868319c60c2c12e825917ca34fc06d8c150522348c8e3c1f70511036e0529213039a31d40d18c49016204ac8e3920f01b51bce0e681cf18ea012c14686210c521a0c682833b06c2488c671825103ea09345f282890cfa34fc90981331a4602941488059182a1b3c0d1880d18921bcc05880db06ca2caa911c361039a073c63a828d0d12188431a868304120c940e28287197e348c098828f052634fc60a8255034605846248309111d486619791f30cfe1a0c1e58c9aa3e719fc9109219076a18d431491f3244607348fd42ed8c6a18a417683b524320e3417582e924460734913921f049e0d7c52d52278d12188431a89fb14b60dc41925223851a1a0c1438c94a4330ed413792192446489c916921d049e09645e68c93192e012405291150d6f1adc38f522d8c4218d43148a5b06ae0924592867d19562cac2e88ae4a457173459552278d12188431a86310c521a146489229064a296c1ab82490cfa32ac2cc9227145628c42e68a36a453188431886850b32296c1b889fb244f084458f4bb9864a28e42cc8211177148960e38c8ea44719fc91052198cfe4864910c3b9165948661da9218a43f073431a862923f548660e686350c5247cc8fdc35914b547ce8f98a5b06f21acc59551f38cfe2cb2176c38907160bb417582e904de1bc23abc35b23f6093448a46f1a3e61bc40e78bcd0eae486460282930522324412d8c968eaf1d5c90ec25f04ba325c90dc28f19211d5e64c81d318ba012c3ab52198066485e0938064a42b07240de46f1851a326c5f281cd18ea485460a89170346067c6248cbf0252073463a81a31892012c08586f50df6202c3f586f10e4a036c88a80311a0a0944671521585260a44671825b1a7d47ce8f98c9b242a071465f5215839a31d4051812f2426012414680590d9a1b3c405880d0e3e1bcc88a8d0501b63054149829119c6093469f40db8d021a0c0d18c4901b6062c0c480170109068e34086830345484e3408683004e00a460a8c49034702ec0d18188a3e7012403581cf03a6075c0e48c5d194e323c051812f02161bd437d880b0fd61b343758099090a120423d91f3194548462318088a41f1bcc40686cea41b32542ed8ca2a15b42b45e649d993b214f44ea51f78cfe1a0c1e591f7240a18d4314920b83a60d6a904c6310c5219fc903c5c70bfd481616b9203922a47ee33f86830796092488351f7a24e0b5c33f868323ee24540e481d3039e075c2ff917123f609241e551ff890a444a8fec04b24020b0c88991fd1b322fd48ff8db6a403012c5ee8d371a5647fe097842500c147f6242848117da47cc6c951fb8d0218c43148c6919f632d468a85c700960b0c05490cf2226120468751e3890a12048f14c31a3f630c4600818d180930c60c9818f186147ee61a8c8f0322301a8fbd1cb23ed47e60548c06a3eb19fc34191f4a3ef47ec8fb81c9224e47e404f80a9236e301a61ccc39025231928fdd1f70392449c8e891f9858a08c402686310c5219fc0eb85ff039e171c8b883ff23f2444c8f784811a6547e6162804d0cfe17fc2d090cd233947de16b8914a3eb0dcc1e551e9821602d40588c30a39347a48e48c0ca3e71a0486791d318f6009c8f8c12f00b147be3408d2d219e34aa8f6c681088e474c226802700f147ae3fd8722a3d30a541488cd8a3cf1c648f2c7fb0da1471e02691c6a3c7343c8678d0ca3c3012c04c917b0225477e04c86e50d6f1adc39c82dea3bb0b2416f51db90261d7a8ecc5a70b5636728ebd1271a59475619a8a84a3a71a048678447183a116c6cb51d1815202945e851cf965647363598b2ca3971a0c33f83770795460e36d918305b547261478c08829f)) (q (ReplayFast.packedGroup 6 0x734028868503ea092c126926524ce01b42ed8d6b0b7a1844245926d197e48dc69f80a304e247f2936c04906660b3465e926b81460262690cd2306663482934c0a505bd499e6b983331ab9499634286110d02498624a8446a4830cbc8ba81cf00921a0492091630666498467381f5049e092c6ae85a1219e112c6b38d5b079a10942074ce78d0233b422583d319cd498e89d8d21049e3362930d1750092073c197924122c644ec34092631a5a47bc22584d71a6e0f3493051638d0235cc867844b1ae200841e684d722c6092a931c06b248245d40e280490d020b348ad8cc7219e112c6688cc5079a135c930c4250819497e26b8ac0a48344ec8ba816301b607140e7806d2482176c6918cb906660b54690824f24bb456c66c5241865e45d40e78049248249742d091991ad616f46b88ceb0666093c6ad4d6b9af633e4199824f1ad5497633f824b0bfe07d467c524180da44ec8ba81c5039e19fc92e85ff00da44ec02485a1233216f46b88cc5248234aa92ecd7b19aa34e4920c2cd22b545d64d5816301b607140e881cf039a01246348c6118ea321489d80a3247a31ac03582cd01321b94374880b0ff61b343bc923b18fa176c8ba8c8ca4771a04902c44b07a631e28bac0490cfe17fc2de85a118f632242129174935707140e881cf039a012491d89ab18c231d464280a305a248f4902924101321ba43fd8723233f1a0c88a823b233e31aa902c1cd039e26ac63a82d1038a3184051923b0c6a18a4118835f009231b441b92449357071402889ab240a48e605191d11975481691d81c503a2073402486810d0648e4168925723e604bc61a8ccd034602ec603818900ce062c92d87270f7a481292dc683222a08ec8cf8cb8a4af01248c387bd0e4e08ec0078005225d26ae91d81c503a20124341923905a2495c4d58ccd025e461c3de8727222a08ec92cd19f1a65461e02486d50dfa461a92bd23905a248ec0e280490146026c60381a3054230d465c812b0162445492ad133021526ae91c82d12476012433f89ab0fd61bac392823b0482002c2d080990bfe493e244910a935748e491d81cd039e18d4314823106be058c06d81c5249e495417189aaa2f345e412049ab8cfe1a0c5259127135609cc65c5255838a074434386a119aa494e302856ca47348ec0e781c500921a043419213197e028c09780590d9a1b4440587fb0dea1c6491c5251998e433c662524f8e361bec921524d81320efc375924b8fd61db2924ccb9244a32c2921c0490d021a0c0979239821607740579238a47748ec92151438132450c0f15243838a073c0e680490cfe1a0c6308c7501460b449219235248a20ec1dc8848a48b07340e88c85247a477a921c1cd03a2321491e81cf18ea0b440e28c610146058c06d80490d021a0c92080990dca202c36c92431806009c92291f3185e02ec0c4818b00f201dc226828d088e449c63e8c6b089e176c923cc810c0a3232922c1cd2486300c01381d1190a48f40e78c7505a2071463080a3009249048885141a2821b92921c1cd03a2321491e81cf18ea0b440e28c610146012492080990dca202c36681a3185e00a409a8058a48301ac0338c6b247f0a84601523d8d0212042428c7d219e31ea91dc1c5039e012434086830672484c65f80a3025e016436686cf1016203437286f50db648dc04a82c5059634fc691912705420a2c1468c15003a01dc91cc18b031148de0e781c5197e04bc05181d11aee01243409237189202c408684d71ae2433c6b9806d0902026291bc1cf038a32fc05181d11aee01243408683034602ec60a818900ce062c04c848108f612148f68d72a46b34fc19c8c6ca46702d40358385067205b490e917f0e0d451e00a8099228e1ae2397c6ed04f21ef439752318d06336c8a88d1ea45f48bc656522583ee4892917c3851a7148b62258d448eff1bbc20887710efd0a8634182a1050d46c68d88098a2970e1404c914b02d942be04c8493215e1b92915c0a3038a32d2914c0b30162324c0e68c68a44f347c1c28d3ea44b1a0c14e8288a3e704ac8f951e7a3ce0772911c38502d94886051809b197632c48dd8c06a43f479436e521d816a042a90cc1c50385481637686e1013211ec240848523da331a3b0c80f0ec147ee02480a303ba042c8bf8718a3e704d463051e98f321dc437151cb8f7a1b828ddc2ad237524ae8dc888f143e034c49551b9a372034406a8972a373239c06b886299331cbc00a8bb98f7a1b02545c0170066070c0c447b1901e1ec2400c803100123ee3768098908b326c0e68c748f3b203c3ce475785d20c3238ec2e90711036e340868301b60cdc38e8757039a211469f8c750096071465f80a903a235dc47d8d23051644ec0108d0508960b146b9806d0902444a47dc0a90cfe01ac16188fb1af617fc2d091132372121468285bd1ae123ee24488fa94fb112c6b948fb858601ac8be489f8516348a422c1cd0de61a2431a86290d0a0d7c1ac913b049e0ae44e147578e3a0cdc06d87572276211412489c30d12188431486850572093c111867d19562c7c9158b24908b326c379c6830de62a6a3afc04d0d06445411d919f19291d5e38e875f0eae48923afcc93193618d4314868318ba0d7c19c86f3148d1d5e649804d066e325c38e8c9b058e036c34086350c5219fc34180a91536211458b8b2d0de6) (q (ReplayFast.packedGroup 6 0x1fec391925a947f329c0e58c8e912b02d4034867f0d06292c29f853d23c207a444a8057147d26ae36f8cb50396345408281c91a0a18d4314835f04e2324c3408683135633ec14580210896343c286911f8d0219fc3418a5516360ee454a49ab8dbe32d40e58d15020a0724682827119261a04314867f0d0618cc1c28a9f152a143429e8d0f223e2a4a36fc67f0d061b7c8af86df135609c4649812f0146012490e91978dea202c38a81e29357465c4d5518f809245d236fc12f014609c402491fd0dbe463c9218c9b1a7e02d490e91fb0dea062c0c7880b24563054366805b237600ac6715243a3fa1b7c09780a305a2495a36fd1fd04e204bc05180491926341405a921d0dbe47ec37c8c0b031606343fd8c3d0ed644349218cfb059a48c61c283baa3fb09c409780a323fa324c68283330dbe302c918818b031a30f4886924304e2324c6828cfb070a340434188a30d0619fc54f837f0d662a72921c28d00920a841528cfd19ae0b1c01582d900b249068f2873ca4631b7c6058271192604bc051868303ba451438d83b7070a1fac67d873f050e0a8414682d919f91b7e1388c9300d204bc0518683031e07748a2871b070a1fac67d86df050e0a340138076a28b02d40349144a3fb47f41388339193601a444f80a3020a012491592311aea48e40128027005630546718d6f010a021c8dd828d08ba48d46b982c508ee444a91cc271193602d4034812f01460124340805b0d9a202c35a86f5002a04341e684d3089635cc1e784171ae148c6915812f246200940138c15246e35ba918c2711936028c024805b0da21fec38c81df247235ba44fc68303da07cc44f522b83b6041413881d92462108c91584e71ae148e60c6818f1892305401d923788c6021a8fec2710d0619fc19783cb0672326c05a81db020a076409780a30092062c0ef87190ff61b4437c91fd021a134c91592318ac635d2915c4231ae235bc909c3d1082d47f609780a323e301240305175805601628a0c02723e126ae09780a304e2463c4d58c9722ea32449129141192945d609780a304e2012433f81ef24ae461c16987bd195a1c9c8fe49aba31e26ac09780a30092487437a880b0d9a45d4607802700b1463e09780a3058a495a8bac049025e487437d87eb0e4a1bd440586cd014619fc8ba925700b20b4c002802b231e47f611f91f38b4217fa8f8c18f00ed463e69c922519f145d609780a322830b2c92b4d6b8bfe353a4d5c049025e26ac90e86f510161b3437d87eb0e4a04bc05180490cfe495c02c82c505960b4c002802b246208fc15085a10bfe34e24d5c12f014609c492b82c50596325c1508c9484e31a0434181d1038a26ac8ba8d6b04e2345465a926b19f6449c145828d003a00840c4844b0316343c036812f24c648ac0ee91fb0e3648a43f58c3d0dbe068c03b8c0a84e307140e886810cfe44ec92186db248209c2897d1f11b251b6e343806b00ce01b46068d2d224615b2138d13b1ad645d40e281d1039e01241388d231972028c097912f01321ba436d87fb0006463a897d13b0d0e0b541638d3924a6347a36dd175038a44ec65c812f014601248a04271a2ea07140e781cd00921a0434186db04e204cc8f9812f197a32fc93c8c35059a009c05d809903121b940c5880b0db201dc148923684e31b6c6b59175039e012413880032426042c166918084e31b6c6b5917500921a043418271031202bc89746db838a014405191d1013647f465d4271838a01441389239039e09c493e818b038a012404c86e524f6202c36d87150522077c65d527d859a0b0c69f4271831607140e881cf00921a1c13891fd24f6026416682cf24a635ea93dcd6b22ea071402486e50dd2202c3fd87150df2042c05881df24f3301c0d18c34a3fb058c06d81c50146029c6658c07224647f466342718316058c06d804901361b6c13891108db7026c9218d6b22ea073c02480770dba1b6c3fd880d0df21b9c088809909a6135c16682cf1ae235ec93bc5bd0839490e89d8d6b22ea07140e881cf009235dc6668d33014601ac166927701321b94374880b0ff61c5437c9242a4ef074434092769ad745d44d581c503a2073c3408d6b1a2a35dc666913b066634cc6b1806b059a093c679915b24ef49cc93acda508960f4c6c552738cfe11fc2418d991b7249c62de85fea4df36e4936c5db1b4935ae8ba89ab038a073c02486810d0635ac9158d05196a04bc8f1926324d633ec893828b051a007401081890896062c687806d24da203436d807718160a8467e82c7222549b638b81dca4d726ac93191e322ea071465a812f039e3414915804900d60b348885263804e00a460581a31879478e34091e29ad71a0433f8d6b24831204244847b090a442c2ff85bd1b26365c8f8c44708ae35fa6b5d175038a073c02492410eea202c3668d6b0056498c8f88cbea4c735ac01592410eea202c366913b22ea07140249263197247c605191f0a4cb0b5469c5263a4821de43fd86e922ea0714024805100d60b3493680990146474491bc253197547f62ed860519a935ae92087790ff61ba40e281cf009235ac1b0824f24c6338c658806b059a49aa6b5d2410ef21fec374913b22ea07140e78d211ad601ac9368ce29ad7073c8ba913b1a4249043bd87eb0df61de43fd86e90eea202c36686d9065e058c06d81c503a2) (ReplayFast.packedGroup 6 0x45042418487232346446d251419a1234cc0f98271194e01a4024868101321b9c406872b04fe176c93a4d0984e2329c03480490d021a0c145802103da112c6d28483195616842d584191b311d7e8cf86df03a61a0433f91410ebe48f468492471a0a343c350850d1635491e244804900d20264372880b0e72074c92386831a4634fc143828d05b5491e350806909121a0433f8b1b2512490e2868d44a47b1b7c0e9848904e219fc6498c9b192e1a8442492888ebf4504244827100d61d7c6499289192d4506244919f04e21a048a080db192648f4906923f88960f4c64f523d84e20124341828b054200840f68c0500ce32ac2d085ab083232828a0c489233e1b7c0e381d300921a0c03480990dca1ba4375880b0ff61fac36687230f761d7c6849141196a32fc6638cb924921a84286828b231e152400e925b024e134c1978124a28312248cf804900d202643af8d090dd61fac3dd86e510161b6436f81d30d0648f435085450a1a34b414382a1051a450460f523d80d21a0c691828705420a348a08c14a477170c20e51ed8d4214342a24d098d021a0c225802107a60a2c693475f8912467c024806901321bac3f5876d0dd21fec39186e510161b6436f81c703a61a043af90cf089648ec1e9848b2246330c684923d183a063c8f6523d809216ac8ce523b8bea1b7c8fdc1c70d0e15b23afc6810cfe47ec3af8d72a3f71a841c283bc93571a0434189ab197d472e2ed8ac4a33f1b7c0e381d30bea09c434086830146029404d80a7191e32fc6668cd51976301c66582a1224632e44d5ccc7070a176c2868ac48dbf17d40298271009231746348c8500d21b8491e89ab18d6467c64682d30dbe32ac052809b247e31b28cfc05304e231742fa8c850d0626ac6358c69050e48f43708069009219fc2ff85a1176232ac16282e318d932ae88e823c9357014c2fa8c85247a31a4370827118ba01a4024867f059626ac64685ff0b4208f439387bd0dda02645d8c0a5014e31b43028c809357014c2fa8c8504e23174340867f247631f43afc50d0e17176c5d846f388ee026236fc5a7191117d602981d518d21b841388c5d00d2075c63a82d10396318405186350c520d7c02486810cfe1b7c11e85a10bea17fc6368c8d0b5631ec8678c7d0906026437286e71016203436c872b0e1631ac1c285db04fd17d6370827118ba01a463080a318ea01243799287191a17d494446e18d0607b40f9828b18d51b7e024805303aa075c63a827118ba31a40e58c6101461b7c168871f10161ce437082df24691b860ea805303963184051827118ba01a463481d718ea0b4402487270f7a1bb404c87230ff61dac39686e10d0218c4314867f0e1631ac0f98385077a09fc2fb8c8d0bfe18142e38c81219e11dc63e470b84e2075462e8069039631840518683050e0a84146914118051b7e03482d10d021a0c8cf87270e3e1c8c3de880b0ff61bb439c876b01320eec1c28c6b05160a1c010828d08960b6463e8c6d090611dc92340538c6a18a408286df13561c2c1da835f00a61d7a44ac7270e461ef43fd86fd0ed6044c1df853d223d1d7e19c875f05a20ed40828271195607649358894a2331a04241848724a122563418d49223e472c51e40538dbe26ac3858339020a18d431483b506be1d7c1688049014a1adc0298cab112a36e2655c3390ebe447c8fd8a5a912b01a416886810cfe1a0c44a8d33070a290c5259243148d2256340868305160a1c010828d0896444c2418da480a701241688339014a1adc3af806904e2014c44a8cab0d4212249264cab8d064464917828d050d1ade33f85ff0b421adc120475f85a209c451f875f0e4e1c7c39187bd10161fec37686d50e721dac1df86a1195a32ac9348c96995709c40248605194a32ac053847b084e0264000805ca4d7225488f816903ce24ca44ac6810d062254521470b84e21c2c64d86df197e26ac44f81052506498c024926b24fe35ec9409235014a4a1a940c67f0bfe1a0431886290d06171c8678d730a1a2a5458b82e3050e26f41398d22a4ff09c464d8069113e0414024868105a61224944923524fe08f439387bd0dda1df404c9281013635cc60a850d05422c5c2ed8d22a5130b4c02480a523bd4a1e162867f0bfe168435b823c8e171b7c941926304e207243858c8ea50b0a2c65c52838396075c65f52818d02433c2258d71079a135c2428412a4ff169c6bc47f5901e1fd430e526b913e02d403480490d0249ac11d87270f7a1bb437e811309ae35c48678d7309020264053927b8ad635d2935c68324430b141658d3f1a4644c617182868e1726ac36f867f0d0607241e5832f00a60b141658cbb19721bee171912680a7012405a86fb198e1434240806900a2496c39387bd0dda1b0437e870b01324874089816f23a2014c26984d70316331491081ef082e0f3400a46fb8d021a0c867844b198a008426b828b022632e437d82cb22624452931cd7703923332921c6812486090439387bd0dda026421b85f71b4a36e48679208a48719fc2d085f30bfe36e28e5c06905a20124341838502d234cc1458287054207b41468c250476026c013807723961c9a8fdc33905a247ea8fec28d04f147ee0e5806923fa33148fd8563199547ee0e58049014e11e48fd51fd839601a40248681219e331c21b85631996029c8fdc0990dd2)))) (q (q (ReplayFast.packedGroup 6 0x250429d81d70bea35d453e840f0eeb1dd44058795092529f6003801324712506212867f0bfe16840298049128235dc1a38d6302760184366880b0eea103c1e791409283109416d867f0c0a17fc2d0804914fa074c4a0877f816a1dfa53ec6811aea124c3cb87fb0ef2103c1e683cf14f925060ed82db0c0a014c138804903b20d1c6408c710276124c03091e50f2d1dfe024812f12810b6e0298271009219fc16d8c970efe34fc0e481d303ae245465d8c6d1a9217fc51f812f016a16846a68d43084a12144a0c4d7021a431c208477f80a644ec16d8d1f04e2325c34486870d0a1a0c1c2877f232a353c51f86111a9a350c212848508fe35246a281cb224632ec0df8c0f031e25023bfc05322760b6c68f8271192e0e14340867f0d061dfc6a190cf1a8a28fc6a78ad58bb61a7456a4a3f8cfe49c24d7c2cd070a00440098173087209fa3bfc27100a644ec8b882db1a3e0b3402480990dd21fec3bc86811a9a10943bf840f079a0f3c916477f8cfe16842d28d6a8d8b135c3508ac085b709c4029913b22e20124340867f0d0a0b6c48a85ff0b4216f4308848b0d8a0b1c4d781c703961dfc04c86e90ff61de451f912f1b6e32248cc84d71b52104c1e6844aa25f109435e4a3f84e2014c89d9171058e012404c86e7101a1c146508d991a5631ec1c280b502e6444c286829123a6364a3bfc6850c221a043bf8d99090244ba3bfc6850c22014c89d82710d121a0c242847f147e34cc6db8da5070a10948918c25057a1dfa4d7c6c5058e19fc48a868500a618442ff85bd0b420b6c138913b22e21a243418c8f197233446628385084a1af423f8cc722460af4603877f852226ba35ec0490d791b1648a80530cfe17fc2de85a105b609c489d917100924a0c3628cb9197e33446628ccd0586074c212848518c2026426b877e8d8b0b6c941891500a619fc2ff85bd0b4209c489d91710092071c0e48c750ebe35e46b88d77084a135c24286c5082144662419118a2831a0493a51198d0244642448487039646426bfd0cf1b4930a68cf80990dd21fec3bc86811ae6458c867832f1ae2135c8f0427b80a644ec691827122e20124340802b03e2005413d83cd0bb629f239dc13b22e90b6e34282db0c151b7e8d58da108fe36aa2facd7703aa31d216dc6df05b61cec14785f500a604ec8a081d519e6093c6b145f585b61cec148828d0d0a014c308867f0bfe16f4138913b22e201249008d7f1b3a17d4614847f224636a2900c73b05861b443fd873d05bd478e8918d72a28304bc09d8c65049e31c26bfc04900c201642128d7f004a484460e473b80a619fc2ff85bd0dbe44ec0288d3303ae07543af8c6b05be490490042db8d0a014c308867f0bfe16f436f8271227645c4024868922820af489182db1a6634ac69681d708fe1d7c88942db8d0a014c30886892276450415e91230cfe17fc2de86df04e245c402482c323c6075c16d8ca10e76328a8f1c0530cfe17fc2de8271227645c40248d991b4a1cee23f911285b70b0c34280530c221a2489d9141057a448c33f85ff0b7a1b7c138917100921a0434182db070a444c16e8a9515361cf439d84370ff620346d48d930da21cac2128279000a01728a0c0530cfe17fc36f913b0d0647dc3af82db135a271c1dc824913450b6e029867f0bfe16f40248d771af235c40ea842518ea0b6c097874100c21ef436a510b870a26b236fc0530d0219fc34286df09121204242910b0bfe16f489786108dbf09c4029913b22e2012436f91df0ebf49f41638d228dbf480c02945f5a27634dc16191de80a709c402485f50dbe071c8a08053192632d468a91e300d2028c04c86e510161ce43af82df19f91d7e36f81c700a632d40518271192601a48a080490bea34548f180990dca202c3ca875f0c0a3464689918b884e124a029d1410cfe1d7c2ff85a10dbe071c2fa827100921a0c0298ca7199a01a4051924d24a2352494381ed03e6462a928c67f0bfe1a0431886290c0a171c6d690cf08ee3692926c0990dd21fec39186831956467492c518b851634ca029d1410cfe1d7c2ff85a10dbe071c13880490d021a0c0298c8f0146462c924828b004207b42258cab00da328a924d171192a07cc655518b8d021204242918a80a7450433f875f0bfe168436f81c700921a040348053247a491c6558481090a4942923c0a5014e32ec3028ccaa47b1a0c0f681f32509014e0348053228219fc3af85ff0b42012434086310c521a0c05185c707fe433c91e81ed001e07cc14591ef0902143404c86e70dd21bac40687fb0fd61c1439187bb02e609041dc8544a47b32ac11e847b09021c7c6d1880b0c0a1ce416f8d44a443108c2494053a28219fc3af85ff0b421b7c0e381d30bea014c0248845197e227c6bb8069014632ac8cfc681090212146b990cf1ae1450636f81d30d0645041689220a2831b7c0e986831a0a0b341638cfb226233f23afc6df03a61d7c684cd0905a60b546824d099a3a0b446bd475fa33e1b7c0e381d30bea09c402486810d061d7c68e8cad19aa35ec6dc910b00d2026437487fb0e46342469c828b004207b42258dab0a1a08ec197911e9a1309c465680690092442c04c86e7101a1cac3828681070a07cc13c828d221e05c42868dab08960f4c6c8475fa33e1b7c0e985f504e21a043af8d151aee329c6848d33070a) (ReplayFast.packedGroup 6 0x4656029913b04e21a040ec8349059e34cc2868d2d08960f4c6934d91929e1b9440587151b2214ec0eb92831a9b35342fa4d918dd21fec37c9175129e014c13880490cfe1a0c0ec83471b2246448c9c12f22bf457c90e5191a2ea1a04642850d240a31f28bac94f12821dd41388053227645c4024810503a617d46918d7b059e0264373880d0f0e45a48c98d72a2d3253c340844b07a635ba614c94f0eea0ffc1388053227645c402486810c5218cc0b4816522d2076c0e381c9039629f463a84f31a4635ec26b82cf172e176c614516984f6075c3ba827b0692074c1ff805322761a04314867f0c6613cc8a285f9859e31ac69984d7172e17e45cd514584f6074c16d8053068e062c4a7894104e244ec8b8804901321b94374880b0ff61b3437c8d91031e36dc60484d7184a46ec8ad8cf29b6f01246388c03027646ec8ba8c649b23012453e8cbd18c2135c099810c84f7062c4a789410eea0b6c1388053227645c40248d231af632fc167818d031e02646248c150dce46ec886880d19c60a3435c872b04f5362e34386810d0a0214045801b007e112c2354cf98d420f02673c27100a644ec8b8827904fa07c467c85db19cd253e3ba894f0d0a18226c3c0990dca202c366805c99ef1dd41388681247e458a64fc44d088d30666358c0318ca4434609c1f123f93026024812f0219253e1388053227645c44a080490eea31e404c86eb0fd61eec372880b0e2a30648b1894f1a7234b464f8cb91ad6361c029913b0316063461f803b246e349a4a7c7751832458c1388053227645c44a0804918f20264373880d0e560e144a78279051a30224a7c94f0eea09c4029913b22e225040248c7901321b9440586cd05b6001439d842500b930264a787751832458c1c2827100a644ec8b88941009231e404c86e510161b3416d8c09084a1cee024824d04a633dc6b3873b19a130261388053227645c44a080490eea31e404c86e7101a1c14372880b0d9a0b6c126805d0006009c015816d196245a4604494f8eea30648b18385038e072c4a78d8b15821a846c8494f8396071c3ba8c1922c60e141388053227645c44a0804918f20264373880d0e0a1ae44a780250086011401f8c1315821a846d58c8d19f20f3c05a81f10029304e6428c55184a02d40c8816c929f072c0e387751832458c1c2827100a644ec8b88941009231e404c86e7101a1e1c3958705182607b413f926f070a253c56083cf2289304e0e581c70eea30648b18385182609c4029913b22e225040248c7901321b9c4068705004602bc0b98db7158214348a2c6a11b5536de3ba8c1922c60e141388053227645c44a0804918f20264373880d0e0a304c01180af02da062c91b86e90ff61be43c3872b228a369461283cf2321304e3ba8c1922c609c4029913b22e225040248c7901321ba43fd86f90dce20343c3872b0e0a0ffc318867f0d0618cc00d83cd07c636dc1c2894f228a304c0e5919498270e1433f8683182607548cacad51b49304e1c2867f0d06304c56a8c7c98270e141388053227645c402480990dd21fec37c86e7101a1e1c3958705016a05b40c592371826301c66391918bb609f403a843c98270b6c0298049025e304a8a2c38505b6014c0248db90396075466a8c8d025e304c8a2818b246d253e1c283ff0d0218a434186330a76253c0e384f315821a846468dab09ae143455d4ac18c6614ec31483ff09e61a0433f868315922b0428684d718f9458e029913b04e2450606d920d1959253e1da894f031648dc8a0818f135633528a0cc1f18561434220c5db0881253e1c286890d0e19fc341817102da14340078dab04f21a84146894f242206fa6dbc63107fe306431983e3003609c4029913b22e22504024877518f2026437587eb0f761b9440587151a7232546968c9f197235ac23180870316361e6a791ed1a65353e029913b1a9d35ae029913b197209c464a86890d0e30340df818f130e34cc6a7c1d518d6353609781dc930f1a0433f86a10a1a261a64fc1c7039631ac69984d70d4214342a44c79859a499260cc05322761a0422384572246113469389410eea09c4029913b22e201241668d4d1b22327c60c86a1070a009c63c91b3038e330a63cc53b07fe18a433f86830c6613cc92f8c789a9b35340e58d8a9a9b330c6a681d51b15353663c827100a644ec8b8894100920b3404c86e90ff61be416d812f193e304e1c2921d228a0ccc0c78253182525063ba83ff00a644ec1388487090a11e436f8cad1a720d246dc8db3224635ec0e581d518560e1466a8c8d031e1de609791448eeb0b6c34086050eea11fc23c8da308960f4c6c3477585b619fc30285ff0b42014c138913b22e2012434087751a9a34dc6d882cd084602644a086e9091e1fec2268779088e103c1e78da89a9b0124029913b04e245c433f85ff0b421dd4212894105b618142498d31059a1af24a0c6810f2e1e643fd87710ef21bbc2078099079a0f3c166844b1a591dd616d860504e21a1c3ba8c9b0eff07240eb856c8eeb0b6c33f86050bfe16843ba8d791b6207240e981d708463344644877f1b6d1dd616d867f0c0a17fc2d08049084a250453e8d4d197e35d40e38c7509ae1dd42084d4d884a014c02483470392074c65e8c61026602d426b8061225a043253ed28324c5250621282db0cfe18142ff85a10092)) (q (ReplayFast.packedGroup 6 0x4cc2208c1d02191cee34090cf031609c4029913b22e2012404c86e90ff61be4373880d0f0e1b9440586cd012e0b6c0c78db71812134c39d8441183e46ec8ad8cec8e770f3420b46ef831605ac16d827100a644ec8b88cc518f6063c39d46d1831609c4029913b22e232e4635818f159a303221fc6eb0fd61eec373880d0f0e1cac38291710d0210fc0b8816f00221b441c28d711af6433c2208d728da31bac3f587bb085d10fe340818b085e15143688d71197e433c0c6818f1ae6312460a85db007610fc22680868da31a0433f8683070a304c5648ac5219e1a84936454599aa35ec8878385051a05cc0078278885f348c6998d390d4215121dec05305b605ac6148271227645c402487750da21e640e98771189e1bbc04c409782d60b6c1388053227645c40248681012e071c0e481cb0bf2313c13d8c2901321bac3f5876d077a10bc8678795185e0e1456a8da50d420f04129926695ab0e1433f868315a930be642850d18f91e566dc850d128110be89d827b070a36846cc8c7b0d420f0419982531ab50ef61388053227645c40b580970392313c02482db039630a404c86e510161e543408a3f0c0a36746cc8d97084e14342478c9f1b25025e0b580530d020ef40eb81d5012e313c6178c7902ce433c51f920f070a32243bc842e991332342418c7c82cf07540eb816b04e2014c89d9171198a31ec0b3812f227131e689d8d2b147e10f2627cc4f059a0b3c6b88a3f1af5313e89d8d231a5628fc63c4c2f812e0ef40ea81d702d609c4029913b22e2012434080990dce2034382872b02ce433c51f827d185e05b400780b504fe45cc6464c2f877a025c13e86e510161c540eb853b070a353465f427d8dca202c38a80532276353c65c416798f634ac6b880b52445025e1de81d502d209f404b806102ce10be88c8cd482cf014c89d816b087a025c0b3816903160b6c1389171009206340c7842f08fa120c8e98c7d18a2307c6c991bb221a33b4146802b03e209e439687fb0d761be400a8c09183b0f3460cc4d3082d10be0c781690d0625046158477086e10bc6d991491565253e3fd86ba887b47bc2418d3880c305ac16d827100a644ec8b88049147e18146ce8cc518f634ac6cb8427025e304c39687fb00c109f61de81d503ae014c89d894f04fa31e48d5427d877a075c0ea894f02d2062c0b582db04e2014c89d917100921a0404c86e50dce202c40687150e0a1cac3c38c551826433c60c8cd52506331c4d785db087a09f42268075051a022c6034c1982d2062c0ea82db04e2014c89d9171031a063c60c812f03c530666178c0323763062609c18b198a06340c78c4f183a46ec8868c1319d531561388053227645c402480990dca202c38a816b05b6348c8f78cb918d634e46b58acda37649724a7c18b02d60b6c1388053227645c451f8cc518f634ac6b8818f059a1cee60e91bb22b633aa1dec16b05b609c4029913b22e2012433f868304f630a41de81d90da20d2416780990dd21fec37c873b190a464c666473b8e76014c89d816b04f609c41de81d90da20d2416782db185245c4340850d159a433c663894f18f92b360b5827100a644ec8b88cc518f6253e09791608e7709c4029913b22e20b6c0b58c29009209ec1de81d90da20d2416780990dce20343958681031605a439d894f1b311cee0b4818b04e2014c89d917105b605ac614804904f60ef40ec86d106920b3c04c86e7101a1cac340850d0e76433c663818d031e314460f91bb221a0a34673473b8a1a1a1c6628d93031e474c245856c8da30b6c029816b1852012451f87750c0a331463d8d9d0f2e365c09787fb084e01863688060877b014c16d816b185244ec13d827122e2012434081d30bf20e141668099077a1b94373880b101a1e54382872b0eea05b4001800f04fe1cec6cc8db9219e49b239dc27100a644ec8b8804901321bb43de87ed0dca202c366816b05b61884318867f0d0a1a0c28689410d42093439d805d0b3217ec2e78acc98531a04614924f1b3249cc6bf4c29947e18146cc847b1b2d0ef60c58053227605ac13d81d30bf20b341c2827122e2012434080990dca1b9c375880b101a1fac3ca872b0eda1dd41de8d991b72253e66690cf031a063c6d28c55184a176c886828d04f90ef62fc82cd070a14344a086a10779250634091088eeb05ac16d8053147e18146ce918b1b2d17e63408d711aee433c2868d7284f747bc2868d3282d733dc4a7877500a644ec34086830bf205ac13d8ac51282075c6918d7b22d22b0e2ed8d7292831a042fc816b0d0609ec562867f159245d43ba83ff04e218c431481d9069217cc2e08ac284f717e40b59175129e09ec4a081d725061de463a49418bf245d44a0877504e2014c89d9171009230a48ca8098985309ec2fc8d91016a464213dc5f922ea1dd40b3827b03ae46548a245f9a2ea253c3ba83ff00a644ec34086290c66076c0e481cb14fa348c6bd916918ea13cc26b8d730bb614345cb416b985245d44a789410eea09c4029913b22e201240b58c89013246cc1ff86810c5219fc31984f303b217e41a44c89a2ea253c1388053227645c402486e50dce202c40686cd0e0a05bc00180b518ea31841a38c710276016c2128c8882d730a48ba894f12821dd41388053227645c4024816b1b2202648ca91b383ae46ae69182cf1af5) (q (ReplayFast.packedGroup 6 0x35720b9c279001e07cc0b98d0f0a1a345256ac04922212b4623f8a3f1ae12b365668c8c8ebf49f43af8d1e959f122c3044acd8bb631aa564cd390b5633ea562c2d119f52b0e8a786cc958334141a486810c6218a42e58d710b562ea255dc357223d2ace14889b0954b0e1419c8a42935f0a1c69149ab8d4216ac5d649878d0a18424a0c6810cfe1a0c1c286a115911eee34086831b3234cc6dc90cf070a472c6d247b9a2f202623c3c2cb22291de60c789868eeb1ddc39dc80d0f0d1c2e02480990dca202c366805d000a32aa37accfb0542302a247c44d091d1bbe60a82a11a451b4604c917b02191b162ed8a468bef1254308443f80d210fa2a4c4d323c1151619c925680af151402b8d2a8a8b0ffc23f80571a59110616382d119f910fe05a833923c110f62d28ace886716ac5674349869235ea218c02700f50ef604c86ed0f7a1fb42fd42db9b5618c4314867f0d06172c8e28ad084fb029424285a9225d09c660f82bd03e30a44885416ba30e059e3de874105bd025e341828b00420186340844a80af18c4314867f2276481a029c27100c2029404d80a700a6325c6028ca5224618148b1405380c2029c04d80a500a61a0434180970392072c0b391d302d607c402b827d1aee36946dc8385239509f602b816b00c2026c053816723a6025c0e486810cfe1a0c13e8ac515920b6c3508ac285b7014c03080a5014e059c0f880970ad636ca13ec097039201840538057070a49ea02bc05302ce44ec6958057082e0f44693405780a6018405280a702ce07c489d8d39012e072469181cb1a661a840e38c6b016a05ac04980490d0219fc26985490f722d4c3fd80570df204320f8ca3f1a8618146cb416b82ce025c030809b014e474c0b5856b1b4505ae04b850d00c2029c0e5856b1b59059e04b81cb0392071c03080a70136014c89d86810c5219fc341863307fe13cc0b5816703e209f41c28ac515762b2421785db0d420b6c1de8c84885f36e426b8c8c84fb18cc31483ff09e61a046bb8c751af635d460a84d722462b0c5cb41f18c6618a41ff84f30d0219fc6918c6b1a6634e426b86a11735059e0b58633012e072c31481c707fe13cc0e48061014e026c0528053227605c40f8827d070a0ef416d850d02ce35221dec3bd085e30948918dac885f19fc34186c4877b30ac8918db285b736ac6d286a11581059e029913b00c2026c0538097039605c40e4827d070a071c0f880b502d602441389171079e14346dc85db02ce0934679427d9aee35d460a850d23c507c66178c03224632020b8cd33181a34c428691231a5905ae3198097039618a40e383ff09e6072403080a7014a014c89d86810d062ec40b5817104fa181491381f11a9109f634086831aea36b41c281f189ae2aea0b8c0532276018405280a702d6025c0e581c9013607c46ba838502e107c63028c0f1a92448c9214171812e071c0308bb10c66072c31483ff09e6029c3418dad1b62135c2128aa482d7347c3028d30812f0184053809b014a028c029913b0c421a0431886290d0a32ec65c8c071996448c663809719aa176c0b583b5068e29f42868b4f049a334433e8599175e174c5d3416b80c2028c04d8c07014e332c8918cc700a644ec65c809719aa176c3408683197e05ac1c28ac5198610cc2318ab282d70184051809b180e029c6659123198e014c89d8cb9012e33542ed80a5197602441389171197e26ac1c28ccd03aa318405a8167049a32c20b3c049005607c464c827e812f0184051924680c3014c138868102d6018465090cf147e458a030c16b05b609c4029913b22e2012404b8061038e07240e58c4f1852026437386eb101a1fac382872b0f0e1eec0b88a3f0d0205c4867867f085e059c37780b502e60e146bb870b1ae5059e64681671af505c663d8d2b1ae2059e05a838502e5018604b816b04e2014c89d917100921a0433f8683077a075c0ea8c4f00c210c40b390cf04fa05c4382880d0dce0264644920f070a2b2456287790bee33520b8c16f02e202d41c28c7484fb014c0b581d7189e09c489d9171009210f413e8098886301841de81d7012e05ac340867f0d06062c21f84410a8a433c907838515922b142fb8cd51282063c23b8431185636cc8a48ab08a8b368466286df08fa063c8e94441831610fc030805302d60ef40eb8c4f03aa025c16d8271227645c4024868101321b94373880b101a1b34382872b0f0e151436890cf0dde02d40b98385197e35cc915812f0882001c02d46ef98ea31f44d784408da335c41c28c12887f0184029816b077a075c62781d5227610f462a406180a605ac1de81d7189e075489d8a3f1a56059c6b8838500c10ef604b816b04e2014c89d9171009219fc34183bd087e313c0e98349059e32e4635918d025e1b440b787070ff61be48af46d180a644ec21f83bd02d6313c1a482cf1972074c635812f05b6012433f86830316063c60691bb19b200ac02c86cd10161bd48af443f877a014c16d816b1852025c138913b22e2012434080990dce20343828787087e0d1c0e983490da205bc00880b518f631ac86787748da309c4029913b22e2012404c86e7101a1e1c04b82db0d021b4437790cf0e76004405a8775888231f239dc6810dde433c16d86d104e2014c89d91710092026437487fb0df21b9c4068787012e1cec6308cbd198e) (ReplayFast.packedGroup 6 0x9746b14149806618d431481488c6700cc31a86291a9214340a44171806601bc24586350c5205c40a4d11f04f60d7c0a480648bf31a2434386850d060af40df85f9070a18cc362850d03e23092362c6810d062a52319c6810d0632ec6078d49031e14344a245f98d02303465c8d33031e14344ac443d80a61a043418bdd215a0e1454a42db8d121a1415e86810d06303c612850d1362472412e827b8c6a18a455d413f8d0604fc64d827b2262450213dcc9305a20134651806d0cfe1a0c30285ff194a168423b827b05420a2c60281ed087909ee6518605194a11dc33f85ff0b42324c0298bcd04f602840558c050d8a323a13dc2d1009a492209fc6310c521a0c16d813f04f617e43778d228bf304fc13d83491a0a35cc0298be505b618d431886290bb617e41af8c750b8635e412f85a723aa354a2fcc3491a0a0ffc34086310c5207542fc85c31af2169c5d4427b8d0644c409f8d730c0a35d423b867f0bfe1684682889f009a01a4562827b03962e6c655427b958a04fc13d867f0bfe16843028d751a0a35cc0298be503b218cc60a86c580661b140f280648d8b1814362463388ee227c0268069087b0284655427b827e35cc3028d7508ee19fc2ff85a100d21a0c0e38b9b2262341444f804d158a32aa09fc6350c5209ec09f8d0f087a0d7c63e83390c6636ac31886290cfe1a0c1c28a4b148e17cc2e18a44887b09ec09f8dab00a62fbc3448687038e075421e8cc71b4a1a843b583851a5a0a8460f81bf04be063c5a789328ed7014c5f7867f0d06292c12f8b4e827f04fc314827b05b618c42e186f589ce107236fc18f126104fe31a8629027e0d7c13d82db07fe18c434186df0ddf0a2c01085c308311b7e36f8385189e1bd236fcd3919f631ac19c8c48827f09ec16d83ff0d06071c0ea86df027e1dac00c803305161bba3b5c6310c52019408d923a8ddf1a0434186ef070a1dac3dd8941128a304c66a476b8d0614343ca8ccd184a176c0c7894a8deb1a043418a471486176c3ca46ef9a72303465c87791a651b7e02986890d0e2ff48568bf517a225045ee82a1037e1de45e2443d8c6a18a45d8427b85b619fc2ff85a104f6343c02682d1087a31f419c863303e6090c39187fb0ed648c2319c683226234b22e5c339016a0b4402686810cfe1a0c1c281f31486292c121853d18aa1c9a21ecd8308670f44276841684f71a0c89886350c5210cc1af867f0bfe168430282db00d22b1413d81cb0b9618cc1c2843d18d2344c65a804b016a11dc05580990dce2034382816d03161b161718d8a887b072c029843d06720cc45e5825f18e110f60f9804d0cfe17fc2d086050d0e188434086310d0a1a0c21e8a471486090c23584370e4e0f4401f87bd0dda02645a9806504b6105c27c859907f118ce0e580691a6232e467d8c6b08ee02ac2fac04d06721ee22e5c6890d0e1a143418471037e17d41c2843d0c660ce46898cb50b96302a319c68318c232042e58c028beb34c465c8cfb181a31ac227818f067224da13dc6350c5210cc1af860505b60ffc02981d904f6447c4eb90ac84f71a1c3428ab108e209ec1c28c4f087909ee3408d3119f6303413d844f067229aa2e5c18f089e250a21ec6810d06291c5218435148110ce0ea860523f510be0e3856c85b701a48d092090dbe342416d8d731a0a0d246b8889f079e16ac2178c75016a10cc2ed8d230dde4894671802f002a1ae440686e70eee02648cc809d14f910ce2178c750c6a18a41af8d0524120d246b885ab00a62f9431885cb185110be6829209069235c42d586290c62172c34486870d0204140e385f5197e143456085db1a461bbc150818f037e260a16dc629241218c42e58635085e343c6d591c50d8a48246d591c50c5218c42e586890d0e1a0433f81c703aa369435082db175a0e140b48d2d13220a840df442fa412342431486310b961b7c8d080690d121a1c31a868313560d7c21781cb14e610cc136922505420a1c14581bf051a07b421e86331a1a31a465a86f519ae0f3c05a818f005e027400a894f00ed18ce19c8c7b18c2300c2d5809d195510f621e91bf23b210f63408683148a29ec0b4893a886718a431885cb0d0618cc2198d0d19f634641c285db087929ce31486310b961a2434386810d0634746468da1067236f42d48a4514f648bc0b482a1037e24ea217c6350c5226ac1af9209085d26ae31492090c62172c31a81d51356097c1ab911f0a1a34546b1833116d91b161af8c7d06722962219c33908660e1463546338d062b241c286c4885f313c31486310b961a042178d1d1a1a345468c850d0b4a29ea217c6330c5213cc3408b6d14f629cc8ec842f1b412db633f850d1b72476461549ab8c5218c42e580530d0219fc5ec8bfd17da42b44d58bf4929f253c36e4ab18d0a1a1c23886810cfe1a0c6178c811806113c5588b6d077229aa63cd1b100f531563de86fd0225313e88f850d185e0ce468a4c2998522a12219c683067231ec6468acd08653126340867f1a6609ec3508a80959334e431886290cfe34ac2e58ac918571a745434c29866a097c6a94c1d98d20cc46384aa58c6a18a41af80530d021a0c5ec8bcb17ca42b45524c13831e30aa5d8c25f06ad2e9e6d180ab198d2e6e6ba80ab197d2d4e0298bd101562fca562cac5059a0b2c6824ac5958a348a5a7cd0f0662))))) (q (q (q (ReplayFast.packedGroup 6 0x293c23881a300661bac88a87270f7a485c37346eb84fe30f46808cd7245245b2373c6ed0dfa026408580b1186a02ac62946df8d0631a463883310d8b28f413989a28cfb18c431086850b3218a433e81f119f632e46358d3119b234dc19c80ab03de32ac52e85cd14ad09c621a8271149e09fe19983391a0109c66348c710662293a0f8c04b009a31a20a4c16301b6073402986810cfe2f645f78bd117960134168806d067204fc5fe84830bb62f74893922505420a345ea8bc5013a00bc63c843503a22a043508bf4827f01b402680530d0618145f98b5308ee026437487fb0e4604fc12181ed03e60a2c5ee413f8cfe47ca02bc0530d1219fc342813f2276015c64d8ca3179a32548a08a3f194211fc0a48c9703e209440e58c910572329c147869f138d07c664b8a3f1942013c64d913b192a0b340298bcd22e2323c05482512436444a0a4c057027e014c12a8bcc80af04fc89d80530d121a04342805702922f946b98d2303e234fc1288ce305720a3c4de850d039635da0f8c05304fd052602b813f22761a24342814903e20e14138825105721b7c0e586c48dbf1a0c6a286e719d91b161c286df0d8a1baa382c28f19bd1bae3418cf30dcf0a3c4d646df9a921b1628686c484e307c41c280570d021a0c54a8053217107c609f913b02921d7c02b917100a61a243428bdd1a3e34b412882b913ae1a0460691c9013e270c4de8829086e444a0a4c13f00ae052412a838500a61b140e590ac829304fc89d805304aa2f7202bc13f227645c40a480571ae6245469f8cbf015244ec3af8a3f15a207c46b84057829204fc89d805300ae2fbc138803322761a2434286e70bf3094415c40578292015c48a42ed822e03220b8c477090636ca02bc13f02921a240b8913b0ebe45c433f8685147e17fc02b83850bf20924128911f05721bac17686e70dbe1bbc65d809f180d1bbe054809d181d1b9e373806485db10dc17646eb8d0620e2373c6890d0e245c0aa81bc8dbf0264372880b0db21adc65d8cdb181e063c017829300ed1ade8e491128bf31a1c34086850d0600d401991af007230c42398945129610d44a140579a3e32e402b8d2b015207c602791de82e344ec02986810d062f740b8838515362a544c38435151e118c5f44149827e014c13f813f00a605242fc813f04aa07c2319d12519a907c689d81f08bf304fc029827f027e28fc302913b22e217e46968da3174e364c6d482cd009e11e421090ae8bf304fc33f85ff0b4228fc302913b22e2095416dc05317ba2d4c5f98bed17f20b3423b804f079e10848d3427f84aa2f920a4c25517dd04fe0a4813f0ad6261a0a4c14919260134651806d027e326c2208c97191e02a413f8cad0906477a13fc0a91936324c02680db04fe10dc88f832f0d6d09fe03680a9009a477a0a4c13f029235cc16d81cb1a7e35dc682805317ca09fc04f89d7182909fe162804d04fd172e145801900c910f601c806485b7052409f89151a7e32fc682889f01520134943427f80d21a0434184810a1a444c54a8b17051a09cc4d74149827e052448a423d809a08f213cc6890d0a1a0c8a9828683e3014c3418bfd17ba176c1c28a9a829304fc0a48683051607c40f68019088218d4314867f038e17fc1af85a12176072c0e3805317b22fd45e5804d047a02d419c889483e30524341828b03da04fc13c81f11a1d09e609f81490d060a1c1458021051a18c4314867f0bfe09e42e3827b89ce105a13cc0210032110403486310c52076413d82790b8e105c08d806484f3014c5fa848104f109ee01086310c52352428685c7223e048c20b427980a62f648e8804d2225052609f86350c5219fc2ff85a10292343c6968279038e072c1af8c7d0b96369213ccd2d03e607c60268d45198e02a494341498cfe17fc09f86350c5205240e381cb06be07c413c89d7154909e60e581c70b42110467d8d3318d6013405a8339112a09020f8c13f03e20b6c37341f18d121a1415e86350c520d7c029868117ba347c67d8d3318d6143419c827b134e09748e441498cfe17fc2d0813f088201a431a86290d0605240ea835f223e07c421e83850bf200cc03281270c6609e48e08c6905be012c54d8741086e446a13cc38500d201340f9919d0e4e1c8c3de87fb0dda1cb413f8279086e0a3404c89170152062c9198c608c67110467e8c6d246a01348ce9133243917e6029868317b22f2c19c8a3c887b075421e41f18d1204fc31a86290cfe17fc0a481d506be447c2d0844100d21a1c3428683057a06fc21e83850bf218cc0f88c0a8c6701348ce81f3009a1c9c39187bd0ff61bb4396827f04f210dc14891f9013117e631a862906be1a0c67e8cbb246a1b7c607443d8882347c67d8cb918d6013405483390d6d05c63448685057a014c5ee863317bd052609f8685087a17e430881711a2a14340a442719a5a351434486850d0609c216dc385027e110403486890d021a1434182bd0dd60b6c148809f1362209c4d9850d086e345404c81f30e5d1bae02986810d0642b45598bc48dcf0e1434081cb00a61a24342868317be3524286827b04ba0ae466d89b10526275c607463380a61a0c0f88bc482e71bac04c4171809a04fc22080690d0610f42fc8171070a18cc0a4850d199a02a454d843701321b9c375880d0fd61c14395876d02e648c4147833119e6) (ReplayFast.packedGroup 6 0x1fac3ad47058fd61c6a35cc80d0d7118763fc861c8d7f1fcc30e40158d7e005235dc6bb00291ae635c80148d6b1ad400a470381460b6e02482da8df701343c346f9816a042e025810a8de700fc91b46ef8cfe1d522ccc6410b310ca632283288657191419546b18cfe1ac2357c67f0d5d1aae33f86aa873f1a0c1cf46a98cfe1aa2356c67f0d59147e340851e8a431a0429045238d02148a28ec6810a39165e32085968b3f19042cf459b8c82166a2cec6410b39134632184d0864f1914193432d8c8a0cb2192c64506490e9634183a487431a0c1d0439d8d060e72292c6810a49026621680988ddb191486146eb87b2105a374c03921751b960298bf48dc3014c5f746df80a62fb2362c05317d11b060298be28d6f014c5ef467d80a62f72319c05317b118860298bd08bf3014c5e5453f80a62f1a220c053178910e60298bcc886f014c5f2433780a62fe216ec2b30d2d0b6e8f3805882db01a4059818d02d90a863a481bb8fe21cd20dcc1bb0d2a06e213fc27f031e0634733427f9d1e06447814279858e09c605482dc83e317bc23541a3809a0ce490e4171a30e05263de876e81b70b140528133066a495a04cc057039e015c89f80570c5218d4905825f065e026402b81d700a61a048568b168133026402b81d7039201b406d92250542449c146825f00a62f345e890ad17aa2f1405a802f031e027403b816f0db204fe405870281b7015c0e4825f00a62f645ee82cb0bb604fc5fe409980ae075c0e4911703e21a046348c5d18c21b846428c2f0902036c04c8b1681b7015c88b81d718ba30bc0e48c610d121a1c34082a1037e300c0c78958813301b433f8c6b159a0b2c30285ff19021684055911d0485015e02986890c6a18a4342868300ae058c0e6814908720d6406d809917de31f49338a3d02e244ec69682730bf2268a0b8c057013205c40e28cc682e302640a48d450872343c31a862900ae07341ac867f18fa499c6b98a5f0d0628f441b804b058e447c0b180db015205c46969127051a45f429f81d11b4905c688a82732199026602b81c500da015c0b186350c52073421c835901b6052419b8099108a32fc6a98d3f009605c4682913b04a21d7c6918ce30bb60a3c1a48ad122f905c60b18845009601b406d86810d060cd41628a55147a10dc8be828d04e6449c691409980ae052421c833700da058c31a8629039a0d6406d86890d0a447c21b843502e244ec128875f057209c413f8099197a32c465c8333051e268a04cc04b0ebe058c31a8629039a0d6406d82790346026213fc6831a7a347c19986c48133012c054809922260ccc3828d2084e301b40e686210c6505c602b81630c6a18a40e6843906b2036c0a4911f086e0cdc036868303e209c4220817105b6074433e86b70d8209fc8a8809884ff32f465a8c3524b602c4096925481331a0c0549113013228f437482730ff630fc37c827e8d83015c3438685034611cc0aa843c8d6f19fc6a4869f14bd19f60e68c6118da02a4922443980ae071402b81490872014c5f782571a1e097467681ef1ae611040e68c7d00960ce411d871f10161ce431a862906be35140b180db0d06331c0548a3d05b209cc14691d688730cdc12b825d038a07340f8806d0cfe0b6c6828cbf1a7e35e467182c5015207bc0e88d77233e32ac2d085a70bfe0d2216dc1cd03e218d4314835f066e01b40b180db0882447c21b8439086a18cc33e8cbb196a32c419c923d24b61c9c3de86ed0d82026404f927901620b6a33ec441039a07c413c81a30cfa02a404c91130dca0a344059127122e1c540c586de84f31bbc13c86b7181e336c68f8293005e31e2373c01517721c9a36fc1dd025230e41478c3e8cfb07c467e8c4319b648d40f7913504fd18ce0e68c6118da31940549113051a0a3c8938c6a866f01b40b180db039a014c31a862917ca2f7c5e581c5058e012c8e88337224e44ec146835f222610dc88f4621a276013c4218c7b147e2b3219bc06d039a014c5ef91d117962f440258337178e04a40e88bf50902450a19bc05317ba2f7c344867f0d0a068c5e282bd052207444e3869f17e909fe05881290215052602b816300a6052419b825517ca07140a4913b00a62fbc5ee827f0bb62ff216dc031002909fe036913b0cfe28fc30291f305b5052602b81c5029109c613f8c1c8293015c0e681f102c6036c0298149108a2f946b98d0504be354c19a86fb00da34145628d23222a176c39383490f7a18143768d7517361bca0a4c6fb029105c6138911e8293188402b81cd0c6a18a41af814904be18c437385c30d12096c19281710c6619f46878dab1aba33b46288da90612169c4fc467d839a058c06d84950dd518ce391815500c905c63448d0900ae058c0e686350c520d7c06d86850dbe0afc0d181711aba33b463e8b4f18a202c48b6417180da2b340b886330cfa176c8ae8cd48e4700d434486870d021a0c54546eba23e2b3421a86eb149d18ce0f8806d159a05c439585db18b618cc05887228e5733ec65c8d391a6234dc19c80ab0b4e1ee2391c1f100da2b340b880990dd21fec37c810b0dd70ce467d85db1a391b9e02b81cd0c6a18a41af81490c0a097c12d82e3224e1b7e02b8163039a18d4314835f01b61a0c56286df1a5a2d3c36246dfa23e07340f8816301b61a1c342806d086e10d433e86df04fe)) (q (ReplayFast.packedGroup 6 0x18f2187c4c50f421e943aa874d0b1e18641874d378ae6162a30ac6130c2a4392698c5330ad934ae1b98c309a4f12bc28e8c0709e5348e3498691037e06f401d80889a4315f42cb4d1f8b9e15c42c584511a3b1dbc3e54d198b32165c0228bf8980b15cc60285dc9a2b0bd4072832a9a271f0c687c7410bb9343601f808c9a1315cc2c68bf397e61f324a0c94100b9341680a8ebf0522409a67ec79b0f4e136a67dc0d3183d1bbe33286ee99ef19843db4cf39cea113c7bd4ced8cbe1eda675d0371ee60cd47ff4ce78be21aba671c4352025337e30e8cdb8ee212f266cc7710c39335e2f2869699ab14e42384cd19df63bbc0c78e5e999b1634665c7550e91331e17380d106193316173830c998715cc2c64cbf8c720caa65ec57304e6177a65dc4350a1d32e632d90f6996b196c08380d31963136c656d0e9097d32ae139843520323d8c19c8fe8994f15cc1398ca5886a178a650c49b01aa439264fc30d19371d343d24c99893e426264bc273071a177c649c76b0ec9323e3aa858a991b323c6468efd03223a22647cc8f1f211c6e38d86d49923064c0c68e84991f3bc40c98e7c991b06340c78e609913199c3564c85807e0222101c203040a18f2640c0890762021a63ec0b50da131ee222844b0a56040a63cc06d09021de263ac2d1235131c6076832c98db0a748e34c6b9d7e00b47954c69806e0192632c6b3165131862578bb898bb15cc2c74803808a200a62dc44f1cc52916522840c98ab3e0c7c285a71ec129ee23c842314f61042629c4e707ba1aa42d9841898a3010407f4c4f8b7a092a624c0b1016a394a621c6b90d9d1b4602586d0987f01140114c3d8b0619b431e4c39890e16942074c35a3020442618c2ef075e0c9a617c4f507e90ac615880889857159428f4c298a72020c0e14c258ae2163260fc499097d307639a87c2982b03a41934c138a5e1a5a607c6630f6d040e257851e81fb040c00b80fc981743d40cc4c0787b21062602c58b18071e143f14bc58bca18421fecbc508a90fce1f9801b07f92ff601f845d17f30f4c1fa4bf58c5616625f9c74d06152fbe3ce87c50b16185c25e4bed895213425f4c22706512f9633784f297c719bc1ac4bdf8f3e13125eec79f09792f6631b85990b2e01141ea83f497ab0bbc19447318e821cc25e8c3eb0b392f3687d8756979719bc08e8358978f14b45dc4bc58e821e225dcc17f0a3d2ec62c08022975b1e7c25f4ba981e613423ddc5810f752e9e254851c97370ea434b4b6d839215b25a9c1790a3d2d3e3338ad1839e1ab2566c1db0ad92b2607a832a958b035c0cc4ac1871a476c3864abb8eba1ed2559c2e907192ac6036806b1549200640087e2954b15cc2f14a9b89361452545c04d0efa469489091a9001608f21e0c03f010d0e161c283c09503111c22583d3216929f6053809b014a3ac253dcac300b929ce8b586d894d70b1c1dd4a4b858e23ec0a483ba948f14cc0e14a459586016a521ca431c0e026c7474a43814602746e64a418066021a405c333021501de03b880b03bd1ef60fc804101d20c043de4a3f8672042a4ebc4af0a4e26ce2a5851c93630ab404449af935e11ec2429080935f422c23c9082935716cc2dc863c8eef1ddc26e49a78c061a5a4c8c6930c11261e29b8696869b13b40928417068a0d344a7c3dd07b618f24a5c06b059a452a4a2c3af0649250e298846a928344ac11e41a38672068c899823a926f1f3c1fa42bb85620aea3d9c78f0f66143a498c2ef0649227e33385510d59225690f8078908b063c0ef4843a3ce463a41cd16b226d20a63038696904f15c42c748138136009c02c480f81f6040c05e8324901b01141fa480ba3861c5a401c7cf07f11fee19a86f88ff30ba41c347f7821a431400a47f387a20fd23f8c02107ed1fbe31f86968fdb1a4c30847eb87a2107a3f4c5350d2d1196322863f07010aee2328088856f0aec34982b6856700f415981b1836202123f2c01d01820c9c11747778eee18723efd1e523e11f760c680290e051f6e1e883f88fab460c03b47d3836206cc34b47cf87ae0f5431e47c9807a0ad4234808885bb0ad416e47c780b244b437c47c18cce154435447bf8e9e1d0a3dec1f90c7a08bc3ddc57f00451ee609786f886bb13b420e435586aa18bc1ae47ada346103a3d5c04d19551e8e02687b884fb0b1413e449388f6124a36dc53b0db51e6616382de887f0b4421f479589024662218c06708611e4602990ac80bb012402e40598092016202fc04900bd016e024805a8477013411d407b80ce01ea0b7c06902dd103e027840e80ef019c03b440d809e1032209c04f082510460278410847f013411f4243809a090a120c04d0481044e0258112821b012c086410f8096043a088c04b022110ee036843a80f3019c03c478f90061fda3c5c8030fa51e1e40187aa8ea7200c3a9478590061f1a3c1c80f0f151aee3fd86ba8eb31fec3ac4779901646f235ac80b0d691dce40587e88e9b1dcc3a647378ee61cda389c7730e251c063b987008eef1f043d647718f821e8a3b7c7c10f211db63e087848e231f04388476b8fe21f923afc7f10fa91d763f8878e8eb71fc43c147558fe21f2235fc8130d7d1d0640987de8e6b204c3e7472f8ee21fba396c7710fb91cae3b887be8e4f1dc43cc47238f7a1fb238fc7bd0fb51c6e3de875c8e2b) (q (ReplayFast.packedGroup 6 0x474a8eac1c503920e828e9c2e305792e6e3418b9aa36b19fc333863ca2e7038c01150fb8f0a31725d4c53507da2ea22f0d1730bc243ec8da5191892a182258dcb1b0d662c623b3c767071917868da85e107521a0c8c885310fde454e8a98b048bc30ea4341826d085a474c8c885310fde1a5c32091cf23aa1acc4b08b1901ae17828eac96316362c8c06b849b175a2a922f0c49b097e1e843cd876b21de178434d850ea3230ea48c851d38d06464429887ef23a340644fe51918a6246428e5c01f003603fa8e4c36514ad47162588022a1f71a0c04183b10a721a5c0bb8627037e07246bf47f9a1f61fe28e0c7710f9546fe1f083d30b2d46f6145820503ee16628dac28b0042112a8d9c1cd06b146c63ff87450f3a0c348d7c61b097d46ae05c84f2a3473bc425f51a18446167a5d6cbad0fc5467e32f85c0a33b097c160519981ae035443350f1896618f2601c573180634da54dc49b153643c425e51958d66258a8c9c0d701aa214a8c8c683078e46328a6c0ad22994636356918b8c3e1a5a66cc2e719b1460e55990fb0de1300e60185e2a303101c2d65173a2e614ac28f852b0d02189434b829f0bed45ee28f86250d022e6a8bcc365198925f626284bd2372035c24c84fd12f945ce2959172a2eb1e3c3f15173892a45c60e2856ca2db17fc3054c35809630d28b4c36514b5458e77884c4a2a71acc58151398d662c8a89ac6050b85446e101828aa1bf19743564bdd89322f743f14ac185d22b040cc50198d6627fa629c4eb18a501de04e8076869b05341a647e581721f92003c0a7000d31d60268c7494f7029c53d4385859a0e120d1c2d103453ffe31c90de9f6b193489c4f9b891644d203dc029223500be017807a9f23013480c4f1d884a3e4265ac49919691f7609a87dc892702ac2494e9981521e623cac04f0f2930561d78c149bef00b47ff4ca38a7237da630c52d18c110c604d8430992b01a40368ca300d6025c64a4d2b8d021a0c0c4801f0896073c02b484f85e2454a418c0e91a5520ae2f485e7109e111c222916100360232398c03d045d023e047873100ce01b42f4806b1d5220c441590d51d3120ae2f285e910552ee6223844509520f4c2684ab1888e111401083df17720a22398cab1011e20c4398844d00ce01ac22283d31d492ac641885e90e6211341cdc2850042111216dc39b0a3d023e41891630bd21cc42268089007600cc045818b011e0004034806d00d62ac47cd8e1b1e3a067c7da813505b5458e4188731089a17a4044801b08894586349869122bf05fc28f863b21954576034806b156520d601e8088905720d44154ab1889a213e0448019050921362739212906b084441f482d84220a62398c5e50e62179c42647318bce17a4033806b105a084442782990e622ac2419c2f706ad20c641a85e510662ac43f3876f00da019c2f384551061454e1d3839ca1bf0e7c1d283a921bd454631c85c68a8b04bc2a2514b8c760d6a8a4d12d00b545161478278a283155c081513f8082040289cc49909b944de32b864d0ca62efa89ac4231ec544ce4f68369115944c60a591b6a25707bc168823aa24b149c254851ea23f18f43e7911d8b0a008a88dc13900b141c609d90708dc314cc1d886e0a23307d41255117807e021288ac01b082d35ee2d58d7aa21f14e40e1510b8a6a1342884c6250c3e13ca880c19f010d43de2a88d3ea1cb126c25e50c38412164285cc721047942b63938490a143159c34b43918722434a845c0a90da13e1605180291f091aee316863b06bd08ce016806701623ffc04e86dd0db245fc35d87790466042a841c4d70219420612c8598a0e3028c02c503781463e127ffc1931ffd406603581f30d713ffe04e80789fd318dc2684f958a6a0fac26886370b2d172633c85c90855104e2d482c501522a2c209800d0026362a7c8c4211c7d3e1609782da9ee71b3402c407b852a01ea7b1d071084e41d27a9c5e51a413bee0f7823a9de31e943a683129ddf376479284231e51151e37f872b0a8d3b860f987aa9dbb08441898ccb0b213ac616591b48dc317a434b409981321b82747c57d0b3136763228d9c8b931db4403454585a215122e2c5c90c561712744c02722213a067408f9503223a32740c193031a3a0266bc64119ad37de2f7808308e9374e0f78d8a88770f3c21d4dc19b8237546df818f1ba537066e08dc3032237da6e0c193031a3702742c2110b2139f61bc8c0e9963196c24c8cb09ceb17942cb4deb8ae2162a6dec499220136e62f686969b6f03542624239a31e1b3411c87789b672fcc6124db1826237426d6c1291bd536ae6d5813b025e04d47704dab9b563bec0998edc9b5704ac09c8f528227090c89981129b5337cc0948de09b4b18141344c29876230a26d1c7450619368609781351dd536761d790a09b3314b434b4d9781aa1dec6c9cc9b0ead36462be85c68ef7035460f40078da61dec211840d000e016a6c5c2c50f55360e31b863b040d35fe1d4839e9af70b4c11e4d7987a6110a6bbc0b3032205ba6b9c3ab214133e616a8cf89ae3012c47d4d6b87c218f26b1c1fd050935761f084449ab7079c6984d4f8ed617726a6c76b0f6935263a087429a8b10b42ee4d439a86351442f80d512dd351606880d711c5350e445892701a6286a3d7c5110f5e065a69fc5fd1a7b19943544d398cde) (ReplayFast.packedGroup 6 0xb6c2f485e50bce0e4c7898a0b13ee3f842b9807508aa1e243a085dd0be2179c8ea91d11aba467a505ca11141e247403a84550f1a1e243c287411416485c4fc4a11941e179c50b8a11242e1f8c3c28a311401283e2f385e5141e28bc5148927242e42ce03a83fc9fc3179c4f74f1385b617a44cb43938d222ac48b042db872614ac16d8f0d830a0f1c28f862d0d593a6e12c86109a270b9c32c86be8e0328b42e78a3285b71c041c9852b05b6125468991529d2f15e42f99180976318642ee4b658b3e16641f78bb085b71c041c9852b05b61a0c216849522a61fbc4f889b915fa2c04108857318ba2d944c84e9585ce0c2a68ecccb062533660e481be8e030e4c2958701092a15b466c8d1303d21422689d1710c22147c316863721021eda66cc18502052dce17b8ac58cda0d6a380c3930a560b6c380897d12b6244c48e821112be1254216857318ba1f0c3a085dd0be2182251ac0d510a925f634183ab02fe4822380c39305b6062c38080d7146a473456289c304222dcc52d82e706221d2c3b8897c96e739f45954a3585b60e4c38080d70a5628d4562857316e6344c3418383138a1fbc28384fb216621a44dd89a30932194c66c877a96e7035c5b98d138422327e2628b8b8f421d5462e4b739cfa2712562c0d7158a2c8452b82e70a0e13ec45b8b0906c62b3e64f877a958b39f45904a3581ae10b43598b230ae6271c10891910be217743f187470f0a0c4c33b858c930312542b6470193f610b44fb8573203226042ee87e30f3e27f486d89f3098a13fc8eb413d820e1e94380813c941728d45058a318b9e34da4c0c5f123211e4e2e98d3687270b6c4c0921b0f260e4c4aa44538cba1aa21c9c2db0726486c3c98ac51602477c2168afd13722bac528821100ea0b9c229874906160d841b290f31605114e2b9875d0ed628c42294ac5a43627c43c9c2db072626043c98ac512be26048ef842d159e256c4b089130ae6197410886a918ba2d962f88d12959f256c4898f0d12652b1648e89818a5a2ac45b94793872634fc16d842d13021e4c57989c3163e2c9410880750ae228ae22a8d1d0b1d1e4e16d83931302035c8ef842d0f2628ac562857315ea293c4db865d05ce084435483110be2353c3a44ac5958a1e842624ac58ae61d743b5845114632b3c2ee4a2b885a0e4c8ef82db13021e4c5908a07878e437a3c9c0d71a7e149c503857314561e4c03a89c1134617348bc8ccb1a6d28ae5788a4f136e17348bc82111999281e06b8a57137e2bbc58e82e70c9e45e403a85790e861d2c35f87111589260669f842d1302284c4cd8a2b146201d42b884550f1a1e142c585cf140d260669f842d13022e2c2b98e9516ca01d422a87890e8217742f883c70d5d2d963418b6513393a563418b6514292e2e3418a2d16cb18fc32e90df088a149c1ef83e10fde0e3c31e498193de27dc4cb89f900ea17341cdc4551a3a34da1c9c39b16e626044aa921b130227c41c98b648c1b122c2f8860c96df00f4046439387362dcc16d868322a626e45758afd0a4e111403a82110fde008400d83df011a08bc28f8e9b07261a7c74a4b6593020b6c1cd89f116e62d944e98b8b00ea0844222802100360f4c046822f1d2d2636339915293030e6c5b98b6f12be486c16d839b16e62dbc48e8f13122610b44c0895b0ae6084462e84450f86008400d83d30e8208bc7f0869b0bb926064ca898d042231743e584fb0ee2436c4c04f1396e64652786c21105ce35ae1b28bf397e631725bcc2e706ca0c2a5b9c52d0756457a5b7d21b05b62dcc4fd80d7031610b48e68b6f138601d4293879296df0b6c4db8b6f16f2149c7864bdf87be35aa5b9d21b0a4e0b6c9078b73244a10b45ef80d703163c3c5778f0d8422478c16d868315ea1fbc222802100360f7c080822f0a3e3c4c1c9869f1e192dce2939225085a0b6c90780d70316478c5b98f0f80ea1e4a5b9cb7304221114010801b07a604041178f0ea44b149c16d920f085a2f7c06b818b244e489290ed21d0619489e8f182db0d0627143f7844500360f7c1e981010a3e3cec1c9869f1e59489616d89c68f27035c22a878d0f261e7c38984c3158b2b1424b81630a3d2f7e359922315ee01d4591821117bd488e35989c6a43b48043a5520fa41e486e8df8444a42f15e42f985dca41f0b6c0c591d5085a47444fb857313de265c03a84550f1a1e243c287410b1617742f8808b088a0fcc1f08ec91d9a467c2d2869b1469483603a8454a413147c3128696a3a71d3418848338cda20ca1cdc2db073545ee01e808685b70ea422f917b05b6111400d808723a547ee17391fa8f7f0cec3df8cc4a40f46544b052058f961f343a68771235f46bc188520385c6088c15c4acf8be22b3a900c771098947b63268b1097bf317468e845485b72f7c8f682db22a52f7e5ef91ed8c7e47b28c6c3e10b0d2f7e5ef864123d92f7e5ef82db87521a0c29391ed231a189416d4bdfa39e09b48bd842d23a248044b080d717be2c82900c6b323a2258c59180d717bf2a945ef87e2a3fb17c41da86aea3f7082418551f984d647ce52082c0a3df0f4c22251ed8a4e2e6a8f1c4b7030e147a8efc3c50cd21ab28ecc2e30c21475e0698880987b1a0c17b8c3ca3ab0f64222517b8a5a05fc8bd45e18bfe182222fc5e10752117c2f083a9092a47542b6445f88be)))) (q (q (ReplayFast.packedGroup 6 0x15662ac83ab0d0614cc321869712a605dc8f14a3b8756439a519c9fd042227124e1ccdb13f926f62b985dc931b09a4634826292fb10d45b449138a7a28ca2acc5590ce6244c31d82f105ee25f48e78b011476270a4bec91305ee0bc417285590ae625f45e3898d137a126c8879255134526f64de8a55042235aa4c6c9f513c2126c3278cde92fb244c17b82f10ab219cc8a989f10f120f1c37749138ab219cc92b91cf24ae156491192570ab22634489897d0ce62bba489c64512a61a0c29983ab0d2e2ac433986b31636244c57b4ab1875605fc5c5498da4ae26342ac497d875605fc4be8ab0938727ec58b89c314b608448b482e70616491c3a5510f8ae6496a86ed25f064928de24d8499160d28ce24f90dc8ab3156488782f705e20b9431d8a33178e2c0c8e88b2b163649544e24a3394762c0c5198b2b246215cc58c849b24aa275492c89a8946728dc4f38a270ae6126c66f865b0cb2289487b8a32a4630f1c44f51cd81aa22f2887c1e70a0e0bc417f8533075605dc9184bc78c76473251dc54d178d156651d84fb0ab2495c8e74559a4ea28ec88784fb0ab20eac92b9273163549d651d84fb24ae454a887ca3b09f6495c8e789c524ae15648a985e70d063674577cb1b24aa474251dd2571476443c1d5915315de2c6c8e7927392262bd2887c177221d0dd633183750f6d443e1d585330d061fbc5c5d1e3073d28ee92b910f239e0eac3418a3b0bce254c6ce897d163647444e28b0f0a7a05dc10890d7073e075c678497d8bce25f251dc68313be2e945c984990bce367451d8211171549c654090be92fb14cc2a7897ca4df12649374acd8a762b3292bc17724ad443e1d58533221d49be2e78a0aa4db126c24f8b80a4d714cc786c54d1e1935366a69098a4d319ac31e911d8b06447292dc64f24b5499e2c282470b8d49961f284d0a4c71e143a3830b0c32163a92fc217044a008a92ec66f06ee44128f4d1e909191ec60eb8d3e8d631ec43f08511248a14ec2f886b0a4b70b9c66f52598cb6337a92bc3ab078e0e7a60ac37b1829254e2f389528c3b196c173861c959f0b9c1b18acea4ab0844928cc5d0f96491e3b890e497172e2c25e4abb95761142887c683248d318606a830e80ff01fc88745598ab23182927c2e706c6493606a830ca4930b9c32d878ea48f179c3f752458ae6177a577c17f07562ac68658aef1561490e39b87cc9a130844684523f9a9a177225cc021097148f626191c11a6d48ee2e78c24a47310d4228523784223a5291ac37d21e5244e21a90e515361e840b1876b1226432a919c94f083d16468e08590a46306f40df803b01fd48be06a9162a45b195c915c49919bd2ac62968ab10a4148a62f8853b08a5030e0618124a44f12c431e522581e208b4195521b8f3e439290ad15f007e0702907c53b0bba17c4229520986fe1eda900c62f0f6d478e0e48d22959f035456751cd875605fc5778bc6a37315f42cd51af8bca3a3a8cfc5e50b3d46263ff8678a30311448b0c75d0f41457e04481c0a13b10d454d4fe1803200841fa4f3b8452167a789d13315cd3c3e4408cdb9722336a543c6490c9e192c5434ecd875648541cf4d73894e46d217ec2fd05fe008a68ec64f0c9a294a66dccdb14b9343e479843511a1336e1b188bc97230d941b4889696c3012c8c44af3882e171a577c1d721cd28e61d58177073d28c617b83c5073d223e1f0859685b717a45cd418585b6061422385350bce190c5cd85350bce49844474a2fa13a19e2514c5810432166250fcaf700ea271a0c2c2db095214a40c2851e942f19ac31e4a139a3a3172490c66d223d1e2e3f1878b0b5d117e2f2860887270bdc1d242db85b60e4c2f3845f24c22482506c499141734dc66d87ca939f126c4dfc499173126662f2921a88bf179c22f4233809a08ca4b9c0d5097d254e3418d72924314c4447c56d08962a0400d81e7010920ce02283f890570924419439981a6224a1c9c44705b70b6c34586910bd217942f3888f0726477c1cc8d3f13e22c0c3c4c9b915fa2bfc52882110b9a0b9c1b28db28727223c16d85e70bca20ac2f483930f1224844e78b9116c225cc03a86b3171e141c1f980fd2372398a490c2db0bd2179c1c9888f12aa1e2416d888f085a24842b989530422266403a8a2a9337135c73549998bce2baa4a9c5e9137124862f28afc8f130b6c2f485e70726223c2f2882b085a26645068a1f1242288c50d80750ae60fcc22a8ecd0f121a6c687488f911e0b6c3488f0c87331a0c32e90df088a35741ef851f073218f2489c26d1549223e16d85e7105617a421683931226257c2f38691111e254c7878af292a717a44e1488f8bce17942f48a131472266c03a86b3146e141c1f980fd111e034c731491385b617a42f383931416244c4a9821118ba26fc3e587cd0ee21d348d780d5142e1acc4b0850710a5285e8cc8507232a26524a9c2db0bd2179c1c985e512b6254c505891305b61a442168f0e8efb1c7c3be495385b617a42f3839312a6282c48982db0bce17945778211137f035c9028c5c92270b6c2f485e7072626fc4894a1181aa283a4dfc9bf0ae60b6c2f485e70726282c21680d714221acc2f385e50bd2271428383f301fa131479d87a10d36353a508c2db0bd2271a4dfc2db0bd217944df4a0fa4021f2a505c2db0bd2179c1c9891d085a) (ReplayFast.packedGroup 6 0xc044e183cb03d6015c88f8f0f0cea148c92383d5034e096c5cc467586c21ef430586110b764aa413489c303d619d40aa81b902c6473c4878b1a8f7b0d844e183cb04b6093404492e1028632ac33accdb23a106862f287bd115619d48b685e50c821a04787853317b228a48e692d70342436495a8522a2eb0ba48ba51cd8bca19043408f0f0a6628a404492d7239a436495a83d48ceb19042f292a50cea48bc8e7510f8cde443a33ac6410bca224c9528674a5031acc93c4675963647448a986b30cea126c54f92ed25211ef63de9247250132ae8e78cab1635491e2f292470c214a0644985e50c824a948e791d119b648be59792e32555336e359836514bd1ef632085e50a66224c4e192a511562e8c5ec836104b6022497092cf01ba1a2427e86710f792e8e2cf85990afe0fd24e1c9c319b62ac2455c5e517b2224c1b08a2904523cec01c859904ce18ac1258ba3245e1422449c5e5145222ac4498c8525023d4c1f48611255213342b581b902ea008a940c8930bca45b2642c5e507e23cea449c5e525023a3c12c825b04123d4c64288ab25b2133444952c9839e0d52940d2d9050e4b2494085810432091417c8206a503179496492d7115613342f292c925ae321445583f107d2008c0f39280a5db2ca42bc8b2ca5af167c2cb824d04b24b5a975c355049a1664973c6390c560d62964c8ab0a6e1794964822904324b9c2cb86370afe45cc26852e7a59222ac12d82590452082496c84cd0112224e28181e711254b2645585e50b3e16641f885810496140c1c0890b80ca099a455c5e511563d4c8b685e51156165c318864125b22f6479d8f530b3e08242bf8f0f2592022412c825b0c56242c07f80b90a124b9c974c5ff13214b9e20c856309e5242e29988930342242a972d1590d9d242e28492cb1215224e0dc81cd11254b262f288ab1e7602242cf825904b6082496492e183d62e660dc81cd02c122ae2f288ab0c162e6496e85fe97331794455860b25b2266486c8bd90c822e6421e83cb0702015c134826b03ea164c18085ff1c0316ec31e4cab94ba2a7457a8cab13892e662f28b990196010c1fa857f0b32082470052ad82ae05541344b998bca22ac30892111731491e2b19246973307ac0dc8163239a4b848e78b1b0d66243e8a98a9b086a2bd2455c8ab17324b742f28bd92559242e48792e5239e47448a98e010af2035448552e5a39e1acc971c579164d4ab6284866f245f42a488751cd82f206e2487d2ad121d2e6645585e506ee2e8c1fa857f0b32082412d92c903d62e625d1c1eb0072010c5ccc11902c122ae86c92d90bca2f6432092e3041208a42c9821904b6093412c83f51a320c0404c83d10c7a14cc455866b0b8a142430281eb0ada07549648160915719c427e88ab121f48bc8e848ab8d662c0c8e891cd1c01224e0dc8dad02c62e8c35988ab121e21f45cc8892a5c7321496c85e50c823a3c2cc856f0c6218e43158581126e092c01c804304ce0e040f581b902c605e495692e1a39e2c6c8a98a9b25bf10d457b52dd8bca3a3c2be824925b608a43f952db8cda171a0bdc2fd02f54b6632085e5254934561f88d1482f714dc0bd80228437160410d8598a5af18e43158356a5ab070c0df80bb18a14b4e02180fea5a307240dc52cf83d63c3c0df8681039e4b1a913c581258144de3379226974344dc5d052cd85160afa1eac043034a0fd41ea8522852f09cc14b52cb8a96040a964c0cb1c0347448b191529b5b36ac7008dad1bb147de2548523034a13426a4cd490bbd1ade35b91f708814b1e2238056a58b1d34961c8090cf143c633590f0a58317942cc52bf83a2075c1cf52478bca2f644cc9246a57b1a049468d38a3c711142bf8d1882fb05f48f14d39895e34e295dc273070d4ae62bc85f3192d4ade0228596a3ef449c8fb82910cf9460e1788326974722a4486889110f62e66139918292fb2e644be8ba2a56b0f4c01152b3889215fc1e9859c99430ba465052b1816204324d7c481135d4abe01081cf00c3018402b52ad8d664aae58c89fd153a2c9c58182e90ca2126c66f52a9892a0222953c12306b52b5e56b89dea4db135c63e4ecd8a5a12dc0be8a3a937f49b44df8b8482f7038c0bd8ecca54b1a0c1d58f0ea54719b4946863ca54300a402d529f87a24a3a94eca9f04e62cb25e0c1d502c12b5e5e0827315ad4a6e21084271c494a6633790f0a52f166431c8324a52b166431c857f0b020cac949c0e100454a461748cdea51f0bcc17a80229a2b0ebc1f48d14a51b0be49465211807e48422a9c5530ad94a3617d8022a51737d426b8e48a5133c3c883860a9a2b03d468a520b953a0ee452e4357a4160d5a943c1c9039e06f268acd1506560bcc011528594b617cc52c528381ea0cb2940c175037112ce33784b305f618f293fc66f220933560418cd4a4fb03a4196527b8c760d5a93cc8bf165e0da44ff527580860fd407f82ef0f9d49ce54883b914a12f960918be4a4b714cc3f75259817a02fc31e522f917e48bc58252478a5a1472675c3b919d5478e25b851ea21f154c09184f29743192c5d050e793c20ee44f44f0f8a661a5a6b5c4b508892f1e528836513e12e2e33585c28d8f196c24f84350a7a1b1c4894b1795ba293408388ac95df296c45d810716192ac63398f0f06ce278251dc4450a4515662ac81771475)) (q (ReplayFast.packedGroup 6 0xc2431f8645021e0cbc0f28147138507960e48331049a318c1998ce0821f29ec5e4830906c2187c3139105028e056c03d824d06b6079203dcbd319de318c053807b016244b408741e58c7e190c53880d703ca24f2882c63f0c8623a406b81e710c9340e2118d9a94f7340c5e4830906d20d9453d825b04aa441467a4a7b97920d941b48d0314f636bc5fb80a700f61b3436b916b0e4e4dac64384e909da36d46cd847b244129ee5e4836506d2340c1848641220a09345e98cef0052029c03d84270d9a45ac9b58c63028e13b44638ce90b9a29ea882c3610c4e44149ad927f14994d6e3229132a20b190430f86270ba6295c88288b697932f2433b935aa6df072c0e384f2a6b736bc9ad8127028e056c6438bf7014e01ec9aed35d0d994d6e6d78d0326b62fdc3748d8ca6b7191409c80a700f6220c366842322d6366c276935a979318fc3228d03179204e427e88909793340c27e83610c3e189c31f86451122270c09681c706b609545e4535da2d64ac2681c64513e618fc3218d0317024d7406a81eb11e9340e1b488b306c231cc0e48d02a6db1acc5884d038c3e189c0a3835898e70d9452943318662340c19a8c7286630ccc1988c66a6d702c408753698c320c2a9b3c6b310cd4d96894858aa6c701149ac5361858a08f29afc46307e54d7631f864526b92f1e5e38b02a6bb289431f86431702035c4bf535ba562321a9acc6410c861f6a9abc63f0c86191451088e901a225d29aac97501aa24b246fc88710b6035c46f53538c86191457c89f301ae255a9a8c66d06bd4d3e17482730719261e32183b1130d146627386ea87bf0f7c28c844aa69b074428e47f180321fc29a5c03b01194d2611185ed0b31243e487802292434a34490534793822c941398a98a68b0124025804f1bdd4d0e02480a5058605ca9a0c6910d2606fa920d241231d4cfe32186810a521a5a99ec033011149ee03083d300ad43ae86d849921d53e3e1dc82eb070d32ee24f8cba9cf749ec73d81911f1d433614a809f21994cee05d80bf0a3d4ce629b84d092630dc44984943892a250a99bc68f0d1a06f293dc1931cf5423e32283270d1218f2843c6b3117d40361688240a01718b493d500796522a641dc8a589f27026c02e4eff8c361372745ce8b201642142d5908e9d173a2c80385a520193a2e2d485a7210d39fe73f8191031a3a2a73fce7f03263e4a77acef51cc93bce779818f1dfd3bd6780818f1de939ee743818d1cf54cd6015805a83c30784999c7050e7d4cc605a810ca65f02d40b7532d8a1635e2995c027206d3d3e7a784d71e89080e1018282a483490416c5329804e016a993c07510f54c962118ee6a647005c9914db1826e076c6d58db11b594c8e00f83f6a643008400f83010f9d465e8cb810aa63f04a40988e5ea63b01ac161828f22254c6e16182dea63300d407f5317824a005c0324a8b87b2107a009ca8b081e003400987aa8b374c0c29191ef0b3542e6025804d067d3e467c890b8a62b17342d85313a36e0982988c5270a9a147a0a0c141261f02e40924da381aa368a986ca4f06ca27ba900c0d719892fd61be822724020c943498bf487af0dec1eb530b874e0caa984c227235d4c1e2c184150b8d0f5e2f28227145242ac2cc832907ae010c06f8022a60b03d461853038c6e35742914bf597ea1eda980c6950ad9361e0248d86a5ff00a4059818d014605bc972805aa5fb11fc1e7840ca5f702cc0b752f98f3a1e021cfc63b073d1eb624381ef0f594bde24c84d8a5eb135c7fb52f3825604a470552f18c7218ac1ad52ef85d21afa621cc4300b94b8e321863d09920caa930c4470bce498454046e783de1b9c895400788f2001a970c129256126be29d89aea4fb0ebc93e4f3b8bca3cea912c3af24494b6633f8cd6a34317b48d04bd18bd62f42017c09f005d460e29392ca82fb14b40be421b8bda086a8bbc3a7230508e602682389087012c8bb446f8146210a236c46f0d2211b26bdc331225523ee16388fb0f331b0c3cc47ad8b561eb46bd4a45825e001c21190c5181200440018a4498fb01a463e52d7892a1112967c2e3043e09aa2a9c5270aa54aae02190d901f54a462c18416a48f03443ab522f806a01928e6c3ad043e0c923d8c7b10ddd46f606b8756a23f0eb434b50f580860fd2871c5550ad9407e88190e30ead336e0e486ac9957126c06984bf21ea440a2a9c54d0ad905ee01f8043037103762f280dd02eb0ebc11385990c72489494a40dd82f605d41f580dc82eb179424a86091ea617fa06ec5e502f614e424a81a114520f9c01180dd0aa6142206ec5e50c22182406e84fd02ea04541f785ff1d1e15f41268af28aa7079c2a941218cda0924090835a97330d64127835e921f4a3494c48ab94be0d944ff47bd8f7a27d2449c11706b51ef61b28a5487df18b431780c8834317941f78f3a82f71794514864103420ec411182e32406167c2cc82c10c6218e4315857f007e24dc0bd91bc8343179451481a10a6e32141ea87bd0046153c0be47bd912617940d083d50a06270c93c89990f7a22ac2be8674915719042f292a514520a24789841b0d662c6458789c516562c9c57a8a9d086a101c139901e8f7b13d40d046758cda092457943d58afe0fa42cb41a191260d842f28a290c822f640d08f531d1e15f496e90d90452346429992a50512) (q (ReplayFast.packedGroup 6 0x5c60518171077d107e7b9832f1b7e028c730824d1cba1e648c343df981236fc03483df1cca1694243912e87bf076c082816303b201a46048dbf18022ffc2db802103ea13bc72b841f0b7e456c0ff848307be399a2dbce61181236fc61f84831cce16dc72b802b0f8e016419986d51cbe1b0c8f0c25305be39722dbc3d918022ffc7b98e63008a42a495a928d0b6e4a6420b4f7383b60414730824f1cbe05841998896987f02d4034884315aa0ccc0158c3e987349b47b98e64981336fc04882d50592398472e81c903a6073c0eb8e551ca23124735812f049a395c01580590d9a45ac604908309a630e47324f7398fa134c61cd2131cc52b0602482d30b4e1eac3bc80051ee5266e56085bd13352b062698021083e266e4cd8e648d7b10942d282d51872003435e4759814e04ec0f1473fa2a207bc3be8e55026208fc39290c513360442100c3330efa395409882011cb207bc168823b03461c9472990c50222135c121c1d11cd50806199877d1caa0ed4082836104aa39740ee824304024b9c4d1828f06df0a1472d41dd81520b1c199820902620a3415b827904da1cf439c873f22fe1d643b487050df20dac1dd8ac103b9090e73683330262090c8f08a57149a174c74c836f0e2a1cfa8f0c0a9066609248f08e5b213e0e0c535924b0e7e3a628f0c04f051e4c744da84051381090e10492c082270ccc728400b80960ce400591a923c247ac0078242801700240058112a15f11ec8574c3f9cbe093c72b4ac3858e1de2207c425081e2b0c8f847cf8f9e30fa8ccc4211cd9455e0a58e50a2a316a473650cb8056432a4cdc1d713354416007823aa197029c02e45d78bae103a3bec6e91cc5145e22284470042145c14582db0509175e3be85d6a147052c21e4ee180d63b826cfc45723dd25062d38d9f0002002c4a05011979a1c72156c2ad24213fa62b284f29f23179c6914e7b864a43fc02080fa99a322bc4f7836915e9033e2f482e3019d2a5e73d8cd0935b295c1dc8a9689d713ac271863c89e3268c4d683b9138d13be27784f103fd3d8e88c826a9e17482c5974ef58ae24c521d1c3a907453a06581896101ae27f2475c39911d52d4e2968b529c8715543564a7b893e29ea62dcc5b1e71379e09781109bab13b40958c6e9b63010c0804d9f85a61c2a68dc1cf0191342e68585a70b52367a685cd1b0b4a342a08ac115019136b601f935897d701f4210842717d536ae1e983f89a5f004420643a38746073c1ce4d0390c225c406a8928925f10944114399a3320e644974cef85c60a0a670ce7d049533266d58dad1b6237540968de6996f108c7214ca9803200841fc489b8be2122c22f45c18afa17f469f866511361702364c6c90621310e24d80d3097d30a629980d897631dac5d84bc989ea19d25b2c2e3045d29ee21a923f0a1d226e4268f5291170a4c1488f0a910f17bc851487f86fa33b2428c62f0c721702411c0270bb23e4c396c72d0dad20867db812f1ec91f762128f6285434284308429785420a5a0b2c165228d1cce7f385a920211cc621a8eb88df7057c03246b59d023bd22e5c62f22a115de26683f88aeb476c38e43fb8bd62d921adc021003e0c02184c24905c6098c1328377236e172c15b429b8bd21fba0f6c49f086a49243f185dc828f14d41f58fe917a1043e0e790ca81b319fc34b40cf875a087c15c407b80f6043c06584fd26a64cdc34681d10ad901f65fb8d031b5d01ee087807b025a04dc62f81d50d1a15b203dc1e500f601f406c80cf00521914443810f0d1a333c83886cd22d64b8453d8c86819f190432280cf11150366320864500f6222c443807d021e0d8431f89c3019e1a3430f862717ee095453d835a80f701f4184807b028e036467a414784b62fdc06cc851019f174c9ad407b80fa0d94087807b0052333c3ee907119521b348b5936b039a321a03dc07d0c8218fc321864500f6350c2e98f1280f7014403e83650612043c0659337019e09340e6807a819f1a3c08780cb0d1a070c0c5802900a201f41b283610c82191413382ad0e6207dc43f805f0d9a455c06787031965033e37d8703196d01f608780cb0d1a1904347863f0c8619140a3889111d20c2444d80d9019e070c03781e505ae46dc2ba83fb19de0ab443d873103da07d40fb829b1a2234bc03e8dae8aeb0b5c34780cb0d1a191431f88911136070c037864311d2033c06c864117a60ab443d873103da07d40fb829b17ae2f6c5fb807d8e661e14165863f0c82240c03e858f0b463e421fdc10f028e191431f88910612190c47480d9019e1a3c065868d1136070c0f28bc90156191431f88910c8623a406c80590d9a0b5c34780cb0d1a226c0e1806f019e20844118641120601f435a8577179e21ec61482ad07e6339203ec2d70d1e1a340e1806f0c7e19044818643079a15d45e7887b18520ab403e83fb19c92f3e14d92430b1d2f2616b806f0c7e20844118641120619146648caf04b60ab45e7887b0e62333c053829b03da109c3998c430f0a15d42c74147821e04b409b8c5f028e1a3431f8645144a29ee274856c913718fc9ab80d501ae21920a3c63f0c86051c45e4431a43e10c243fc427084a36149b18d94821f043c0f248518c8222dc320864506d227da198c87f1136035c42841e58d161842087cbc90c7e190c53d810f028f0354581410f9792) (ReplayFast.packedGroup 6 0x39942d4842500260b4473081fd05c244b48f8400f801a39640498c0117fe05ac733806d03ba07f47308c7523d6003c72881c709da395420b813b003e0d3472f400f85a20ce43d1823b0b42003c2a4841c83fb07240e98e55025e39420eec16b1cce01b40068e5900be39ac0498c0117fe2b0473781dd231e01647318e57004a001490983d1215219ac27185a10b6618f43d58d8b05fa0b2c72e8c6d1cb507760068e59009a1b3463c82c50c0a39720b5ce6308ae4752049c09300be39ac24284811cca399c1ec92d680bf003472c81d503ae072c7288e610a8a3952006c00d00be39543be81c7038a072c0e48dbf1ca2394c7358e6102e204cc0348e6f1cbe094c1278e6d1cba395c05282c7005605ac6c384850902399473385bd180d05ae2128e631cca16f4854405f801a017c6df8167824e044e21e8e6280bf003409781710276028c7288e6f1cbe074c0e681d5049e094c7308e531cd639b472b8e5d058e01a4015805f1cca10942428d8680bf16f41ae400d83ba45ac0068e5d04aa094c7368dbf03fa397c121804900be398473586d323ca1c140898e55014605ac3ac8e511cd2073472980690c0a39bc60484892351044e0e381130415003600680a9014a052672a877d1b7d00360068e5f04ae093c6df8e5700be1b5436181fd1cc2052472881c71caa451413c8e5b051a358a0a4c00d1cbe095c0fe8e61058e36fc02f86d50d8639b41218e6b0292093c72b81dd22d6059c0b58e6f1caa071462482d921060a3c73290971cb507f60ee916b0292074c0e782e11ca231247328167021a39bc4cd8c4e801b07748b5800d0e7a479402f8dbf04a2395c10081fd1cc908061708e6104e20804735427183aa07447288c4910150806027848511f6206c100915683fb07743b9814903fa16842de8e6f02ce39440e981d51cc239ac3508489059217ea0fec24b03eb008420c400d86c20b5c0a481fd001a399413581f5189e4774737400d83fa36fc02f91e5009207748b5814905c239841638271223239b42d082431cd612148d4800d081d09c61b082d704d507f60ee916b02921df41288e551cae477473782711cb607f484b8e6505c2398413c828d05090b860e981cf03ae394462490831cd507760a486cd0e72017c6df877d04aa094472a8e5d1cae07748498e5b04e30b0c147827083bb095472e877d1caa02a412382e126360a341b7405f80be39b20b2c0a5231d017e0b28e5d049a094c72b8e5f00560e14838805f1caa10940e38e651ca216f40b38e6e82cb052405291f1231e398c2128e571cca44642de92131cde13b40b38e50829309240a48dbf02ca093472e8e6d014a0774366835323e107760a481651cda090c7358dbf049a39740528049065e1da48b581dd0416398472a82c702d60efc7288123023222cc40d8541158505960a48dbf04920cbc72b802b1cda0e14366916b03ba05921c2c05f06a710941a7ce63215239920b2ce610292395c0b28e5d1cda090c73582531cbe36fc0158249065e30045ff914f22d6082c72a80a302d641c472886d3069e0d4c091870524661d647328e69090a1af4107c6051cdd082e0e381c51ca21be47294165829236fc015832f014a0164366876922d607740b28e6083bb07240e981cf1caa0f7c7284165814a0b1c92083bb051a0a3c107414984920cbc3be825704aa09440b28e551cbe395c72881490dfa1be40888e5309a6073c20e8e61040239920a4c1671cde397472b8249065e0524361820b1cc207745359145041f396c1c1909e84170f242ff416584a2095c5ea8249065e1df472a82551cba02a472b8c0117fe074c0e6834f06a6048c08c8e611ca606e440c88811166214c919881b11720b1c732840b081245f4525820b041e0592121c1d503ae072c728816b1ca905c612181711cd9090629784d082e30e1472c82d30b4e05c4728812f1caa072c0e48e6b1cc21a8419c82410e521cbc2fd417185a6071c72a80a302e225021c2c04900a2059c6048e51039a071c7298e5500d2028c09d87791cbe1ce48f04243890e12242418e651cd614647334171884a39942198e6282cf090c0e481cf03ae39547298e6b02e201a409781671b7d090e73082d5070a1df412a82571caa397472f931f01520ccc16f873d0e7245fc3b486f9077e394c3508242870b36fc1c280691ca6071472a812f083d0e166df8e6105aa0e14099812f1cbe3954129824f039639747368e571cd6029401584890d4235c46c38723084a17ec7328e630b4242a21c2cdbf1cc20b5420f8e55038a072c7298e6b09120e140158e57049a30fc0528e5c870b072c73586a1091207146248e5305aa012c88880a51cba094c72f833310161bf40a4838519f2396c1c181fd19dd107e0b58e6c82e3073c0eb8e531cd601a40b881678912095472e82c90152059c6b8417183ae39ac24481cf1ca601a46df80a3181230e20b5c16b1cc213bc0b88e6f1b7e028c20f8e5700561f1c02c8e530d9a07448b58e6b1bce134c26b92771cc90f7e3dc8e5282d736fc0518e611cba0b1c1ef832f02d50f7e6df8e61058e028c7b98e5724820a341478d631cb505c66df80a31cc230241ef8e5303a239ac35085b71cba05c474c832f0e7a3dcc8f2918f1cad16de6df80a307be394c0e88c091cc216dc277c33309dd16de7308e6b0d4205c2277c2531cbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c88e496d87a20fda4a7c5e9130d25062f583eb07aa39d431b858126722ea48b949258cbe36441278e8e85370ec414d48fb85d632e2455c53101b122363348a3105ee0f148d948218dd607c240cc1eb1a61202e2f78b9a9003072444f47fba1d213723e3d2dd1ea51ee62e687998ae21da63b490da8f17190c609477d8a6226023b9c3eb1ea51da664787a08eb315542f0473f8ae2173c2d641e18152078239ec0d709891cbe06b81948e570fcc1fc803f217d1ca64558b2e8e4b2084710472380ce012404d8e888b5f15e42f985ae8e2b2c1406b89628e170b0415b83a9051515de02185768dff041c19f46fd8086133486c80fe8df73ebc7af812f1c1d1be621a8d4d0bb91b9e10887c50e8a1b0e9b4858c83c3078474c46bd826a4bfa2fdc0d101aa25522fac5cd1b65177e9a681888b6f38fc2278e3c8b6733cc7bc45498086472c1fc4545929e105a2a1c019003a03ea1fdc01d00423f841fd83f88a8303c4070911c8a570c8462844ef9a0613bc06980d7111913be47280d11439129e06b916288f70ee4574443f817e471220fc5df19260e1a208c03b010d103e40086788817191494780610c7910262a78b5287c3008414143df82aa48ba1dfc5e91f210eee1bd927c870b0f8422443738bce426a1b7c0f1001d0dae25384ab0ce90d761f6910a86a70bbc1b980ed06510b861778373179509e617082790c9a1f04583434f876206f21a6c2ef06e649fa13cc27905c319cc58d42798bfa09e216fc3ad043e24c214ec47508e20a3e1e9844a84f709cc80a42798c962c52138c01f003603e2121c24312da034450c424381a60354492405f80be3acc74e828f1d5508fe11f8eeb1ed604e46f9423f847e37840998f28847f04b40958e28847719046dc420fa42e15e43c5420b80ce0b0c1489112840310d455d8cba83fb0b2c77041dd81ae364c26241738c8a447a0b8c3af1591059e1398f8e8293058c55941138bde3352088c5ed04463a3a04ac897117e0ee4451409381620ce4373405f80be403c1498fd680bf0a541488fd48027073c968400f85e24c2a006c44b088a14ac28f400b851635fc14240098b6a3802000c00d1cb2003c7348111000236fc3be8e55001239ac0ea81d703a239447308c490672465c0048e6b000236fc0098e65024e019400d827a801300046df8167001e39a40008dbf0efa395423d8111001a396402680091ca2074c0e68e611ca60b4403491428013003c734847b0222004c732800d1cb200240e78e6105a20ce400585a1083a301c2698e6700da30d2004c0011b7e003472c8009058a39740b8800d1cb200046df8009058a397412d8e5703de394c0078e6908f6004c73283350ff61bf437f91210e5608fc2d0841d180e134c733850d0a85002672980691892003c734847b000236fc08880131cca003472c8c7d1086134c19a84171cbe006c37d40018002003c73484271cd900060078e69000211dc733847b1cd6004c28c8e648003003c73481110126052472a80011b7e017c73081d31ca200240e78c49001a396404a815f1cbe0cd48cb40958002044c6df40098012003c7348111001a3964093931f18d2097c72b8dd31cb9017e0078e690222024c0008dbf0012052472a80131cca003472c804d05a205cc382800b1ca2078c09384ed082e006c032400b801a39640078e690222002416885f48013003c7348111002639940068e5900da01a404a8e671ca60f640e681cf1ca2398460c800a8003052472a800f1cd204440068e5900be01a400080091ca607340e78e511cc204bc8a48a3e80bf052472a800f1cd20444049800d1cb2017c3858e6b05a239840fe91f103471b5c393849282d71c9c2464149801e39a40888093001a39643be81c5039236fc7298e6100d20b443854111814e02ac0a440af83ee0a7414240938b420d3c009c00f1cd2004c72881c71caa02ac0e68e5300d2003472c804d03a6398416881d51cd6024c6df8423215d024e00981a31ca1004e0078e6908f2003472c804d0126395405580af09ae39ac0eb81d11cc2394c62482d1067201a48d4884323d6049c0978dbf001a39646348012815f003c73480931caa02ac23c800d1cb201340578e61039e394c034811102d646a48d29199082105ae0068e59058a39740578e61001e39a40498e5508f202ac5228dbf001a396412d825f1cae397c19a873e822300348a88e58815f003c73480931caa11e4055800d1cb20b448a8800a8127003c7348479001a39643be81c5039607246df8e531cd6398405384d7087d003e049816b1cba003c6df800d1cb2097c12d8e5f1cae35ec0f78e6103a6394419a823b05a6083a049c16b1cba003c6df877d1caa003472c8c0117fe1c94862871524960774728825f1cbe4c7c04987fb066a39ac729810b0222073c05784d309ae39841aa8e6505a20eec20e8417077e0dac1c1802107b61a841818301135639ba0eec00f1b7e068e0a5811282e3097c72f416b801e36fc089800d001e36fc0b582d702be098a0b5c77d1caa02a40068e59058a09746348e5f024e0b7c39e917f23d6052c7288335220a042a049c1d704e23982009d12b1cad003e736800d1cb2003c0518e55038e07140e48e511ca6398419c80130416068c37e90c5000a448436983850b424032009c00f014a39740b8820e801f024c0068e59001e) (ReplayFast.packedGroup 6 0x2aa686f8a6383921df2188c49b01aa0c444b9451195b62a34531851115522b8456f89ed15ca49544da4aa995be19fc32283730bce3674298849512a205a414e806f155222b4553c555154d2aa662180d318152a9e0f4856c8a23298c2988495151a19fc7488aa715be126c4f6895102d2035c87c879b0f4a43bc3898511159a440a553c4950bce020c540811295470bac2b98273192e0e342f887630f821e3c32d8adc952b15cc64b41b1807e06c215fc5ef01060afa531cad91bce2a545a08b43168e2a8c531849f09f62cfa531ca630f622d12531c573086a2a9c73e8a62954f0bac32c878f0f661f8c9074a959bce2b845538aa9152a1ec45a64a95954e2aa454a849909f62d2a54aca951cfa2992554c50f15521ec45ac4aa989362a5473e8a68952b15c41758a94954f2a9c2878aa89bcf2b7c5708adb0f62126c5738ae51bce2b8a7eac43518093e9e0eb86a88a1f10d424d90e50f421e6c3b590ef137a48a428744b9803a12e27cdd07f20f214347d34f9581be43727c9c54d0d513e462848cf38cce33ca7c7c5e721693e1e2a68ae89b9303c494945b78b6e37227c0cdf502763d6a705c1330262382a2f6c52f0a1108ae11585ed252d3de62f387e882e303d40b8863b26713dce0698d7e9e4314bc06c4bed8a522fb277ac47908193bae0de8c8103713b861d882b89d670ec404185ef05813aa607a83af26723a7631d83269d2317a40b94e89874e0dca636d07d1f3631b47244e8383aa074c86f4e6f8bd63e52736d06d20ce176c80d4e6b8792227a734c2e90e8a1bc43fa82090ade4b0269ec1d71a7a0f2a733ce670322063c7824e67800206347484e659d7e064c7df4e6382964c5a730c3f907ea17ac7474e5f8e7a035c1884e5d80ce01b47414b6180d22d824cac995130a14f44bf4e5b961e2cbc29e8b1894f3193453c4e5980d6019c0368ea89caf4254268490fa26e243a243c04f090e469a72ace551efe12047c04e55890a11fc7c34e538bd2182a728c49f15f512de340863d096b12dc25a80229c9f101c35a4e3f97fe4b946f04e01a516393a6edce011c4204b46ed4e01825604cc7904c099dc63d9409c8dec80bb017460480290001379e2e68a0a8fd3190c3f44185830a2e9a0c1c18325950d461a8824a9247041c491447d88fa4532445c88b0001378601480a3026a01626e9c3ad043e0cb26dfc0a301363a323bac43b0eea4bf26dcc531092a35c2618c3711861364e31d84ab095a497c0b84d7f941e162a6b8c471222e11aa693c271177132861d889608853436c97c842899132f142b89128978b173c6f5460d8b9e101c32b86930f861f2c39a876d0e7e183484842ed85f60bb22bac5750f6d086e171821a952b196466f40c783120734063801f083213ca14ec6950d260a7210dc3b10d26088c10d4989a58a1d5a017c02f230a2622511d21b0ec525de4a880d11159255611182e30437467c10d8bc50de61c2a475ca41056d0e661cc88eb12ee0344511493f89ea03f2403c01f0036040213cc4fd04f11a7e34f893e85b302a416c933303c51a7e34f89628e3b43646d8469f877224ca121c24311c2035c444457586c20e266c990f884f313d427d8d2707620eb41d4828d0d3e09e44ac8d7b12aa24fc48e8ca110a509e627a84fb04f247444fa89f113d222042a8849b02d2310c655879b03b643bc3be89fb0a2a10d44f7427989ea13ec2ba827915f6454c4588a910cce1544356836901a205a41da901084f313ec06b838915be2a5445a8b1b04f20da42a88d3f0eae2c543a685d125850e2606b84f509f6126c87c879b0f4a1dc487791db0e9a201c1c48a9f151a228c2a883691a7e185433c85d11afd0e2617481690eae0e242889279076a14ec644457589ea13ec58c8b031b662cbc85890f90cce154435681690f360ed42ba469f87620eb414686991ae2454c8e88b1b0d66035c24d90b121f205a43cd90ef23b6144434f871c9ae31a649034d2787620eb41d4828d09f635c49038d2709ea35c48a991d11b72077454f4db99ae247448a986b303ba42c2693c4fd06c2460c0e6854b0d2a270c3378d2704924b226d9cdb326aa034c0688a209b6723a443280d71121361e78392f31eb535fe54c8aff237a25726bdc91d10a60da44b04d718d2a2d3a69ccf211f6e04a47b24d03a646324a67cd30d15e9326e6ae851c8623326c1884b4f8aae2d3c8a04cf38206349a677d1830a9645c2081c4e9039a040a4d6c9ad164532de3178627196d33563178cb78c6a18ec88d4c938bbe148a062c0c5031131f624f853d09b129e6327864914f131e624f90ec98eb127c29e90ec9243045c49045af8ca216ba636c421196d31263258ef4987f01ac9a145598b12156221dc47f087530e621390ca9337188c4cd4c358a6a499235bd1550d6d250e2f389429827026c9944c09804e3e4a600c66b260d2ffe0c692fa958319cc5604ba78a522e9a5e5c1ab08212e8686c927497370ebc94a4b918bd24b32119c1290465244e329891296a7472459047e5802e1f92296c52d23ed2b263408d38958319245d04ab197222ac255dc5ed240529ae1e883db09a11ef63de8b189497010487e4a458262078a422c09d108928fe8db84f917f928c60a9922e943b43441ec9183082d1f5604f87d4943318b48a543bd8d420ef24cdc62b0c7218c4919498181e6)) (q (ReplayFast.packedGroup 6 0x12a42fa8522942f034c00046778ce61ec48a98a17261219da427c3a7109e435e0e790d68cef19cc50b87b101ba46bc1048677232f47442539206a3231c548e8518f8c16093490985c4a3130b9c3644c158a4e324a50bc7b1142d0af61d485e90d060e8c15c82bd0c4e1b848bd488d8c8a30541d780e9077618d44464cd58c8a087c807837b019e3354192518786ca27da8c2c5d3227145f68e489f687cf278c1f34c9b8c6e153464d5179876208ea8b9d1f304c945c6326864b16152aee10d8abaa2b70f241ac5157a4b203ea6c8c57d1b220f445795155844e24c28a8c2290432008a8a6c1510ad93bc6778877aa29743fc34a8e56a29315fc2c08892a28b18ac1af512f875e3c3a895ca1f2329323e293854f0ad92f2600b83f1194e44ba1f3cc8f07ce17941ea912b0afa2f22653c3d50c82165c31b86310c56329a1f3c673191e03742f2895507cd20361a2893687cf323c33980dd225619b47a9857d04921f1c1f3880d15e5443e0f48160901b46bc2f2910f0c2246ec7a980450afa190440692bd150236e2887c57d0bca12545ec880d082a443a8a1c11906a9450658689f315264d3c4dd480d8bca39d44068598a26f02e407c8041225d44ce8bd82bca25f167c2cc83f10f7544b61f38e74a2571acc574cb290ba22ba2647c9e3191d44a68709258a24310d458a4d459a9a179c6a28db8a23f0b8c2f483b12511445e20e808b1d6d44463419066991f323c89c510b90be235403a8874a20b327c4834cbb8d0632ea647c5cd191e3192570cb1d0ba22b82881c5ff1a9943f66c18e569a8b17c46a24e7b85de39ec259d0e1096543ee8e0858ea1db149c34b50dda1ba2d5e3598b56976b19cc28446b1a1ba1ac25abcb570ba22ed286ec5cd0ba643463598b5aa19712a429490b1992602ec291409981321ada857c6930c1540362f38db8912703dc4494f879ed604bc7144d9d8b8a4a442e14d938bce125439589429a9b179c8c84d278d22182a653ca4b09a1323e6478a178d66285a647c3c90ddd2f06124866d05de0dc41ab4a1795d2174c591489381ca008a17dc2fb11251b2624c80d70d910d4e11283528bc710fc50b43698bc60da2258c4b124d12b4605d80fa9547202457345f78bce17da4c4c6b315d122360f58a470dc20dcc41a4883978215b2404c6b307162ba23d7c5e71b391d9e298900c8d631acc5ab447b88f6293234cc02b206d11ee23d8a8c8beb349c22243c585d609cc26d438b878a14041c545e386ce0d94441451582d2127c55144db886a127c0b487670a290e2e1c583c50a0622b20c2c54d03090e2e1e284f50a5e17d4093864315c20e2c78984db05b62b9c56e89b513da193410880d106261d344048ca689b72b9c1c581271e262b841e284f50bea2b7454689ed0c9a0344358898887172b841e2852f0cfe3a441c58ae7024e223427a8add191e19342e686790ffe1f146f5438b87162b9a207d311071b1534568438b95c217d41e284f50c861a644da838d06ce29343348add151a19341c584a91f0e2b44988438b95ca09cc334867f15be05a424f8aa307162b643d4849506e60a740378fd70a76136c09887ae871b0f1427a8ae1136a1a6456e8a8d0c9a0e347c38ae51a7e2e9c2b9827315c610b42e6840f0bc50e361e284f50bea2b8456e864d151a26d456f8169093e0e345728a4d04e619a41c587ff194f19e4358c5cd191d0e2e3b086b1076a0e2a551cd4d194d17d68578aa312a20f1427a864315c219fc37090b120ce2a3456e89ed136a48dc10887430e9e23ec57383b50dde17d2551d0af12a20f14297867f1d2242c432180f5075e364c5708373267248540b19067154542c61b38ae695470f1427a8add151a2b841c6c9b505d61a645728573154609cc64b849f071a17c456f87631f0e1d4c35783b511f517d617485f515c542be52689e38aaa3f5a1b4c9e306d22262446c361115a44cc1b383a7111a293284dc0c906ba008a18ac3150f9d41e683c8ae69d6b00fc15847758a1a1dd22dbc5b30b6e04cc81e903b089e3ad2721c1cf1c85425e90c81c0a0ff03d46185079949a0d944f65071a1f61d8a15fc3b1057d3e4e00986ac9d1310f41334a3586b615121b5c63706d5281e37491b7148d25ce80d8a348a23150c19543c595b60f1427d83c50a0e2b7457083c50c7e144433f88ad20ce2544503853b196a39f452643c58a2219fc5708ae712e625441e28cbb13da035c9188add183e1e943a69179149a379e2aa91de9977191474443c595b20f1445684fd15ba379c3dc879b15c643bc33285fd1a7e3e4c29d8adf19762b921e2c0d3098a1e843aa83c515ba43dc57185cd1bd50f163dc8ae31a7e1bbc29d83c5196a29324b9cae712e613f456e87b9191f1ec45714973a0e227b49358adf09362b9c456907912e62b8c3d085710b9a323a83ec3c5113d41e687b8508a0e3191433f90678dc2156280dc0d701a6220a807c2f106f64732806c5ef02e533ce40585588a4b073c29291d51553074c27945118a22149c2888cf30cba153435681cf155235ae2a68d6b26213d3e24c86570ae2337a6b5cd6b0a4133ce56d85110a9a149c69f8cf315c2153469f8f4e9faf19a41e486ac9e9f2b9c56e87b915c5379e86d8adc981712bc2044b4b839e4c425a3c2eb0ae62d0e139841e96833d3c7764b3f84122f52566cbef2311) (q (ReplayFast.packedGroup 6 0x1d1433983811ace174474a8209235e091c55881811a3a19e43ff87450ce61744173830d1d2a1ff43598643054616842a0877320ce1b9c37789c6907f091c3398381156206046b3894e8ee720fc45b8b09019b00c43a782e721720332151c2470ce60e045588181054603f479587b109b71acc8c842a3848e0a8c33983811562060426d8773235e32147a985e5011a463c75f85fd0bc71acc89544db8a82091c1518ab10302178c68e86790ffe1d144bb8313061a0b9c26d497792ee17d43d891388beb1f143c945e3848e17d22a0c6730f62473a151c28d0c86091c3398381156206042f482e30c22182c6b39027214215ac2b18e3b05463efc8298c69131a40540548e2d0b7a01ac161804923fe411a1b7c043101d091e53c8247075a3352123ca79048e2ba43418766848f29e410f8ae9001e19141788e5106de03842a082471ca62ed2123c6830bc6091c9344e5194f20b8c53c821f15d239440074e5394f20b8c5748a79043e003c07a8e51875a17a420882c097831114865440f8c76103a574ca79075a087c2f482e315d246dc1604a79a6122f0453c837b12ce29e4377850309fa39ba69ece5322a512b631d84ad0956497c19446ef8bfa34f43774a7994f239443d88e6f830219cc35991532272394e8e78a0d1621394687b81810ce61acc8a99139030a22fc3278367159929e627a87b114f137261b38a2e94f329e40c086730d6644e48e78185117e15cc1b386790ffe1f142c54d83875e4a0a671c24906ad329e31d8c350d730bcc449835d251d15ee1dc88fa8943041c77f8cb8867f394457c423d81d614dc1a7421d9612307c57e40cd819a1d3c0838cb9067e07bc168823d0e421ae42bd84a10d7d05c607a8171267208b410e4c9b86f60e9c7ca9176992f4254123c281048d319615b824b003232025adc2e31ca52d6642e843510c52d5e2f491d89687075459bc1d30d592c5617185e9075a033c849821f22e52ba68b3826484570eb41154ae3886a3a2a570cf6304d12b7e2bc8c9694eb0bc492b47318c961cc2534d16913f5299652c836513f1285e94e89c69393285c11282171391091e1238d82942f0ebc4a2832d01e24a3a4e4c3af1b924a3c19349a586ce24ca1dec4890779259e1788935874e226637690d705e20e9c37690d50739144617985109003006c0424733a32e454a2fac6730ba31ec48e844db9346084452b41858d66297a0c0c4db030206142e883e70bea089c960856f0c56262452689b515ca155435486ad0be20ed41e38a8d05d62d0a2fac5f509b706040c285d109b62b84358c5e502e917461f38535875a17a4067821f05c6424c160826504c60dec8db44db8a6a1ac42e8818503020f9c2978ae10bca0f541138a292582224c00784f515e21acc52c895d164a2ba454c93471616326c17584db16291cc6326864f14e914d60c286b115c214d42f383eb1cde467c0728ca68d631ac42e8818503022b842f2822721564b045d18d0d0c72010c1eb8af115fe25744e088b900ea285a358c1810ce6440c2aa877d03d22004284436986ce22e20c2c18516ae27b20c2cb57030a47c45ab867307ce061478e836920f2190c2f292a507aa060428184f50702106c4da8ae515c62a3451482730512092c39945f583020e2c3584185830a25541b4cb57101106165ab8ae516ae0da40c289b486d32d5c4a84185830a259c1b48f1d16ae14bc2fa85e5179202341b283d507ce19cc03a8503113211241c0873115bd22662f2852f179228a41ea8503004646cc1d9933e8beb2d5c56c436996ae259c78e81850bca0f541f3867314d2269449a8a61190a28a403a808d0046140c1b4889901a2000405d85f514ca112421a83811d71259e0c291f31e3906160c285cd16ae477a0c2cb570302259c4e48ce3166e01d41f38b5918ca299c359818516b5338e0c08f1d16ae47cc632c38b21a12d5e0c08b570ba227e25abc5d31e3a190c0c0867318ca14dc67185e90762477406c8b5699c73c7463285370c860f9c339850315c217941ea8bc912824a9455883810bca17440c08a290512008c7668449164a2bc49a38ce316293196632895515c131960c08ae123921744592818112ba3c748f9818118ca2bc40c280751381061678e852f0bca190c06c8bc907aa140c1b291f3011a06041f3867307660e040c2844522423ae28f9c5e5092a0fac2fb90b52376467a8f8c3b10ce614cc8ee880892ab17a44aa51e18a4e326a899d1330571477e0c0838b16ad461606b921c9e3b3c744f683e70ce63c7483c8adb07ce0604526864f05ce2b8c5728579243a035445684fd24562b7278ecf1d0ba206044fc4f1da30a174478e82e706ca193c2e8818115c2487406a88b909fa2c2c24c90db19be1e942b7874d23f64b02570c5d303022b828eed2d901b946162e88181230947262e8918587ce296278ec18115fd087610e9094830306043d889888777089c1dd4181830204448c240979d22033c04b80569c77469c1c0870b048e098a3eec7dd1e3a38ea8e2d29b1c52109482251a7870219de8db826a830319dc8c291af21aa089c2f283d51ea60fc41f387b10ce603748d784f5231e469c17e86830a5e190c5149151212a140c0048381030226341d291c18c0a1dfa8d9c1870be9469e1e583b300c21e2a08ac181022946661b388b6a30b1ec48c245f58a5e) (ReplayFast.packedGroup 6 0x1d6c3af889a8d630604358864f0cf21ffc3e2879d097517460e881bc897712ec69b85d08d630604066864f0a0628bc2fdc78115f917d61dd8bc68ba32bf486d8b088b931ae419344db895228ea1b3c2e70ed90c3e20385c88547464c2fd88b08343049466440e381e6038c3dd41838d02149c748411193e6436c4f840cd8222296c18782a3022203341b385e50306061444b8933149e43dc27a87c123c6296452885f113ae15e40698a55098a10d46a787a0830717945148531034236e44d980230306112a1b3c2a3022203340c2889714ae24cc27a838b14a21e4c0698a0e861f0c3c06682a30222025c1b38184861f033413c8673061e088c39a430f9562033413c82a3022219cc4f0889714ae24cc27a80d10e6a2944104830e8547044406682a3075e19140c287c10aa22a4461442a39562044406689e1112e061427a8c0b14a2295406a9231071228f2088c1810c9e04442fa86790ffe1e7445d82a312be21044da8b0085470a8c08880cd09ea2c0435881810c9e17d45668b1e8547060432781110bea19e43ff8745019a27ec2fa88bb054613d45804367843e09e428880cf113e0f1c1454175a25203ea088c17502220d9c113919f2582091c29a864f108215fc2f28a29019a060435984db160a465445f9103143e034c6868001008630ba26dc7c10be2092c26d87ff0cf20d8474444db8ade1e743f08d450bba478426d84c521ca256406988b489b72bac21a8afa822306043278ab10cf21ffc3a283670ce604448d782091d2a1742088c67307022ac40c0836702ea044406686ef09ea03f426d8f2a8ddf179433983811562193c33c88050ebe1ffc3f0866709ea03f479584ef0af2227c3e085511a8a2f642f885ad07fe2aa2088c367019a19cc11181110e6105d61b385e502ea19cc06683670bca28a432092a507020374377824b0f8215446ad860513191cc613c87308edb0bac4f4436786ce44e43b6895d06ce25cc12381810c9e466433c87ff0f3a033425d8673116e256c6218b130aa2149c7c843678eda03340c0864f06ce2b9456643678c9e27041b387c10be2282c602849b085a275c45a495d819a257456c9139019a257456c8a8d15cb0d9c8434ad98cfe1f042a88171152318046ad47af8cfe1eba4aecab112ba44e4546c1810c9e19e43ff87c50f2620224aec1810c9e2ac433c87ff0e8a1db44ae81810c9e270633c87ff0f8a1e4c1c549b581a613124b9c1810c9e466433c87ff0e8a257645b82a313ed1cc61c087308edb0334420876d0c9e06043398afd137222c41b386790ffe1f848a987c10be2491413992311521247e33f8e908edb1db412385348edb193c0c08ab10cf21ffc3a2876d10822bf44dc923713e1210627a80cc8f031e4c56d476d9562060432786790ffe1d143e2876d0412330c74a89f68edb033433982790e6b0b8c2f491a705811cc617185e9193517d61b388ba8943406c4b9891e819b03345da442b8b620cd47da42a385ce493213dc5e52155066e2f29225173505c6322912e818304940ea930f0182071c9808326819b060433982a30e6203348e78a5b15de2c9445d8b0d06ce19e440287fd0ebe1d3c3d38ae5080e128426e84df076a185c29d8ce70b5903361518181019a0d845588171030a025c0cd827b14ad066e52c8a53149a101c2bc88970e6206040cd87eb1a6e1f0c3e587a70e6a1db42d6842b0be204e409984df0a761abc26681d31dcd066e558836103023aa40cd8c7c87d70da43e8419b93460fac5298a4d080e225c1b48d370f021f2c2158711027204ec0cd43eb80de01d453c8a4e86d31f1469b417195620d84398836902e209ee1138cd482e31acc1b388bf233220240b885f50fa105c61b388b3080e15e42d885ad066a17c42fa87a909ba137c24b849f0a7622d45a586ae819b0a8c39881810cf220143ad875f1c76033452c8a530af2226c52640cd9c76060415187310cf220143af875b0bca28a45bc83eb019a05c411385351a1a4b042b786310f160e9c144884104f6226c57889c112ba4d1c03a8eaa84f726ec576895704f62a4a44dc4072122226c2d64841936a2b644a88a8d04f701d41398eaa819b06041518e3b16f21cc433c87ff0e8a19cc3fe85e507aa106c51486430702411c6b384cd0f163cac10d8cf304f6101c42089f91172033474a427b937634549528a93051209ea679c673070227b474a824b19e52de639886790bca42ac3ff87450ce60e048cf8e750412266c5bc904713da27e420389f29c77060415187310cf21ffc3e28e3b14ae1e4c5264e3b83020a8c39886790ffe1f144048d370cf21ff43d3874f100a1d7c89c88b716122c7408384070af2137c2d684a10a7647f268ac8b313e62b0c4ab4cf384123a2266ad2c1190a1604663c24b121505c6113817099370ae41609093262531f64d2885297a32f448a48146812f17a41d686430a5e0b6c06c83cb012d1ae631d86b892830bc464d42ff928247ca08ac2ff022930d629c8cf295d3194c63e41719a2a05c2207c62f081d2b0e1b18cc694f312547c749b38afe44b2265c0691cb912ae2558c3482a305440d784cb01f925de16290cc81270134049420b813e082a107c5f3041d11f6164847c87f700641fd483f895e26ca3b9c0a9158515065328b2685470a8c3d8818485470a8c1238ab10302347433c87ff107e)))) (q (q (ReplayFast.packedGroup 6 0x7142d98509230645bc2b583cb154603140668f0b098a04ee23690cf14c1031600f81c50b6614248c1856b22de071c0ed83f3019a111c55888bc803f007c193862f0f6e007c19382f5065a085c11280230c7218d431d82270b6619142848aa3018a04ec1b983f2818b0c9c31786350c760cb41e586451992025422c80c506e62dbc646879288b3152c4eb83d909e504ee0e684ed23060f8c0428ae521421164223401f8b6615dc5fa84c50aee21fc881857710fe13ec9878bf5019616cc1e587b70c5e0c94104822516de03ec00f841b02760f2c392905f0266177c47f910b11de101c76145df8b9e441447245c98d0243b22bbc5b30aee089c407836f1e7515de2d984c5154616cc1e58577019a2bc22bbc509079619142bb84ed0c6a0c740668f0b14c2159c41445b3812e16ca28ac0cd0a2916ce29783cb09ea14042d9832d064e256410b8227044a18ec17a928f256a17241e88d0d1546049460a85df12ee15ac0668f0b0a2a1bbe6ed823f1eca1bbc6f649778796332404a8c8d240d16ce28084f50a5e0f2c26484cd261e2c4c2b581c50aca45bc23a851f019a0a1c7858cd7019a2a8c53086eb12ee11b428a85b312e52c4e28084f5019a0f2c9878af19e1604cc45e4acd883a2b32392c09515de1db2081c10309da2b3209dc47b115a04ce3928133027604c46f641339eaa04cc7014aefa00e173c4d6489d9206466444e49a5934a2582572c3cb14761a7c5304ad98496099a28ac90d10ca23d447e88a91206236c28a887a959b111c1f14ab18b6e2ad44b58b6319562daa2d9c5b30b6e041c5b44aa185d609cc2f9841e8edb1db47168fbf025e3db2546cc6900ca00d419644b18962272223ac6870d021a1402b927b08e92a167b5903506723fd2463c8c3193e231a534c4cd255529966c38135025e3bb2530d05b1c62108c82b4a4f88321ca251dce7f1de6000251bc423205528be62d8f36943f11ac603872893bf007c1fc49d9850e081a4e0c5370a720fca4dac7bb258120a6414826a93674bcc6fa497788da29b42db88a08ffb1ff470745b38b6625ac55a89cb16d609cc0b48f5092e724342db8b7692bf2da45bd853d16d525764ec89de92b72ce42db88ca8c9b4a3c32649599d3a13424abc2550b9521065308b3d15422104675489b9136169c2d4904891373fc42d28ffa90832cf459a853d16651ff67f884231fe91f862f292968fbb010c1fc4793a6ce21923c0c021082d1db67058f808e671ccc709447588ea111a3adc01f003603ea39acea51d96176c7684733a00a108c80147318052009c00041e38146078a394c7dd18d91bbe09c813326491ae681e903f084e388a327d1c50c9d172626683e50b911ac60f7897726c1193e71690510846411a326c893064d17ee86d8435230117d62938d6a8b83283c69b459b84e627422c8c57319bd15de1928327008242da26fc907150a041c5cf44db8b22436a262c0430aee007c07d436f86de0cb21ddc4a909b60f4c29141118cd209242fe8d9c819b044452d80cd09fa0eea215c08717210eee066842b07ae1bbc2158111030219cc1dd84df13c2294468e89330cf2035c3ff879d09890eee33983bb09bf294c5e3864d20f2436c3d0875b0ebe166c0c243bb8c8206144f08a511a3a294c2f285c1254a19e424c8a59147a0eec3fe44c594a2307c529442b822203340c086ef14ae294427e8a0d14a50eee2bc92ee822304441dd83d701990446066811114d2193c0c084fd161a140c58086790e621ffa1ddc3bb085512ee3e2879d0b16185c261442b82222c7c0668b0d0856140c58087b9048e2c92215c1110c9e03340c08a690a062b34580411182220eee27e80cc86171a046cc421d86f62fa2088c21d019a0f5c10e864f019a060433986b302220d9439489f30b8241e453285790a062f1c86d86b90f41044610e811103021bbc32786730cf21ffc40287450eb61d7c215830b09761cc41dd8afe89771cc456d442ba35e1ec4104873286170c2c57c433f8bca26cc6dc844b03d2153c3be430b861627ca10ec33f043a1ac41238b1d0af21bbc57e8b090c9e0604404840709761ea43e8842a8977060425d433f8d661ac41b086ef043a193c0c085fb09be1cd44dd8b110bea282c3e58497067e1dc4293854d098a1474065842d22ee300c1398a928e6b060450644df8c9e087437786b1030219cc57c915306d2091c3d487d110122bfc203873f189217c4118833509ba137c24b833f0a764c44293851d039a1bac62a45fb86c206040c1833f1416091c8e6880915fe0b9464444bb8f3a1f1425d85fa867f28dc19f421d830219cc377821d06ca461c5e38a0d13e5087637781110eda27dc4ad8afd0e6a035c3a5877104391db60c086ef0c9e19e43ff87c517de17ea39ac9f712b6480457e46ef8a0603321ebc3d7044e18e496045f595ba1e4c584430ba402255a088c0cd111a0c2c066818106ca27cc32789ed0ce604448c385030bea436c3d0875b0ebe1acc394859b8f6229941ddc579113504463c987cb0ee2140c088430b819a1ac41dd8181019a1ac4377850303d6190429986730bca03748ee92a507620c2c1b3c5550ef90c2e1b381810c9e19e43ff85e50ec21d145ec873113e64504549830b02c639a4104859b146d1cc63ce90da8ddf193c339850301ba1ec457c8adb15fe19e42bc88050d73) (ReplayFast.packedGroup 6 0x440c1f9431b89fa030218cc5b70e4a417a0c2c01f074e0ebc1d680c1026e141c1b783cb0d2603340c28917063212c453c87928633007c1d383af018204dc28383ad06de13f40c2891702aa1a4c19483190bee36e43758956863303341e583f30f25061600f83a70796030409b850715461a541d783ad06de13f40c28319092a07a44414319819a0f2c1f9808b0f2506161d683af0d121a4c322831b064603b4133818502760fcc22c8e60830b16fc2a2413b87c6417a09bc503018304dc09d80c1003e0eb41d78693030a10f4258831883f736ac85f41858a0204dc09d831d030a0fb425580c1003e1a2432284f50ce212b4947863d065207ec2c3431d844e4b0431c832886330ca41798ad8830b04dc060843d030a0fcc7f0822715b106162808137003e1a4c0608185087a1fc456c86450d124c8c18c87cf09ea19c20c2c227190a0c7209cc6450f9e0ca209bc27b0276030400f83a70d2a04dc3db86610c5a18bc2688329083a061463483cb20be0f8c8188f2d1c6204e445643e39c62109482b41858bbe11ea09bc01f074e0ebc1d680c102762a8c34a8693026e125485a8917143d04de55181850796145448b86350e4a40c47968137113a071c1f14635954606141e5905e8a2b2a8c0c283cb0a2a12544a18c0714c114565518185079640c47968e31011604e409b8ec110a606440e28fa2826f3b048188f2d1f8204dc31a418595de0612262c4cd098906168038f0b012a26b46f58a871b92061218eca29198d04ee917801f06460ebc09d854301822b6209dc01f06460304344864501ee140427a86711216019456c84c903fd030600f83ad075e1a5434980c102760c74258c227044a0fcc1fc845987a636e218ec87f1d1e0fcc2588db88277007c1d383af075a21fc06080cd1e160f2c09d831d122e31a40668f0b07963cb48188329196e454c41480d313490c7643f88bd1c6240c409c8f2c82770eb41d3887f075e0c8c2a18289221a256c4e240c1803e21fc1d380cd1e160f2c18e84cd087a13d41d683a710fe0ebc34a86890d2611641138319231e2a8c2f884f5019a19142639213001204ec060864f0dde227448688a110f62d1c454445989ea3a3c22c83291b7218ec17a8125192625dc28a431d803e21fc1d380cd1e160f2c34a8437074e21fc27a83ad019a0ebc344864506360c8c07b930f12160194042909f10521054264831d132120a64ad887a8c9b34e4326813702623b8a326cefd025a3d5231ac19310a5177e4d6900715de15dc3cc86ec898307340ea9124896314246cf8cef051d11661948ca7177110de25684d0882b15ac099431d8012242a070cacb04e6276a00fc645003e14cc07082db12cd038600f8645111a038418e83730c5218d43db832701ea14221f1d031025a3dba18ec01f0a66191420a8227043e22340708459044a08241e5831d086e1edc28080890c5a18a4317862b07e63c3c19380cb098212c420e89c907c620a406583f30a6606fc28d856d0c020f7c099864d20be25042ef88ff120217cc482464d918e232a258c01f082a089c10f888d044a038422c831d086e14043db862b0c5a27241f98acc886f0f2c06685331e16142407a8ea9064e457c50382e502c625dc454890d122221ec95c8908863b1054113821f003e223407084590a66089410b83cb019a21fc785850901ea3aa43268a6b064e457c503885105ca058c4bb85f1115224344818a9510f5038600f8645019a13ec78583cb111a03842f38373092a172402b8437236e2a02070c4fb082a089c551801f019a3c2c27a821f238e089410483cb07e6405c2cd831d064e032c07084b10b6e283c23644b19ade1914258431d844a087c299831d12b3022484b4415803e22341928d830c5e1edc20a8508905306746154415803e14cc192863519ae19141b9888d1816111c192863b05e618e46c183f312b220a420a89c892ef376c60449738112291a4add0171fba0a4c7604959951a2b624a0d06d20ca109471c48e5971e2e342f98b928b1b15c42d68c1d0b19166e5c7859b1571213e2d385a51ff9040e82f810320ad21063db865f0bfd13064d68577200e1bb424c857121f61302414c3e313911bb63768b108417121410546ed94a60ee4549413b9b4a171200fc01f02761bb44a08021201e0bc4142884e901f262457347e58d662b9a3f0ce3720d6108c831413b8fc2473431a87670fc2087c09d47e1803e141c3f282270fc11f961e586450fca0dcc24a85e70d02015c0668a811e16245c21b47e5803e11d428183f3011a0f2c0668f0b0f2716cc76047258ba6173c7608b7513ba01d44c745b7819a2c822d9d207138a01d457a4577a4e62c1223ac22518e111b691d8c5d177911663f2812482770b8c2f491f8803f2a3400f41038842416a00fc01f018b0bc48e68966803f4b3c2d9801f018a0cb41938217044e089431782f500461edc0e380850aca15a431d81c50a3e18e4317856b03b614245518fe9253e0f2c081813b06df0334785410384122dbc066810324c22ac44b988e91206494447e40c5803e16cc0628bf5098a15ac1e5916f08ea19141b9854310fe092c27d841d17ea15a42b583cb22de071c0e280cb0aca1ca43db862d04ce147c1048841088e16dc463895a818b007c2d98509018a089c8528325101e0dbc317801b237210649b740c5803e)) (q (ReplayFast.packedGroup 6 0xc865db8acb13b62e745d98273080e407218dc4a90a5203045f642f5844e0874196863b0c720bd434986950b3a47bc6494317840a003c6e9923507890a065e08bdf219506de4f19235050206dc2848527001e19142548bc101ee00843c08f2104960c8c4854281a46a06dc4298508843f087c1d691cd05e610aa0dbd2350a12278c280852f123e23aa007c3710012003c17892570501003e00780cf05020dc4004800f043e0eb40db832a85031444007c31705e20e9c267837100120dec322800f24ae0a046b985430c69003e007831786e2002426786670c8a227c2a88cdb039e0c5c1d78d2318510c5e1b884cf0012227c3f8820506fa13d40e791830cce154466d867f06f61914045838b07e6164451d8321063e0c5c2a1875b02ea092c2c38035236a0c6c13286070d55164649e898f129a25d44c2899313161964175849b0b211fc6004889f03a615443338227258218dc62984f2836f0b8c0db44cf899e1fc407a837b06fa1422446c88d19b5033e65b80ce8fe3133c3f88645223d22762c78c5d0ae22ef243fcda11b511fc626783af0a661fc411289588fe3133c1d7853306e20024195862f1c8620fc0de44cf899e14461b88b14899f0dec44e8321063e0c5c46384cf0a2218d2267c4cf113a0c7c190837100124cfc254854d26222e9c0e285531462181c22282650042092a267c37b113a0c7c18b88c706e20504102837d099e022c0048635004211241c587f110fe21ec46d89091206219403a85cf1d9d231e1b8889d063e0df4004837b11f6142429484a9267e1e062a688c7262215b4300878091f70dc41be88eb840a0f1244ec89d001f0e9c178800f042e18d244ec37d06f6227428448c78a4e07146b548a18002370c0958e70913b08141b8837d0012214c1e2c9c512c2297457a8b0f153a2c641e28b2a90a714bc42948998d6a10946e044cf86e200241bd8227233e226418f92d9099e4aaa44cc371044e4b04004837b0c562d0c1be8509258218ac31c8637190a390c06487ba90a7153442941b7923e17a40db82c0911b18b4988487f938a258452e8b2b15ea2c3c58c8075020e10d473b485397722e9a41fc56519b5081610282df01991aae27190a10e522a8a123cfa70d5508161238204905309141ee4205907e440c102827b019a081441f83d7044e0dc45ea804305de19a45e88945105120fe102827b040a089c066837117aa4554349883f01de21460218ba2907f081411380cd06e22f5417789452556081411380cd06e22f5402180e5136920a607d80b922b51f3e33385088f270fa44494781839e1aba170c88b1e1108161238205019a0bbc49a82e08d6f0e9c17788988b7f191434386951cf50e6e34483dc810b021453c42e185c203344f1910285c30fbc066820505c24c141f3867322721acc8e7912b142e4bb457b89c70b161f341cd8737085a16d414c90cb167d0b8606683ef05c230c406583e70f250d36564918d13ad0b86066878107de16fc1f3820516de0474339920722721acc8a992ed1ee622fa08ec2170c8a0b841a6811d049a09440e486b702c212cc1ee47938ce644e435991530f1f4bb46bf478187de39ba392c6930bfe1452377c54f0a39180e25a8c148b7f03341f3820517aa032c1f786732272454c21fc5c1239d0f7633782ef0c8a0d4c170811d03ae243c21f802307ba13ca2dbcac9231a20fa2dac6730d662c6c96f91ce8b0b12d423a43ef93c6033208bc11705f64b241f74559849a17da28ac24d0c1513061778356895b11d42608354892f18141354475839e075c28f4387848a0d5a09cc4ad1cae423c870813881d30ebc07481eb08ea25ca102c3710199025e2e988088013002404b93090a69002600f837d0012025c11392c10ade4c240668f0b138a2c9c5958a5d165e2a8454e419b84e6243204bc01f0012025c1be836e8307022c00040978012007c1be80cd14ba2a74175819b019e060c04b826d16322c0c51183868337007c1be80cd1642271452e8009153a0bac597865506f622f41e583610c8a2cac2df857304e61d8c3b2841f0ea61e3c3b585f10be623ec24b8aa5164e2c3c216866b00ae353427a820307e6405a004c0090336191434186e08337002410f800f074e17a417182c1007632ec043400985e2002410282270335081600486450d06007c1be90670b6d043e12c82a080130e9c178851500120bc41d38683003e0dec1be86350a2213d4338810f040a4b8a275d093021d0a0608782050c690026341864500121b84004801f06fa4c240668559164100261788683003e0dec322858509d6087c17185e905021c2c00791b7007609942dd80090b6a325c8ab44eb874e0bc42c2810f003e0dec34184eb21aa0a1400c85110f16180c03282648b0b2d6c17883a709d617142c284f50f0218d22c2c01f06f60df428482f1074e13ac5c585850c6b0a1408743a396ba2cec21a8b5085030a0417883a28bbf097c47545bf819a2cac52e89c502ce2a7228ad0d5021d13ae6b1810f821e0e72258c3cb1e1604ea18dc72909d6142218ccf2d1c6204d47e0418594ca26cc6f241379e163232060cbb91a05007e06083d70182141c09b801f074e0f2c1d683af0d2a1a4c551836f030a0c6c48b806308b20fcc18c4459892a42d46d58d708637030428381850636007c1d3813706de2a8c1e5841d0276) (q (ReplayFast.packedGroup 6 0x10c44094171858e0b6209cc6ed08f6101c803411f8a4e147a08ecb6300ea274208bc4b903fd03de55a8435158d03b647e843511b5037e06f80ed004503d657a8b2b086a2c62067c03d1361003e03a843514550026067800f00120bbc3368ce2801300243d8800e819f003c1b887b10011003e0078e7d019d03c68168a371c39033e00792350011021642f88ff1c9e23ba007c0851976003a042c00f010a033c00485e7075e24c4177837102e215643148356819f003c3d78085810a440c007408d823e346c5cc4085811a033c00780ef010903068dd8610810b021400785e7011a19fc3228531092a0dcc28183d7018215342078553229a0ca411282b308b1030624a8531018215548a640c18182250c53c8801089503061eb85030c8a19fc1b984950a62179c06083d3217e245c0d888828183112c39540858a12023400784950182003c07880f7099a0212078c4950a62179c21b828f1ae102361b88535001e0234077c89f0aa2298a046c08d06f61422062c43d04c9023633f800f1ef20c7c24a808d018315342a981c52249023625585e7089636e200fc7a909b9003e00780c105e2473404686b7003d02360468a750183003c060801f1cfa0312074c1cf19b1031600780c1003e0b7c04683af1262085c104915520fe20c417782050c8a0312070c62d08110316284834d078a2c82060c00f019e48d404680c1106241fc73585088183191404683af1852003c07480c1044a031407a85090f82154454840c58a660ebc193915f0c5e390a060c00f011a14cc33f83af0c8a0cb419280f10c5e0bcc1258e43107e1a5c0df933d05620982046c00f018a003c0ba801f1cfa0474340800f02ea007c1778645011a030407080ef0966045c414927e822f0bbc32285430b7e16da077c645003e0bbc56484af22aa1a549818475039a2f8a070c645003e0bbc56484af0d0243fc5ea8695042e089c259918d192503060078175003e19bc08e868105de1914140800f0272007a046c175040a0474007801f05be03041a9808d01de087408b80df01c2082410b91c7062e180a070c0c1022e0814077800f02ea007c08e821d05be0d4c1778645060624c434a8321048a16140708359039a4c0c25b40e19ac608c434a80cb011a0cbc31690b1085a2a2c07085ff13220bd412a90ae85eb122c1f9812706da239417a8b27239e17cc18e42f589761f4459391cf15ea16bc17a4321801e05d400f8931023a0304260862d22861a5423a431b880e163208bc205001e05d400f82df023a0304077821d06a6023487f8bd50d2a082410b91c70e4a0c5c25a811719250c5e2168a8b01c222743e18741164e0e9c8e7421d86a61a041778645044e455410e80df06420c5c49b40ef823a003c0ba801f05de03bc10e831a8183030428440e597022e342038b48818304740078175003e081406080e506fa09ec12685ff0c1e432c216832a81c32dc44c589db173a2ecc0708b5500ea101c753437d823a432c0078175003e0394216820512624ba4195c48b164e2bd44078d1f16410c765dd85cf16bd0bd668f8b5e84f714a425484ac81cb03dc072811d001e05d400f822722aa2f041f483208183047429484a9001e05d400f8bd509a2089c060411d801e05d400f8e7d001e05d400f82df06564d2c13d82f505de0c7408e927f01be24c4122839a863b08140ba827b06fa0fcc007801f05be0cac9a5875b08920c72195c00f02ea007c73e800f02ea007c16f8bd506fa09ec102832a84f7003c0ba801f05ea19bc177822722aa0ca42608689048a09ec06f83dc84f7003c0ba801f05ea19bc1be822705de0ca48aa86890c8a2e8413d413985de43fc5ea86890d2a085c113822502710df627a82f5801e05d400f8e7d05ea032c0ba800f003e0b7c102837d0856089c1d6442b840a0df40078175003e0b7c17a80cb08560eb21b6d0411c8a3b441b6871b10250eb65909153075a273c5d6442b801e05d400f89310d260df417a885104f50df6102817506fa089c590800f003e0b7c10483c5913a1f0c3a083ad964e473c58d8af5086a0e9e90b8ad715490df61028175001e007c16f82f501ee0df40778931269601941d392e9088e125c6b191cf0b661cd21d3c2f50992003c0ba801f05de0b7c1ab862b13b22b34449437d85ea039407b89b501de131217ac00f02ea007c73e800f02ea007c16f8bd5044e081417a832b96de0fcc223831da39e2c6c57a84350b663b2a17ac00f02ea007c5ea90ff0e4a08141128217229635e420e85ff164e06de8e78b1b15c62bd20bac00f02ea033e06791cc82eb06dc33381750aae12bc29286ac843f1574554889e82eb0bd40db821f001e0c744f186670cfe191427e81750a86089401a8ad8863b278c0db8205246a087c17a83f30aa2199c7218cdb0b22022c51d42f589ea06da10fc6670cfe003c3228227063a09ec2f292c1008628a431c8793126d06de91a81b705ea03b4007821f05ea06dc007820513c60f142a68527229a35ac0e786af02aa181457043218d261eec2ce43178c5a18bc31583250d261a542ce90b11fc24ad217ac00f05ea2f540db82ef0cd20f2408c8b9885eb48d417a40e181c22eda17ac00f036e0c5c17a820506360e2c1f98dd30a9a149c20783290412085c11291c7096a14742168a8b064211b43e5876f15ea114424581e90aa5) (ReplayFast.packedGroup 6 0x3aea183c01d002e08ba17fcff1090a3fda17ac5270a3900d60048034850325d4072859b023a3a9a10dcb0315ea258458789c501ea060a10bc85711a2233c364888483ff399c7cb8e6719223bda090d07b1c82108c839403582420b8c0ff8035044625547598186806b07fc01a82f483ff048419682230436085c4aa412183fe13f40ff81210ce60a044f1830501ba107419f808b07ce0be63598b29131244ac58884071da90a064f18121006a44e20ffc9e3050204820c1c1ff21b504861b0832d05f204844f1832d05f239f406e84f5220613f40c142f9865a278c182832d05fe39f406e8509067e2c3c2f282f901ba022c4e28ae715ea481c5938e81060d060e66889c51af603f46d9818285ff0cb428083050bca0be458789e323a20bfc2818f13164e101c4e288bd19a203746bd808b01a201d400086fd1d910cb673e803516410cae2b291248637285455a8b7513962ddc1748ade830701d40c14307880e01d4000871d1d9104867a991af008a0924600928d02424542182c66d1ea609246c842fba1d243e217cc99b0fd6165a13dd2b508e107ee24a829c8337066c43d407f8bd20ec428181eb0106125403f81fb14f1066e0cd88a884c728446f542158002222c14a8f1682330a743f4411184e229aa082c271095500d673e8034820303542e04035820a39ac08281110012040401a8b0324f22cac08c8b270be6085458c8f13093649e432885730b9e48f49b2830723a108564eb842d1e26173c602411982222cac01a8b03020a09246008119163200241b091d124a20824108826305c6271208cd18313ae152c22281c50ef904164f18101001204445878105164e195c2b88035160612648e888bd0ef61e6c35f8305065504164f18111001204045958249006a2c0c587849906c249e43298119163214f410a8a9d16e604148e888bd19fa1dea10ac00924f214f4329857309320bec66885f71a9a0b8c2f889c504e647448ba924482330924293811903a6286423a4119a016085201ac4f513c600d4088800902022c3c297864324f2194c08c8b2705b6271459585f323a2084478985cf063500d60808111006a278c5878b2700122cac93c865704f5088600482e308120eca01ac9e306c2040433682f9049204440048a9d161e162493c8653165615cc1108b190a7a127c17d8cd10bee0dac01a82e3045e01041ae42fb886a1ecc17491d084f73c4c2e783eb1d2d0886124827a842b0d540e681d5023d04064f18101065a0b8c2f4916c8203040408cc361049220ac0e98b728203278c27e81110a0604041a6850700122c9c8e88b0f065615c4182922c82030d442838503001204442c483610cda092417d85e905c60c241a3821504420fcc145811903d22b141aa919b0c4e073c3708087020244cc51d8ca086a3278c19643498bee0fcc394432d8222140c1a4432b964e2c3c196832b0fc90d3628391528693141c00484fd23a22c0c8e78b0f138a084462e87cb0ee2436a1a3c249023207a41aa81d70ef90cb65af8ba5177e0cae2e784da864f101c32b90db21d61e8429d875f06561aa2112c6eb242611ca088c009022219cc112411189fa0cb408886b313c60c9c594432d8d66140c4f18b04865717c439f41118a060442194c64923d90c9e3dc8b1082230f9c0888326842b091410a8262806b3a24133890b006a0902193c6730d6634f2192c119221d0be617c838686430eac95f8d5a863f02b40528e2881cf18a48c5407f81ce01fa18ec4f30a110c5e83185ab20010c3e2e9858910110b5e16b85f680a7014c0c380cd05eb1acc4f18b22844f09e41d942058a7a29ea029c2050a06014a102c0530d6603341f3867309fa0814088800922a6089c21f4205801203341f3867313c6454c113878e80a71acc029867300120fbc93c4053801203340298de7019a014c1f386b3040a190c80c91950a5e0b6c4e38edd01a2140c45f4205819a0f9c102405387de03341798317030e0f9c3598a9f165a0ba468489c70bd20bd4404830909ea014c5948b1115820c3a18bc3e70d662a7c4b18b05165a34dc66591bc85e7033435982f285eb1acc3c582e304f20c244048b11165218345e242f393c627fa178cc7313e50bbe33f8683079609242ff891504aa1a1489d867d068e0ed41a482e30bc2072431081d70dca1224167832f039e10e40e985f90d8204c45b0809d0882484436242df8956426a16cd13701f90b5616a83bc812700c404942438316090a107c651041d011e268804721f90b1e129835e856710d44fd42b199963a120c3d1af07de061a147d1710cf1061e0c3867301b908760958f56830f03344f18009030e0874140c67325010876281821c830f03344f1818684c325541d941878d66098410e80090302061c56086790ffe1d142818a9f13fe22fc9238962830f1acc8cf8af7043a14bc32082db0302098456086790ffe1e0c0c385b50bc611520c3c21d07e214bc4da81870775098627a821c844f1c544ff421d801208743398227044a0332113c181001203344f18204844b278c94042058ce647448a98205232908768cf80090e3a033410e85e5244e0ddc5d1803904ce0d44887421da33e033432085e5258218c431c862b126e00e41bb826b02324baa071c63701c64ce210bc5e50c823c3c31892c0840b035c30a91b10cf107fe8b0920c82eb))))) (q (q (q (ReplayFast.packedGroup 6 0x3fbc02184cd07a208ac3ed90f5017a14c42f58225083215f4878402b804e0f7c70780bf19fe340488684110bde03ec7e9802b00763fd42b5856308b642847d78ff71fe60abc15480a3090201b47f58fe705862b5201dc027082214c488680b5091600ec27a84cd104100ee7f780fb007602d41e88e61215103ee01384110a62443467f8d0105b902d61ef8e0f1fe202d47fa87fd08f2029c7f784cd01f6113424684b30f2d03ee7f780a7004e02fc1e090f51d3e0f4c6098ff30dae113c0b540b59fe20f7c70785631fee3fbc05a814309fa11b47af40b5804e1bcc74f84cd0086158c7fb856b1f5e159c05f8a6915a203ec22b8f9926763fcc0c7850d10b900f6369870503c5009e7f780271d3e06ac7d781b50076062c0ce8463016a06fc05f8cff1a02028c0ef87190e0a479401e8fd302ca3fac15d90a0807b48442318cff1a020ab4152803d1fd63f9c17f8c3e833b06740dfc40b1c1d06760138e9f03563ebc05f818b1fea02ac0ef871923ca06d467f8d01033a4cd47e987c91e1d067602880271d3e06ac262402783163fbc2608e0f033a3ebc01384c5013602fc8f38c12804f009c7cc81a51fde14cc67f8d01099a42842308cd707e502d6299921309f647744b64027833a3ebc2608e0f004e026c7f7806f0a66062c05f8163108a06fc38c8717075e47948bf91c3182601e422684c5017e13342b186fd21ea3fdc0a183d11ebe3fc405a9082898b34c442687fc833b13047f7818b033a3e64250856b1c1e3fd47fc8027017e109c25b8c13089a113c3668ff3027e4cb499744c188163fba25bcc130136225225ac1cb1f5d04368a7916b081a004408644b39c1e02fc3ef44ad83a23e621dfc3bf0fdd125e2f290f319da1782236cff909ae109456e440b82aa11ca115c0091b6106be68788ec835b06045934175852a05d205fc46d1f5e02fc095c56b1fe902fe05f8127236e06b47f8846d1f5e071c7af81cb1fee135c0d780bf0916049c6808e0f0ffa04ac78a8bcb22de1d9c07e84f515b906be05f846d1f5e06ac78a81af024e46dc05f41ad817e049c8db8e0f035a3fba0d7c1af1c1d06b605f846d1f5e06b478a81af825612820d6c3d1024e06ac8b784cd0fba08ac07e40bf88da3ebc0938cff1a023fbc2598f5f0392125c707812b1e2a010c26680bf07a2484c3ee90c90832138c2be840b24b20fa205fce9f08da3ebc0e28f9903963fdc7f8849709161ff42598f5f09ae12dc7f98fef1c1e04ac78a84cd008607247f684ad00960284033812719fe34047fc84b5017e06b40d789a6817f03ec3ad80bf001912ee7d786e91fdd12de2278774896b3fec44d82d4896711b40e38fae895f02e41f444ad9fde11b47d786e904d112ae05091e900f112860e38f5e8937072c7fb446d88da383c24bc12708eb3fbc239c0391216096c4c6446d80a2076c09a8f150df6049c00480b907d23fba22cc19310724b82220c4211ff110fe0a58f5e852f316462b869683830a5c3784149838209b40a444398cbe19ac28444378942230c4b280d1140510c609581748773033459542eba58e1a5a0b3c2eb02ce0ee43b18753197110ae0048a08881f35742218e750042006c5b243f1806a2f1a1f6c03522f90bc601a82f1161d0fae28d8442819318dc31c80c887d3133496943e59eee3df42108f7a82830cbc083841d024e3e0c0e38141262e3f2c7a281351c910f762f48ee087b3424c2f48c6522650f5e1fd824a878b156c25c42e18012474210ac21505c10dae33983e707010d961ff836504aa096c44d8fdb1ff21eb482a43659c5e169471642fd806a29341b28ae6858f1fe43ab42738a7a2b72110c2731a921d5a08cc0b1021503ce398805a81d718ac31c82c725cd03a617e83a4812f11146cf888e811b3b1c71c882320d901860e181bf01764c6202fc589012e0334336808d019a190c2c4824902324b6c2e1822106d64ce407980eb00c2008461e8c010516079c2fe933901d603cc29b91d507fe092400486430ce603a44d586e1045e242c1a0834500be14b40d281d90a761acc58d91cf06522bdc63c8b1080bf190c3708537134e09948db805f244503a6344833701d2015a030c5370c864a8c344833701d201821b5c36b01990886066811904924b6c27a9212823315bc3d880cd006a162c3aa88050cf213d4194408d819a0f1431b808d13024ce2046c0cd078a18dc5d485830c620924321808d06ee2484978408d819a0f141eb8637175218e431885e70c8644744c0808d0f161f4c0d3877d03aa0322046c5e70c860234952878b092a088408c408d8492023413243d78c6e2ea403243c58a6e190c1e283ed07ca19d41b584f925461a2419b927b01d346dc07443c586d62ea499c80eb078a019419b43c59752092496d864325460f644a143bd9c4e38ac2868df8877700d44e143ad806a15021d3c1e7148d07de0fb8009045d0db6108836c87370f2c02b43878422209a1beca35082d0dee0e88d3086e31b9426b85f886db00244f3435d80120e0215ac1d51a6100f601e8c81106a0ad42b04359a2d6453c26b84851a5e420a0fcc4b903f10d5e21384211c650d4e439886d086a21e21a8d0070dda26b420385cf20e90d3600b89de868f3c14704812b1eb107fe6e081ff08461ad218ac64506290446088841a867f37e47d084231f390cb675b8dc50846) (ReplayFast.packedGroup 6 0x16e917803506c243cc05083cb087a0d8427d8035262e1edc2808439083a18ac87980a70d26165c055805b012102ae01a847b162e3dba02dc03507ca040c0969007135a173c02d40a7a36e0e9a050d1b70a660eac84b409187960254081405b806a3bb479e8a070dd20eac78383cb0262025479a40438afa165c9098924807725fc2038968805b14e41d8808302920afa015c021003608ba013c65f1a423a3c3db8925008a1fca008c1cd03aa030c28f40079fde001c1e88c1900563ebc0958ff90022383c003842715ba078c05f80111c1e3fe421380271e2a00a4053935d00b5004601584ba800f00ac7d781c71fe200ac7d78f5f000e135c24d40078022001c7f98ff100761bdc39d843b005a3fdc2868f99005607147d7403b9ebe009c78a80bf256100b601584b480233d7c0088ff5005605aa008c44d000e3fcc0158faf089e3a7c7f7803f078244040c58f99004e3c54058802b1f5e001c7f980110dee45640b7850d093500460138f1501623fc40158faf017e0042015c0271e2a02fc01d80911fea00b40558e9f1fde028422683c10316077c38c917f00563fc402180b4805702447fa802d1d3e3fbc050844d078200fc04483b1000e3fcc68083d100560fdc29b823a81433fbc0508f5f016610cc021c091005a3a7c7f8804322621ff2021c0071fe60f3c8f291a501223fd405580271e2a02fc77a80432542383a059c0911fea02ac0038ff30f2e42f2050c0271e2a02c47f7803b01223fd405580071fe6120405f84910f2e45fc07d409181223fba021c03b008611d2048c0b31ebe009c78a803b017a4b848bf8719014202fc085809103bd042e01d80b31ebe02f40138f150162001c7f9848100da02fc368908b013a3fac74f82e3242102f626984d7017902ce05990a31c1e3fe421284331fe102f69098ff0816702cc7cc81cd0076009c78a80bf1ebe042c70780290146016c366916b06b202f2085c0b31f3210f40b28e9f0de6118c0d481a7033a2b7427c84ff23ba0fca059c03b000e3fcc0138f15017e02cc28686bd17fe383c383843d22fe052c7af80fba10602f69708ff109a6484a050c0271e2a062c0c986f31d3d00ee7fb803b1fe2028405e84411fe903ce74c87730e7102f62b18ff6814302fc0138f151fee028470780290146016c366813f22d6001c7f9803b1fe211fc027806d017a3d7c058810b0ef207440eb8f991fda0edc0b640bd83aa3fda050c0271e2a02840c684ac8143158c0168e9f1fea02ac7f780a100763fc40ed84ad08e6052c01c802702c602f41e08089069e08f44e090d90f764d2205ec46712a211340b18ff500a2001c7f983cf08fe013c0368027022606f41d580f31ff602f424382cf050e3f9a079c0271e2a3d7c0588cff1a02075c7f68355129611ec7f386a507160a0c8698203028e0f1205ec0071fe60f3c027806d1ff60d9423e8fea805b009c78a81930059028601d8ff1000e3fcc0138f1509a613a497e80a11ebd00ee273803a8143431c9704007800e3fba008d0830935001e0138f15017e02f474f80070dd63fc40088ff5005a02840c98faf0dd2383c3fe80f30d9a071c7af83590935004605e8e9f000e1bac00840bd88ba47ba016cff50142009c78a802d017a03ec2698fef0dd211cc0038faf02963fcc7af844f25c229cc03c40fb9fea02840138f15005a03ec7f886eb1fe6113c23b8079215a1b8a07dcfef1fea11e40138f15005a03ec7f9844f088212aa07dc0bd00723fd422083d31fea11e40138f15005a12ac226899907ed02f67fa80271e2a00b405f8e0f1fde02f460984b70d9a1b5c226844f0e4e3fcc00386eb1fe203ec7fb81d11af23e6428581aa81f702fc249835909423eba05ecff51c1e109c7fc4007836a001c7fa801188ae03ec0b54007800e383c08684f908e5001e05081bf1fe2009c78a802d09a602fc003805b0e121b3c8e180111f3206446bb80790a1611346bc401189a60f4c7f881bf014202fc0138f15005a016c36b872708f21b348a7840d002202f405f8007218a11e499890831f323fdc24783ea821b2ff474f81bf07a63fc423c84d3007201941fa844d004e3c5405f86e902963ebc7af8df7021a1b620dfc3d30916134c0138f150ffa00e451f86e908e613e41fa8e9f1f5e052c2268df71ebe1b748bf92e0836b14640da91d50dd6134c226845d1d3e06fc0f1c4ed1ebd06fe0138f15017e4ac437b81c5238637dc7d741b587a631ec37541ab804e3c540c880b30d9a04fc0b741659ebe05947f7819d89a63d7c9098ff10ac64bd20b2c0271e2a027405f845881f73fc467f8d0101f6067470785631fee059474f8033806602243708a40833b009c78a80a3033a1b4c38281ab0316064c74f86f31fdd06760138de11e2903ee0138f151f3202cc0c680fb0e2e45640b7819d1fdd03ee0ed8ff101f6383c05180271e2a3e640c681ab817e077a07dcf99004e158c7fb856701f63a7c0198eeb010d067628590a6831f02c426b8547210505960b2816b8ad63eba0b2c0271e2a02fc04e819303be1c648bf81cd016903ee0138f15005a019c242804f017e02cc0c8856b1f5e02744228077227a1c5c146915902de05b4285838304de110c1f08fe6817b07347af40b59ebe02c4841404389ae10fa01dd2131fdd00ae226844f07ea00fc74f4027804e33fc68080b50056)) (q (ReplayFast.packedGroup 6 0xd43de8cf924722a2206bc2fd23462d2201dc5030086141c59385e5174610ac27e85070026010c2f286410e52159c34b832313f6289c50a8a25086a101c83740378a06010c2f28017174618c43208639126e15f427e899b070a16042bf8bd90a0e02bc01182ed019a2c9c8bd8a3b132626144b5803b086a41ba00bcf3b0afe140c2838043015e43d401f801701ba390c0dc40178a0e15f40218045030e00fc2bf850321ea160400980af002e05840e68ad9006a2a5c4b04017808601140c3803f0afe140c87a80170afa13f44cd85810c7215bc2f28507002603a4057836101ae15b430486950be200dc1bb812b12aa0a1431a812d050206240ee81ff1555035e283857d008601140c38b2709fa004c0748377030e15f44cd83850b02035a06fc00904c1035e12582650c0a1aa40db40c1932a030205ad2b70b3100de00d8019045a037c65f85988027010c2f286410226004c2cc919f0c6218e431580390a0624da009c113008602bc2f2820904b6094401b84470c22122c12e80090446141c99e811f255a13f4281814b002600d406b8131025a02d45b48b63231229b205ac9bf006a04ec0998a7f016a2e1209dc035171e02d45444133886a09fc84c87b50eba48e2096c9fb144e28544ce8a21025a2892098c035019904b621a818281af00d434a85e50c220334245804301ae264c4c2897512d617ec4bf40d7808600d40578eeb0f7a2f1c0b180f51535004e07480af0bca28a414280090086111c00380d70316037409687b103022c9c20e85a900263ee481081e12065035e72c81310266035c0c08e651e5504ce7d98ea303263c6206bc2cb03e6035c7568e871d7a3ae473980a9090225f426b87ab0b42445a06bc11d026601d41488a1501ae3c7a099c4a7133904c60968181132626144b58919086a3ae48098291204504b680a90271d7e341463582cb0fa904ae4c9897f125a26144b581ed1279047e2f2825b0c2209741288113008619042b3814b2142466c175411398d210f48cf410d932a257403a895e81ff00246d980cd0d66278c1cc40e981d217942b180430a02009c3ac40e98ac6157c02185550bca28a430882e3050a002432080dd0bc207440eb91af1ea60bac126884d0766172c1d240c192d6264c4bf82011309010e0578495008614c48714043892a179406084fb08be125c02185fe8183037406084950bca46bc2f040c1815e12542f280c1191e49c2060c4950bca0302057c1e70ad217942b5861101fe0964089825b0d82335c11480af157600242b2810d076607a40e281c9038e3ffc1d280e90b2e18ec31783d507a20c72089c1e900b504362b585e5021a184422f908121e62102086c0ff0bca18ac3db856b1d3503fe2b580ff08bd042e196833f03223bba07fd1af0bfe15540e486ad0c564b0207dc8db264e2192073d20723a246148a9400d8396071400640bf87860e4a05ec143095d02361b68a8280b7023402d80b3017a21941b087b701ce023402d80bd06c202cc43288550f6e197c43084fb10b6101c323862b0c5a140442c90f310ce436c3d090eb0eaa14ec29e8bc510ba02fc42f40bd811a0d8405e80a121e613ec28087b70cbe18b4315864701f6230446b88dd11a2233c07f808d1182101c46790eb0a7614f42f288d31a320bd207fc8d50b9e1e6207dc0a106c21edc073c65f21e6440a05ec0a1017a1134046850101ce0fcc45685e923b213ec1b087b70cbe1074879863f011a016c01a856705b60f2c04a813b05c631a41ec898c81cf0d843db862b269102f622680b3011a0d8405e887b21e613ec28087b70cbe21f4438886b10de18b4315864710ee436c20387a121d61d5429d853d178a21cc43a80bf8a4e179468c851c817b028402d844d0116023428088b100b6002428080fd00ea000404680d7110102d61738e5e816719cc050408d811a13ec05040ab9dda16a476f40a781a603444f2408d80b60d8405090f30a021edc32f862d0c8e002401a808d149a00d44f08a5314a224cc52f8a590ef61264203879b0f4a1e9c38992f715d2137429d8a550262149c28f81630e5d02361b1891d13da27c44f989f9093233ec08384070ff5016e05083610f6e18a4316805b0ac615ac32f850109f643cc2998035016602d41d783b10756029c3028d4d011a047c05580bf15b246dc9179317017902fe00c801d01fe3baa055c0cf03724c3c0ec408d86c2028402d87b70cbe02d405383b10c0a35341d58693006a43cc27d85010c5202cc20e862b0c5a15ac33981cd034a069c20480bd19920254055858913324b045148289223222e405f8941011902fe4278f751cda0c5c26f40ab86c2028487983f3027602aa05ec41d06c20284879803518d2019421e919f0032006c055828308920d441b0864d12b60d4c82c40a7806a0d8405380650032092c4c640b58a660d84050805b0ad61edc073865f017a070c1ef80b4817b46dc05ac607014d02ce2b58533079605dc1d583be814f00d41b08ae0814300241dd4091a36e018202dc36121e600d402d83cb06c21edc317832080b70d843db862f14720d8402d87b70a0210e427d841d006a029c8798091012a028445640a7838e0ad2048c36121e613ec28087b70872016c0f3809081431f841ab9061084a38d2048c361006a34c466481330a76032c37690070aee11ec24c8cad1b79) (q (ReplayFast.packedGroup 6 0x25c4f783130e961dc44db8221155a307c55740b9880e0502020c05b0082025c21a89f506261d2c3b88db7139a088455b409789f627ec52d831305ce1d0c3a78cb9157a2e5c2ba8b7e8083010421a89fb114e15d4473404191c2458c444403b8bca167c2cb857f22a100de01184fb0bca165c004850100860e147a9841d0b3e082400b805b002603a405786111a621ca406780fd086e2b7451788c114023bc459840238026010c2f28023007601041d180371ea6165c394857f083100de0218023015e03a401d8d310082035c00b80090ada14bc6d98695006e016c7f080bf012e28545b58b630712461405c80f6817f36cc4fd8baf171e0e248c28ad301730b944aa8634812f10d45138b85230a07741738ac714fe41f458d4041808600242f2803b0c12184405f8017015e03a469880230ada14bc6d980fd0be200dc02d8013012e02e45a88969167628240208b5c817f17949598d79081d02e67a58f47084e377a020cdb300b6010c02080b9061a1d243ae845512aa047205cc2e705d229c455c907d22a501060208c42812f36cc48688fd10ca224447490f900831e845d891848077008c004801700b6004c0748043015e17943208097007614cc95280dd23ba0ec43d88287017e037c809819b1c4e3eec060812f0dfa3da42cf8597017201043dd40dfa3ba0ec42f2809901821bf42cf8597008218dc315857f01c61eec28484192355030666481cd1dd606e40bd88350b3d00ee011803b008603d201dc5e50086025c0118009002e004c01d80c109ea03f46d98dde8183005c28480130bca010c04b80e90076392c0578e07002e016c7138023001214bc5e480871b9a38f45348ddf017e064c4ca403b8076179402180970046002400b80e9015e030406f8fcd01ca0f5427a84171f8e10945a8827316bd039607e8db31e05037e02180170012008c245803b0bca025c06080df026a04bc573842501ca14241ea841720de29a479f40e589ea03f479f84ed1dd1037e466890d11b623f443288911222109491c878d0f3e1e1c39e8ae911d213d447a40c18076179402180970046002400b805b015e1ec40608fbb01be2334212903b2152410a06fc135025e3c9c16c8f688183002400b80be81173b4c13e8ea0807700ec05785e50086025c06f8fcf0026393406080e9211a008c0048017070225540458ed913c603ec0868135127e3d2a06fc043004603d206bc993130a10d44b540c18012005c06e80bf93c60e0201dc0130bca010c04b80230012005c02d80af1c5a3efc8268099026a00ec795409981da243201dc05b0dfa40fa011c043030e088c1f78022806f17b42b6402381ba1794021818721aa004c0c083370012005c0668023008203f407c878b017602fc1d94023819a010c011830509ea1f1a011c0dd0012004c0c08337002e010c0c380e9019a008c66b83b316de00dc27a811105f100de17b85e50c822f64284866f0c7a15fc20c8be48047016c2f286410d2a14bc150825901fe3caa00bc0170c52140c02185e50c56165c7f080b50046055c1b085990412346427e8507015e1904004822321020ddc142860b0c220a8406685f10916159c90889bf007600dc95280dd1dd61ec40b18b2706360ee42bc80990df212f45c240998f421e943ae874d08a210d407b86f1144d00de004862f01be00dc1d28163132626144b5909d12e900ee4df812d094e2e145c7813316c500de35380c1025a129c8a940238bca005c31585970086140c86c85990a0e004c011866901ba002489f83248047179400b862b0b32004c011824d0a2a16ec57040238046140c02185e5002e18ac2cc859721b202d41fa80cd0a0e088c00483d11fc218bc00980e9015e09a406780370cca171406e8605227e15b40b08695039a18d409b9206806f179400b862b0b32010c01184fd0a060334283822301d202bc33886af0c0a34c410d40238012140c02185e5002e18ac2cb80b507ea03341e88fe11a32141c00980af03a6058440380dd0f621a9c1258b271d16033407a40178bca005c2cb80430a0643647f08599006e00ec01191f50629008e27e85e5002e165c2cc80370076093c6c880430a0602d41fa83d11a322f64283801301d2008c04c83370dbe34ac3c88633030216a45d540998bca190431e834106b60e3c84082a0807700dc1b085e5002e165c021850321b23f8468c859917b2141c074864100ae1ab431e831501ba0b9407340378bca005c2cb80430a0602d41fa8d190b32141c00980090446008c045803700ae0bbc04c40378c8203a427e80430bca140c5ec8017002602bc2cb90d90012166428380b507ea008c89f8161166e07341118fe1050a022c104863d03a60c9417280e9008602bc066835b07421a542b6848b018204b454b8e5f07e1008e07485e50c824a9406e8fd70cfe4c8200bc507002603a402186310afa005c0118533103245e406e80890d52181401b8fd715c100de0ab8f928047140c02185e5002e2e8c31886410b0215fc5ec8013015e00ec01b81cd0046058412c82a1022a037a01dc1570c62010c32086390a06005c49b857d09fa266c1c2856f007606040668035207d00ee0ab80cb0a06010c2f28ba3041213f42838013164e26fc01d830301ae1ca42458113170a2e3c5b180e507e210d48214113860612fc3d0879b0f4a1d74689874d0626) (ReplayFast.packedGroup 6 0x2437e805d00ee17543ec914f012e10946ef8de30f2a374204bc3ff0082175c53381071ca901de2d4840701563be46eb812f0081017656e84251bbe375c2d4809680af008c01292c1004e015c02cce7d2231015e01180370bca009405a8013002e13ec0218d790c82022c02e8027007a00ec56e842500ae06bc47885a91c29015e01180370bca009405a80af01d2004c00b84fb008635e4320808b00ba015c013803d00762b742128fe100b216a403b81291bfd015e06586870d12015c0e78791037a002412189788117022c0e9805680bb00ec00980e906e200f401d8043006e35e401180170026009c02e84250842101c02c890711f2235c100843509ae37c202cc023006e179401280b5004e032c02183f5002e004c05786411992002433d805909dd017601180370bca009405a80270196010c1fa803d0076005c00980af0c82010466480090cf610dc02cd2a51cfa4c82020c05d1192230c46585790b4a2f742ee403d80760ffc2f28025016a010c01b8d79004613ec00b805b002603a40578641066e009c01e850107ea0f34020808b030a016470080bf00ba027484640bf880e108c48388f911ae080421a809d89ae3e2202cc05915b9022e86c84fb024a303c331880c80b3013c0c281af11e223cc40e908d1f9e39347c484050052028c05886d1031e083c11a87f68083436419b8d791e963cac33d893700b206140204059868a0492020cb41035d00fe21b84ef080e237a01dc043006e35e401d802309f6179401280b500260cdc013841d210a005c0578fcb007a3d147248135035e14041fa80a301d24224240806d00b6411c00492c10412190433d893705ca00fc99092a509de24ac10b8579086a48b4470403f865e0d141a083431f06418c80480b105a2210a013c0430bca009a01dc5e50046010c01d80278a02009a01dc02309f6179420e80130dbe00f401d80370086140486c803f004a4b04320810f004639f42f28025016a010c07480af0c82008c00984fb083a1b7c01e850117b200ec01b90d9007e19ec31e800907ea005c0929321071e0e540ec403f80261b7c2f28025016a010c01b8d79004613ec00b805b015e190460790431f723894092813500523d9c02e864f214232040458eb6807b00dc00b804300121bf201dc013004613ec2f2841d0dbe00949608209016a010c01b8d79002e016c05786410a023cfc6ee8f011e4a2f6486c83f5001239f40928ee7025e01742138f410cf6428431e932119020b9495283950d6a2d6410b4025808600dc01184fb002e140486c80251cfa0492012c03b006e008c28080430c8218c431c862b126e00fc86c857f21ea15f427d899b0b2616043398017002603a405785e500820094000803d00b2378c6e884d7012e16a46708dd6812f2e7c5ca843516cd01662c4892e807b00046ee8f431e023b9c7888481025e01743918699084e062c44c8f410312073c8508f2f072e0b3478d4025815e010c0748013002e008c27d85810afa00dc2c9899b0c5615fc28090f50c8218c431c8937004a00fc01d80410ce6162401e8059012e38140948dee812f04d410e40598b1202bc02180e90026005c011867309f616042be80370b2614044cd857f21ea190431886390c5624dc012803f0076010401e8059026a109441188a080b300ec23f8589015e010c0748013002e008c33984fb0b0215f401b85930a02266c2bf90f50c8218c431c862b126e009401f8041007a01642d48077025233846ff407799c237a202cc0230c561edc00480370a02010c32086310c7224dc01f857d0b02005c00980af0bca13bc29992a5053605ec1448e43039e17fc305825301d6401c7088e171c06371c04e81fc807b06bc02e803d00b2101c48388f9086a235a02ccdcb1c0a38340c98077051a0a4c1428e18807b00f402c408b832640da01ec03d1bc1017646288cb086a230202cc08b00ba025c02c892f1ead025e4978fc880b301b424084d71f5a016436686d522d61c7c08c85d5065e08e41258fb080bb3a4c02e8e8c811736fc051809b1d26017626b8e70808306140d78e01168201047e88edb1f1a01747f240418082135c76a8fcb1fc601760c98698808339e47ad8f5d032611ba01dc02309f618ac3db8009006e140402186410c6218e449b803f004a43642bf90f50afa266c6bc8673002e004c07480af0b12290c02e80411e9642347e790851db2061401d8f8880bb00fc52184fb039a074c092817b0996437c1a585ff1d1613bc7a48ddf1e623d3402482d48083290c045805d031601042128fc71e7e064c769405d812e109402e872d0bb1025e7e390371efd022e5218e071c96377c7238dcd1be204a401dc4d708b100de01184fb0ce6004c0748043015e179432085890b3e3d4c2cb841d0c6218ac1c287b7001200dc85082590076025c86f824f0722074c9a291a1106a396405f818b0182022c7258e471b9a386c1058e1e811703244118eaf01163b5a064c42520dd03067e78e4d1db24cac7c440bf878e0eca04bc5e50046167c7a985970c561edc12c916c808303f421b80011046377a01dd1a10bca008c2cf8f530b2e18ac3db82590c1617fc74180230bca167c2cb862b0f6e002401d8e7d04b2182c2f885010ade082400b805b01d2010c86f83b5078e073c06480cb0082025c442886d11b20884452409789f6)))) (q (q (ReplayFast.packedGroup 6 0x2b6c0088aff01ba2c0c06c87ff0f8a2f1206ec63f01ba004c57e801115fe0024045911f13e22b6c1f9850701fa0a8c2e78f3c81bb004c06e8b0301be025c28388b081bf004c57e89b9001227c410880dd1606004457f8e7d14a248dc3a4875524762b6a06ec00915fa004457f85cd0ce626e44f883f10dce1e243ff80d8802300443d89152802333b4004850709f60d845808e7d01ba02bc0088b0481bb27c473e8a5105ce0d840098afd011626e41088bf2802322c457c8a51020e27c4173863f00262bf457583f30d8e2bec340852700222fcc10889b90dc203f41518ee48173134c05c40d987ce00d406c80dd0f620a3a06cc4f501be0f9c01a86b30cf219cc06c8b0481bf004c1f3803521ee13d433c86130c962c9458e8a0b15fd0376194867881b300248e880d709fa22fa06bc0d50c29019e03380f2819f019c3fb409380ce024a065c06715a903260338d8a818f019c368401580ce0052061c0672351030603387a2817f446c25c828a816b125404f40af8cba1edc69f85fd0ac63674129860e815b139406140ab8a56190c52540a78c8618fc284408f88ae43d2035c2a703ed00b6065802c80d31a4c2349341038602ec1f4406780ce033403389e30d662122033c08f10360024417806b108e019c3878747158639f441b4067811e206c004882f00ce01ac0688069033101ae0358824811f141c423406b80d6211a036c1d1039e437a035c06d076201ac004808e80d732549578683038a0a2c64a806b0db60744699406d80da019c03580a7192a449c6068d2d038a448c1bd40a78012141c280808f075620f441780ab012e0354053883a8157019c0358815102e45743b281bb105a004c40f408f811e496a053cbcd22b9026600489e8812f049c02d40878d060e6a042c3ed010a28b2040c87f068d01ce6228c470d2d01c62d485a30eed015e1589236808f1d5c66289a080830cc4053893901aa246a00cc0190ad60aac3f64019838a0cac3498689130e0ea40e2869502e609e402080810ad60a745408053099614040508ca100e2006414f80470036105c0e481c70a021ca40a7807304aa040c12083551e1618b441f40478a0242ec0238e5700ae105c39440478142007401080f9082e011c129810a803315940e284cb051a0adc8b2828b0032008485d81c7082e1ccc07893450242025c16289af222502062b586930d12261c3748041038a2a04265829d00a609e40ed9213010214041b086930d12261c02983a90d2a05cc13c8ca106ba01c404c80871631026655f8ad301ee22a44f580d10132101c1848b268133133479f408782d2021c055809901a20acc50a40ab9bfa3eac2118fa8810f05a40ca901f0e1a285451289fb21de3262038c84b115a2d745048aab16762d44068807081030a741d48501014232840408501099a042c650408187462aac5a881691f3d01062808041055e19da020c6930d12261c0e481c706ba020402984110782021c520824100361aec124804115cd02063498689130e07142978173020a15ac2b29125053a112c04082a903e2071c94681c9099a131c16f8245228a081a04fc55519b6438a04ec9fb0302330a04bca7d015a027c6e7408d85ce1efa013ce7d0795008e434805b0a0217a431f85890606008c1d886e10a66009c24a80831946152484b4027876216241f98d570d8a46dc12e919c804717a4181808b1cfa0b8c5ad86110ace13ec2c483f3115a18fc16d8023012a0f2c82f808d1ade009a046c6c507c610742dc837c81170b8c2fb4085806a2d4a03bc1d1018d01ce12e85de80e310d40b487570e921d0c3a5876b21de476c38890990a262acc0cc86170946129413a827700e601c42ee8489228d017610882e917e5010e17482110de21d243a1876b23b632f434e92ba808315ac527403b8cbe482200bc54d1a7e153401d801721be073c02040178a4e3c340218503001200ec2a9854d0efa01040bc838d0c3e005a02cc3771ac9010e01d8553008615342938f91174e367c5f64043807615343be804300b20e342fa40598a9a149c316851d0012111402bc2710a06201a021c0e10a9a1ab40e7803b008315343be85f4807b0a8c48e403b8a9a07144464037811a26a2019c44d00a50096298880a8047005c00983f3071619fc07e856b0ac634fc01186a90d5a016c300860501b2390c0e989e30766089c1be8027004a350c27785cf030a00fc83a40278c0a1804019806518d200643854025804a45ec1ec8264804b03f41f98a3b004a009c01b85cf130625c44a48389125100de493897b128e365c4b74027810a173c4304025830a2d0442d40238cba1f3a00bc54d0bea2d3c0e7801721be142200bc1270a9a17d40e786af0c020364356862d0a3a111400d8c811a7e145c30289e300260fcc1c5856b0a0e033459383b3051a328415b8209002e1c042e78b53094e2e2200bd05f205e05c47e240138026149c2f2804300461bbc2f291bf002d008e2548bd8802f010c22240138046009c28080570c82010c00b8023006e35e42f28025016a022c86c803d00764b0410484fb002603a40578059012e303c33183750a5614fc02e893700ee0274172842500822d345a28311140902766f184d71ba1025e2f28023004a4b0401b804300b2015c32080171af202d404583f5079a00f401d84fb0ce6004c07480af0b12) (q (ReplayFast.packedGroup 6 0x1ec0a18c4a80f7191431f8097006a190c01487030316028a039c4950111000e0599109014e008434686410d1e190c345800318de34ec6aa8dad07a20fcc4198c110fba113466e8073052a10c2001c0a70166442406184d3004203b46a080a5012e00d463b80db1a0e01ec6c782c90912031c00180ca81db02cc88480210c82190c1e8883304d5030e01086410c86351c6b08097018611346c48dad07a220cc611817519e1030e3208643018502ce04480b301d31904321849501870fcc6c440b3818631bc0538089016603a464380eb884a02e2061c0890166135c06180e989161a34320863f0c861914312849501720fcc1f880851afa10a420e86eb0ba634fc28e8e5a818735649098d54816702243208643092a0fcc31f864505e23552053c0890c82190c24a83f317cd028e0668e80811300840f2407b8b7a07d462740598c7e190c0a684ed0a1100de1fd8ad88043029c010863f05c601644e2402b80a202ca010c0b9006e1904311861f0c86191414680210056096c419824d15e6106c0594021851a008403d80370112105c00d92132552305a044c0890172028c90880b39b1a35f42128be68147309c60d84251785022612a80890c3e188c2e3863f0146181468581ac8147309c9088d8c8113095401b86230c3e44d420e407b80420a3401b868d0d16028c03d808904aa097c99e8d5f016634446d786230c3e18fc3228d950b8e16a41d6408980f60084051828d017202245f88d95084a36ba03dc02101460a3405c807b01122faa053c037014d022601b868d0d161bac6d6846b222a022203dc0370d1a1a2c8db933d00f602ce3758dad08d501ee12f825501721904311861f0c7e19142e3807b1b3635641d685cf010901ee12f80b90d1a1a3c31f868b0c8a10846b28155052e01ec20383ac814702e401b868d0c82190c3458c21182e0fcc112847118360f4c21183f900722f0a010c28d0146030c01080b31af9008601b841700420a12061c0b90186109407440c3818603a60598d8c818701bc05c868d0c82190c3458421018636145f883f3069a0fec01c827a81870ffc037868d0c82188c30f868f0c8a02cc5f38ce504aa0f7c2b585c71a0e312c0e18cc10b52064c0a240b38c860fec14240a380de02e401b868d0c82188c30f863f0c861a2c05183f3069a089405980c3084a0fec07482550072171c95a818108e22c9c3028d0a81d32f6c1498bd2818733d41498d34816733a41498d28814733941498d2480fb19141b54059819a060401a8058809b0ccc52e4037809a00dc27e8464806f013406682e300fa00dc66e80f30c7e19145194037806e0b8c311807d0c82190c322824d04b600ac5c588330172181435c407d8c7e13f4050404d824600dc34686230c4e09249a881c903ae494c5c54037809a097c01b807d1aca0c3c1f78641227101f627e80b2806f03a4026825f00fa096c17186410c7e191459380a30776021408d80b90b9e33d468b8c87066a00da051c2e30d1a190431f8cdd000e35942d485a71ab235a4302803709da31bc19c877f1aa101f630f8627254d0136074861f0c4e18fc075804d164e22f403e820904ce11940518bf70246321c1af812f0392333a051c0eb01d218fc0268b27117a01f4104826708ca028c5eb861f0c4e048c1af8c67039204bc65940a381d603a431f804d164e22f403e820904ce1194091863f009a2c9c2d380e901d622f403e820904ce1194735868b01462fec30285e0814703a4313861f01d618fc0268b27117a01f4104826708ca0d7c0518c8b0c0a075c63f8c830392109c61c81a318bd028e07486270c3e03ac31f804d164e22f403e820904ce11941af812f0146072466940a381d2189c30f80eb0c7e013459388bd00fa0824133846506be1a348e0407d8c7e0284171861f0c4e01f4051846504b22f4c0918c6306be04bc0e48cae81471a34320868f0c861a2c322826717c2001c18385a918a235646ea8072809b03ac026863f0142060403eccf504b23592026c0eb01d20824133846507ce345c0268bf7065e01f43028dbb05a63bec8f585630ad636d466784890146030a03ec07d017103ae07580ed0c0a03a409380f11a2e2fdc6dd82d31b1a190432183f308ae118c6d38c2709061c8a078c63f01ea42a468580f081eb18fc6c78d070b4e03c60668b2681db03b431f80f1164e03cc05c85cf00f903ce320863f164103c632080b921ba01f603e90a91b1903b630f8625043e42a405c8be71b1a109c6c240eb81d2189c92e40e984aa094c05c80e9006a2f846b284251aaa42a46ac40e98172093430f86270d1e18fc321824b00420fec20c87290c0a091c27580cd0961039e78583cb06ba35446a986e0817300244f680b91cfa141c27d8a4d115a2b7456780e58a02004205cc013154501c61f78b8909f601c41f78e7d171101c600b8b8316fa127c1f78b890716141c4718009143618fc0718a6f16860b9c083865b015e10745c380b901c2101c0388f60817329bc1c588e3012e2e1c0718b7d083a2d0c203810701723d9a05ac5310169038e32e86670cca19a40088017019a26fc00980e5164e038c323838b1642173c9b282e714b6283453b40e5819a2c9c0048a25145a27ec9378a0881c715c42bc8bb681c319fc08b824a81bf049c1f481a081bb213c18b401181ba2c0c066801315fa) (ReplayFast.packedGroup 6 0x17a413c80890006028c03b844707e63e6a085c21105c104262b9843507fa3292001c2e30bd20ea40598015002604140268003057a09b406186110916349c2f892450fce1dbc91c80f0806b0adc1ee8a40805b1d143b0802c806700d40194105806a2c82073c03501cd040e01a88bc820300d438040ff806a2c9a07dc0351d0103e601a8a2481ef00d454e40f5806a2d8a079c035142903c601a8af481db00d44fe40e9806a2972072c0351389038601a8b2e81b300d452440cd806a2582063c03513a9031601a893c818700d459540af8b9e02e2055cbc5017100d606689e3006901fe0be8014806b004c01a913880bf0b8c759405389520052024c8a30de2220200cc77d0a06006201ac131009202ac03f8053006a017c171894f220e245203fc2090012060406680d90ffe1f143a2807e809303341f380d90ffe1f1486180d90ffe1e7402480af0029012601a80ab00a60ec402440b58a0622ea057d0e5002102ae0458034814b147400a409da24a005201ac3ef2446002404e80cd006a0f9c37382f2813b1ffc06c80cc80ff1b0c04e4033806601fc33f808880ff0c0c01983bb006a062c04480a500fe111c0434033806a2c8401983ab01563c2c4e28211153a0ba45959071257502ae18183bb0a060fc459084fd01c602ac178403380660094590403386060eec590850307e202bc01a83cb1e1614cc05a803324f635ba05ac303006a0eec28184fd07963c2c0f5868500f60fcc691817903a2396c82e40af89fa038c1788303015702e419387b10759029e069813d19f5029665080498bd2029a000c555000100e600983f28003004c27d865d0d5a000469f841d016a0384308869116d9000600b803909f614042838009239643041ef865d0ac6114c302867f002634fc87980c70156000201cc56b0ac61df432e856308a6012401c860509f614047c9933d106a0002042c2110625012601c865d0ac61ab422980090cfe0f1c1d98601009101b66fd850d1c7900e6052803904ba43ca01cc0a5044614040048507014a2d5c2b585670cfe00e4038801709f61974062806d0ace002433f83f3069a030c04289e3060101c61d892d480db2d5c2b185070a0202e4146800900da350c03885cf1a7e13ba038c507001214046a180fd0cba158c35681d30ad60614011888080db1404004850701fa3cf428080090a0e03f400b80a509f62d5c2b1856b0ace1974356867f007202e400a84951a7e01341e4806d147602bc03885cf125225c45858acf127501c632e800900e2249c2ba8946814b0b8c05240e181c2097c87940e18a020fcc05fc72901710296052865d056e13ec2aa85010d5a005c33f83c7017d02be431885f10b2143c42b40a589f6141c28091b70003005c32e80af1cfa00041324027804e025c459850701b5009e06d800913e6009c0098b090a0e022c07088b2804f2bb40528013161203944dd80db161a140428380270022040445940e580262c2406d82110a02141c0088c61116503864dd821118c20392039c0150d0201ca06dc0db161d00b63788757041200b2052c00913e5009e22680b90ba6173c5878b0b001239f45ad82e316ae33b43d8865f13e62c3452985f10ad648241b0857305ce22cc0528a93004e1bb420f8bf304da082415b83dd236e1bcc2088318814b17a434183a90149036e1f7936c8003000407040bf800202fa063c0012251031600081f88187000440140b380021722053c0010615029600082a081470004455408980021b82042c001101501f6000854480f700041b940738002221a02cc0012549013600082da80930004850403980020b72019c0010d2d00be32d86fe8057000461a402580024442010c00112a5005600a80210a0e2c6200ac015116900863398020802b00540108015163100861f78b1a802b13ec5838501002a00445678e7d14a9005600489f480070094000c0150006057c0178001002a000c010868d0d1e18fc321864504ba02446d9802b04ae0314625402f80020054001868d0d1e18fc321864502b2053c0328039189636cc0e291ac8003005400180210d1a1a3c321868b0c8a0fbc000815904ba1acc03e814f236e0b046138d4b19ea0a5c14a887d13a603544cf400180020fbc00a80030d66057c001868d0d1e190c32280910731000600a800302be000c010868d0d1e190c32291b704ba0244019802b1882000461b825718760b14017402b8006190c322815301f90056039813100e6016c001815500e6016c00a81eb0d1e000c3468a47029601242b6804d250e00aa026c6410c864d7a024c07300b600540f5868d0d1e174200ac07300b6000c03190bb0c86191431f8e810c86000c039805b0c8a18fc01080630c8201241fc83cd069a36c43ed803507e202146208c33189a02a40278a5d13fa258417384fd0296397c1788c2d042608340848a450e0a0052024c63f0c8a190c0018e8107be312a015c0350c7e31dc0268d6c8007000c2b180888007190c3208003011212541f940038112000c03d80a7092a00ac024848123aa3602024c56b198200ac02c8c77025e00846a080b900921a34320863f0c4a36340338d6d039e147c64e8a1d1b02143471f8c4b02ae22f42e988f6805700ac05c407b81d20222001c00300e702243208643092a0fcc6aa40038c86029c001864100e60fcc0e3805b1982))) (q (ReplayFast.packedGroup 6 0x1cc2d4814b02aa056c0318ebb161640f47b58f291f7a2fe407c80b9089a08ca039c003005214145fe903c80df000c014850507ae40f201fc0031c5200a427f80330076107201cc4ff000500a6001806d001201bc7948069005213ec047841d007e4112014d03d00e601a40378f290dd238a401486e91c52062c03681cb00723aec5fe81b3033e01d201cc09b10261b3c8e18079089a00e2039c069011e01cc69886f5208a40f421e80f280e7000c034808f09f601cc81e408f8212000a039c06900de3ca40368009007e1fac822406f800601bc0478ced00e5023e0018009239633b4001806f19ee106a039c017083901be822922f01e501b604b806d1c52019c03786eb006501be004809700e63ef4037806d047e05442b281c500eb0464071406f812e01bc039c009012e01b47148127026a3e1c79480bd019e075427686eb039a046404e91cb082d01be0e38fbc80db025c093843d207901a6280800280a7484c375841700360f6c85d80530149019e27d800280ab39f4001403581e61fac01a401d803a0c1c56c40538dd60714027cf9b009e014c83b850d1f49014e077806c809f41ec0778e40806b3894019c0f3208e03bc822402d838601a475a401999da000a00ac0950aee1a7c27880d30429003e0758055023d000e009800902020064082806f002e009c00080e1001e000c06680f701da0ba407d810301a20c343a487430eaa1d3c2bd80e9009e00b2007c06f0032000400a80f101c2005c013800f0ca602240478c750185006600c8009020a0394076806f019a140c10881030142034450980c2802b022c004806f0a060052016c0ff022237aa00ac0e5018602840818015020a033407680d1013d005600082e1016601bc0078001002e009c07080f70066005401687a915d201ca00ac0330166041407b80e504220052007c129001e00d4000810100de02cc28180e7002e036c02982e9020a031402780fe80a7003c05980f6806b003c00cc0b301ee04a4174810501ca08440808122802b0ba4091400f80de0064004800f0bd20004001810f020a01bc00b91d1004e038407880f705d20b8c06280ff009e182c30880c306de0f2c2f88573040a2fcc20f8053002a0734104826d0a0600d408b404f86120824091400f81ca0004903810f01e202ac0078075009e0004082806f002e036c08580f9018615cc0338bce801f01d40878001020a01bc085800f0a5e014c095842d01b2058c0cb870f0f0a317406140ab81560004070400f820a000400740ab821e0004082806f002e039406d9207021603c4055800f801e030a055c0750ca602ac09580c318ba1f0c3e688110e6e046a095d20d0f1a498c094c00901d902ae037853b0d3602ac21690b3137a030a087c08b000204146a6900d0be210b406189bd0ae61f8c07287850216163a080c01900dd03ee281806e8157014c055407785f6244a037c0090002004407080ed00ee03dc03780db0932194c009810501f61e6c9778573018503ee03790db01b501de008800300de009c24c80e5001203b400981050166084407d920500ee130a067c0cf207903ce07980eb01ea38a2079c10f1c59033e71180f32071005605180cf002901be0378100802f004c27b801682472fcc061411381aa044a090c39f0029046608c904a815b02b400a411d823a3caa08fcfb9206e3d9a08ecf230fd63c94075843d1bb1046e35185db05310466827850d1f41045e081836f06ba1052007c57301ca042c078800f240d02ae05580a4822b00244fc4113810a332c1c3411181fe02bc082410f81e64142086c509021310e43db41018026041205cc401017103e620180b881eb108405c40f3884602e202ac055017103be21380b8802b147c00a40e38a42005206cc5230029033e2a78014818f05fc00a40ab8a520052051c5270029023e3408014810f0f4c047407b8cfe021a025c3490171008602580ce8033140c050401780de0412000c7b1002e028c33f807b03f6004c0008009004202e408080170146041400a80c301de03e424f8a0b13e2140c298841d003219fc03d8495236e1ca40d890e280430004009810500421ec405780fe8043006405180ef000202ac01080c70026041406185731a9a1ec42f880ff06d2195c3e885ad018b101c05c40ab81461254298800100122a9c1dd40218002004c08282110146030c04f802105ae070204fc2111425008605184950a620084071809e8043278c00080c30026041428180b90206034401082e71a12173c05540218146000406c80210189028e051800101e102ce01281048033000405180f10cfe01ec1b385550392006407186ac81571ec407f40a38146038c1238001002e00540618435002604142f885fd137a02ac07f40a3802e00540008013020a028c2f885fd01fe030c21a89bd01571f8c3c280aa814700040618017002a10d4297800100260414123866501fe02e468f848b0aaa2db4357406f80de02e405180170f8243dc27a80ef002a030c2f880ff0b9e3f5492880f4814701bc27a915309fa040c0508c6105c101de2c787a50c32474a037c0c3041201dc08580e50bd209e4059801505c60ae4160826d00de04242fb80f080ef030c05c8009002e1f0487b80150be203fc2e7807701de3f540798211136d01de05c90f701fe173c00b801509ea199c2a8867f0b12) (q (ReplayFast.packedGroup 6 0x8c2b3804d008228f2006c069000e005c0088005004a00fc02a8067004e436c3d087a50eba1d3400e8451085a01ec044801f01aa00341088018803f0164023401d80d20044547802d115d005e2458007002e2d5c00dc069000e0044002803f00aa0a8c01b802905ce08444d1401780d200fc01280050036004400b86190ae6008445d401b80d20044001800511722a641748020802f01a4008848b007e002c69880670a76009c24c876921b603d43b890eb0c3a014400e4007803e01a4008800500420b9c02a8a568007017400d80af000a001c02b803f002e000a00dc01b0026007e01f88b6803701a40088017800a001c00b8067004d005e32c82e70932041c0628033003d001e02a801314ae0174002803f00aa005c0578263000d005e00d8896800f00fc017400580d200fc440801100aa278400089ff0caa001c4cb801313ee019c0138031002e045400589fb00b60264012891d01fa034c65a80770a76028c002877d07e63b9200bc571015e005c062858b183a16b2003c069006a01544f0803f1102004400089ff000e019c01390db0f36159c3a7804d00a627a201ac48b16ad00c6004805513c2041c013402f8026000c45b402181aa00da00bc0170b420154942401d80aa225a00bc009002e17cc4fd4017805e16ac2d3801d006215c417386510b4217c401086a1067200e43fa87a909c2009c00b8035002100e601e8011093200e201ec017083a3e0c0ea9088804300bc2d585a7046200c417386510b42017c3a880150042009c01e84d5083a42240eb80dc807b00c401785a70b56017c32882e70ea2005401080270f521a6c26c40218ae20b9c32880170022337c00b8011046e15c4173803d0426008401b403d999a00f202fc02f0b4e00c45f7805d80d20042010c0b701aa126424e8020805f007401882e70be200bc0088f4f0073009c01ac30300722d6c0068036805f00c4057857105ce17cc3288017004e03142d887d70d9600bc05a401d80620b9c328803504221d243a187550e9e30942d3869d003900c62f98013163d001601880048037006c089405b8036059a023c01b008d015e00d805680b3006c042402f803600ba029c01b0af5014600d80d6809f006c16340438036010a025c01b00b9012600d808c808b006c80840418036331201ec01b1d2900de00d921c806b006c91b40338036368a016c01b1b2d00a600d91628047006c3ab401d80360cea00ac01b067900364cb80d510d1002e2b580690026002c374856900ce1594029804b000a00cc034801300160fcc2b5856900ce159402982530b8e18dc2c1800d1b25002e002815d03ce15ac2b480670aca014c011800900d203f400080410b42007405f825704be09740e485cb038a002c1d28b57002a00a482d80f520ad00a68008ec51fbe1ac4814401d800a05740e291b7005a02fa00cc01b0091001602a803f0032004c0028009005200ec7318125003a0b8c570402d8dd6484c02780e2801f020c038805e800b00640048069000a00fc07e8067001e047400dc03f00b5003e151803d23ae0042002c01b000a00640348037000a006c028803f00b600d42b58069001e00b410c8ca8801f006c0228019007e016c0338005001e014408e80350ad600a4317818b0002018404a805907560e742ca806a805b0064299803f000200241e5824b00b20eac016898c80c338847b28f851f6d014601f800900b600d424a86fc801f001400d803f00b600d42b5856300ce00643f5818b00d2002466480df0eda021c05d807f001e0ef200dc01900ce001420e803f00b640fc81c80eb1c45001601f805b007e10f401f8067003210748db853300d2002400d83ab00c215ac0028051007e01b407a903e803700fc034806700020f2c032810d0036106c8188139207100d60348067007e043401a406da07210f471240238066499a001c0230005018e2ba800280830de4001403f8a0e000a01dc661000500ce32f800280531edc00140078006001c002837913c1001e001800500220dfc4408067004e001c05185330a7a32d448e4007800600141bf8881000e0de40088067004e041c87383b5005200cc29d8565196a3d6448e83ab012237cc09a8cb08067041c00283610ada3e2c0ed853d014e24741d580c7024100a60ea842e800f000c27d8007005100c6001837906fe07340ea80ac8053000c002837f01fa004444083790052074c0e48081087a3dec79c888101a6248c0204029800600141bf80fd1102004479980d30079001e001800506fe22042998007005207542b28f711f8604bc71a825f0fda0242014c0070a6615b4834802920c21bac018863b014a14f40134031800600a483080051aea19ec03e4029a0d603ac82d86e91c69001e299877e800b000c283805b000600a401d8003005200fc0a58f6b02b63ef48288031204a01b4037800709fe018c20e904b208a11fc2d4841300ea0012018c003006200a427f825b006501b6014831f0152056c7de400580de001c162802900da03240608005150a032c0a58e2880df000c018802909fe0944019ce290066484c81e4031800633b473e806f000600a401f814b1ed6055479480b11fb200c4676806d000e07bc031904b00e641141e78093004240d403ac4d703ae413a039c003005233b427f841c80c7000c01484ff0dd64114282905101e6) (ReplayFast.packedGroup 3 0x24009800d000e00040028069007e01541518003002e296a001c0690ae600fc1518011002a186c25f87a10ed6022c6a24001801a001c0c5802b0006002c000800d000e00ac002803f00aa003c00d80191346297c52d80431479006e00288691176012c451400f80d200fc29c800e803301a400880d5002f0b9c00ac069006e0042001c0690022000c0028a99000200fc02a82e9165222e452c90070caa035492780450092013c3a18eb10e9e1c84029801522b2009c997803b00c500360348011001a006c033802721b61e943a68069000a00fc02a8b570546)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38149 : (runProg 6 (evenMask 217) (s38149,get4 s38149 0) p38149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h32 h34 h64 h79 h84 h96 h100 h108 h112 h116 h117 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R Z7603 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5352 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z6032,Z1767,Z1767⟩,⟨(R u120 Z2907 120),Z6783,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z292,(R (R Z4786 u32 32) u96 96),Z7818,Z292⟩,⟨Z1054,Z5487,Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z6216,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6925,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z491,(R Z4890 u117 117),Z491,Z491⟩,⟨Z1282,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1282,Z1282⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6412,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3439,Z7075,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z637 79),Z5028,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1443 u96 96),Z5759,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2542 121),(R Z6606 u34 34),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,Z7275,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4041,Z7690,(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z5380,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1824,Z6082,Z1824,Z1824⟩,⟨(R u121 Z2950 121),Z6839,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4811,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R Z5521 u100 100),Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z6268,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,Z6965,Z3231,Z3231⟩⟩,⟨⟨Z535,Z4942,Z535,Z535⟩,⟨Z1328,(R (R Z5641 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2345,Z6456,Z2345,Z2345⟩,⟨Z3500,Z7128,Z3500,Z3500⟩⟩,⟨⟨Z681,Z5208,Z681,Z681⟩,⟨Z1497,Z5810,Z1497,Z1497⟩,⟨Z2613,Z6652,Z2613,Z2613⟩,⟨Z3712,Z7357,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4451 u32 32) u96 96),(R Z7747 u34 34),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z5420,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z6126,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6860 u34 34),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4838 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1128,Z5558,Z1128,Z1128⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),(R Z6318 u34 34),(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,⟨Z3325,(R Z7001 u34 34),Z3325,Z3325⟩⟩,⟨⟨Z575,(R Z4967 u100 100),Z575,Z575⟩,⟨Z1368,(R Z5664 u100 100),Z1368,Z1368⟩,⟨Z2418,(R Z6502 u34 34),Z2418,Z2418⟩,⟨Z3550,Z7153,Z3550,Z3550⟩⟩,⟨⟨Z703,(R (R Z5242 u32 32) u96 96),Z703,Z703⟩,⟨(R Z1579 u15 15),(R Z5871 u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2660 u116 116),Z6715,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3763,(R Z7453 u34 34),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4746,Z7777,(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5443 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1962,Z6176,Z1962,Z1962⟩,⟨(R u121 Z3047 121),Z6892,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z472,Z4860,Z472,Z472⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2215,Z6366,Z2215,Z2215⟩,⟨Z3378,Z7043,Z3378,Z3378⟩⟩,⟨⟨Z593,(R (R Z4989 u32 32) u96 96),Z593,Z593⟩,⟨Z1394,(R Z5713 u117 117),Z1394,Z1394⟩,⟨(R u112 Z2482 112),Z6558,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3591,Z7220,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R Z5314 u32 32) u96 96),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1704 65),Z5990,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6743,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3803,(R Z7543 u34 34),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R Z7616 u116 116),(R u1 Z12 1)⟩,⟨Z864,(R Z5361 u100 100),Z864,Z864⟩,⟨Z1779,Z6048,Z1779,Z1779⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6788,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4791,(R Z7830 u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5504 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),Z6937,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z509,Z4896,Z509,Z509⟩,⟨Z1302,(R (R Z5619 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6420 u34 34),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3446,Z7083,Z3446,Z3446⟩⟩,⟨⟨(R Z650 u69 69),Z5042,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5777,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,(R Z6618 u34 34),Z2560,Z2560⟩,⟨Z3671,(R Z7281 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4201 u32 32) u96 96),(R Z7703 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z5403,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z6096 u116 116),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u121 Z2954 121),Z6843,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4824,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1110,(R (R Z5528 u100 100) u117 117),Z1110,Z1110⟩,⟨(R u121 Z2115 121),(R Z6286 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3258 u128 128),Z6976,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z547,Z4947,Z547,Z547⟩,⟨Z1338,(R (R Z5646 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u126 Z2380 126),Z6466,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z7132,Z3506,Z3506⟩⟩,⟨⟨Z687,Z5220,Z687,Z687⟩,⟨(R u126 Z1535 126),(R Z5828 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2623,(R Z6668 u116 116),Z2623,Z2623⟩,⟨Z3718,Z7377,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4467 u32 32) u96 96),Z7753,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z5429,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6136,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),(R Z6867 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R Z4844 u100 100),Z436,Z436⟩,⟨(R u7 Z1139 7),Z5565,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2166 108),Z6330,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3337,(R Z7009 u34 34),Z3337,Z3337⟩⟩,⟨⟨Z580,Z4974,Z580,Z580⟩,⟨Z1373,(R Z5670 u100 100),Z1373,Z1373⟩,⟨(R Z2427 u15 15),Z6524,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3568,Z7160,Z3568,Z3568⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5253 u100 100),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u79 Z1598 79),Z5962,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2664 u116 116),(R Z6723 u34 34),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3780,Z7471,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4771 u32 32) u96 96),Z7788,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5450 u100 100) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨(R u121 Z3057 121),Z6896,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z478,Z4866,Z478,Z478⟩,⟨(R u57 Z1242 57),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2222 108),Z6374,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3385,Z7047,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z5000 u100 100),Z609,Z609⟩,⟨Z1410,Z5723,Z1410,Z1410⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6566,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3606,Z7251,Z3606,Z3606⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z5327 u32 32) u96 96),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1746,(R Z6000 u34 34),Z1746,Z1746⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6751,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3818,Z7572,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z7645,(R u1 Z16 1)⟩,⟨Z882,Z5368,Z882,Z882⟩,⟨Z1790,Z6062,Z1790,Z1790⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6809,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4797,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R (R Z5511 u32 32) u96 96),Z1079,Z1079⟩,⟨(R (R Z2054 u48 48) u56 56),Z6240,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3207 126),Z6941,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z518 u15 15),Z4903,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5624 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6430,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,Z7088,Z3456,Z3456⟩⟩,⟨⟨Z657,Z5050,Z657,Z657⟩,⟨Z1475,(R Z5785 u117 117),Z1475,Z1475⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z6628 u34 34),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3677,Z7298,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4271,(R Z7733 u34 34),(R u1 Z43 1)⟩,⟨Z917,(R Z5408 u117 117),Z917,Z917⟩,⟨Z1874,Z6108,Z1874,Z1874⟩,⟨(R u121 Z2958 121),(R Z6848 u34 34),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4828 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,Z5534,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6296,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3263,Z6987,Z3263,Z3263⟩⟩,⟨⟨Z552,Z4952,Z552,Z552⟩,⟨Z1346,(R Z5653 u100 100),Z1346,Z1346⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6476,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3527,Z7139,Z3527,Z3527⟩⟩,⟨⟨Z692,Z5227,Z692,Z692⟩,⟨(R u126 Z1546 126),(R Z5834 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2637,(R Z6684 u116 116),Z2637,Z2637⟩,⟨Z3735,Z7416,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4736,(R Z7761 u116 116),Z141⟩,⟨(R u84 Z999 84),(R (R Z5433 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6148,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z452,Z4850,Z452,Z452⟩,⟨(R u7 Z1146 7),Z5580,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6344 u116 116),Z2187,Z2187⟩,⟨Z3353,(R Z7015 u34 34),Z3353,Z3353⟩⟩,⟨⟨(R u108 Z585 108),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1384,(R Z5685 u100 100),Z1384,Z1384⟩,⟨(R u112 Z2433 112),Z6534,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3574,Z7176,Z3574,Z3574⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5275,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1689 65),Z5972,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,Z6731,Z2674,Z2674⟩,⟨Z3786,(R Z7486 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z262,Z4775,(R Z7798 u34 34),Z262⟩,⟨Z1027,Z5471,Z1027,Z1027⟩,⟨Z1974,Z6196,Z1974,Z1974⟩,⟨Z3069,Z6902,Z3069,Z3069⟩⟩,⟨⟨Z483,Z4871,Z483,Z483⟩,⟨(R u121 Z1268 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z6390,Z2232,Z2232⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩,⟨⟨(R Z623 u15 15),Z5016,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u84 Z1422 84),Z5741,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),Z6576,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7260,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5342 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z6010,Z1758,Z1758⟩,⟨Z2825,Z6758,Z2825,Z2825⟩,⟨Z3830,Z7590,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3997 u32 32) u96 96),Z7654,(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z5374,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6072 u34 34),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z6822,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4801 u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5516 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6256,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z6953,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z525 79),Z4935,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1319,(R (R Z5630 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2332,(R Z6444 u116 116),Z2332,Z2332⟩,⟨Z3471,Z7108,Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5198,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,Z5794,Z1485,Z1485⟩,⟨(R Z2608 u116 116),Z6644,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3696,Z7322,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4369 u32 32) u96 96),(R Z7741 u34 34),(R u65 Z65 65)⟩,⟨Z935,(R Z5414 u117 117),Z935,Z935⟩,⟨Z1888,Z6116,Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6855,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4833 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1124,Z5549,Z1124,Z1124⟩,⟨Z2131,Z6304,Z2131,Z2131⟩,⟨Z3319,Z6995,Z3319,Z3319⟩⟩,⟨⟨Z560,Z4956,Z560,Z560⟩,⟨Z1358,(R (R Z5659 u100 100) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6492,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z7147 u34 34),Z3545,Z3545⟩⟩,⟨⟨Z699,(R (R Z5237 u32 32) u96 96),Z699,Z699⟩,⟨Z1566,(R Z5859 u117 117),Z1566,Z1566⟩,⟨Z2656,Z6708,Z2656,Z2656⟩,⟨Z3753,Z7446,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4741,(R Z7770 u34 34),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1953,(R Z6164 u116 116),Z1953,Z1953⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,(R Z4855 u117 117),Z460,Z460⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2210 u44 44),Z6356,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3372,(R Z7025 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z589,(R (R Z4983 u32 32) u96 96),Z589,Z589⟩,⟨Z1390,(R (R Z5698 u100 100) u117 117),Z1390,Z1390⟩,⟨(R u79 Z2440 79),Z6542,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3583,Z7197,Z3583,Z3583⟩⟩,⟨⟨(R u79 Z754 79),Z5290,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1698 65),Z5980,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6738,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3793,Z7526,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z269,(R Z4780 u117 117),(R (R Z7806 u34 34) u116 116),Z269⟩,⟨Z1044,Z5480,Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z6204 u34 34),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6915 u116 116),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z487,Z4878,Z487,Z487⟩,⟨(R u121 Z1276 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2272 108),Z6400,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3425,Z7069,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z629 79),Z5021,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u84 Z1429 84),(R Z5749 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),(R Z6596 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7266 u34 34),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5347 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),(R Z6024 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2840,Z6769,Z2840,Z2840⟩,⟨Z3840,(R Z7595 u116 116),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7605 u34 34),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5353 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z6036,Z1770,Z1770⟩,⟨(R u120 Z2908 120),Z6784,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z293,(R Z4787 u100 100),Z7820,Z293⟩,⟨(R (R Z1070 u69 69) u87 87),Z5497,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z6222,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6926,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z492,Z4892,Z492,Z492⟩,⟨Z1288,(R (R Z5615 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6414,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3441,Z7076,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z638 79),Z5031,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1447,Z5762,Z1447,Z1447⟩,⟨(R u121 Z2547 121),(R Z6608 u34 34),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R Z7276 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4043,Z7691,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z903 84),Z5381,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,Z6090,Z1825,Z1825⟩,⟨(R u121 Z2951 121),(R Z6840 u34 34),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4813 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,(R Z5522 u100 100),Z1107,Z1107⟩,⟨(R u57 Z2100 57),Z6272,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3237 u61 61),Z6972,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u79 Z538 79),Z4943,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1331,(R (R Z5642 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2346,Z6460,Z2346,Z2346⟩,⟨Z3501,(R Z7129 u34 34),Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R Z5209 u32 32) u96 96),Z683,Z683⟩,⟨Z1498,(R Z5812 u117 117),Z1498,Z1498⟩,⟨Z2617,Z6656,Z2617,Z2617⟩,⟨Z3713,(R Z7362 u34 34),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4453 u32 32) u96 96) u117 117),Z7748,(R u65 Z70 65)⟩,⟨Z943,Z5423,Z943,Z943⟩,⟨(R (R Z1919 u69 69) u103 103),Z6128,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6861 u34 34) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4839 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),Z5561,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z6320 u34 34),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z576 108),Z4968,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1369,(R Z5666 u100 100),Z1369,Z1369⟩,⟨(R (R Z2423 u15 15) u48 48),Z6508,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3563,Z7155,Z3563,Z3563⟩⟩,⟨⟨Z704,(R (R (R Z5243 u32 32) u96 96) u117 117),Z704,Z704⟩,⟨(R u79 Z1591 79),Z5954,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2661 u116 116),Z6716,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3775,Z7456,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4747 u117 117),(R Z7780 u116 116),(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5444 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1963,Z6178,Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z6893 u34 34),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4862,Z473,Z473⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2217 108),Z6368,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3380,Z7044,Z3380,Z3380⟩⟩,⟨⟨Z599,(R (R Z4990 u32 32) u96 96),Z599,Z599⟩,⟨Z1397,Z5715,Z1397,Z1397⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6560,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3593,Z7232,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z5315 u100 100),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1706,Z5992,Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z6745,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3805,(R Z7550 u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R Z7621 u116 116),(R u1 Z13 1)⟩,⟨Z869,(R Z5362 u100 100),Z869,Z869⟩,⟨Z1782,Z6052,Z1782,Z1782⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6791 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4793,Z7834,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5505 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2030,Z6230,Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z6938 u34 34),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4897,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5620 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2295,Z6422,Z2295,Z2295⟩,⟨Z3447,Z7084,Z3447,Z3447⟩⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z5778,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z6620 u34 34),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3672,Z7284,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4203 u32 32) u96 96),(R Z7705 u34 34),(R u1 Z38 1)⟩,⟨Z908,(R Z5404 u117 117),Z908,Z908⟩,⟨(R (R Z1842 u34 34) u44 44),Z6100,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R u121 Z2955 121),Z6845,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4825,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1113,(R Z5530 u100 100),Z1113,Z1113⟩,⟨(R u121 Z2117 121),(R Z6288 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3259 u128 128),(R Z6980 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z548,(R Z4948 u117 117),Z548,Z548⟩,⟨Z1339,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1339,Z1339⟩,⟨(R u126 Z2382 126),Z6468,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,(R Z7135 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z689,Z5221,Z689,Z689⟩,⟨(R u126 Z1536 126),Z5830,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2632,Z6672,Z2632,Z2632⟩,⟨Z3719,Z7383,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4505 u100 100),Z7754,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z969 u67 67) u87 87),Z5430,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6138 u34 34),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),Z6871,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R (R Z4845 u100 100) u117 117),Z440,Z440⟩,⟨(R u7 Z1141 7),Z5575,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2175 108),Z6332,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3339,(R Z7010 u34 34),Z3339,Z3339⟩⟩,⟨⟨(R u108 Z581 108),(R Z4975 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1375,(R Z5672 u100 100),Z1375,Z1375⟩,⟨(R u112 Z2428 112),(R Z6526 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3569,(R Z7161 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5266,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5964,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2665,Z6724,Z2665,Z2665⟩,⟨Z3782,(R Z7472 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4772 u100 100),(R Z7789 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5456,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1971,Z6188,Z1971,Z1971⟩,⟨(R u121 Z3058 121),Z6898,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z479,Z4867,Z479,Z479⟩,⟨(R u57 Z1248 57),(R (R Z5598 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2223 108),Z6376,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3386,Z7048,Z3386,Z3386⟩⟩,⟨⟨Z618,Z5010,Z618,Z618⟩,⟨(R (R Z1415 u20 20) u32 32),Z5730,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6568,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3609,Z7252,Z3609,Z3609⟩⟩,⟨⟨(R u112 Z797 112),Z5338,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1755,Z6002,Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z6754,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3823,Z7578,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z7646,(R u1 Z17 1)⟩,⟨Z884,(R Z5369 u117 117),Z884,Z884⟩,⟨Z1791,Z6064,Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R Z6810 u34 34),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4798,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R (R Z5512 u32 32) u96 96),Z1082,Z1082⟩,⟨(R (R Z2055 u48 48) u56 56),Z6244,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3208 126),Z6943,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4924 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5626 u32 32) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6432,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,Z7092,Z3458,Z3458⟩⟩,⟨⟨Z663,(R Z5052 u117 117),Z663,Z663⟩,⟨Z1476,Z5788,Z1476,Z1476⟩,⟨Z2596,Z6632,Z2596,Z2596⟩,⟨Z3679,(R Z7299 u34 34),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4291,Z7734,(R u65 Z62 65)⟩,⟨Z928,Z5410,Z928,Z928⟩,⟨Z1876,Z6110,Z1876,Z1876⟩,⟨(R u121 Z2959 121),Z6849,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4829 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1119,(R Z5538 u117 117),Z1119,Z1119⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6990 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z554,(R (R Z4953 u32 32) u96 96),Z554,Z554⟩,⟨Z1347,(R Z5654 u100 100),Z1347,Z1347⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6484,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3530,Z7140,Z3530,Z3530⟩⟩,⟨⟨Z693,(R Z5231 u117 117),Z693,Z693⟩,⟨(R Z1547 u96 96),Z5855,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2651,Z6688,Z2651,Z2651⟩,⟨Z3737,Z7424,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4738 u32 32) u96 96),(R Z7766 u116 116),Z152⟩,⟨(R u84 Z1001 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6152,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z453,Z4851,Z453,Z453⟩,⟨(R u7 Z1148 7),(R Z5582 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6346,Z2189,Z2189⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩,⟨⟨Z586,(R (R Z4980 u32 32) u96 96),Z586,Z586⟩,⟨Z1387,(R Z5686 u100 100),Z1387,Z1387⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6536,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3575,Z7192,Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5276,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z6732,Z2680,Z2680⟩,⟨Z3787,Z7491,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z265,Z4776,(R Z7800 u34 34),Z265⟩,⟨Z1032,Z5473,Z1032,Z1032⟩,⟨Z1975,Z6198,Z1975,Z1975⟩,⟨Z3071,Z6907,Z3071,Z3071⟩⟩,⟨⟨Z484,(R Z4872 u117 117),Z484,Z484⟩,⟨(R u121 Z1270 121),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨Z3413,(R Z7060 u34 34),Z3413,Z3413⟩⟩,⟨⟨(R Z625 u15 15),(R Z5017 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1423,Z5742,Z1423,Z1423⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7262,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5343 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),Z6012,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2836,Z6759,Z2836,Z2836⟩,⟨Z3833,Z7591,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3999 u32 32) u96 96),(R Z7658 u116 116),(R u65 Z23 65)⟩,⟨Z897,Z5376,Z897,Z897⟩,⟨(R (R Z1815 u67 67) u100 100),Z6074,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4803,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5517 u32 32) u96 96) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3219 64),Z6956,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4937,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1320,(R (R Z5631 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2336,Z6446,Z2336,Z2336⟩,⟨Z3472,Z7111,Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5204 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,Z5795,Z1487,Z1487⟩,⟨(R Z2610 u116 116),(R Z6646 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3707,Z7337,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4371 u32 32) u96 96),(R Z7742 u34 34),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z5417,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z6856 u34 34),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4834 u32 32) u96 96) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1125,Z5551,Z1125,Z1125⟩,⟨Z2136,Z6308,Z2136,Z2136⟩,⟨Z3321,Z6996,Z3321,Z3321⟩⟩,⟨⟨Z563,Z4961,Z563,Z563⟩,⟨Z1363,(R Z5661 u100 100),Z1363,Z1363⟩,⟨Z2401,Z6494,Z2401,Z2401⟩,⟨Z3546,(R Z7149 u34 34),Z3546,Z3546⟩⟩,⟨⟨Z700,(R (R Z5238 u32 32) u96 96),Z700,Z700⟩,⟨(R (R Z1574 u15 15) u32 32),Z5862,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2657,(R Z6710 u116 116),Z2657,Z2657⟩,⟨Z3754,Z7447,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z163,Z4742,(R Z7771 u34 34),Z163⟩,⟨(R u84 Z1008 84),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,Z6168,Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z461,Z4857,Z461,Z461⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5588 u32 32) u96 96) u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2212 u44 44),Z6360,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,(R Z7034 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4985 u32 32) u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1391,(R Z5701 u100 100),Z1391,Z1391⟩,⟨(R u79 Z2443 79),Z6544,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3585,(R Z7200 u116 116),Z3585,Z3585⟩⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6739,Z2735,Z2735⟩,⟨Z3799,(R Z7529 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z270,Z4782,(R Z7809 u34 34),Z270⟩,⟨Z1046,Z5483,Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6208,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3107 108),Z6922,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z488,(R Z4879 u117 117),Z488,Z488⟩,⟨(R u121 Z1277 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6404,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3427,Z7072,Z3427,Z3427⟩⟩,⟨⟨Z631,Z5023,Z631,Z631⟩,⟨(R u84 Z1434 84),Z5752,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2524 57),Z6600,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3647,(R Z7267 u34 34),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z6026,Z1763,Z1763⟩,⟨(R Z2850 u56 56),(R Z6771 u34 34),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3854,Z7596,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R Z7607 u34 34),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5358 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z6040,Z1771,Z1771⟩,⟨(R u120 Z2914 120),Z6786,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4788,(R Z7821 u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5499 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1995 7),Z6224,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),Z6927,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,Z4893,Z493,Z493⟩,⟨Z1290,(R (R Z5616 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u108 Z2284 108),Z6416,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3443,Z7077,Z3443,Z3443⟩⟩,⟨⟨(R u79 Z641 79),Z5034,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z6610 u34 34),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,Z7277,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4071 u32 32) u96 96),Z7692,Z35⟩,⟨(R u84 Z904 84),Z5388,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,Z6092,Z1828,Z1828⟩,⟨(R u121 Z2952 121),Z6841,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4815,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5523 u100 100),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z6276,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3254,(R Z6974 u34 34),Z3254,Z3254⟩⟩,⟨⟨(R Z543 u67 67),Z4944,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1336,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1336,Z1336⟩,⟨Z2347,(R Z6462 u34 34),Z2347,Z2347⟩,⟨Z3503,Z7130,Z3503,Z3503⟩⟩,⟨⟨Z684,(R Z5210 u100 100),Z684,Z684⟩,⟨Z1499,Z5816,Z1499,Z1499⟩,⟨Z2619,Z6664,Z2619,Z2619⟩,⟨Z3715,(R Z7372 u34 34),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4455 u32 32) u96 96) u117 117),Z7749,(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5426,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6130,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6862 u34 34),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4841 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),(R Z5562 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z6324,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3328,(R Z7007 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z577,Z4971,Z577,Z577⟩,⟨Z1370,(R Z5667 u100 100),Z1370,Z1370⟩,⟨(R (R Z2425 u15 15) u48 48),Z6512,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3564,(R Z7156 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5245 u32 32) u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1592,Z5956,Z1592,Z1592⟩,⟨(R Z2662 u116 116),Z6721,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3776,(R (R Z7466 u34 34) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4749,Z7781,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5446 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1966,Z6180,Z1966,Z1966⟩,⟨(R u121 Z3055 121),Z6894,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z476,Z4863,Z476,Z476⟩,⟨Z1235,(R (R (R (R Z5594 u32 32) u96 96) u100 100) u117 117),Z1235,Z1235⟩,⟨(R u108 Z2219 108),(R Z6370 u34 34),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3382,(R Z7045 u34 34),Z3382,Z3382⟩⟩,⟨⟨Z605,(R Z4992 u100 100),Z605,Z605⟩,⟨Z1398,Z5716,Z1398,Z1398⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z6562 u116 116),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3594,Z7248,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z785 79),Z5317,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1743,Z5996,Z1743,Z1743⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6746 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3806,(R Z7564 u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7622,(R u1 Z14 1)⟩,⟨Z873,Z5363,Z873,Z873⟩,⟨Z1787,Z6056,Z1787,Z1787⟩,⟨(R (R u120 Z2928 120) u128 128),Z6799,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z298 u69 69),Z4794,(R Z7840 u116 116),(R Z298 u69 69)⟩,⟨Z1076,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1076,Z1076⟩,⟨(R Z2052 u48 48),Z6232,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3205 126),Z6939,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4899 u117 117),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2310,Z6424,Z2310,Z2310⟩,⟨Z3451,Z7086,Z3451,Z3451⟩⟩,⟨⟨Z653,Z5046,Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),Z5781,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6622 u34 34) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3674,(R Z7290 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R Z7707 u34 34),(R u1 Z40 1)⟩,⟨Z910,Z5406,Z910,Z910⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z6846 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4826 u32 32) u96 96) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,Z5532,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6292,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3260 u128 128),Z6982,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z549,Z4950,Z549,Z549⟩,⟨Z1340,(R (R (R Z5649 u32 32) u96 96) u117 117),Z1340,Z1340⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,(R Z7137 u34 34),Z3521,Z3521⟩⟩,⟨⟨Z690,(R (R Z5222 u32 32) u96 96),Z690,Z690⟩,⟨(R u126 Z1544 126),Z5831,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2634,Z6680,Z2634,Z2634⟩,⟨Z3722,Z7404,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R Z7757 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u57 Z3021 57),(R Z6872 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z443,(R Z4847 u100 100),Z443,Z443⟩,⟨(R u7 Z1143 7),Z5576,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2177 108),Z6340,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3351,(R Z7013 u34 34),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z582 108),Z4977,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1377,(R Z5682 u100 100),Z1377,Z1377⟩,⟨(R u112 Z2430 112),(R Z6528 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3570,Z7162,Z3570,Z3570⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5269,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1659,Z5968,Z1659,Z1659⟩,⟨Z2668,Z6725,Z2668,Z2668⟩,⟨Z3783,Z7476,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4773,(R Z7796 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5462,Z1023,Z1023⟩,⟨Z1972,Z6192,Z1972,Z1972⟩,⟨(R u121 Z3059 121),(R Z6899 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z480,Z4868,Z480,Z480⟩,⟨(R u57 Z1254 57),(R (R Z5599 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2224 108),Z6380,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3388,(R Z7051 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z620 u15 15),Z5013,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1418 u20 20),Z5731,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R u112 Z2504 112) u128 128),(R Z6570 u34 34),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3610,(R Z7255 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z811,(R (R (R Z5340 u32 32) u96 96) u100 100),Z811,Z811⟩,⟨Z1756,Z6004,Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6755,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,Z7588,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3983,(R Z7650 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z5371,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,Z6068,Z1805,Z1805⟩,⟨(R u57 Z2941 57),Z6812,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4799,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R (R Z5513 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6248,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u126 Z3209 126),Z6950,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z520 79),Z4928,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1316,(R (R Z5627 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2320 u46 46) u61 61),Z6440,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,Z7097,Z3469,Z3469⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5056,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1479,Z5791,Z1479,Z1479⟩,⟨Z2605,Z6634,Z2605,Z2605⟩,⟨Z3689,Z7300,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4299 u117 117),Z7736,(R u65 Z63 65)⟩,⟨Z930,Z5411,Z930,Z930⟩,⟨Z1879,Z6112,Z1879,Z1879⟩,⟨(R u121 Z2960 121),Z6851,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4830 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1121,Z5540,Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z6300,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z6993 u34 34),Z3317,Z3317⟩⟩,⟨⟨Z557,(R Z4954 u100 100),Z557,Z557⟩,⟨Z1349,(R Z5655 u100 100),Z1349,Z1349⟩,⟨(R u126 Z2391 126),(R Z6486 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,(R Z7143 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R (R Z5235 u32 32) u96 96) u100 100),Z695,Z695⟩,⟨Z1553,Z5856,Z1553,Z1553⟩,⟨Z2652,(R Z6702 u116 116),Z2652,Z2652⟩,⟨Z3738,Z7428,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z156,(R Z4739 u100 100),(R Z7768 u116 116),Z156⟩,⟨(R u84 Z1002 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6160,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3031 57),Z6886,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z456,Z4853,Z456,Z456⟩,⟨(R u7 Z1149 7),(R Z5583 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,Z6348,Z2202,Z2202⟩,⟨Z3357,(R Z7020 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4981 u32 32) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1388,(R Z5696 u100 100),Z1388,Z1388⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6538 u34 34),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3579,Z7193,Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5283,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1694 65),Z5976,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6733,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3789,(R Z7510 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z267,Z4778,(R (R Z7801 u34 34) u116 116),Z267⟩,⟨Z1038,Z5476,Z1038,Z1038⟩,⟨Z1976,Z6200,Z1976,Z1976⟩,⟨(R u64 Z3078 64),(R Z6909 u34 34),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z485,Z4874,Z485,Z485⟩,⟨(R u121 Z1271 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6394 u116 116),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3422,Z7061,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z626 79),Z5019,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1424,Z5745,Z1424,Z1424⟩,⟨(R u57 Z2515 57),Z6584,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,(R Z7263 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5344 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),Z6020,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2837,(R Z6762 u116 116),Z2837,Z2837⟩,⟨Z3835,Z7592,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R Z7660 u34 34),(R u65 Z31 65)⟩,⟨Z899,Z5377,Z899,Z899⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6076,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6831 u34 34),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4807,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R (R Z5519 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u57 Z2091 57),(R Z6262 u34 34),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z3220 64),(R Z6957 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z529,(R (R Z4939 u32 32) u96 96),Z529,Z529⟩,⟨Z1322,(R (R Z5638 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2342,Z6448,Z2342,Z2342⟩,⟨Z3473,Z7112,Z3473,Z3473⟩⟩,⟨⟨Z679,Z5206,Z679,Z679⟩,⟨Z1495,Z5805,Z1495,Z1495⟩,⟨Z2611,(R Z6648 u116 116),Z2611,Z2611⟩,⟨Z3708,Z7355,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4431 u32 32) u96 96),(R Z7743 u34 34),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R Z5418 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z6120,Z1894,Z1894⟩,⟨(R u121 Z2964 121),(R Z6857 u34 34),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4836 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1126,(R Z5555 u117 117),Z1126,Z1126⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z6312,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3322,Z6998,Z3322,Z3322⟩⟩,⟨⟨(R Z569 u44 44),Z4964,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1364,(R Z5662 u100 100),Z1364,Z1364⟩,⟨Z2413,Z6496,Z2413,Z2413⟩,⟨Z3547,(R (R Z7150 u34 34) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z701,(R (R Z5239 u32 32) u96 96),Z701,Z701⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5864 u117 117),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2658,(R Z6712 u116 116),Z2658,Z2658⟩,⟨Z3756,Z7448,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4743,(R Z7773 u34 34),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R (R Z5441 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R u121 Z3045 121),Z6890,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z467,Z4858,Z467,Z467⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z5589 u32 32) u96 96) u100 100),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2213 u44 44),Z6362,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,Z7038,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4986 u32 32) u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1392,(R (R Z5703 u100 100) u117 117),Z1392,Z1392⟩,⟨(R u79 Z2446 79),Z6548,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3586,(R Z7213 u116 116),Z3586,Z3586⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5305,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1701 65),Z5984,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6741,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3800,(R Z7531 u34 34),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z290,Z4783,(R (R Z7810 u34 34) u116 116),Z290⟩,⟨Z1047,(R Z5484 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6212,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6923,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z489,Z4881,Z489,Z489⟩,⟨(R u121 Z1279 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6408,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3428,Z7073,Z3428,Z3428⟩⟩,⟨⟨Z632,(R Z5025 u117 117),Z632,Z632⟩,⟨(R u84 Z1435 84),Z5755,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),(R Z6602 u34 34),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R (R Z7270 u34 34) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5350 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z6028,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2856 120),Z6773,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3858,Z7598,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7612,(R u1 Z7 1)⟩,⟨Z859,(R (R Z5359 u100 100) u117 117),Z859,Z859⟩,⟨Z1773,Z6044,Z1773,Z1773⟩,⟨(R u120 Z2920 120),Z6787,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4790,Z7822,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5502,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R Z6226 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),Z6936,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z503,(R Z4894 u117 117),Z503,Z503⟩,⟨Z1291,(R (R Z5617 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6418 u34 34),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3445,(R Z7080 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z644,Z5035,Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z5774,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R Z6612 u34 34),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z7280,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4197,(R Z7695 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z5395,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1837,(R Z6094 u116 116),Z1837,Z1837⟩,⟨(R u121 Z2953 121),Z6842,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4822 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1109,(R Z5524 u100 100),Z1109,Z1109⟩,⟨(R u121 Z2112 121),Z6284,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3255,Z6975,Z3255,Z3255⟩⟩,⟨⟨Z546,Z4946,Z546,Z546⟩,⟨Z1337,(R (R Z5645 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6464 u34 34),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3505,Z7131,Z3505,Z3505⟩⟩,⟨⟨Z686,Z5214,Z686,Z686⟩,⟨(R u126 Z1533 126),(R Z5824 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2620,(R Z6666 u116 116),Z2620,Z2620⟩,⟨Z3716,(R (R Z7375 u34 34) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4463 u32 32) u96 96),(R Z7752 u116 116),Z87⟩,⟨(R u84 Z947 84),(R Z5427 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6132,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3018,Z6863,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4843 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),Z5564,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2164 108),Z6328,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3333,Z7008,Z3333,Z3333⟩⟩,⟨⟨(R u108 Z579 108),Z4973,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1372,(R (R Z5668 u100 100) u117 117),Z1372,Z1372⟩,⟨(R (R Z2426 u15 15) u48 48),Z6522,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5246 u32 32) u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u79 Z1595 79),Z5960,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2663 u116 116),Z6722,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3778,Z7468,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4750,(R Z7785 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5449 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨(R u121 Z3056 121),Z6895,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z477,(R Z4864 u117 117),Z477,Z477⟩,⟨(R u57 Z1239 57),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2220 108),(R Z6372 u34 34),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3384,Z7046,Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z4997 u100 100),Z606,Z606⟩,⟨Z1404,Z5720,Z1404,Z1404⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z6564 u116 116),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3595,Z7250,Z3595,Z3595⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5325,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1744,(R Z5998 u34 34),Z1744,Z1744⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6749,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3808,Z7568,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R Z7641 u116 116),(R u1 Z15 1)⟩,⟨Z881,Z5367,Z881,Z881⟩,⟨Z1788,Z6060,Z1788,Z1788⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6808,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4795 u117 117),(R Z7842 u116 116),(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5510 u32 32) u96 96),Z1077,Z1077⟩,⟨(R Z2053 u56 56),Z6236,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),Z6940,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z517,(R Z4900 u117 117),Z517,Z517⟩,⟨(R Z1312 u58 58),(R (R Z5623 u32 32) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6428,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,(R Z7087 u34 34),Z3454,Z3454⟩⟩,⟨⟨Z654,Z5049,Z654,Z654⟩,⟨Z1474,(R Z5784 u117 117),Z1474,Z1474⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z6626 u34 34),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3675,Z7297,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4263 u32 32) u96 96),(R (R Z7710 u34 34) u116 116),(R u1 Z41 1)⟩,⟨Z915,Z5407,Z915,Z915⟩,⟨Z1873,Z6104,Z1873,Z1873⟩,⟨(R u121 Z2957 121),Z6847,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R Z4827 u32 32) u96 96),Z387,Z387⟩,⟨Z1116,Z5533,Z1116,Z1116⟩,⟨(R u121 Z2121 121),Z6294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3261 u128 128),Z6986,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z551,Z4951,Z551,Z551⟩,⟨Z1341,(R (R Z5652 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6474,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3524,Z7138,Z3524,Z3524⟩⟩,⟨⟨Z691,(R Z5223 u100 100),Z691,Z691⟩,⟨(R u126 Z1545 126),(R Z5833 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2635,(R Z6682 u116 116),Z2635,Z2635⟩,⟨Z3733,Z7413,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4539 u117 117),Z7760,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5432 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,Z6144,Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z6881 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,Z4849,Z450,Z450⟩,⟨(R u7 Z1145 7),(R Z5577 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R Z6342 u116 116),Z2180,Z2180⟩,⟨Z3352,(R (R Z7014 u34 34) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z583,Z4978,Z583,Z583⟩,⟨Z1381,(R (R Z5683 u100 100) u117 117),Z1381,Z1381⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6532,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3572,(R Z7170 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5273 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1672 1),Z5970,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z6726,Z2669,Z2669⟩,⟨Z3784,(R Z7477 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z247,Z4774,(R Z7797 u34 34),Z247⟩,⟨Z1025,Z5467,Z1025,Z1025⟩,⟨Z1973,Z6194,Z1973,Z1973⟩,⟨(R u121 Z3060 121),Z6900,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z482,Z4870,Z482,Z482⟩,⟨(R u121 Z1265 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2226,Z6382,Z2226,Z2226⟩,⟨Z3390,Z7058,Z3390,Z3390⟩⟩,⟨⟨(R Z621 u15 15),Z5015,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5739 u117 117),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2507,(R Z6572 u34 34),Z2507,Z2507⟩,⟨Z3611,(R Z7257 u34 34),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5341 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z6008,Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6757,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3825,(R Z7589 u34 34),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R Z7652 u34 34),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z5372,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z6070 u34 34),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2945 57),Z6820,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4800 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5515 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6951 u34 34),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z522,Z4932,Z522,Z522⟩,⟨Z1317,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1317,Z1317⟩,⟨Z2330,(R Z6442 u116 116),Z2330,Z2330⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5195 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1481,(R Z5792 u117 117),Z1481,Z1481⟩,⟨(R Z2607 u116 116),Z6636,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3691,Z7302,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4319 u32 32) u96 96),Z7738,(R u65 Z64 65)⟩,⟨Z932,(R Z5413 u117 117),Z932,Z932⟩,⟨Z1885,Z6114,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6854 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4832 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1123,Z5543,Z1123,Z1123⟩,⟨(R u121 Z2128 121),Z6302,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z6994,Z3318,Z3318⟩⟩,⟨⟨Z558,Z4955,Z558,Z558⟩,⟨Z1351,(R Z5658 u100 100),Z1351,Z1351⟩,⟨(R u126 Z2393 126),(R Z6488 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R Z7146 u34 34),Z3534,Z3534⟩⟩,⟨⟨Z696,(R (R Z5236 u32 32) u96 96),Z696,Z696⟩,⟨Z1564,(R Z5858 u117 117),Z1564,Z1564⟩,⟨Z2655,(R Z6704 u116 116),Z2655,Z2655⟩,⟨Z3739,Z7444,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z159,Z4740,(R Z7769 u34 34),Z159⟩,⟨(R u84 Z1004 84),(R (R Z5437 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1951,(R Z6162 u116 116),Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,Z4854,Z459,Z459⟩,⟨Z1182,Z5586,Z1182,Z1182⟩,⟨Z2207,Z6352,Z2207,Z2207⟩,⟨Z3359,Z7024,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4982 u32 32) u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1389,(R Z5697 u100 100),Z1389,Z1389⟩,⟨Z2439,(R Z6540 u34 34),Z2439,Z2439⟩,⟨Z3581,Z7195,Z3581,Z3581⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5284,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1695 65),Z5978,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6735,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3792,(R Z7520 u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z268,Z4779,(R Z7803 u34 34),Z268⟩,⟨Z1041,Z5479,Z1041,Z1041⟩,⟨(R u7 Z1981 7),(R Z6202 u34 34),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 Z3089 64),Z6911,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z486,Z4877,Z486,Z486⟩,⟨(R u121 Z1274 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2271 108),(R Z6396 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3424,Z7063,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z628 79),Z5020,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u84 Z1428 84),(R Z5748 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2516 57),Z6592,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3644,(R Z7265 u34 34),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5346 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),(R Z6022 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2839,Z6764,Z2839,Z2839⟩,⟨Z3837,Z7594,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,Z7667,(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z5378 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6080,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2949 121),Z6833,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4809 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1104,(R (R Z5520 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R Z6264 u34 34),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3221 64),Z6961,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4940 u100 100),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1326,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1326,Z1326⟩,⟨Z2344,Z6452,Z2344,Z2344⟩,⟨Z3498,Z7118,Z3498,Z3498⟩⟩,⟨⟨Z680,Z5207,Z680,Z680⟩,⟨Z1496,(R Z5807 u117 117),Z1496,Z1496⟩,⟨(R Z2612 u116 116),Z6650,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3710,Z7356,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4447 u32 32) u96 96),(R (R Z7746 u34 34) u116 116),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z5419 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1895,Z6124,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6858 u34 34),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4837 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1127,Z5557,Z1127,Z1127⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6316,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3323,(R Z6999 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z574,(R (R Z4966 u32 32) u96 96),Z574,Z574⟩,⟨Z1365,(R Z5663 u100 100),Z1365,Z1365⟩,⟨Z2415,Z6500,Z2415,Z2415⟩,⟨Z3548,Z7152,Z3548,Z3548⟩⟩,⟨⟨Z702,(R (R Z5241 u32 32) u96 96),Z702,Z702⟩,⟨(R (R Z1578 u15 15) u32 32),Z5868,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2659,Z6713,Z2659,Z2659⟩,⟨Z3757,(R Z7451 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4745,(R (R Z7774 u34 34) u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z5442 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1959,Z6174,Z1959,Z1959⟩,⟨(R u121 Z3046 121),Z6891,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z469,Z4859,Z469,Z469⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R Z2214 u44 44),Z6364,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3376,Z7040,Z3376,Z3376⟩⟩,⟨⟨(R u108 Z592 108),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1393,(R Z5707 u100 100),Z1393,Z1393⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6550,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3589,Z7217,Z3589,Z3589⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5312,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1703 65),Z5988,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6742,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3801,(R Z7537 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z291,Z4784,(R (R Z7815 u34 34) u116 116),Z291⟩,⟨Z1049,Z5486,Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6214,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6924 u34 34),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z490,Z4889,Z490,Z490⟩,⟨(R u121 Z1280 121),(R (R Z5612 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2278 108),Z6410,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3430,(R Z7074 u34 34),Z3430,Z3430⟩⟩,⟨⟨Z635,Z5027,Z635,Z635⟩,⟨(R u84 Z1440 84),(R Z5757 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),(R Z6604 u34 34),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7272,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5351 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6780,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3859,Z7602,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38149 ok38149)
