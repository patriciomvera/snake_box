import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s15491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130514567211335702) (lf 155653) (lf 155653)) (lf 12550840499) (lf 1603336999258325028) (lf 954848890426392604)) (node (node (lf 3288604689) (lf 1130534361507938372) (lf 3288604689) (lf 3288604689)) (lf 15235375299) (lf 2056427) (lf 963869283820683316)) (node (node (lf 5972893705) (lf 8781505956480817807402) (lf 5972893705) (lf 5972893705)) (lf 5302214727) (lf 3375413) (lf 918836586618650682)) (node (lf 12148056227) (lf 14564368537) (lf 7822194189957278826520) (lf 1144034160576069722))) (node (node (node (lf 4630585349) (lf 1130525562596212762) (lf 4630585349) (lf 4630585349)) (lf 4228309015) (lf 925773) (lf 837764095402262572)) (node (node (lf 46732801122309) (lf 5534689829625983565832) (lf 46732801122309) (lf 46732801122309)) (lf 14362927298) (lf 17249059040) (lf 8264979114614571089974)) (node (lf 15944730714125) (lf 14698586323) (lf 3178833) (lf 1053944574903140410)) (node (lf 11879620745) (lf 15101305037) (lf 819738702581776408) (lf 128650914381926))) (node (node (node (lf 1188959098322862084) (lf 1130507971080994852) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 991257) (lf 2081007) (lf 963864886311043116)) (node (node (lf 117110136283269) (lf 7674521151578461880332) (lf 117110136283269) (lf 117110136283269)) (lf 1663051) (lf 3178765) (lf 8265096208204882935862)) (node (lf 1564833) (lf 9002984002601856041108) (lf 3514795) (lf 112157703045196)) (node (lf 102266125508770) (lf 123710025195735) (lf 963853890657894424) (lf 1130514566271811592))) (node (node (node (lf 112711552835717) (lf 1130517867088445482) (lf 112711552835717) (lf 112711552835717)) (lf 139650796044470) (lf 2007221) (lf 94566053969964)) (node (node (lf 963870386017198226) (lf 7453367393773962166294) (lf 963870386017198226) (lf 963870386017198226)) (lf 1679437) (lf 3244315) (lf 1053942375477182518)) (node (lf 15100813469) (lf 53332287348821) (lf 3416479) (lf 1144030862041186388)) (node (lf 3288719403) (lf 123710025179297) (lf 774704904525938716) (lf 1130534357749841932)))) (node (node (node (node (lf 548883) (lf 1130534358420930582) (lf 548883) (lf 548883)) (lf 12282388643) (lf 7449960491) (lf 1008892085149630492)) (node (node (lf 1543675923) (lf 1130534361642156102) (lf 1543675923) (lf 1543675923)) (lf 13758931139) (lf 2056413) (lf 1008905280094470196)) (node (node (lf 972865490711117960) (lf 7969885257028256448574) (lf 972865490711117960) (lf 972865490711117960)) (lf 7449731143) (lf 3391803) (lf 9371909862027747311674)) (node (lf 1368103) (lf 1558297154224275530) (lf 774702705502683160) (lf 119854821408858))) (node (node (node (lf 9463472261) (lf 1130496975696117792) (lf 9463472261) (lf 9463472261)) (lf 855784546461073558) (lf 630829) (lf 918828889500385324)) (node (node (lf 99516339626131) (lf 7969669054559328321544) (lf 99516339626131) (lf 99516339626131)) (lf 14027382921) (lf 3219847) (lf 837769593765707830)) (node (lf 1279039888305586188) (lf 14430134467) (lf 3490133) (lf 954875277900152908)) (node (lf 96768164659336) (lf 14832738461) (lf 837753101628162072) (lf 1144042956669255786))) (node (node (node (lf 1122437) (lf 1130500274633703462) (lf 1122437) (lf 1122437)) (lf 1126004372998078634) (lf 2056437) (lf 981879284283686956)) (node (node (lf 1237015) (lf 8191210129628363997196) (lf 1237015) (lf 1237015)) (lf 58829979607107) (lf 3293453) (lf 9371900852629469298742)) (node (lf 1826971) (lf 52232775720983) (lf 3391859) (lf 112158240014412)) (node (lf 128655344099490) (lf 17114587351) (lf 1008889886126374936) (lf 1130534357481406472))) (node (node (node (lf 112161729912964) (lf 1130507971886301232) (lf 112161729912964) (lf 112161729912964)) (lf 401441) (lf 8121147447) (lf 8633895980591412068404)) (node (node (lf 18143619768329) (lf 7010483408616565243930) (lf 18143619768329) (lf 18143619768329)) (lf 44535388872717) (lf 3440925) (lf 1053942375477198902)) (node (lf 1335331) (lf 53332287348761) (lf 3441023) (lf 1008923971792142422)) (node (lf 3154468903) (lf 141302345441441) (lf 6863008536317934354460) (lf 1130494775867523092)))) (node (node (node (node (lf 1335443) (lf 1130496975293464602) (lf 1335443) (lf 1335443)) (lf 1387137825643986964) (lf 1126030764498763946) (lf 85769960947740)) (node (node (lf 12013707411) (lf 1130534361910591562) (lf 12013707411) (lf 12013707411)) (lf 13758931077) (lf 1720444884563640414) (lf 98964100382772)) (node (node (lf 10404368996933625331722) (lf 8781587032269226901566) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 12396644407632502292496) (lf 3178821) (lf 9371927876426256826426)) (node (lf 12282290339) (lf 9224371956933029675210) (lf 810731502521712664) (lf 123153356292192))) (node (node (node (lf 13221666949) (lf 1130512368859136032) (lf 13221666949) (lf 13221666949)) (lf 1107989974220062870) (lf 62129856929871) (lf 954857685714108460)) (node (node (lf 99516339658901) (lf 8191210127429340741640) (lf 99516339658901) (lf 99516339658901)) (lf 14027366537) (lf 3293443) (lf 918834386253217846)) (node (lf 121506572181645) (lf 46734814781461) (lf 3440987) (lf 981896875664425036)) (node (lf 58827831877675) (lf 53332690034767) (lf 7896161310237346398232) (lf 1130488177992351752))) (node (node (node (lf 352267) (lf 1130514568285077542) (lf 352267) (lf 352267)) (lf 4228341815) (lf 2023603) (lf 94564845912108)) (node (node (lf 10256777044238889312262) (lf 7010483405318030360596) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 99740291233317385788735498) (lf 3260687) (lf 9371909859828724056118)) (node (lf 999903581619568790) (lf 135804653084887) (lf 3252619) (lf 963886875201421396)) (node (lf 97318390292645) (lf 53332690018337) (lf 9371954879332323426328) (lf 1130493675819008012))) (node (node (node (lf 9961593105863934033926) (lf 1130534360165761072) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 5033746499) (lf 7986798679) (lf 918833287546896436)) (node (node (lf 48929945346057) (lf 8191210140623480274976) (lf 48929945346057) (lf 48929945346057)) (lf 990906280989769924) (lf 3277089) (lf 9371999931821271629878)) (node (lf 11208532131) (lf 66526426865689) (lf 1053944574500093959) (lf 1144031961552814166)) (node (lf 7449468967) (lf 9445746396616225063072) (lf 819740900933943324) (lf 1130488178931875862)))) (node (node (node (node (lf 1089541) (lf 1130512368456482842) (lf 1089541) (lf 1089541)) (lf 1098977826827436180) (lf 876645) (lf 819749696892747820)) (node (node (lf 1220629) (lf 1130534363252768862) (lf 1220629) (lf 1220629)) (lf 12027664488512300269574) (lf 9445881521099734106334) (lf 7527109351664846848054)) (node (lf 981886983818403986) (lf 5839167571) (lf 3293511) (lf 1144016568390025274)) (node (lf 1368229) (lf 15101305051) (lf 7896026202248525037592) (lf 128650914381924))) (node (node (node (lf 581639) (lf 1130525562998865952) (lf 581639) (lf 581639)) (lf 991287) (lf 69826438324303) (lf 8265105209906579554348)) (node (node (lf 117110136316053) (lf 7674755336560062316552) (lf 117110136316053) (lf 117110136316053)) (lf 14564335753) (lf 3211529) (lf 918834387595395126)) (node (lf 990878240020267148) (lf 1531270608053633044) (lf 3318163) (lf 9371927886321861476428)) (node (lf 90068884532267570048622602) (lf 69825364451415) (lf 954846691940007960) (lf 1130496974085505032))) (node (node (node (lf 81000833945388945089052676) (lf 1130500274902138922) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 8523341879) (lf 1859763) (lf 1144008871808630828)) (node (node (lf 14429659287) (lf 7969741119849947774998) (lf 14429659287) (lf 14429659287)) (lf 129207314768067) (lf 3277079) (lf 981884781841825846)) (node (lf 6509830173) (lf 9076770979996205891734) (lf 3449251) (lf 1008922872280514644)) (node (lf 96768634470564) (lf 1585320401054597152) (lf 83570937692184) (lf 1130507969470382092))) (node (node (node (lf 5435957261) (lf 1130517868430622782) (lf 5435957261) (lf 5435957261)) (lf 15235326147) (lf 16577650871) (lf 954862084565925940)) (node (node (lf 1677893641) (lf 8781505953182282924068) (lf 1677893641) (lf 1677893641)) (lf 990906280989720716) (lf 3309863) (lf 8043699252721969889338)) (node (lf 15235113123) (lf 15101272279) (lf 6346382606463792283672) (lf 9371954915616207143002)) (node (lf 1466419) (lf 15772442819) (lf 9371783744745506291740) (lf 1130496975025029142))))) (node (node (node (node (node (lf 286725) (lf 1130517865746268182) (lf 286725) (lf 286725)) (lf 12148170915) (lf 61029808136231) (lf 963856088875843612)) (node (node (lf 5436088337) (lf 1130514570432561222) (lf 5436088337) (lf 5436088337)) (lf 8338874188302428700867) (lf 2056411) (lf 981883681524891700)) (node (node (lf 720660063086346376) (lf 7969876249829001691198) (lf 720660063086346376) (lf 720660063086346376)) (lf 6375989323) (lf 3391797) (lf 9371864826031473524794)) (node (lf 12148121765) (lf 15101272217) (lf 7895981166252251250712) (lf 1053962166686498906))) (node (node (node (lf 2483134469) (lf 1130534358689366042) (lf 2483134469) (lf 2483134469)) (lf 3691307031) (lf 925741) (lf 837764096207568940)) (node (node (lf 86321931657363) (lf 5903624711100845686792) (lf 86321931657363) (lf 86321931657363)) (lf 14564253893) (lf 3162371) (lf 837769592960401462)) (node (lf 18143888187405) (lf 14295916739) (lf 3375445) (lf 9371999934020294885434)) (node (lf 1450149) (lf 15101304989) (lf 819738703118647320) (lf 8053981286))) (node (node (node (lf 1188963496369373188) (lf 1130525563267301412) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 34638576050203) (lf 17047609578) (lf 9371909854331165917228)) (node (node (lf 7822122132367603810436) (lf 7010456379322219577356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 50032947060803) (lf 3195149) (lf 954863183272247350)) (node (lf 1826977) (lf 9003002017000365523092) (lf 3391845) (lf 112158239916108)) (node (lf 128654404575394) (lf 15101321431) (lf 963853891194765336) (lf 1130517864806744072))) (node (node (node (lf 112711552966797) (lf 1130522265135022122) (lf 112711552966797) (lf 112711552966797)) (lf 516145) (lf 8523817079) (lf 1144008871808729132)) (node (node (lf 1253401) (lf 7674728322658879438870) (lf 1253401) (lf 1253401)) (lf 44535388921925) (lf 3277083) (lf 100063075139638)) (node (lf 15100813465) (lf 66526426882133) (lf 3359103) (lf 116556286525524)) (node (lf 3288719399) (lf 141302345490641) (lf 774704905331245084) (lf 1130485979774369812)))) (node (node (node (node (lf 548899) (lf 1130491477735243802) (lf 548899) (lf 548899)) (lf 12282388627) (lf 61030076604459) (lf 85769423978524)) (node (node (lf 1812127763) (lf 1130517869235929162) (lf 1812127763) (lf 1812127763)) (lf 14295802051) (lf 2105565) (lf 98962892423220)) (node (node (lf 1269787) (lf 8781541996272953114686) (lf 1269787) (lf 1269787)) (lf 7449862223) (lf 3506491) (lf 8265123232001670463546)) (node (lf 10846928735012479320070) (lf 1558297154224275482) (lf 774702706307989528) (lf 123152819322976))) (node (node (node (lf 10000375941) (lf 1130500274231050272) (lf 10000375941) (lf 10000375941)) (lf 1107989974220161190) (lf 1957999) (lf 918828890037256236)) (node (node (lf 117108525670547) (lf 7010483398720960593928) (lf 117108525670547) (lf 117108525670547)) (lf 1777863) (lf 3227907) (lf 837769594302578742)) (node (lf 88521223397525) (lf 14430134419) (lf 3539285) (lf 954875279242330188)) (node (lf 1400875) (lf 8265136760400524181660) (lf 9371783742546483036184) (lf 139646433427568))) (node (node (node (lf 1253513) (lf 1130507971215212582) (lf 1253513) (lf 1253513)) (lf 1126004372998078618) (lf 2056439) (lf 1008900881242652716)) (node (node (lf 47832447000599) (lf 5903633724897170210836) (lf 47832447000599) (lf 47832447000599)) (lf 99739700883462732043010058) (lf 3162383) (lf 8265105215404137693238)) (node (lf 1564823) (lf 52232641372183) (lf 3424627) (lf 1144026463994773580)) (node (lf 1417261) (lf 1144037465621479638) (lf 1008889886260592664) (lf 1130485979237498892))) (node (node (node (lf 139271) (lf 1130512369932877872) (lf 139271) (lf 139271)) (lf 1597507) (lf 8523800679) (lf 819754095744565300)) (node (node (lf 2214797335) (lf 8781505947684724785178) (lf 2214797335) (lf 2214797335)) (lf 114912724082829) (lf 3522845) (lf 1144014369366786102)) (node (lf 2617548835) (lf 66526426882073) (lf 3506559) (lf 1008923972329013334)) (node (lf 4228243499) (lf 8302034753247350751392) (lf 7527091322972686172188) (lf 1130507970007253012)))) (node (node (node (node (lf 1597587) (lf 1130500273828397082) (lf 1597587) (lf 1597587)) (lf 99517816152213) (lf 1126030764498567338) (lf 810742497637990444)) (node (node (lf 14161191059) (lf 1130525566220091472) (lf 14161191059) (lf 14161191059)) (lf 14295801989) (lf 1720444884563640382) (lf 1144013269855141940)) (node (node (lf 10404369013426366930954) (lf 8191327250706466537534) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 15101206733) (lf 3227973) (lf 9371954898024021098554)) (node (lf 12215181474) (lf 9224371956933029675162) (lf 810731503327019032) (lf 7517028452))) (node (node (node (lf 73735) (lf 1130514567882424352) (lf 73735) (lf 73735)) (lf 9076653868811560468630) (lf 62129856929839) (lf 954857686519414828)) (node (node (lf 117108525703317) (lf 8781505937789120135176) (lf 117108525703317) (lf 117108525703317)) (lf 1777861) (lf 3318163) (lf 918834386387435574)) (node (lf 720662262378037388) (lf 48933972254741) (lf 3490139) (lf 981896875798642764)) (node (lf 58827831894059) (lf 69825498701915) (lf 8265096191712208519192) (lf 1130491476527284232))) (node (node (node (lf 614411) (lf 1130517866820010022) (lf 614411) (lf 614411)) (lf 4228341807) (lf 2056403) (lf 1053936877919043628)) (node (node (lf 10256777044238822162438) (lf 8781505944386189901844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 120410282221763) (lf 3293455) (lf 8265123229802647207990)) (node (lf 1318945) (lf 9076798002144061571270) (lf 3375481) (lf 963886876006727764)) (node (lf 97318390292621) (lf 53332689952801) (lf 83570400722968) (lf 1130494775330652172))) (node (node (node (lf 1140957193) (lf 1130511271360757822) (lf 1140957193) (lf 1140957193)) (lf 13356277955) (lf 7986798647) (lf 7896161325630509187124)) (node (node (lf 5972893719) (lf 8781505950983259668512) (lf 5972893719) (lf 5972893719)) (lf 936861435992506508) (lf 3195173) (lf 100063612108854)) (node (lf 11476967587) (lf 66526963769369) (lf 1008923970718318603) (lf 117655261200470)) (node (lf 7449600047) (lf 6913040483) (lf 8633895967397272535068) (lf 1130491477466808342)))) (node (node (node (node (lf 872488965) (lf 1130514567479771162) (lf 872488965) (lf 872488965)) (lf 134152566636692) (lf 876621) (lf 819749697698054188)) (node (node (lf 46732801122323) (lf 7231754255613330292744) (lf 46732801122323) (lf 46732801122323)) (lf 12027736546106338197510) (lf 9445881521099733975230) (lf 7822257256844736544822)) (node (lf 1286173) (lf 6107603027) (lf 3195211) (lf 1053944574500454458)) (node (lf 11879637129) (lf 14832853205) (lf 8043600154838469885976) (lf 8053981284))) (node (node (node (lf 1122313) (lf 1130534359092019232) (lf 1122313) (lf 1122313)) (lf 8120623129) (lf 17047609578) (lf 963864884968865836)) (node (node (lf 99516339626117) (lf 7010429357724455305228) (lf 99516339626117) (lf 99516339626117)) (lf 1712265) (lf 3227913) (lf 9371864823832450269238)) (node (lf 990879889489035404) (lf 121510599237781) (lf 3408225) (lf 1008918473428697164)) (node (lf 90068884532267569981440010) (lf 12913153249393756520526) (lf 9371900836136794882072) (lf 1130500272620437512))) (node (node (node (lf 81000834017446539126980612) (lf 1130507971483648042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 69823216705591) (lf 1728691) (lf 94565517017132)) (node (node (lf 118209782161559) (lf 7969849206241004863510) (lf 118209782161559) (lf 118209782161559)) (lf 119860459299010) (lf 3293463) (lf 9371927874227233570870)) (node (lf 6509830169) (lf 9076798002144061472918) (lf 3506553) (lf 1008922872817385556)) (node (lf 96768634470540) (lf 123710025212113) (lf 1143997876692516888) (lf 1130512367516958732))) (node (node (node (lf 2214731785) (lf 1130522266477199422) (lf 2214731785) (lf 2214731785)) (lf 13624729795) (lf 139654554370230) (lf 8265105214304626065460)) (node (node (lf 2214797321) (lf 7674701309857208188966) (lf 2214797321) (lf 2214797321)) (lf 5436465227) (lf 3195179) (lf 918836585410691130)) (node (lf 8338730055520019054755) (lf 123709622509721) (lf 702645111464624152) (lf 119853613351002)) (node (lf 3959857203) (lf 15772442787) (lf 918820093944234012) (lf 1130500273559961622))))) (node (node (node (node (node (lf 286731) (lf 1130522263792844822) (lf 286731) (lf 286731)) (lf 12148170899) (lf 1925227) (lf 981870487519576092)) (node (node (lf 5436219409) (lf 1130517868967493702) (lf 5436219409) (lf 5436219409)) (lf 1613893) (lf 2056379) (lf 981883682330198068)) (node (node (lf 972861642219094152) (lf 8781532989073698357310) (lf 972861642219094152) (lf 972861642219094152)) (lf 7449731147) (lf 3522869) (lf 9371900854828492554298)) (node (lf 11611185285) (lf 1008925627905638552) (lf 8043555118842196099096) (lf 1144034160576086106))) (node (node (node (lf 4630683653) (lf 1130493677161185312) (lf 4630683653) (lf 4630683653)) (lf 34638307581975) (lf 827469) (lf 9371783753541599313964)) (node (node (lf 99516071190675) (lf 5903633718300100444168) (lf 99516071190675) (lf 99516071190675)) (lf 14564335815) (lf 3187075) (lf 837769593094619190)) (node (lf 1279039888305635348) (lf 14295916691) (lf 3391829) (lf 102262635364410)) (node (lf 1351817) (lf 14832804045) (lf 9371765728147973521432) (lf 139646433427558))) (node (node (node (lf 1188963496839159814) (lf 1130534359360454692) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 1414164371814629402) (lf 679987) (lf 981879283478380588)) (node (node (lf 7822230220957683957892) (lf 6493974566855176880140) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 58829979623499) (lf 3244301) (lf 954863183406465078)) (node (lf 1269911) (lf 9003002018649834291348) (lf 3285391) (lf 1144026463994691660)) (node (lf 128655344107691) (lf 17114603743) (lf 8634058094784834912280) (lf 1130522262853320712))) (node (node (node (lf 94568470126724) (lf 1130525563669954602) (lf 94568470126724) (lf 94568470126724)) (lf 516129) (lf 8121147495) (lf 1144008871808794668)) (node (node (lf 13745439023113) (lf 7674755344256643710998) (lf 13745439023113) (lf 13745439023113)) (lf 44535388921869) (lf 3375389) (lf 100063612010550)) (node (lf 123705863938201) (lf 48934106603545) (lf 3383707) (lf 8634058128869695373398)) (node (lf 4228259887) (lf 123709890961569) (lf 810733701544968220) (lf 1130491477332590612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130493676758532122) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1482805) (lf 131407411765419) (lf 85769960849436)) (node (node (lf 10134659219) (lf 1130522267282505802) (lf 10134659219) (lf 10134659219)) (lf 117111747289283) (lf 140754267570396) (lf 1053941275965554740)) (node (node (lf 50031738724379) (lf 7969930293024530235454) (lf 50031738724379) (lf 50031738724379)) (lf 1712209) (lf 3522875) (lf 981886980059775034)) (node (lf 10847144907794593103878) (lf 1558295504352788506) (lf 774702706844860440) (lf 123153356193888))) (node (node (node (lf 11074117765) (lf 1130507970812559392) (lf 11074117765) (lf 11074117765)) (lf 1107989974220161174) (lf 62129856929895) (lf 7896161321232462676012)) (node (node (lf 117110136283283) (lf 7969714090555602108424) (lf 117110136283283) (lf 117110136283283)) (lf 14564253833) (lf 3252619) (lf 9371783759039157452854)) (node (lf 86322065875085) (lf 14698569923) (lf 3490135) (lf 963882477154910284)) (node (lf 32438747504683) (lf 1826911) (lf 918817893578801176) (lf 1130480481410842632))) (node (node (node (lf 106507) (lf 1130511269750145062) (lf 106507) (lf 106507)) (lf 1126002723126591642) (lf 2023651) (lf 1008900882047959084)) (node (node (lf 10256632912558071889926) (lf 7010456383720266088468) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 99740291179273090748661770) (lf 3211535) (lf 963870382661222454)) (node (lf 1826967) (lf 103367511432038939215151126) (lf 3506547) (lf 1144026463994839116)) (node (lf 26941055131685) (lf 1843297) (lf 1008889886931681304) (lf 1130488178260787212))) (node (node (node (lf 385041) (lf 1130514568956166192) (lf 385041) (lf 385041)) (lf 4765294659) (lf 8523800663) (lf 8633913994989921583156)) (node (node (lf 48930482233367) (lf 7674701306558673305632) (lf 48930482233367) (lf 48930482233367)) (lf 112713566560397) (lf 3178785) (lf 1053942375879884854)) (node (lf 2885984291) (lf 66526963769429) (lf 981879282806915079) (lf 117655261184086)) (node (lf 7449468971) (lf 9445746397716005126304) (lf 8043600157037493141532) (lf 1130525562193559572)))) (node (node (node (node (lf 1597603) (lf 1130507970409906202) (lf 1597603) (lf 1597603)) (lf 134152566751396) (lf 1126029114627145898) (lf 810742498443296812)) (node (node (lf 12013756563) (lf 1130534362313244752) (lf 12013756563) (lf 12013756563)) (lf 117111747289221) (lf 1720444884563509310) (lf 1053941276368257076)) (node (node (lf 10404369013426299748362) (lf 8781623061066245931070) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 15034097868) (lf 3211591) (lf 102262098395194)) (node (lf 11879637157) (lf 9224362949183415074970) (lf 6863008534118911098904) (lf 8053899364))) (node (node (node (lf 188423) (lf 1130517866417356832) (lf 188423) (lf 188423)) (lf 450613) (lf 69826572574823) (lf 954857687056285740)) (node (node (lf 99516071190661) (lf 7453367386077380771848) (lf 99516071190661) (lf 99516071190661)) (lf 1613961) (lf 3449251) (lf 8633995060882726027318)) (node (lf 990879889489084564) (lf 1531272257522516036) (lf 3211615) (lf 981896876469731404)) (node (lf 90067113590792198824411146) (lf 69825498701911) (lf 954846690597830680) (lf 1130493675550572552))) (node (node (node (lf 1155085) (lf 1130525563401519142) (lf 1155085) (lf 1155085)) (lf 8523341883) (lf 2056371) (lf 94565517000748)) (node (node (lf 100615582834835) (lf 7010483406417541988374) (lf 100615582834835) (lf 100615582834835)) (lf 129206375243971) (lf 3162391) (lf 981884781036519478)) (node (lf 2214830105) (lf 8191327264458147414166) (lf 3408249) (lf 963886876543598676)) (node (lf 95119232770189) (lf 53332287299617) (lf 83570937593880) (lf 1130496974353940492))) (node (node (node (lf 2214731789) (lf 1130512370872401982) (lf 2214731789) (lf 2214731789)) (lf 13624713411) (lf 17114783959) (lf 8265096207105371308084)) (node (node (lf 18143619751945) (lf 7674701308757696561188) (lf 18143619751945) (lf 18143619751945)) (lf 990906280989769868) (lf 3227943) (lf 1144014369366868022)) (node (lf 11476983971) (lf 14564384981) (lf 8053882887) (lf 1144031961552830550)) (node (lf 1450033) (lf 6913024067) (lf 819740902141902876) (lf 1130493676490096662)))) (node (node (node (node (lf 1409359877) (lf 1130517866014703642) (lf 1409359877) (lf 1409359877)) (lf 1499191) (lf 876589) (lf 9371765739143089799212)) (node (node (lf 46731190542357) (lf 7453115184498247565320) (lf 46731190542357) (lf 46731190542357)) (lf 98531217821735768159698950) (lf 9408965512754617893054) (lf 7896044233139708969014)) (node (lf 18143888236565) (lf 6107619411) (lf 3244363) (lf 102262098411578)) (node (lf 1450151) (lf 14832853197) (lf 8264961083723387158552) (lf 139646433362020))) (node (node (node (lf 9739988966106397196292) (lf 1130494776941264932) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 434201) (lf 1958122) (lf 963864885103083564)) (node (node (lf 117108525670533) (lf 7231799293808627335180) (lf 117108525670533) (lf 117108525670533)) (lf 1777801) (lf 3260681) (lf 7896161326730020814902)) (node (lf 1319067) (lf 9003002018649834406084) (lf 3440993) (lf 1008918474234003532)) (node (lf 129204227498147) (lf 12913288357932669026382) (lf 8265105198911463276568) (lf 1130507969201946632))) (node (node (node (lf 95118293049477) (lf 1130512369530224682) (lf 95118293049477) (lf 95118293049477)) (lf 140200551866551) (lf 9224480056518695862450) (lf 1053936878321745964)) (node (node (lf 118209782145171) (lf 8191210135125922136086) (lf 118209782145171) (lf 118209782145171)) (lf 128657491853515) (lf 3162395) (lf 1008906380142968886)) (node (lf 10625756950164750401552) (lf 9076798001593970114710) (lf 3187075) (lf 116555749556308)) (node (lf 95119165653132) (lf 123710025179345) (lf 7895981168451274506268) (lf 1130514566540247052))) (node (node (node (lf 3288473609) (lf 1130525565012131902) (lf 3288473609) (lf 3288473609)) (lf 15235342531) (lf 206716307161176) (lf 963869283015376948)) (node (node (lf 48930482233353) (lf 7969849215037097885734) (lf 48930482233353) (lf 48930482233353)) (lf 5436465223) (lf 3309867) (lf 8633995063081749282874)) (node (lf 10773132750418740527108) (lf 14564384921) (lf 6715389545532692463640) (lf 119854284439642)) (node (lf 3959873587) (lf 128658095751330) (lf 9371864809538799108124) (lf 1130507970141470742))))) (node (node (node (node (node (lf 286739) (lf 1130525562327777302) (lf 286739) (lf 286739)) (lf 12550856883) (lf 7449960523) (lf 9371927859933582409756)) (node (node (lf 1204243) (lf 1130525565549002822) (lf 1204243) (lf 1204243)) (lf 11953940561512599404548) (lf 2105595) (lf 1008905279289163828)) (node (node (lf 972865490711134344) (lf 7674737351848366751806) (lf 972865490711134344) (lf 972865490711134344)) (lf 6375989319) (lf 3359035) (lf 8043744288718243676218)) (node (lf 12148056197) (lf 52232909840411) (lf 8264916047727113371672) (lf 9371999951612480929882))) (node (node (node (lf 4630814725) (lf 1130494776672829472) (lf 4630814725) (lf 4630814725)) (lf 105015642742935) (lf 827437) (lf 918828888695078956)) (node (node (lf 117108257235091) (lf 7010438362724686807048) (lf 117108257235091) (lf 117108257235091)) (lf 1712327) (lf 3195139) (lf 8633913996089433210934)) (node (lf 1279039888305635340) (lf 14698602707) (lf 3424597) (lf 1144016568390189114)) (node (lf 1450121) (lf 14832803997) (lf 837753100285984792) (lf 128650914431082))) (node (node (node (lf 10268778629) (lf 1130496976098770982) (lf 10268778629) (lf 10268778629)) (lf 1414162721943142426) (lf 1666396739890462770) (lf 8634058105779951190060)) (node (node (lf 7822230220957885309060) (lf 7010483400919983849484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 58829979639883) (lf 3260685) (lf 954863184614424630)) (node (lf 1564827) (lf 1761367) (lf 3359091) (lf 1053954471044661324)) (node (lf 1053944578930204834) (lf 17114587355) (lf 981868289167409176) (lf 1130525561388253192))) (node (node (node (lf 112160656171140) (lf 1130534359763107882) (lf 112160656171140) (lf 112160656171140)) (lf 4228259873) (lf 8121147479) (lf 819754094939258932)) (node (node (lf 1677910037) (lf 6493974574551758274586) (lf 1677910037) (lf 1677910037)) (lf 42336231399437) (lf 3391773) (lf 1144014369366769718)) (node (lf 123156108116120) (lf 66526963769431) (lf 3408255) (lf 9371927891819419615318)) (node (lf 7449485359) (lf 123709622460577) (lf 810733702350274588) (lf 1130493676355878932)))) (node (node (node (node (lf 1597573) (lf 1130494776270176282) (lf 1597573) (lf 1597573)) (lf 3557187605) (lf 1126030764498763978) (lf 1144000075715624988)) (node (node (lf 10403094675) (lf 1130525565817438282) (lf 10403094675) (lf 10403094675)) (lf 14295867589) (lf 69826438225983) (lf 98963563511860)) (node (node (lf 10404224881745549475850) (lf 8191291221909447508030) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 62128917192781) (lf 3547567) (lf 8634058113476532584506)) (node (lf 10847144912193109417990) (lf 122610245001371) (lf 9371720692151699734552) (lf 1144037459110969440))) (node (node (node (lf 11074183301) (lf 1130511269347491872) (lf 11074183301) (lf 11074183301)) (lf 1107986125593821334) (lf 69826572574827) (lf 8265096202707324796972)) (node (node (lf 86321931657349) (lf 7969849198544423469064) (lf 86321931657349) (lf 86321931657349)) (lf 1630345) (lf 3285391) (lf 8043699250522946633782)) (node (lf 88521223348365) (lf 14698569875) (lf 3391835) (lf 9371909871923351961676)) (node (lf 58827026571307) (lf 53332690034775) (lf 918817894384107544) (lf 1130485978969063432))) (node (node (node (lf 221195) (lf 1130512369261789222) (lf 221195) (lf 221195)) (lf 1564735) (lf 2023635) (lf 1008900882584829996)) (node (node (lf 10256777027746147745798) (lf 6493974571253223391252) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 99740291233317385855918090) (lf 3244303) (lf 963870383869182006)) (node (lf 1827007) (lf 122610110881991) (lf 3539315) (lf 8265105231896812109908)) (node (lf 3288703019) (lf 53332690018385) (lf 1008889887468552216) (lf 1130491476795719692))) (node (node (node (lf 385035) (lf 1130525564072607792) (lf 385035) (lf 385035)) (lf 5033730115) (lf 8523800631) (lf 918833286741590068)) (node (node (lf 1677910025) (lf 7969849211738563002400) (lf 1677910025) (lf 1677910025)) (lf 114912724033677) (lf 3244321) (lf 1053942376416755766)) (node (lf 2886000675) (lf 53332287332377) (lf 1144014369366392843) (lf 117655798054998)) (node (lf 4228243495) (lf 9445746397715736690848) (lf 819740900799725596) (lf 1130534358286712852)))) (node (node (node (node (lf 106663500726404) (lf 1130511268944838682) (lf 106663500726404) (lf 106663500726404)) (lf 134152566751380) (lf 925803) (lf 6863008545114027376684)) (node (node (lf 7748434236364146507923) (lf 1130534362850115672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630279) (lf 140203773386943) (lf 98964100481076)) (node (node (lf 12550627475) (lf 8781650082664010203198) (lf 12550627475) (lf 12550627475)) (lf 1728595) (lf 3227975) (lf 102262635266106)) (node (lf 11208532105) (lf 9224371956382669815962) (lf 7822239225953552613400) (lf 128650377511012))) (node (node (node (lf 319495) (lf 1130522264463933472) (lf 319495) (lf 319495)) (lf 450585) (lf 69826438324327) (lf 8043744281021662281772)) (node (node (lf 117108257235077) (lf 7674728314962298044424) (lf 117108257235077) (lf 117108257235077)) (lf 1777873) (lf 3178761) (lf 918834387058524214)) (node (lf 990879889489084556) (lf 1531272257522515988) (lf 3277151) (lf 981896877006602316)) (node (lf 90068884478223274941366282) (lf 52232909938767) (lf 954846691403137048) (lf 1130494775062216712))) (node (node (node (lf 80999653353768227677749252) (lf 1130534359494672422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4228309039) (lf 1859795) (lf 94566053871660)) (node (node (lf 12282175639) (lf 7969714098252183502870) (lf 12282175639) (lf 12282175639)) (lf 129207314784459) (lf 3227927) (lf 981884781170737206)) (node (lf 53328528777241) (lf 9076798002144061571222) (lf 3424633) (lf 1008922871475208276)) (node (lf 97318390243469) (lf 1585320401457315872) (lf 1053925883742339096) (lf 1130500272888872972))) (node (node (node (lf 3288473613) (lf 1130514569895690302) (lf 3288473613) (lf 3288473613)) (lf 14161584323) (lf 17114783927) (lf 954862083760619572)) (node (node (lf 2214797333) (lf 7969849213937586257956) (lf 2214797333) (lf 2214797333)) (lf 990904631520952460) (lf 3260711) (lf 1144014369366933558)) (node (lf 12013887651) (lf 119311441764505) (lf 8053882891) (lf 117655798153302)) (node (lf 11216124826914795126800) (lf 6913024035) (lf 9371765730346996776988) (lf 1130494776001740822)))) (node (node (node (node (lf 2483101701) (lf 1130522264061280282) (lf 2483101701) (lf 2483101701)) (lf 4228309031) (lf 925797) (lf 8043618180232095678508)) (node (node (lf 46732801187861) (lf 7674476113383164837896) (lf 46732801187861) (lf 46732801187861)) (lf 14430036163) (lf 17249067233) (lf 8043618185729653817398)) (node (lf 18143888236557) (lf 14430150867) (lf 3260747) (lf 1144016568390041658)) (node (lf 1368201) (lf 15101305045) (lf 819738701776470040) (lf 139646433427556))) (node (node (node (lf 9739988966106397196292) (lf 1130500274499485732) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 991285) (lf 17047609578) (lf 963864885774172204)) (node (node (lf 117110136348821) (lf 7453160222693544607756) (lf 117110136348821) (lf 117110136348821)) (lf 972891882010476680) (lf 3293449) (lf 8043735279319965663286)) (node (lf 1319063) (lf 9003002018649834406036) (lf 3490145) (lf 1008918474770874444)) (node (lf 129205167038635) (lf 12913288357382577635406) (lf 963853889852588056) (lf 1130512367248523272))) (node (node (node (lf 112710479093893) (lf 1130514568553513002) (lf 112710479093893) (lf 112710479093893)) (lf 17114325175) (lf 2007253) (lf 1053936878858616876)) (node (node (lf 14429905047) (lf 8781505945485701529622) (lf 14429905047) (lf 14429905047)) (lf 128657491845314) (lf 3195163) (lf 9371954895824997842998)) (node (lf 10805813401) (lf 1777753) (lf 3219847) (lf 116556286427220)) (node (lf 96768634421388) (lf 141302345490649) (lf 8043555121041219354652) (lf 1130525561656688652))) (node (node (node (lf 5435957257) (lf 1130534361105285182) (lf 5435957257) (lf 5435957257)) (lf 14161633475) (lf 2089211) (lf 963869283149594676)) (node (node (lf 5972959257) (lf 8781505954281794551846) (lf 5972959257) (lf 5972959257)) (lf 6376005711) (lf 3178801) (lf 918836586081779770)) (node (lf 11611185315) (lf 15101272277) (lf 6862963498122637312024) (lf 119854821310554)) (node (lf 12282405043) (lf 6778560549) (lf 954848889621086236) (lf 1130512368188047382))))))
set_option maxRecDepth 524288 in
private def p15491 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x257e434826912bd258e0ce822a92c3098c409495f827a20b2096c483090a04b249ac483090a006c00e87d90fd604b6047812d0231158e2b2856312692576408840b1035247e48f87b0853b07840f1884683eb07d449e829c8fcf0c1c18187e692b7120c240885f125621724acc48309020b7417582e1003601624abc551097525562418481060a0c243f3c8511256213a01ac03500e21f9c06945078aca141a4a9c2230dd10bae241848112560b743ed82eb11090206040807d0f6525461a48764853b052c14e494f90a2100c441494d89061204407881b080624ac40c402d805a0192323c64709e9252608f807100b224fe265855d098124a6242848108fe1c7c217871a91030c1418488828feb13e429c85188c8700dc01c884e8c3f05a40e444ad8906120430f429d80d6121423f893e844f09c41a5829c83cf100c14d407789061204182830910da24ac435406b826a01dc0358141090a11fc130821d044e053c0a381e7095a1f5a0f3c1ed00a21fd4321830b04d2067c49441db9256221a03bc06b03b618e409a87d5028201da0cbc4d7019901de42c8077009a079c242847f10520984113814f028e1fe443281971021177e01e8001019912b60f68051090a11fc415826100ea089c0a781470ff621bc409819781d60c2c08f84ac80d701ac0ba8135090a11fc0a7814b028e0504130821d032e177c3f982690ff5177e440830b094a00d44a4882b102621643dd80eb011607b403d85de92971f9c0384949894a079c1348929806a202c3d9808b00fa03bc2efc5df00e1220643787f584d220e23f3c4d70c8f1544267464384d21fca2efc4d11252033226ec34b0ec912960278051102101ae0ba81d9026a053c0a581470282129402881ed00d620fc3fa880d104a210c040830b09ba03ac25644dd82360474032802b0fcd01ae09a8175094a07b402881410296053c035882b0ff621bc18584a9033e1eea256c035129112a601a801f00f603a40e6c03d036701c40d0c1b3096d01ae09a8175094a05b40a081470296053c0ec81cd00d6121423f8261043a12a2035c483090201ac0408085034220d430f8832895307b40288483090209a440587f31072022c01a830b034201c441984cf125612b441884d70696034a252c141028e052c0a7848508fe216440887f910ca20a40f3804f011600d4185808100e2133c25684d709ba09820d0c1ed00a2120c24083050816191c0db84fb09521334038808110160e1c41c4175890a12040ba4135890a120409a81a10bbe12940ec817582ea0722252c48508fe09842ef814110760684422821d044e202401a80eb0c86033426a84a5096e066c3e4801f00f600f2321c08b028e208a2efc48508fe052c49f44dd843a03ac06641a1828220ec0d0813503ae177a0d0c7e1026a076c0a0883b00ea013426e886703ba053c0a5814711322024411811f0c8603a40d04643806a2514321807103d2065442b41a183421f2228fc55f09bd13763f0813503b6050441d8075009a072c2428483090207440e48845002a008c0a38823023e015c26084a509ba053c0a582df11322024448808b070e04420edc4850902076c271c1df059705cc0e44135828204d214cc2fd007201c426584cf094a12b4290851706220ebc14c41ad85761f2209ac1350c72219c028883b029e052c0a388991012208c4a280eb0fde022c0d6807500f6020c3f087c9112a00a403482e105d60bbc4488881070e09bc08882cb09c6151428f41ad811600d402884850906120423f864300e206b40d78723021e1c3c26e83b3094a13b40ae4643811600d43214949811601c4321c4cb099a133c25284a9095a13b426f84d702ba04441d780ce8c6f13642eec54509ed15b6066803d09aa157425b4135826a17743214135890615b431c88670902114c225814f0296051c0a088991012208c0458135112224ac444835d069618da49fc93f04c1190e241848108fe114c225814f0296051c44c880910460e1c448892b11120d741a586428c73121424081c48c3f0bac16e45dd8912121c241848108a6112c0a7814b028e050444c882310760ee41d983870fde224449582dd06ba177431c813705d60fb2259c4f900e212cc26945df84d221c2257c16f031506ce2ae84ca826b208c41d87ef128a013c2448485090612041c386470c3e06cc2ef8111026e04d426f84e3005601a425484af05c2133428f82cb00e209bc041888105de22523f7c11b023a047c3f787e1128f00ac0324945890612041838303128722244958890923b118c249891d08f9250620b8660927f1154225822e927b120423f84429277117c14783a5067924e61228445071524de06d822e824b0434092493588c61252281c5610a0524ce058853d88c224ca25ac53d096a155c23e493383fe085a309c23f0c2524c629383368a9711bc24a45338a96111a274c4e90a4f1564293450b8a66150428543fd8022004c1fe492f873a0b5c178492d849a070e0b981c2925709ec16f424d890a0932494c54509b1249e1008214924b0e8417a4923811a030a490c3a105f10f8e23f8481090a1c8a1adc55d0a410d561ad844f06a90f6e1f183db0919247e3e083870f8d150e2b08542923b154c48dc5650ac51da648d875906c61da248dc36706da1d4a219c323064a005a218c431086601c248cc1750325) (q (ReplayFast.packedGroup 6 0x3f403884cf01121544000819681fb05d423f848103e6033622188668113020409e8175105203a403d803301f9021e04080ef035e05c404081470066021c0008935019a07ac4a54087835e05c40408033090612140448119010e15b20d7c073039904b60f581e110d1022608d84bd028e00cc23f8481035e0734044807103d607b4068c44310fd02260b88081027a051c0a2803309061154225847f0996133c268855d0aa2151427684d7019a0344044812d09e205741da822d0db504b63e7812d0fc9073608581f5027a11fc240807b00fe20d43e784ad095220ca0d7c11b021607d4019807312ae06bc0e644bd827a05240a3887d04ca20e20b8c0810292051c0b8822110f9095e221889882e3001409e81470066120c240848502e220144258827097a007426488470c7207240e58011002a046416f811b10a2014c12b855f0986015c3e989690bbf099c4244257899a095c03844c9800a007425e8081027a209c074814710962014019805103d6073200ec01b003a1f4c09687e8897f008401f44bd890612043f3417188fe120421881708953102c4bc4171843a02040a381710442064e241848110ee0b7c00a819282e305d4040810b03ea051c0b8840b0442216a0b8c21d095211fc2408193088605c442244a980a605d4040813d028e11fc240844310fe20ec43381eb095102060a281470ffa04f4037c2650fe5001609e8149028e0514019806f000a1fcc3fe880700f607bc4b7808112e601c4267855109ea120424284af0316187c3fc4081828a051c00287fd027a1fcc13387fa800b04f401d8005097a01ec040882a897b01bc09e8149028a00cc2418485097a07bc00186ef01d21f9441c812d011e1f3c08c804d0236062427c8539099106262408485095e062c30f8828800700cc25f853909f2062c00380030ad90016037813d029200cc2408485097a07bc0c48005107203a425f853909f212bc0c5861f10c912fe01984bf09b6177a0c4c4bd03de01bc09e803300f601cc3e7812d12d21f9441480e5011212bc31b80cc800b12f40f7806f006611fc24081890a8a134427b818b000a01c4218c443061625120c4c4bd03de01bc0a2814708aa112c0c48233021607d409e803308fe12043f184f112f615bc21f86f5107610b42188647031d25ee09e847f0902123c4bcc43f10751f8e25e806f028a051c22a844b031208cc4ba44bd80de05140a3845508960624119813d029200cc241847f090a24d4416887d00f603a401e84b7097612f42ae85510a8a135427784f1019a034436d8087076a1f8a4bac48308fe121436d82550d3d13c627884d90066120c24280e9019a034404383af0fc7046408d815c81eb20a40e8882480df01bc09e8147028a1fcc3fe80f504ce20fa07ac1450292201c4b781470ffa07bc09e87f300f6042c0fa8033090611fc240848512e601c4265855d098203d43e5801b12ea1bbc3f1808f0232046c02c805705c2072c16e863910021fe42058977887e20224bac14501ea1f2c00d8149100e25bc0a387fd03de04f43f9807b006625cc0e640f5828a0524403896f028e1ff40f7813d0fe601ec019897300e2132c2ae84b7025a1f8c00e80f5007925ce028804d0ff225c64b487ca92df120c2408303060e200449587fe80df04f40a38033090612042428225126a20b403d80e9007a12dc25c855d0abe132c26a84c312de01bc0f181e910d2216c31c89690392072c3ec801100ae046c08c496f828e04f441680e900f6052443e8033090612044b787eb0112033c1a58875125621dc029830300e125be0a3813d105a01ec0a4887d0066120c242812d011e1f6408c804d023601c418182ff060e256443b483f90d208943fd42cb8902121441f82cb10b125b64b6882283a305cc0e8496d8486219a289c5510a2525a6240848503a607124aac47f0902255421f8856927f24fc03849678abe1334038435b80e20c441ad84ca900b01ec09e882683a3120424281d1038d1bbe072880481db03b43774957806601cc02b803f12ae13124afc08b019920de18e83af0715132626984c900e20bfc181830712b220ca284c5610a11201607a87f28f8b154428b829a89fb1154225822a896314e426441d79042050c405402d83ae00b20d0c4fd001a14e425840fd834200fa076c0ed0fe603f43d740ed81e203b43d946ef900a20dc07487c48cdb159c297c5610a5d155e2ac85568a5b14b42a0856a8a4b158429241f5845e07d433686ef12bd258e416826910d11bc60e4885a8ddf051422a844b0cd308b41f1c481090a19a44b483e28cdb08bc40981f504c62052224c03709021214257818b0c3e20420fac22f028e07d4409422f8892051c224847f090a098422484550896052c117814f1042052c3f88141101606540cd893d02ea20343d881351022129418581ed0951112633684550896112440a89630cd3094423f848104aa1bc2224c14508aa112c116866d08fe1204224825504a21bc2224c455089608b43fe8967034612042248455042a19a411f86ee92d70c6c19b496784460674425466d889211542258481090a0f8c4b58967028a08b435382590ffa088c11a884b0cda065410a496b890a120439083e308fe10fc09a84350e3525a612c86a692cf20541f1845508961204242825912c61a9a4b0c9611029259623683b50929) (ReplayFast.packedGroup 6 0x123c12184090e4500662418481090a006441640d188161c3a037c003027e052c01f800509061204242807b00fa01cc03f880b105a20e441d882b0f9e20d44b484ad10520066419824308160e1c3874003807e000c0028033090212143f887f7100e013c00c896f00de1fe40e48015127a20240f880d1019e01f403989710ff50346225845308061ffc15082ab06ad033e259818c80df000c23f848112ee000c3fb81e9007e201c4b78019000a1fc40278033090611fc240806f10020e1c2058787091e1ff40a087f300f601c4266855f09f6146c066c1b708520b3a037c0190066120c240892b05be1ffc13584030536146429c84f90319014613587c4807f000c0a6814f0ffa050c0374019890212140b4816f03921fe2001c019000a000c022803f102a050440540458286053c416403f819200640018007007e11542258045046620b41118050810315842a4844680a3065c045804f0066120c23f848100a2062c27c853909a6136c4af80d301e20d2c43d8875125621dc181838700e21b6c03f83b510f20f9c369405188fe12040f880d0808b00fc00c847f090212140a08261043a01140f88978808b00cc045804510660c0c02780c90076062427c853909a6136c038895f01a601fc076834b106a0a94418404589061204242892b05be20c400a834b0392034c41484d903d21774257400790fa050441c4003807e0064064800500661154225847f0902121412781ef044a08cc4ba83e3000e075c027804502a20144437807d000603943f680810d5a090c08688650bee07240e2812f02e6077a040c081031e13e429c84d300e210e449e8898810311fc24080cc80a308940f7803308fe120424280510d5a020429c84f9031e033621b8256810300cc26d80ef12bd014602781ef006612042428243021a21940e481c512d205a40e587df031601cc00d8057096213e2022c22503de0324019803b02860114076808112bd01160a1808b009e00cc241847f008a20c4028883507ba0f2c1a380d3010313642a284f7031101460a1803300fe0bf403884cf0aa213d40c440458286013c019848308fe1204495834f10660f2c16382c5079a0f7441a807f06b5001e112897503de001423f8481008a001c2478080800f0014019847f0ade001c1a4834b076e207c40c805100e2133c2a884f50891001e23f856f075a032400280330906112c24084530da20d5c1ae892b10360c0c0288071006a133c003855109ea062a028c00500fe0a9440e4045849e032400283ad02a225d4241844b08fe1204229804f01160e1c0228255021a17dc0b086df075e0ec4368803506ae0d7403f892b054a222a022c3ad0192112c23f848508a61ab41d983b90d421a741bc8356807f0064064800509061154225847f09021214229880f104e05040a182331096215401e838710a224ac16f884f06ba00541a581c9108e090c34e82590e1100f6241847f090a25d412882590e210076019803c803303a403d80c9000a00cc23f8485003a08741308051044a205402780cd032e03f443c803f0032006c00f80210fb221044398067005a0bb441f887703c60bec0d98044807f001440a808b009e054c064815101d201ec0198489090611fc2438481007e12dc2ae84a309aa0034067826b068e0b7c1e5887707e209bc1388873054621d207ec005102a022c027815301920544074807b0066120c23f848101fa00fc25b855d0946135400680cf04d60d1c16f83cb10ee0f340ae40fd8032006c01087d901fa21ca0aec005102a013c03d8033007e12dc25d855d0aa2128c277800d02ba09bc0b88872832f1204242816902de1bc20b8c11d023e1fac3ec802b01fb0bbc03340cd81d201ec08d80fd02ba13bc2a884bb019903f60a98005090a11fc10e8261044a205404580c902a203a40198483079a0f2c1a380cf09aa157425b80cd81d201ec019804480a3121423f801d043a0984110884a803b03a403d800500660074028880f009e257c26a84d90aba151425b84d112aa01c4066883d007b007c01e40cd80f600cc01e801900361f4c01680651092075414e408980360222028c05101d201ec002847f0902000c0f880818886208a028c0cd00a203a403d803312be13542ae84b701021f5c00d803c819b03a403d81e30005020601980e912be13542ae84b700f611fc2408081000600f40f8801f0886021a044c11f00ad021e43381d110890206074807b03d2000a00ec01d0912054c002813700a300cc074805112be13542ae84b701d201ec019847f0902000c01e81e303d207c400f82cb12d20332028c0e900f6001400181e303d2204c4b48810803b12240a98005026e046c074807b019200cc2418481101e013c045895f09aa136426b855d0a8a154425b84d109c2043c088801d10a20b7417684bf10990076027845508960e1c42a814f0466212c1f18253058e01c2002c48308aa112c2408485028a051c0a4813d000a02040b88051046620144258855104e007426488470c7207240e58011002a046416f811b10a2014c1338975109213c44b485450fa6131c02b4051810204f40a4814508fe12040ba84bd00a210c404340518912120c22584870902114c028804d00a620a43ea885f12b624ac256834b06ba0fb443083d30ae5021e0ba8171010204f40a38033010e216c414807b01d2))) (q (ReplayFast.packedGroup 6 0x21fc43c87d9069612b403b8764807f114c225829706ba120c23f885b0ff22194433834b091e1d9a01dc93d08a600640a1844b027e0a5c1ae8141000601fc039807d000205d401d807b007e090c010806f070e01b4437402181da00843ef84ad1125008623f8485004103b63f084ad112901be448888f091e01ba036c00102ea000c039807f0032050c01d8141007e090c09f807b011624f40368005094a09c41c38899081603b40ca8842807f21f443c87d9070e00fa03dc0e90f9612b4401403b90ca1f544308387095a217a00cc00300fe01cc03d800102ea00ec241848110521f3c41a84ad106624f441d840b01e220c400c824f0296001c3f9838701de171415281068033000c03d80730f9e01fc41a84ad106600040ba8829127a20ec2058483090212144168019048609bc387882f05860bbc37e40f1800601ec03987cf00fe20d42568833000205d4414893d1076102c241844b0902114c14b82710032093c0a5814f000e1fcc1ae838709b90066001807b00e61f3c03f8835095a20cc0008175105224f441d840b00fa20ac0368005094a20b400c8243107205343f9808b01da065441240ed8066007c0b681a10375002e15288628013102c004800a81d3201c1c3880081a722641c380d281cb154425540d3890612044a140cf8906120443a887d12560e1c43b408992b60e1c4324077881621da001c001033a000a037c453075a112c14b835d090611fc24287110e120e1c1a5880080d700040ba8005008b07d44ae8822806b120c23f848f070e181a003c045000d000e000847f0902000c01a8869088601aa01ac003006a01dc49e8870806b00040ba800310b207ac0028813048612940198483090201c4266855f09be13ec28d803510d624ac4368009127a21c4205800b837210a4166400983d6090c004800b022a0b240dd4035800a000c409800102ea2164121893d10e200d402cc265105500d614b844b08fe1214229813f02861fec1ae886f00430d2c2478708800724f40198005000209a403581750042098c0ba84a5008a20b440a887f10b621f409f80030ffa01c404584cd0abe13ec28d803508160e1c168800b039e06da01ac0030906120443b81931256087443a834b00690146440888906022242020c87d029a1ff201fc4ad10ed008609681e510b5000e241848106060c1c43b892b10e9000649e80030296000400ec01d03e207cc425401d90ae07bc43f400180de000c09f814b007e00140198481090a008442b8823107621fc44c8945009e01c4265855d096e000443381c902e6211407d801c80030014411804f0066251403884cd0abe13ec26f84830902090c0b781b503961fbc0878113001200041c3889112560b7444482e112921f842568299112900860378003029600fc00284830902008442a887d10420104432824300a20c1418481db111d0146020886502de0014410804f0066120c2408071099a133c2af855109f6145c0dd840b111e24ac16f888704d6079a020c0051042013c0198483090212140e4801502e60b7c421888f003e0c14020402180de000c09f814b00660c2c02880210112013c03884cf0aa2145c02c80cf104e177c42540cf819e052c09f8481090a05a40b5819703920b2c1338828819f0c2c019804f00e213442a28537099e154427a84cb0aba13fc0a5813f019e062c201821d01ca034c4198387007903961858481090a21dc43a885b10d20e1c0e481c5002a072c15081f7068e10d41df40d384ce00f41c3886c8113000c0a5813f000a0222010c003029604fc02880050042022640a880b04ce204a028c30b00de00140198483090202240fa80d3094a20444ae8071081624ac16f84cf129a014440c40d3800a00cc4b487cd009a006c020c0710996157425b804081130c2c0378003027e052c0198481090a013c03884cb099e13442ae85510a8a12dc28b84f50a6e008402c8089104e20b4419882901ea123c1c381c9003a0efc008818901c60d1c10e80e081130c2c0378033009e01c426785510a2e008402c84d10a8a14dc265855d096e1304001814b0902121406980e9091e03941c3885f038a25a40e580890fb903a60278481090a216c0e28969039602243ec40e580de000c09f83bd07a20f4c072885d10c60a9443040e5800a1224241847f12d2074409b860702ae047c00e87d081a70c2c0378033009e01c426785510a2e008402c84cd0abe146c001814b01a621441c38271080e0b42069c30b0066013c03884cf0aa213d42408485080603340e4816903190336241847f10b6217c24783870f09016601984830902121416082df002a09ac0e4884703ce256a010c30b00de00cc0278071099e154428b84cd0abe146c27d84cb0aba1304001813f0296120c24080cd12560b7416f82e104d6034c13a830d095a039401080e90fb6047c4ac4021809e21343e98021023e0162074c03303cd039601980e481a7120c2408003029604fc1858033009e01c4266855f09f6146c06682df04d624ac26785510a2e034c072c82703ce20c2069c03f000604fc243848907da1204241814b061600cc0278071099a157c27d851b019a0b7417084cb0aba1484260847f090a034c24782430e3e1c4c0ac83d312b2100c42940d390f20f4c18840cd809e0c2c069884b032e21dc1c3840b0199034e23f8481090a) (q (ReplayFast.packedGroup 6 0x13f4004896905ea04dc002800a8013013c24084850042090c01d88991072224c182840b0012020c2af84cd0ae201c201dc387019e04b2005c03d001604340b94021890e12241f6848308fe12144308829011221941e986d30ef2096c385400b8906120424286a70d3e0b1434c4007809e190c49e8051003a002c43b884b004221d40cb8271080600ec3fe808b007e102c42d807b03a22104011800d094e157c266851500e2089c03a8006807f00ec3fe8455089608cc425893d004221d4201848112a500ee425893d004221d420184890906032409f8041105a0e1c078840b10b601ec4b4811f026e1812005c44b127a115423f848500762144448894f00b624f4448894f0912120c23f813f029a223c247800b0f0a090c086885f0c1e25a409b403b807624f42258643009e122422a8481090a01ac119803f028601cc04381ab03a225a40e281c9026e072c0b480cd01a2213c3fb882700fa20f4138808b023e008c03a800d01ca015a068c001044a0aec3d740cd8002033415d87b6819b0aec00087bf0f5a1ecc201811f0be1021e15d806e80e700040d6403f807624f401f406b807624f40a6803f8576034201dc44b127a115423f848500762144448894f007e016e1198801044a1a9412a86ea807f222c244847f090e04fc0a6883307da223c1e9848f0f1d00ee49e801d08960144321804f08aa00fc119805b028601ac02a896900e6021c01d807d10a604bc413403b844a00ec12187f8810f120424280f500db090c036406f80021ee4121806e80e700042448483090212143e48857101225b411286a702de1a7a035c0510c86122423f82f5026e01ac04388530fa6209c1728073023e17ac12d85fc810f122417a819503260622035c48510ae202444a87e100d6089417282430d31016e22a844b007e08cc49e8643091212042428115010e25a40e281c905ea03a40e5816900b608840c7403f927a00740288643009e1154225813f029a034401f808703a208ac01e83871086224c41c896903421f7a043c0cd10c901ae027889500d6021c41d81a185ca01e4011894882e300043e483050f6e00dc0b8419589120bd423f822510061f2c3ff82e500e6100c12d8744831f25a40d5847f090206240c9807d031e214a0c4c4830902062436b419388fe120420188850fb6063e17286b5086e1aea0c4c6e9058a1aca02dc04f1012225403580871112022c02d417388fe12142fb82550bd10346000848308fe1edc3e487bf123e03443e3405b84e2008c172807900b60034072c0e5098903a624482f5090611fc24280e910061f2c17286f90e72096c357417180021edc3e187b50f5a07bc01182e500f204d649f805a80ff05c403f80cf026905c61c380e9044a215207ec2590bd100ee2408485044a1ffc40480fd007505be1628699056a0bc2037c001090212143db87af00de1f2208ac24308aa112c119803d070e045444c415d890611fc432808902a3123c36d40f590ce120442e80f5080e1ba2096c8990912121c096403f848611fc240848502a2102c391848f007d0546244848711320e1c15d812d87da04b444a4135843e215a097c08312ce0022096c483090a090c067870b07a620ea08ac40b007d044e1c380ec819b219c42e80f50199001610e803d000a0e1c10f885481fb03f4404410f90da2164205887081fb102c3fc40f590ce100c42340f190960084241848110ea100c3c140ed89fa00f2068c48f08061e12067c48308fe1214121848f0e2101fe2418481090a221c43288991256090c068888e806b047c01a407d908e25a43e9407b8fb225a442d407788fe12042428723086a1214494871c80e7122402a82e505ea11fc24084850dfa1c0c21b86fa80df0894036c40b0d4d01ae43389690fc1002626f84fb0a36090c0f5804f001100fe42a889909021214443803b88061c6a010c13510fd0066131886c8017224423f8485129e1c7a002c21f10a1000e1338832800311fc2408005000601cc03f80010f9a2074256843f00d50006001807f00e6120c2408485003205040a1802105d600ec49e8001001621f4447889904860342005c0010076000c039807f00420bac00c8141090611fc240848500161c3c388803f091e01da01fc47f00761214241800b0e22000c03f893d003204fc4048895007e1c1c1a483b5112e0f9c385403f803204fc001807f004224f444a8889028600fa005c001000601fc010893d007601cc17580190286050409f84830896120422982430ffa21fc43b840b00160d5c4a8887a801700640a0800300fe0084000824310f20a9443a40018002000c03f8021127a00ec00c8143028204fc0ba848308fe216c42e87f910ca219c430848f00da1d9c1a4800a80db0004001807f004205d400c8143027e218442e803f8896114c15283568077000c039807f00420bac00c8143028204fc0008175089611fc2428453019e022403d8243127a034c01d888f091e00fc1ab888d06921c2201fc021000601cc03f82eb0076222c15288828077008400c8143000224f4069817501120504067813f08aa112c2058668804300640a18141027e000c03f8073000205d4241844b08fe12042428453052e0d7449e803b007e01b4121870f0e0e1c4403e840b091e01bc010880680fb22641a5880880db114c225829706ba120c240887d0ffa) (ReplayFast.packedGroup 6 0x4a20b8c17103e90b162358435092107d618d81f485870cac22e42bb84aa1c5a158c0cd0ab605a2125c361013e056412581c48547106415142af847e08d437242a9847e1e6a152c23f0f3d078621a81e08547105c3cd429d919e098c468429b8cd608e434b429986ce16c214bc7a7083e1e6210ac2150d1a105c3474215883e106434a41e7873a0852021c01f03cd006e00d804283270e7c0c94233875208ca001c483090a0464009848105be051c001422b840e08aa140c40d087909e624f807684ef0e7c03a427188e2119c23687a484d30fe416a804484cf0d941b4836b0eb500de201803684af0ea409d4253874a015a126c31b0669092e292853b07b109261ce82f4848722e4173889e8467018c17c423182a6040a117c24f037108a618c8334844f03cc452422581d622820f8c8a501ce228a07cc0fb01f203bc465403783e200da110c5130a39087613a82da84370a0422e42198482168210bc46508f9085616b82f683ef11e41a941f587660e220f9c1f311820b8c45e41f385ca0b9c47141ef87520bd20f6c38100e9048e025810681a7034c295411d824604744688121118d048e09188e882f303b42b44123919a048c461411d823a047c45d417782ee05e422e41eb8a760f5a0f4c39d0369079e0b5817c83cb02d401f41e383a601a20f0c46b0925076e2b1855283af0a7c00b41d58cda0e2a0e8c1b1085e24020e7c3a900c604ea0e6c22111b1071618c8361066d06e618c81b883770f5c067856a83730d844b283370a4e15a20dbc39f00b106d6193807283670c8449d41af864201620d6c201008106860ff818e833711e41164197863e01d20cac1ff0105064e1bf8058831f11e406d822c831b06fc126418b866e03342ad847c83130e7416b806c82eb11e406d817386fa0d5a0b8c31b02df24c4298416988c611f20aec36d066e0cd404c828502760be40a9830d07b1054623f848c8287141c2724135837e00ea097c0bf007d049e0ac8126825b0c6c1c6407d88ea01f208ac39d00dd00a6014806682270fbc24583ea80130fec004411188c21232063c1ff0079024606180c7012200f207ac31b01e9043e24b844081eb0394044407988ea01e2078c27904ee1172026c22908a208c201cc7f50071010e0268956806700cc021404f809e044201cc0390535014e02982cc806f00dc0c640ed8ab214ca074c56109cd00362ae800c81cb143c28640d38a1e1412068c50f09d5033e2a0853e819b150429440858aca021204bc55f09e502262a78446810f153422340858a8e111a006c4a30019020e230821880ff1204208407d88fe127203dc485049501e623f849880ef11fc24d407588be0cfa039c483072501c6240841480df120c1ca406d89060e42035c45f0689016e22f834080b3117c19e405788be0d0a028c48108250116240840e8083118410b403f88c2086a01ec461042900ee2428248806b120c1cb402388c2249a000c0010f65008600087ac803b00043d8401980021ef2004c3f9002d0016250848c8007000c09e800512c600141318058800b000c0858005045e066c002817500021f043dc893d08161f22002c003027a000400281a70f790016001814508aa112c11981a7021607d40a28001090611fc3db87c10f661ebc01b81ef00a6089449e87c9060a102c3dc863903a225a40e587b50f5a01d40118135058a052436d848f0f8d000e002800302ea24f4022400580060004002819f0f790016001819f000a000413187ba800f035404b4005800a00043e0819b00050016001893d033600043e4800102ea1ee4121840b0902121403b87208007000c0028960800700140018007028600043de886910960aec004400b8db208e43c4400990fa078c01b804f10f2002c267855109ea04fc3fe8223032e062a003c003000a258a001c0030286001400c80050011000e0028003000a24f42408485000e053401081c5003a00d4131882a806b099c22a844b046611fc242884910e220fc1f1841b006a1ab421786a8806b00f423f810d04aa05cc03186ba804311542258233090212140108267104e20a441d87f3044a01b2010c10f07c50076240848509c60712004c2630011000e001886c8017021417f8070800f0014004800701d90026089886e800f0e1c1338838800b000422a844b08fe12042428453000a205440d87b1101e014c01b81ef127a011441181d112d20714182880d0f9a072c0118007026a01e403a881d03ae202c1d6848f027e0ae411987f1103e0d5c11283490da1001e00087b105ce0b9440b82b11039001600280010f7a0abc0034005800e000400282af0f81001649e801d000e122422a844b000a08cc0048143004207444b4813700160aa40278001090612043db87af0f921ecc3da87ad006e08941828023023e01d42f98949058a17b2005c485090200840e281cb12d2074449e800b000d008622a844b000a08cc49e8007055e01ba004c45508960014119893d000e0a5c2408485001207444b481c50396002c1548001090611fc3db87af0f92247c3e3822502a1002e02782af02e10026004824300fe002a004c867108e1fe4112815c800b24f4003813f029a001415480088017120c24084850d4e1a7c20580d28013000424487c9123e1f1c3d980cf0f7225a409b80350f5900160a6813f127a007400382970912)))) (q (q (ReplayFast.packedGroup 6 0x9b605f83d304d900361fa800c86570d8c114420b803a01c20c7c20b031d0b0e219805684cf0cac161422784ce089a197c48308ba0cb6197832d002d121637982510e4907ce0f98485117e0ba44724391847e0e4211ec5d9047a1a5a21bc7690f221ddc1b08762853b24640d44263830600fa090c265049e098c090829c87130d8c1c440fd81fa10dc2fc4499864e0d5a217c657083e19821b2c42f06ca168c1b1859886cb0d941b886ce885f165c35e836b0d8d04ce0a28132885b10bc216449780c60c1a1fdc3fb0e8610a432b43fb884e109431543ef837a0fec1f74495837a05ea235c38102d50dbe23583b30929055e0ab836f013912461b6896a8247036c0914095812a051c0c7438b875a05d206fc3c301bd0896086831b0716089207ec43701f9118e0bf8185002d10f61288224886f095412885f6886b107c3384431856e0bc220cc68702b217921fbc23f0cdd0b7620f841705b90fb637184190dd90f762d6841f0b5d034e0698210872309042c942a985521a3a1c7c3dd07d90b7616e8214823310c42ea823d0d2101b6036806e812b025408c40b7814e02dc00b42d385a610f2180c463072101f60a6807d01c10b7e1c782de801b0fcc1fb800c858f096c16441518742054214dc4770602081c12e82c6846b0a6c11a823f0de510be21787a3086e1e9a217c42f086a1e82216c7a50f5610b43d4411585ae045419780c3006200ac0f3448f888201120aac3a500b10496086815504a204940a182248913043411241f781620422044c3f308e202220ebc44703ee03740eb44878ace1424297893880db01b408c42e5916e0b9445a448583e62382167c093059d11fe015806688eb00540e0446f8902123222fc29504a5114e0ff80b50105112e0ff8346853307fc207426784ce0a641b883730e9d0a6613382990ed50c7618989208533099c1b78754844f089c2e785b906c2170a113c227063a16ca113c36d053105de0bb8226832f0ddc0cb43bb89060e74088416b851e05aa1cbc1bf00e10bde03282f6845b0eec12c839681af035c11642a5854a1a4a224c37106e61d5a091c37d02450fb637382510e310f7612c82550d450f461ee861d04a218921cbc39707770fb42d24227844e22b407788d6844f04041134395872a0f421c3c3870775037e06f844788f20d5a0f8c3a905e1031601580c481f31b24128870481ef03e407b81f0888b0564092444386320d8c19b4121918a0484473443f83060ef221ec32d0229076603381dc82e7060c0ec40d981b205ca21cc41f0eed10c6120823f0b210f8e20f85d8869b107c210872c86230db41b885cc86130dc42df4115822a01b60a4806c85870b0c00b428788ea0f2403b426f82920f8a110c46d069a1252029c26f00a608841434277811e024c039426d874e015a0b5c3a500d500de184816b04da00da0bbc0eb01f603fc454401d82ee0702001c003003909161bf8276844b07f412240f781ee054c07c822486170c44185402d805a074c0bd42a184f60a8220ec2d70229106e04680e0882b02e401f43d7875e0f5a209c3cf002e0294020417982f212521c3c3870b0e0db42c043bb8c6a193c1b7858c870f0dcc1b8862e86f70e1c1bd404f8776013c28f8534881b0e0c1db438b8a160e2a201c40d087d0e6e184816b006d0e4e086883683db0e9c0f6408583f60212166c063072506d620682cc835f0e640da4039873606ba01bc403007200da208c1550139103e0c1803c82a3127c0a8440b8306008a04ec31b013a0cdc2748124881305641eb43358096036c1be810483b7076c3d384210e8d076e20b833482d3076c0b444078766152a161c3cb05850fc622c844d04590fbe0c8817a87db09542ca432b88f20caa1c8c27107210fae0e481dc836b0f040da43e3829e01ea1eec25904aa185a1eac275002d0f4e22d8040836306c433243d18e4e094437b41b18f5206c439342c388f20b0a054c0a9002d0f3e1018205002d0f2e104820b002d01d61d38433002e02ac03a43bf82be04ea0f7c06303dd013606d804c877b02c401f43b782ca044a1cfc32108f90e5e12885aa872b096412a86aa86b7118c1ad439387520bda1c8c4650ee90e261b585b6870f0e1c1b183710b050e1e316836b0b010dee31a864106ca16321a9c359029a0d4a1b4c34900790d6e236846f0d9d0d3e11b85ba83db02cc0f6434d8a5a0d321a4c181030e005a1a3c479126d0d1611f8686868708e430c4341847208fc333433f847e19da19ec2390c350c761b883630b790756236831d0772075424a405f80be095a0ddc1bb09290bee17d8417083a106432a4329851e0c1217ac32905e90cd620d874886570ca422e42c5876a0b12006c00d0a220a1a190c46308d2119437543118622243c1ea88f086230f441e788ec861723bc48683d312250c1e16f82f685ff0bfc20e8940860b0e9c059838100d50c0e085838c8603081c12e807a8457066411542ff8f4e108c32f42fb85f6108c20f865285f71e5c213865c84ff116401d41f583ea084210dc27f04350bd623f847508b90bbe0ac81550b910bb615b823285d7052c03d42e7896a0f5a16ec23f0f310b4611c86e2859f0ca400b415d875215542ad8525019e0572166c1c9002a0b7a165c37b06a50b2621a891c858f051411641f5888a0cda0b7c1f506360db40b7412982b2) (q (ReplayFast.packedGroup 6 0xd7c1558385008210a40f4823a80830b8c21740018002010422c81c100fd000602d8261036e0494109802f039a019415982b706be030c047809902ce10a417982c1013a000408a816e813b0e141af835103d205ba02dc26102ce016c07b814500ca027407ec11d098102760b3812101f9016e0b38213005e04ea001c005093e00c4024809d0006096c0118261045a0c241b988f707fe240a001c03f0046098401e816702ee106c0a6831100b6000c1858373046e1b7204ec09d048a096e1f185d4813b128404e83bb048a056e2598421083e1d0a04ec00500460d7c12284ab083e056c04e42458612107c0cb41b7894e0e1a0b4c169038504ee13084c500b709041ca400580b600140c38181048a0dfc21981b680b704ec00281870306060402d8041015a10cc129c4830851016e109831f00b504ee09d8041067600140c184a108c211bc0c9c2ef05fd04ee18f80050306084c22d82530851001601e845b0406064c01f803d0182001422f841b0276116c49d825b0052069c0ef425b82ce116c49d8177023d04ee01e800508b624ec214400588c200f422a803f06760dfc00241258b42107c2cf411f87ba108421285d28203107c21286b70e96096c37f400188c2024406180650426024c1fe800108b903ee09d81250bf5008601088db01de22ba010c0f30202229a00cc28d06d1000e45780fb11dd0006130801900060004010811f01f9049638086b9024a1cda262c4c501f603ac45344c591aa03bc45543cf84020f3c23a84bc8987175411c859e85d7051417544c1848208dc2fa4225844a1d7a0abc423083e162431086310c8a192c0ab85e087a70f4c25344bf8b16178c31186330c9a055c32444bd88b212dc1e7425f85b2097a25dc37908bd12de16a8070896b173c2e685d10592172a0b8c74d0e6e05c439544b18e7e10943c644a98eba25ac3be423b873e1554292823b0952107c258876089530b24211841f0ca108ee11d879d084e198a11dc91d02d210ac1d6835d089a011416084a9084e08ec25344b38e9210943cd44b192d61e02257c2210bb112b61a985d4885310a42118421083e189a214c4ad0caa10a43a044ad884a109c31444ab8c221d8c3c487250bb2055c3c8407f80fe0bea171c423084e1e6a0b7c16f094e0b8a0b7c3d30952107c322864b0cb218c40b786568953198c326863302e21922171c57d0af215fc2c3858505c6163a253c423084e174a1e9c423084e182c3c587150eba055c3be431188a20adc1538310813b18343bf8717013a1d7a10ec21d091d016e1e9805a87730b541c442238b3216941dc859a80ff110403f421f801201fa0e6c1cd0446087c46d41cd839a23f2252c013001e030a24fc091007d0fb63bb878907721eaa1b4c3ed06d1112622c828281971d5406586c6844b183438b86e5044a1dfa017c03d008200bc4914031806200fa1f5c72d06c61ca2178c60b021a1df2033c06707d50bbe11c82ee85430c4c02582bf05420bc221ec6a3084a1a621eac0b908d5057618c815c86cf043421e4233889219cc1b3867483df08cc1ea81ee86df1b0436286c906de1afa027c96b009d0dd61ba845f88a20c4414f83ce87db116c22f437784020dda169c39d05a506ee24f81ba822b0e7408a401d8c720072177c3ed083e105c370415b85de15ec0ad8608806300c4048449d85120c721a4c18304c6103c10181c9012201841f541c9839209fa041c45b064a0c8c1a4808287a30e3c21383d0832709140c9449984721ac2243c0bb051a09b2234c0ad069200fa22fc203015a117c1e74389879e0e221b2c23906c90e6611c839886e708e41b9424585260a2c05684330489114e2db84430b8107de1c1816503ed0e26209801106d10dde24e81ac86e30e243a983710b810dce1bb836d06e6165a1ccc45307321b02229c36d06ce1af2224c36d06c619ea084c5ff0886180a083c75d06c61db2046c109011a041a03cc3c900f10e661b186ca8433119410c43778b3a0dc436043538892114a05fc0bf04da010418fc29305160f3a0e1c2390b4902ee05d81870302070a0fbc04b03ed0c4622d8352817700f401f80bb079d070e1e780a9008100ee10080230076051c496403b8402008c0e1803a80730e0401c421988ce11a436641978472086205bc377063e0e9424180b7032d0c2611c8230858708e435b425f873201b211dc23b0dc508c6120859e81af097c06b422186221d641b985b6837711dc12f83c500ed06e616183090ea1032618c83b5044206e40dd8099019208c2229c5c906da16d214ac23f0cfd01be036808f00dd02b606080ac80d70e941918433016e0a5403544078296041a1b5c0af079502b6056801685870dac1b185b4815702ac16143bf847e19f21d3c23f0bc90cde11f868e81a70c6404f80d3066d0c0e0c3845285d308fc34542e5811e030a171c25b080e0ecc0868486835f06bc1e081450931090e1d48302806f245448188fd11ee00dc48441f3874e04e209dc1f301de0b9412182e305d2227209cc13b02710ec603183be85eb0fe417a419581320652181c063059a04e4160830280a70ec4029427f80c607720dfc14f0311043e0df827f072d014616b810f00a1128e11f8214893b02941b4432f83020d241fc832e827704f409d449b8866120e1468154815302ec05443f5827a04e2172c2e51135) (ReplayFast.packedGroup 6 0xbec019806900da108c3ae801d0ed901b60198631003a18ea034c41f084e18cc31f801d888600740ca400789020c0c0ff8461089602540c882670012115c052800680a30684193814f02e90116007841f084e0434324401d85ae0604015830303fe1184197832d01aa0fc40c4801d00a100de18181ff08c20bd41c44033806e0114019406580ca107c213862280cb1884211871480b70adc159892e80af08e421e404f8f16108c3254045883e00da00ac28f002900fe11c859f0bde1b0c20886d4806f0d0c21182d08067109c19e4027801e056400f402180c61272008c01100d9007e213841f0c99006e1e98157097d0056041805680271b9411b85d4801f107c21385e2800301c400080bb004200040fb80150036007c13181c705de0e54130843b085a234c009800f00fe038407388de803f000400d82ef004202fc00a80b1001e007c01381da803f0bbc1ca8261085a10ec20d88df01320f3408d81c700fe2404047801f01e6032c07581b105720ab4479835b09262444485812b07c2159c17e88eb122e1494045834b009d003e00d82ef00420e54130843b085a003c00a84bb06f2103c48a81c700fe023c07f813f11e5007e46f80ef1165006e000801b003e02ec23d840f09021184078821b00ca10a200fc001017600040108379053e027400080210036103c01e8187074601a400f83c306a9007e0a2813f026d006e010800103ee000405d80210746003c061800108b202ec0398459000202ec07b807b00420274097803f0132038c00d82bd056a069c0cf803302e6100c0ad826106420d9402d80368037116400080bb01ee01ec230848100420e8c246809d025e00fc04c820501c6056c0e580e1001e098408d832106ca016c00f842b008a087c13a8919035200dc0b081d307be131404b801a803f0c841cf805b123a155400f852508860d3c36440f78002008405d809d0851038e00080210176003c25d40c38426060c09c83cf00d1027614482d5062607c202dc47d00b6155204bc2390445008601080718402000405d840f05f6110413484288043000405d802100020054220826905f6009e0c181c880430004013827304da09f4038844104c20a7c15582a7008a0bbc1ca842d120a244448a80210666089c05888d28127116c2244027804e0bbc0ed402788820fe4022800104ea1104250826d05b20b04240826b04c210a40c18263087e009c04c8111123204c40ef81a7062a0afc1af8093072a12cc2588171061e241c47d88f507362442049c39f0aaa154c48d805b01260e7c2aa852512d6025c21282310efa1dec38682c70f01025e39a873305921ce2049c23906dd016e292838f00b610944b586f904aa1ce2038c27b01750196166803b81760fe423a84b6803722c4464801b11ba03bc458403388b6116414180ba804f07740988110803f1cbc21287708003007c0008377004e102c22082690075009e00f840b085100863ad8763061e1caa00fc0010092009c00f83a10712012c1c1831305120afc14f82a0803f00840c181cb04c20004071820d009600cc1778395003d00ce0008027009600840c18415081e080c22c845108aa116c024846103b20e24038806502b601ec10e803280f709ec247403392320e0c13082bf05060f6c20182cb006e00cc1f58421020d010e20f84250e9100ce20f84250585009e00080490042010c1c4840f0306072c13080e3041a012c144807b05de11041ca842d11f224144598027006501ee22c80678772123a021c0010042060c2078203009201ec033401f885a10ec47c88b3003e00ce01984b9012e05f4021816d11fe2464480402980520a7203dc001009200841c48183082a103c22c8455094204441d5807385b2123a002c049077200141c4818107f200aa038c389065a004c12f405b81f2095412c869a8093061c0f24005890200fc01e80b508b6114422c80048043064c21480010042061c0c083b900560fe4209402b838201c2010c03d000200fc05a845908a2115422d80210852001417f402188b2114422a845b05de10a4002c4610772082a000c005000200841008023035a061c172807b04de00aa017c4a70b16107c2c4402b8402103c0d68141128e10a4189831d0566044a010c001000a00bc0c182630062127c015831d023e0004002802f030600c4131849f00560c7402484a50132103c22d826100b60e54049841b004213141f383e107ca04f403982db01f5024e1bc8021027e0534188811280b70004002802f030600c4131849f00560c7402484a5081e0984177805b0836024c0328020812700040178263081e00140c18031094a127c024802b063a0bbc02d841b08aa098404e8093098902761f483e50221024e000802f04c600140c18031093e00ac18e806582020e3a02dc45908a20de424781af05b500be017805b094e163202dc197083e130a017c193000a0004130806507a2061c2308429074211bc1e7802f034a016c1f48020811f0bbc21d842d122a03cc46f407f8bae16a42ec858d03a2176a032c0050062000401f849f00560c74214405b898a0514017821300ca03f2001c2370de5000600181870306060400281a50332068c0008201035a0bac04c80c3022e09bc049803b00f6093c02d807f095e107c256407f896a01040e181690766130c214841d083e171a02dc16702ee))) (q (q (ReplayFast.packedGroup 6 0x58c091402581b611e419a837d014602bc00b82cf053e0d6200fc209003d00160008005047e0092013c329006100860308291063900460ae847c8013017405780470266040a002c005005a000401a815f024500160008035009600b400280010012107c00880270752018c015847d004208fc344868102ba19e2010c16506260084492808d005204dc0f7840d08c60f2c1f782de806714942818543080207d41078331010100b60028001005a107c1c8802f8002048c19a802f033a06640ef80c50282063a017c12302820132016c033000a0004004802d0742107c1c8838305420a14013847d0aaa149411f8681065619e2013c23f004d00b600080090066001400d847d0aaa156c29280cf0036107c11f86810d12179c10a86790452056414283d907ae0c344978684803708fc1194005805a00cc015828f003606cc01780048063012c182838103da0a4c145845708b60c9403a8463032205ec0d481e30061002e1478039001500b60008033005a06cc02d84a2805b0004019803500170e94147804b070211ac02c801b014e115c22d806b08c6064400581a9005a0c1a01ac41f072100ce0008010806302cc0f9402f80360ea4147893b02d600bc05e827f037a10ca017c17f030a02ac231402b85660bb2014c0af00bd0076000801c804f19e41b18680804b107c213861480470b5c1cb810f08ae06fa00fc191068d004611f8010803b107c11a401180221a3c210866e80370c8c241401588da0322009c3a90761004621284348017064424a400988ce119414a40058752125a001c2a3052d0006000840b0035000600180010012002c002843f0691001600282ff0017000400480150075000e00484870003000c00082990035001e23b80d680070024002846100360a64207826303f202640a880030022001c024838905a6002c20f87a30ec61bcc3c4802307e611cc07a400b8e2e18343bf878d003e050c2224007803611840048151000600442078183093e00c403081dd06220bcc17c82810039000e0048299000a000c1ea804907120b4c005841f000d002e3bf876f00160ebc3c6400385320014001841f0025001e3d187770e4a1d8c3cd86f300460c6400340238c221c9424286f309121e22005c00b0449007e38b86e506ce1dfa00ec48b00f1006e002804080330aec3cf401184c6103c0608374801f1dbc3af81c50f19002e38b82510dc90026002815a800f07f407280888007000c2ec4005800a0a641778183001200f41318007016a0e241dc84bd0016074c1448093054e0bca005c0070096002a003c005003a002400d8183007a0814228845b04c6008c230829905de00040a881a7000e127c018811500c2077400c800f07920d5c188814b00220be2007c16701320864113841b08fa05dc2aa800f0a4a107c2294019870a0adc15583c905e60d740da814b00f9001e0048005030600f4102820304c60a6417783a508d2001c00c82d508610076004801b000a060c01e845b04c6077c0058061056a0af40aa80908037001414c82ef002b060c031827f037a005405482d505120b3200ac3a907ea095a007c03f0b4d002e002829903060a740b94009800a00240c183bd003500260028183007a114422d82990002002400d83c901b10026002829905de060c131847f03ba06ac04c803d08a207e422d80230002005400e80b501720e241cc800b05b20022005c21908fa155428485250a5e015c123801f0016003c248810d0c01007e210841f069a1cec08483930e6100760028299032e107c2108498802b001400a8183007a114414c800100360f140b18279034e0e0c203401b8482047a00ac0050532060c0ef802902e500462458286801f1e2c212873c801301bc1e3848b00ee051c01a40078182126c0564005800a007c0c381810866001c1af80330a7a094c056400585f6001c1af803303fe11842408005004606b40c08187001e004413382cf00120374223814f033500460dc841f06e1003e01980050046061c008800f06ed004623b825d0455001600e801508c200cc0038005002207fc240801f0302061c133845706be037c00d401588c200cc0038005002207fc240801f0302061c133845706be00541e081d6802b088420f835280230dec2118370800b00142144007800e10a400883a50029004600380b90021007e0638032800f00cc00389330021007601d8428800f001c008c241005d003e1fc80670851001e0198303000e06b4052829b05f610a40048066800f007c019830300220bec2148065000e0c0423e8555001e0e840134011803e00cc028830108fa155429282fb0852007416b839d089e1134008802a803f00cc1818037004a10a403283a1004e155400f4027885214942978045009e108c3ae877d05e2009a027c6310c8a1784126810d050a04b416082f6808b14bc292841f084e01143198649004f04b412682c1050a0bda012c03300ca003c00fc217003e1e4c2118650803f107c213865a801f10a417082fb080a15542ad85250a5e033c007804f003e12a404c853c803f108c31886450bc20c6c126896b021a10241c6802500a5003e2ad80cf0aaa14bc29280e9003e003c20f8427004e0114319864907b2049c096824d061a0154160828505e500de019847705f600dc00e80cd0ab6085c23e84670c7a108c3b9401d8852) (ReplayFast.packedGroup 4 0x33c04f822908320a141ec83d7061a009c49782dc806f1a44306875f0496027c0ac8361061a0714295852501a214ec09483d700aa1dfc12482d7082e1e6201ac2e90f2900ce1df876e80630d143c6402d800a0462015c041000a0cdc2118612804f08fc341400d813602841078229001a0202011c383074605940318313026e05241db4015841200b2002c0050002005420f823c802b009c14d8015004e00a40158207000a010c018841f00061ddc09a818d0046093c08581d50f1100c620f87aa804f00540dd8027002a0e0c025800500520104018804307420084150828908720c6413883cb0002107c00186970e4a1e8c3d5802d03f609541f9801702f203541d683ed04ee0412018c41f0ec5004e16682d506d6004a00ac027000a00e40138035006e012c000841f050a001434b87910ec61e8c3bb843707e60c64238802b002a1eac00183ff00621c940fd808501a603b428086110a620844031809903ce090c3c44015876a00541ff8265006607aa01bc41f004e000400287a3006e00e600f8025005e010201bc3f3000a1d8c3c88697086e1ddc18c84710452148c06680850e4a081c0208003010e00c409a820f045e1eaa013c0270056002c01ac005008500c6103825d026900b60bf83ee805700140204027804e001419483fa8053)) (q (ReplayFast.packedGroup 3 0x141548003000a056c004c42107ed001e19f875e800700b40158005000e0e841c18021055200cc01a82a1050a0a3c14481bb0796008c1528003067e0cac1b182b080071a44306875f013e0c6419c852312360784001824f026a0062003c02b005a00140058063065200cc01a803108e2001c00d8011067d001e001802d00160ca4002802b05c200d400682a5002a057c00481cf0146005c003828900250036002803308e200c415482c50ace15a42ab800d003611f2006c52508e21a442bb85750ebe003c1b083190019002e015802d000a002c1548033006a00c42388037074e006c19f847d063215542ad818b0a4a) (ReplayFast.packedGroup 2 0x60004002400380060072002c0050d22000c15740058682000e0008003000e00140148118800f002c002800700120cda003c003005a007c0058005016e0cd409182e9068a001c04c815308ca0db40c582e7062e0e2a005c15b0006001408c801f004a00140018119003e02dc017802a8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15491 : (runProg 6 (evenMask 217) (s15491,get4 s15491 0) p15491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s15491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6212,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1268 121),(R (R Z2584 u52 52) u58 58),(R Z5018 u120 120)⟩,⟨⟨(R u7 Z342 7),Z6628,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1704 65),(R u126 (R u121 Z3155 121) 126),(R Z5387 u120 120)⟩,⟨⟨(R u28 Z566 28),Z7659,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u7 Z1990 7),Z3563,(R Z5540 u124 124)⟩,⟨(R u84 Z892 84),(R u100 Z2283 100),Z4774,(R Z5827 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6284,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 Z1347 28),(R u62 (R u54 Z2786 54) 62),(R Z5229 u114 114)⟩,⟨⟨Z460,Z6731,Z460,Z460⟩,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z3315 u96 96) u120 120) u124 124),Z5424⟩,⟨Z657,(R u121 Z2115 121),Z3689,(R Z5581 u120 120)⟩,⟨(R u84 Z1008 84),(R u126 Z2388 126),(R Z4810 u120 120),(R (R Z5864 u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6368,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u32 (R u28 Z1413 28) 32),(R (R (R (R Z2876 u87 87) u103 103) u115 115) u120 120),(R Z5283 u124 124)⟩,⟨⟨Z486,Z6912,Z486,Z486⟩,Z1871,Z3372,Z5466⟩,⟨(R u79 (R u71 Z739 71) 79),Z2186,Z3763,(R (R Z5740 u114 114) u120 120)⟩,⟨(R (R Z1070 u69 69) u87 87),Z2428,(R Z4873 u120 120),Z6008⟩⟩,⟨⟨⟨Z292,Z6476,Z292,Z292⟩,(R (R Z1601 u87 87) u96 96),(R u126 (R u121 Z2998 121) 126),(R (R Z5310 u120 120) u124 124)⟩,⟨⟨(R Z543 u67 67),Z7266,(R Z543 u67 67),(R Z543 u67 67)⟩,Z1924,Z3445,(R Z5495 u114 114)⟩,⟨(R u79 Z788 79),Z2243,Z3875,(R Z5778 u114 114)⟩,⟨(R u7 Z1132 7),Z2487,(R Z4931 u114 114),Z6100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6232,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1276 121),(R u54 Z2723 54),(R Z5036 u114 114)⟩,⟨⟨(R u1 Z389 1),Z6652,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u100 Z1739 100),(R u126 Z3198 126),(R Z5400 u120 120)⟩,⟨⟨(R Z598 u92 92),Z7778,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u7 Z1996 7),Z3591,Z5558⟩,⟨Z917,(R (R Z2316 u46 46) u61 61),(R Z4778 u114 114),(R (R Z5835 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6304,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1388 u92 92),(R u62 (R u54 Z2792 54) 62),(R Z5265 u120 120)⟩,⟨⟨Z472,Z6760,Z472,Z472⟩,(R u100 Z1851 100),Z3320,(R Z5428 u120 120)⟩,⟨(R (R Z678 u30 30) u46 46),(R u121 Z2123 121),Z3713,(R Z5711 u114 114)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u126 Z2394 126),(R Z4824 u124 124),(R Z5871 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z6408,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R Z1495 u94 94),(R u121 Z2950 121),(R Z5289 u120 120)⟩,⟨⟨Z493,Z7006,Z493,Z493⟩,Z1888,Z3378,Z5472⟩,⟨(R u79 (R u71 Z746 71) 79),Z2196,Z3835,(R (R Z5750 u120 120) u124 124)⟩,⟨(R (R Z1075 u69 69) u87 87),(R u79 Z2446 79),(R Z4883 u114 114),Z6028⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6500,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u32 (R u28 Z1623 28) 32),(R u57 Z3022 57),Z5323⟩,⟨⟨Z551,Z7298,Z551,Z551⟩,Z1937,Z3454,(R Z5499 u115 115)⟩,⟨Z811,Z2249,Z3883,(R Z5799 u120 120)⟩,⟨(R u7 Z1141 7),Z2499,Z4952,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6248,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1313 u30 30) u58 58),(R Z2767 u118 118),(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u65 Z421 65),Z6672,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u100 Z1751 100),(R (R Z3232 u61 61) u64 64),(R (R Z5406 u114 114) u124 124)⟩,⟨⟨(R Z621 u15 15),Z7790,(R Z621 u15 15),(R Z621 u15 15)⟩,(R Z2052 u36 36),Z3632,Z5565⟩,⟨(R u84 Z945 84),Z2342,(R Z4793 u114 114),(R (R Z5850 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6324,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1392 u92 92),Z2828,(R Z5271 u114 114)⟩,⟨⟨Z478,Z6853,Z478,Z478⟩,(R u100 Z1857 100),Z3325,(R Z5458 u114 114)⟩,⟨Z696,Z2145,Z3737,(R Z5726 u114 114)⟩,⟨Z1032,Z2403,Z4859,Z5968⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6428,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 Z1554 32),(R u121 Z2957 121),(R (R Z5298 u114 114) u115 115)⟩,⟨⟨(R Z518 u15 15),Z7073,(R Z518 u15 15),(R Z518 u15 15)⟩,Z1897,Z3386,Z5480⟩,⟨(R u79 Z754 79),Z2221,Z3854,(R Z5755 u114 114)⟩,⟨Z1103,Z2461,Z4888,Z6048⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z6532,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R u1 Z1672 1),(R u57 Z3032 57),(R Z5370 u120 120)⟩,⟨⟨Z555,Z7458,Z555,Z555⟩,(R Z1971 u118 118),Z3472,Z5505⟩,⟨(R u65 Z840 65),Z2258,Z4405,(R Z5806 u114 114)⟩,⟨(R u7 Z1148 7),Z2506,(R Z4961 u115 115),Z6172⟩⟩⟩,⟨⟨⟨⟨Z35,Z6268,Z35,Z35⟩,(R Z1339 u94 94),(R u62 (R u54 Z2777 54) 62),(R Z5216 u114 114)⟩,⟨⟨Z440,Z6708,Z440,Z440⟩,(R Z1787 u36 36),Z3258,Z5420⟩,⟨(R Z650 u69 69),(R u57 Z2086 57),Z3649,(R Z5576 u114 114)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u126 Z2377 126),Z4804,(R (R Z5858 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6340,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 (R u28 Z1401 28) 32),Z2839,Z5278⟩,⟨⟨Z482,Z6869,Z482,Z482⟩,(R u100 Z1862 100),Z3352,(R Z5462 u124 124)⟩,⟨(R Z703 u94 94),(R (R Z2161 u46 46) u58 58),Z3756,Z5731⟩,⟨Z1047,Z2413,(R Z4866 u124 124),Z5984⟩⟩,⟨⟨⟨Z269,Z6452,Z269,Z269⟩,(R u32 Z1560 32),(R u121 Z2962 121),(R Z5302 u114 114)⟩,⟨⟨(R u79 Z526 79),Z7223,(R u79 Z526 79),(R u79 Z526 79)⟩,Z1914,Z3427,(R Z5485 u120 120)⟩,⟨(R u32 Z774 32),Z2239,Z3861,(R Z5771 u120 120)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z2480 u46 46) u64 64),(R (R Z4901 u120 120) u124 124),Z6068⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6584,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1695 65),(R u121 Z3060 121),(R Z5379 u120 120)⟩,⟨⟨(R u28 Z560 28),Z7538,(R u28 Z560 28),(R u28 Z560 28)⟩,(R Z1976 u118 118),Z3505,Z5534⟩,⟨(R u65 Z856 65),(R u100 Z2273 100),Z4734,Z5822⟩,⟨Z1235,(R u121 Z2550 121),Z4978,Z6188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6216,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1270 121),Z2632,(R Z5023 u114 114)⟩,⟨⟨(R u7 Z343 7),Z6632,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1706,(R u126 (R u121 Z3156 121) 126),(R Z5391 u114 114)⟩,⟨⟨(R Z593 u92 92),Z7772,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u7 Z1992 7),Z3564,Z5541⟩,⟨(R u84 Z901 84),(R u100 Z2286 100),Z4775,(R Z5828 u115 115)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6292,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 Z1349 28),(R u62 (R u54 Z2787 54) 62),(R Z5232 u120 120)⟩,⟨⟨Z467,Z6733,Z467,Z467⟩,(R u100 Z1846 100),Z3317,(R Z5425 u114 114)⟩,⟨Z663,(R u121 Z2117 121),Z3707,Z5583⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u126 Z2390 126),(R Z4811 u124 124),(R (R (R Z5866 u115 115) u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z6392,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1461,(R (R (R Z2877 u87 87) u103 103) u115 115),Z5284⟩,⟨⟨Z488,Z6923,Z488,Z488⟩,Z1876,Z3373,(R Z5467 u114 114)⟩,⟨(R u79 (R u71 Z740 71) 79),Z2187,Z3776,(R (R Z5741 u114 114) u124 124)⟩,⟨(R (R Z1072 u69 69) u87 87),(R u79 Z2434 79),(R Z4874 u124 124),Z6012⟩⟩,⟨⟨⟨Z293,Z6480,Z293,Z293⟩,(R u32 (R u28 Z1611 28) 32),(R u57 Z3019 57),(R Z5311 u120 120)⟩,⟨⟨Z546,Z7267,Z546,Z546⟩,Z1925,Z3446,(R (R Z5496 u114 114) u120 120)⟩,⟨(R u79 Z791 79),Z2245,Z3880,(R (R Z5786 u120 120) u124 124)⟩,⟨(R u7 Z1135 7),Z2488,(R Z4934 u120 120),Z6104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6236,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 Z1277 121),Z2735,(R (R Z5044 u114 114) u120 120)⟩,⟨⟨(R u1 Z398 1),Z6656,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1740 100),(R u126 Z3202 126),(R (R Z5403 u114 114) u115 115)⟩,⟨⟨Z599,Z7781,Z599,Z599⟩,(R u7 Z1997 7),Z3595,Z5559⟩,⟨(R Z938 u20 20),(R (R Z2318 u46 46) u61 61),(R Z4781 u120 120),(R (R Z5840 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6308,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1389 u92 92),Z2825,(R Z5266 u124 124)⟩,⟨⟨Z473,Z6784,Z473,Z473⟩,(R u116 (R u100 Z1852 100) 116),Z3321,(R Z5429 u124 124)⟩,⟨Z679,(R u121 Z2125 121),Z3715,(R Z5715 u124 124)⟩,⟨Z1023,Z2396,Z4825,(R (R Z5872 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z6416,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R Z1496 u94 94),(R u121 Z2954 121),(R Z5292 u114 114)⟩,⟨⟨Z503,Z7038,Z503,Z503⟩,Z1893,Z3382,Z5474⟩,⟨(R u79 (R u71 Z748 71) 79),Z2207,Z3837,(R Z5751 u120 120)⟩,⟨Z1076,(R Z2448 u103 103),(R Z4884 u115 115),Z6036⟩⟩,⟨⟨⟨(R u7 Z303 7),Z6508,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1659,(R u57 Z3029 57),(R Z5324 u120 120)⟩,⟨⟨(R u28 Z552 28),Z7369,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1954,Z3458,(R Z5502 u115 115)⟩,⟨(R u1 Z814 1),Z2252,Z3885,(R Z5800 u124 124)⟩,⟨(R u7 Z1143 7),Z2502,Z4955,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6252,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1322,(R Z2769 u118 118),(R Z5202 u114 114)⟩,⟨⟨(R u65 Z422 65),Z6680,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u100 Z1753 100),(R (R Z3233 u61 61) u64 64),(R Z5407 u114 114)⟩,⟨⟨(R Z623 u15 15),Z7791,(R Z623 u15 15),(R Z623 u15 15)⟩,(R u100 Z2067 100),Z3635,Z5571⟩,⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z2344,(R Z4796 u120 120),(R (R (R Z5854 u114 114) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6328,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1393,Z2829,(R Z5274 u120 120)⟩,⟨⟨Z479,Z6855,Z479,Z479⟩,(R u116 (R u100 Z1858 100) 116),Z3326,(R Z5459 u115 115)⟩,⟨(R Z699 u94 94),Z2151,Z3739,(R Z5727 u115 115)⟩,⟨Z1038,Z2404,Z4861,Z5972⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6432,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 Z1555 32),(R u121 Z2959 121),(R Z5299 u114 114)⟩,⟨⟨(R Z519 u15 15),Z7144,(R Z519 u15 15),(R Z519 u15 15)⟩,Z1902,Z3388,Z5481⟩,⟨Z758,Z2236,Z3858,(R Z5758 u120 120)⟩,⟨Z1105,Z2463,(R (R Z4891 u114 114) u120 120),Z6052⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6572,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1689 65),(R u57 Z3033 57),Z5373⟩,⟨⟨(R u28 Z556 28),Z7460,(R u28 Z556 28),(R u28 Z556 28)⟩,(R Z1973 u118 118),Z3489,(R (R Z5506 u120 120) u124 124)⟩,⟨(R u65 Z843 65),Z2261,Z4595,(R (R Z5808 u115 115) u120 120)⟩,⟨(R u7 Z1149 7),(R u57 Z2509 57),Z4962,Z6176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6272,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1340 u92 92) u94 94),(R u62 (R u54 Z2780 54) 62),(R Z5219 u120 120)⟩,⟨⟨Z450,Z6723,Z450,Z450⟩,(R Z1788 u36 36),Z3260,Z5421⟩,⟨Z652,(R u57 Z2089 57),Z3663,(R Z5577 u115 115)⟩,⟨(R u84 Z1002 84),(R u126 Z2380 126),Z4805,(R (R (R Z5860 u114 114) u120 120) u124 124)⟩⟩,⟨⟨⟨Z141,Z6348,Z141,Z141⟩,(R u28 Z1404 28),(R (R (R Z2872 u103 103) u115 115) u120 120),(R Z5279 u114 114)⟩,⟨⟨Z483,Z6892,Z483,Z483⟩,(R u116 (R u100 Z1863 100) 116),Z3353,Z5463⟩,⟨(R Z704 u94 94),Z2175,Z3759,(R Z5732 u114 114)⟩,⟨Z1049,(R Z2423 u15 15),Z4867,Z5988⟩⟩,⟨⟨⟨Z270,Z6460,Z270,Z270⟩,Z1566,(R u121 Z2963 121),(R (R Z5304 u115 115) u120 120)⟩,⟨⟨Z529,Z7261,Z529,Z529⟩,(R (R Z1919 u69 69) u103 103),Z3428,Z5487⟩,⟨(R u32 Z777 32),Z2240,Z3863,(R Z5772 u124 124)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2482,(R Z4903 u124 124),Z6076⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6588,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1698 65),(R (R Z3069 u115 115) u124 124),Z5383⟩,⟨⟨(R u28 Z563 28),Z7600,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u7 Z1981 7),Z3519,(R Z5537 u115 115)⟩,⟨Z859,Z2275,(R Z4745 u114 114),(R (R Z5823 u114 114) u115 115)⟩,⟨(R u57 Z1242 57),(R u121 Z2551 121),(R Z5010 u124 124),Z6192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6220,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u121 Z1271 121),Z2719,(R Z5031 u115 115)⟩,⟨⟨(R u7 Z344 7),Z6636,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1712,(R u126 (R u121 Z3157 121) 126),(R Z5394 u120 120)⟩,⟨⟨(R Z596 u92 92),Z7775,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u7 Z1993 7),Z3570,Z5550⟩,⟨(R u84 Z902 84),(R Z2291 u124 124),Z4776,(R Z5831 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6296,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1358,(R u62 (R u54 Z2789 54) 62),Z5234⟩,⟨⟨Z469,Z6749,Z469,Z469⟩,(R u100 Z1849 100),Z3318,(R Z5426 u115 115)⟩,⟨(R (R Z675 u30 30) u46 46),(R u121 Z2119 121),Z3708,(R (R Z5584 u120 120) u124 124)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u126 Z2391 126),Z4812,(R (R Z5868 u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z6400,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R (R Z1470 u30 30) u61 61),(R u57 Z2947 57),(R Z5286 u114 114)⟩,⟨⟨Z491,Z6935,Z491,Z491⟩,Z1879,Z3375,(R Z5468 u115 115)⟩,⟨(R u79 (R u71 Z742 71) 79),Z2188,Z3823,(R Z5746 u115 115)⟩,⟨(R (R Z1073 u69 69) u87 87),(R u79 Z2437 79),Z4879,Z6016⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6484,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u32 (R u28 Z1612 28) 32),(R u57 Z3020 57),(R Z5312 u124 124)⟩,⟨⟨Z548,Z7278,Z548,Z548⟩,Z1928,Z3451,(R (R Z5497 u114 114) u124 124)⟩,⟨Z797,Z2246,Z3881,Z5792⟩,⟨(R u7 Z1137 7),Z2493,(R Z4946 u114 114),Z6112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6240,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1288,Z2761,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R u65 Z415 65),Z6660,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1743,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z5404 u114 114)⟩,⟨⟨Z609,Z7787,Z609,Z609⟩,Z2030,Z3596,(R Z5560 u114 114)⟩,⟨(R Z940 u20 20),(R (R Z2320 u46 46) u61 61),(R Z4782 u124 124),(R (R Z5841 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6316,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1390 u92 92),Z2826,Z5268⟩,⟨⟨Z476,Z6789,Z476,Z476⟩,(R u100 Z1853 100),Z3322,Z5430⟩,⟨Z683,(R u121 Z2126 121),Z3722,(R Z5719 u114 114)⟩,⟨Z1025,Z2401,(R Z4853 u114 114),Z5956⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6420,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1498 u94 94),(R u121 Z2955 121),(R Z5295 u120 120)⟩,⟨⟨(R Z514 u15 15),Z7059,(R Z514 u15 15),(R Z514 u15 15)⟩,Z1894,Z3384,(R Z5476 u115 115)⟩,⟨(R u79 (R u71 Z749 71) 79),Z2212,Z3840,(R Z5752 u124 124)⟩,⟨Z1077,Z2454,(R Z4886 u120 120),Z6040⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6512,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u1 Z1663 1),(R u57 Z3030 57),Z5336⟩,⟨⟨Z553,Z7456,Z553,Z553⟩,Z1957,Z3469,(R Z5503 u120 120)⟩,⟨(R u1 Z817 1),Z2254,Z4221,(R (R Z5804 u114 114) u120 120)⟩,⟨(R u7 Z1145 7),Z2504,Z4958,Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6260,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1336 u92 92) u94 94),(R Z2770 u118 118),(R Z5205 u120 120)⟩,⟨⟨(R u65 Z430 65),Z6688,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1756,(R (R Z3234 u61 61) u64 64),(R Z5412 u120 120)⟩,⟨⟨(R Z625 u15 15),Z7793,(R Z625 u15 15),(R Z625 u15 15)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3644,(R (R Z5574 u114 114) u120 120)⟩,⟨(R u84 Z997 84),Z2346,Z4799,(R (R (R Z5855 u114 114) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6332,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 (R u28 Z1395 28) 32),Z2830,(R Z5275 u124 124)⟩,⟨⟨Z480,Z6857,Z480,Z480⟩,(R u116 (R u100 Z1860 100) 116),Z3333,Z5460⟩,⟨(R Z701 u94 94),(R (R Z2157 u46 46) u58 58),Z3752,(R Z5729 u120 120)⟩,⟨Z1044,Z2407,(R Z4862 u114 114),Z5976⟩⟩,⟨⟨⟨Z247,Z6440,Z247,Z247⟩,(R u32 Z1557 32),(R u121 Z2960 121),(R (R Z5300 u114 114) u120 120)⟩,⟨⟨Z522,Z7193,Z522,Z522⟩,Z1903,Z3422,(R Z5482 u114 114)⟩,⟨(R u32 Z770 32),Z2237,Z3859,(R Z5759 u124 124)⟩,⟨Z1108,Z2472,(R (R Z4892 u114 114) u124 124),Z6056⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6576,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1692 65),(R u121 Z3056 121),Z5375⟩,⟨⟨Z557,Z7534,Z557,Z557⟩,(R Z1974 u118 118),Z3501,(R Z5507 u120 120)⟩,⟨(R u65 Z849 65),(R u100 Z2270 100),(R (R Z4685 u114 114) u124 124),(R Z5810 u115 115)⟩,⟨Z1182,(R u57 Z2521 57),(R Z4964 u124 124),Z6180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6276,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1341,(R u62 (R u54 Z2781 54) 62),Z5221⟩,⟨⟨Z453,Z6725,Z453,Z453⟩,Z1791,Z3263,Z5422⟩,⟨Z653,(R u57 Z2095 57),Z3665,(R (R Z5578 u115 115) u120 120)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u126 Z2382 126),Z4806,(R (R Z5861 u114 114) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6352,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u32 (R u28 Z1406 28) 32),(R (R (R (R Z2874 u87 87) u103 103) u115 115) u120 120),(R Z5280 u115 115)⟩,⟨⟨Z484,Z6909,Z484,Z484⟩,(R u116 (R u100 Z1864 100) 116),Z3355,Z5464⟩,⟨(R u79 (R u71 Z733 71) 79),Z2183,Z3760,(R Z5735 u120 120)⟩,⟨Z1056,(R Z2425 u15 15),Z4869,Z5996⟩⟩,⟨⟨⟨Z290,Z6468,Z290,Z290⟩,Z1592,(R u121 Z2964 121),(R Z5307 u120 120)⟩,⟨⟨Z535,Z7262,Z535,Z535⟩,(R (R Z1921 u69 69) u103 103),Z3441,(R Z5492 u124 124)⟩,⟨(R Z780 u15 15),Z2241,Z3866,(R (R Z5776 u114 114) u120 120)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2485,Z4928,Z6080⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6592,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1701 65),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5384 u114 114)⟩,⟨⟨Z564,Z7601,Z564,Z564⟩,(R u7 Z1984 7),Z3524,Z5538⟩,⟨(R Z885 u20 20),(R u100 Z2277 100),Z4769,(R (R Z5825 u114 114) u120 120)⟩,⟨(R u57 Z1248 57),(R (R Z2556 u114 114) u115 115),Z5011,Z6200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6224,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1274 121),(R u54 Z2722 54),Z5035⟩,⟨⟨Z387,Z6644,Z387,Z387⟩,(R Z1735 u36 36),(R u126 Z3195 126),(R Z5397 u114 114)⟩,⟨⟨(R Z597 u92 92),Z7777,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u7 Z1995 7),Z3589,Z5551⟩,⟨(R u84 Z904 84),Z2310,Z4777,Z5834⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6300,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1384,(R u62 (R u54 Z2790 54) 62),(R Z5262 u114 114)⟩,⟨⟨Z470,Z6755,Z470,Z470⟩,(R u116 (R u100 Z1850 100) 116),Z3319,Z5427⟩,⟨(R (R Z676 u30 30) u46 46),(R u121 Z2121 121),Z3710,(R Z5586 u124 124)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u126 Z2393 126),(R Z4820 u114 114),(R (R Z5869 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z6404,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5288⟩,⟨⟨Z492,Z6937,Z492,Z492⟩,Z1885,Z3376,(R Z5471 u124 124)⟩,⟨(R u79 (R u71 Z745 71) 79),Z2189,Z3833,(R Z5748 u124 124)⟩,⟨(R Z1074 u69 69),(R u79 Z2443 79),(R Z4880 u120 120),Z6020⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6492,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u32 Z1614 32),(R u57 Z3021 57),(R Z5321 u114 114)⟩,⟨⟨(R u28 Z549 28),Z7296,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1931,Z3452,(R Z5498 u114 114)⟩,⟨(R (R Z810 u72 72) u96 96),Z2248,Z3882,Z5795⟩,⟨(R u7 Z1139 7),Z2498,(R Z4949 u120 120),Z6116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6244,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1291 28),(R Z2766 u118 118),(R Z5050 u115 115)⟩,⟨⟨(R u65 Z418 65),Z6664,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u100 Z1749 100),Z3231,(R (R Z5405 u114 114) u120 120)⟩,⟨⟨(R Z620 u15 15),Z7788,(R Z620 u15 15),(R Z620 u15 15)⟩,Z2044,Z3620,Z5562⟩,⟨(R Z942 u20 20),Z2336,Z4783,(R Z5846 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6320,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1391 u92 92),Z2827,Z5270⟩,⟨⟨Z477,Z6852,Z477,Z477⟩,(R u116 (R u100 Z1854 100) 116),Z3324,Z5456⟩,⟨Z689,(R u121 Z2128 121),Z3735,Z5724⟩,⟨Z1027,Z2402,(R Z4856 u120 120),Z5964⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6424,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1553,(R u121 Z2956 121),(R Z5296 u124 124)⟩,⟨⟨(R Z515 u15 15),Z7071,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1895,Z3385,(R Z5479 u124 124)⟩,⟨(R u79 (R u71 Z751 71) 79),Z2220,Z3841,Z5754⟩,⟨(R u54 Z1080 54),Z2459,(R Z4887 u124 124),Z6044⟩⟩,⟨⟨⟨(R u7 Z309 7),Z6524,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u1 Z1666 1),(R u57 Z3031 57),(R Z5367 u114 114)⟩,⟨⟨(R u28 Z554 28),Z7457,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1963,Z3471,(R Z5504 u124 124)⟩,⟨(R u1 Z823 1),Z2255,Z4367,(R (R Z5805 u114 114) u124 124)⟩,⟨(R u7 Z1146 7),Z2505,(R Z4960 u114 114),Z6168⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6264,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1337 u92 92) u94 94),(R u62 (R u54 Z2774 54) 62),Z5208⟩,⟨⟨Z436,Z6700,Z436,Z436⟩,Z1765,Z3257,(R (R Z5415 u120 120) u124 124)⟩,⟨⟨(R u79 Z637 79),Z7795,(R u79 Z637 79),(R u79 Z637 79)⟩,Z2083,Z3645,(R (R Z5575 u114 114) u124 124)⟩,⟨(R u84 Z999 84),Z2347,Z4803,(R (R Z5857 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6336,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 (R u28 Z1400 28) 32),Z2836,Z5277⟩,⟨⟨Z481,Z6858,Z481,Z481⟩,(R u116 (R u100 Z1861 100) 116),Z3351,(R Z5461 u120 120)⟩,⟨(R Z702 u94 94),(R (R Z2159 u46 46) u58 58),Z3754,(R Z5730 u124 124)⟩,⟨Z1046,Z2412,(R Z4865 u120 120),Z5980⟩⟩,⟨⟨⟨Z268,Z6448,Z268,Z268⟩,(R u32 Z1558 32),(R u121 Z2961 121),(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u79 Z525 79),Z7198,(R u79 Z525 79),(R u79 Z525 79)⟩,Z1905,Z3425,(R Z5483 u115 115)⟩,⟨Z771,Z2238,Z3860,(R Z5768 u114 114)⟩,⟨Z1114,(R (R Z2477 u46 46) u64 64),(R Z4899 u124 124),Z6060⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6580,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1694 65),(R u121 Z3057 121),(R Z5376 u114 114)⟩,⟨⟨(R u28 Z558 28),Z7535,(R u28 Z558 28),(R u28 Z558 28)⟩,(R Z1975 u118 118),Z3503,(R Z5508 u124 124)⟩,⟨(R u65 Z854 65),Z2272,(R (R Z4687 u114 114) u124 124),(R (R Z5814 u120 120) u124 124)⟩,⟨(R Z1205 u20 20),(R u57 Z2522 57),Z4965,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6280,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u28 Z1346 28),(R u62 (R u54 Z2783 54) 62),Z5227⟩,⟨⟨Z459,Z6726,Z459,Z459⟩,(R u100 Z1793 100),(R u126 Z3293 126),Z5423⟩,⟨Z654,(R u121 Z2112 121),Z3666,(R Z5580 u115 115)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u126 Z2386 126),(R Z4807 u114 114),(R (R Z5862 u114 114) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6360,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u32 (R u28 Z1407 28) 32),(R (R (R Z2875 u87 87) u103 103) u120 120),(R Z5282 u120 120)⟩,⟨⟨Z485,Z6911,Z485,Z485⟩,(R u100 Z1866 100),Z3357,Z5465⟩,⟨(R u79 (R u71 Z736 71) 79),Z2185,Z3762,(R Z5736 u124 124)⟩,⟨Z1058,(R Z2427 u15 15),(R Z4870 u114 114),Z6004⟩⟩,⟨⟨⟨Z291,Z6472,Z291,Z291⟩,(R u79 Z1598 79),(R u126 (R u121 Z2997 121) 126),(R Z5308 u124 124)⟩,⟨⟨(R u79 Z538 79),Z7264,(R u79 Z538 79),(R u79 Z538 79)⟩,(R (R Z1923 u69 69) u103 103),Z3443,Z5493⟩,⟨(R u79 Z785 79),Z2242,Z3868,(R (R Z5777 u114 114) u124 124)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2486,Z4929,Z6092⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6600,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1703 65),(R u126 (R u121 Z3151 121) 126),(R Z5385 u115 115)⟩,⟨⟨(R u28 Z565 28),Z7604,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u7 Z1986 7),Z3545,(R Z5539 u120 120)⟩,⟨(R u84 Z891 84),(R u100 Z2279 100),Z4770,(R (R Z5826 u114 114) u124 124)⟩,⟨(R u121 Z1265 121),(R u54 Z2579 54),(R Z5015 u114 114),Z6208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15491 ok15491)
