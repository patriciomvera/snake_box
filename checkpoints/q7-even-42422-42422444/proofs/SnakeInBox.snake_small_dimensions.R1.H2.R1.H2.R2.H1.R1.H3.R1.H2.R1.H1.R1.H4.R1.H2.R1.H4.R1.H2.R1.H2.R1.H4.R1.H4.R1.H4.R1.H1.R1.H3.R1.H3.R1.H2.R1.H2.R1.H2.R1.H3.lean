import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s26541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530078236) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 7231754255613330292744) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1531272257522516036) (lf 91264834125856) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3277083)) (node (node (lf 79174032212100) (lf 100059182432300) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388643) (lf 828737103596027912) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 8191327237512327004198) (lf 52232909840411) (lf 52232909840411)) (lf 3457357)) (node (node (lf 10403094675) (lf 136351656132662) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 8191102043237306908684) (lf 15235326147) (lf 15235326147)) (lf 13208400242012121219142) (lf 3441023)) (node (node (lf 18143888187405) (lf 131956831207496) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410416455883) (lf 909808493958610964) (lf 120410416455883) (lf 120410416455883)) (lf 2023651) (lf 123159530528852))) (node (node (node (lf 1335429) (lf 100059182366760) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 7453151213295266594824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 7969741127546529169444) (lf 52232775720983) (lf 52232775720983)) (lf 3309863)) (node (node (lf 79174300680324) (lf 136353669611564) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015777091751) (lf 8191327221019652587528) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087583) (lf 7969885253729721565240) (lf 6376087583) (lf 6376087583)) (lf 3424599)) (node (node (lf 14295408773) (lf 1035951071812173878) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311491) (lf 8191264172823892541452) (lf 125907840311491) (lf 125907840311491)) (lf 135805726941351) (lf 116557292929064)) (node (node (lf 12819095703) (lf 1026943874570682452) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 8191120063133374562326) (lf 44535388872717) (lf 44535388872717)) (lf 16712130743) (lf 136354072715354))) (node (node (node (lf 4630585349) (lf 125351036928040) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 7010456377123196321800) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415303) (lf 7305793448880598712356) (lf 135804250415303) (lf 135804250415303)) (lf 3424565)) (node (node (lf 1433739) (lf 1035927976698888244) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 8781316788803793485836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313240) (lf 972886377069412422) (lf 15101313240) (lf 15101313240)) (lf 3375461)) (node (node (lf 7896026205551422750854) (lf 136353803845690) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 56630687899719) (lf 747678904554356756) (lf 56630687899719) (lf 56630687899719)) (lf 1630363545429098538) (lf 16644104236)) (node (node (lf 11476983971) (lf 1117018066275565654) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 747682203089240090) (lf 7449731147) (lf 7449731147)) (lf 3260675) (lf 131956831207435))) (node (node (node (lf 1105927) (lf 123159664312360) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 7969732104954111623176) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 7453313359374526644262) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 5435957257) (lf 1035945568885194804) (lf 5435957257) (lf 5435957257)) (node (lf 11732412989545260630046) (lf 747674506507845644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15504007331) (lf 3309935)) (node (node (lf 118759605043336) (lf 123159664312392) (lf 118759605043336) (lf 118759605043336)) (node (lf 48933703852103) (lf 8191102047635353419796) (lf 48933703852103) (lf 48933703852103)) (lf 132507192090855) (lf 15033524282)) (node (node (lf 125355399856260) (lf 136354878718054) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 7305739400187512029210) (lf 5839167571) (lf 5839167571)) (lf 3162383) (lf 16643358748)))) (node (node (node (node (lf 548869) (lf 1035945568885194780) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 8190984947447971807240) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522401300) (lf 891813885987192864) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522845)) (node (node (lf 614411) (lf 16643424300) (lf 614411) (lf 614411)) (node (lf 1387139475112869908) (lf 7305766411889671651336) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 882802289357127728) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211601)) (node (node (lf 12013723795) (lf 131953609736246) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 7453250294686092181516) (lf 14161633475) (lf 14161633475)) (lf 15504007367) (lf 9060024348)) (node (node (lf 2214846487) (lf 1117009269511323724) (lf 2214846487) (lf 2214846487)) (node (lf 129207314784459) (lf 7010456384819777716246) (lf 129207314784459) (lf 129207314784459)) (lf 1859763) (lf 136353670062164))) (node (node (node (lf 1597575) (lf 125351036813352) (lf 1597575) (lf 1597575)) (node (lf 95668988559498) (lf 8781316786604770230280) (lf 95668988559498) (lf 95668988559498)) (node (lf 65427317907527) (lf 6789194542823244169252) (lf 65427317907527) (lf 65427317907527)) (lf 3162411)) (node (node (lf 385041) (lf 126458870415404) (lf 385041) (lf 385041)) (node (lf 105015642841255) (lf 6051198665889813790732) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195735) (lf 999900278654894136) (lf 123710025195735) (lf 123710025195735)) (lf 3227993)) (node (node (lf 10256632915856606773254) (lf 1117019163639726134) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182341) (lf 8781650055176219508748) (lf 125908377182341) (lf 125908377182341)) (lf 16175128805) (lf 126453166161960)) (node (node (lf 1297054836638056464) (lf 136354475966548) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13758972100) (lf 828744800177422358) (lf 13758972100) (lf 13758972100)) (lf 1117028512710705334) (lf 126458870685798))) (node (node (node (lf 2483200005) (lf 117653516124200) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 792708304429383688) (lf 4228243499) (lf 4228243499)) (node (lf 118211661586583) (lf 909817290051633188) (lf 118211661586583) (lf 118211661586583)) (lf 3359031)) (node (node (lf 1695879) (lf 16643473460) (lf 1695879) (lf 1695879)) (node (lf 171527639580712) (lf 8191029985643268849676) (lf 171527639580712) (lf 171527639580712)) (node (lf 1859683) (lf 8781650087062056714310) (lf 1859683) (lf 1859683)) (lf 3506533)) (node (node (lf 12416376969) (lf 126458870415418) (lf 12416376969) (lf 12416376969)) (node (lf 98531217785703672605851654) (lf 882786895388737556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411962059) (lf 126450682724363)) (node (node (lf 15235113123) (lf 1026943874973335642) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 882790193923620890) (lf 13893198023) (lf 13893198023)) (lf 3449251) (lf 136355146186763))) (node (node (node (lf 581639) (lf 1053962166686400552) (lf 581639) (lf 581639)) (node (lf 26941189365801) (lf 7231871349203642138632) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509781) (lf 8781478932684030279718) (lf 123709622509781) (lf 123709622509781)) (lf 3162439)) (node (node (lf 9731940489) (lf 126458870415412) (lf 9731940489) (lf 9731940489)) (node (lf 1564857) (lf 882782497342226444) (lf 1564857) (lf 1564857)) (lf 195719848542276) (lf 3391859)) (node (node (lf 50031738724379) (lf 136353803845704) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120437257) (lf 792714903646765076) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317913796814) (lf 16644137018)) (node (node (lf 56628540153895) (lf 1117019166726733924) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430150867) (lf 8781541976481743814682) (lf 14430150867) (lf 14430150867)) (lf 3293455) (lf 963870381587218460)))) (node (node (node (node (lf 548875) (lf 126458870415388) (lf 548875) (lf 548875)) (node (lf 31339370061861) (lf 666607513789169672) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311307415701) (lf 107757508788256) (lf 119311307415701) (lf 119311307415701)) (lf 3277089)) (node (node (lf 1663115) (lf 136351656099884) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 882780299124572168) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 972874282441506864) (lf 120410684874907) (lf 120410684874907)) (lf 3375445)) (node (node (lf 7748434236364146507923) (lf 1080980471015964726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 42336097181763) (lf 7453313345080875483148) (lf 42336097181763) (lf 42336097181763)) (lf 16040911015) (lf 128652189450268)) (node (node (lf 4228112411) (lf 1117019165116121164) (lf 4228112411) (lf 4228112411)) (node (lf 8634004080183119200394) (lf 82468741054486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974951) (lf 1035945571099918422))) (node (node (node (lf 1335443) (lf 15032811560) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 6493929528659879837704) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151126) (lf 7010591500505180471332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440941)) (node (node (lf 647215) (lf 136354877718572) (lf 647215) (lf 647215)) (node (lf 135802505322663) (lf 6789068428839538032652) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025162911) (lf 891817185193279550) (lf 123710025162911) (lf 123710025162911)) (lf 3473755)) (node (node (lf 84023517546408279781031942) (lf 15032975418) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1026937276495052932) (lf 6125012668180596998164) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16108011748) (lf 16644104232)) (node (node (lf 2617548835) (lf 1117021364676280404) (lf 2617548835) (lf 2617548835)) (node (lf 13758922892) (lf 7305793441184017317910) (lf 13758922892) (lf 13758922892)) (lf 909375) (lf 16107962379))) (node (node (node (lf 11074084997) (lf 16106717224) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 74772159660040) (lf 7449600047) (lf 7449600047)) (node (lf 135804116066455) (lf 7010528451209908797478) (lf 135804116066455) (lf 135804116066455)) (lf 3309881)) (node (node (lf 7600842271574581133446) (lf 126450682888244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2039993) (lf 6789095450437302304780) (lf 2039993) (lf 2039993)) (lf 6913024067) (lf 3457383)) (node (node (lf 14563844233) (lf 136354877718586) (lf 14563844233) (lf 14563844233)) (node (lf 963883583311200390) (lf 6493992585651732906004) (lf 963883583311200390) (lf 963883583311200390)) (lf 130857656139978) (lf 16644137012)) (node (node (lf 55528357437477) (lf 1117019166055645274) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714439) (lf 6789140494130157486106) (lf 16040714439) (lf 16040714439)) (lf 3260681) (lf 2953117724))) (node (node (node (lf 1630343) (lf 16107962408) (lf 1630343) (lf 1630343)) (node (lf 1369121227842846736) (lf 8191102041038283653128) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101272279) (lf 882796791798988838) (lf 15101272279) (lf 15101272279)) (lf 3293511)) (node (node (lf 1204243) (lf 1035953265466703924) (lf 1204243) (lf 1204243)) (node (lf 12752191664) (lf 6789140486433576091660) (lf 12752191664) (lf 12752191664)) (lf 195719848296484) (lf 3252619)) (node (node (lf 86871821664394) (lf 125359358771272) (lf 86871821664394) (lf 86871821664394)) (node (lf 12101460469257547055112) (lf 8191183112428646236180) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1080995317645164718) (lf 15033491528)) (node (node (lf 88859811084653856798556166) (lf 136355549888618) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698602707) (lf 747687700647411744) (lf 14698602707) (lf 14698602707)) (lf 3162391) (lf 131953609588764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136354743484444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606218145828) (lf 6789068426640514777096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 117112082825364) (lf 6494001601647080685604) (lf 117112082825364) (lf 117112082825364)) (lf 3162407)) (node (node (lf 80999653353768227677749252) (lf 16106717228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 8781541966586139164680) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 7453367412465659838520) (lf 120410617757850) (lf 120410617757850)) (lf 3490133)) (node (node (lf 46732801187861) (lf 1117010367546572854) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 7453376395475658784780) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526599) (lf 9060122664)) (node (node (lf 6375858207) (lf 8412679184486756958292) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 6789149499130388987926) (lf 1679437) (lf 1679437)) (lf 7986798647) (lf 123159932780555))) (node (node (node (lf 1089541) (lf 1026920777309929512) (lf 1089541) (lf 1089541)) (node (lf 1351104630041640972) (lf 675614716265152520) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311441748119) (lf 7969822192339821985828) (lf 119311441748119) (lf 119311441748119)) (lf 3244337)) (node (node (lf 1302673) (lf 954863182198259764) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 7453151215494289850380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708973726) (lf 7969885260326791331908) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277151)) (node (node (lf 14429708439) (lf 136353132675130) (lf 14429708439) (lf 14429708439)) (node (lf 47833655337027) (lf 7231817312605183361044) (lf 47833655337027) (lf 47833655337027)) (lf 1925227) (lf 15033524268)) (node (node (lf 11208532131) (lf 1026943874704900182) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 909809593470238742) (lf 6376005711) (lf 6376005711)) (lf 3162371) (lf 16644833419))) (node (node (node (lf 13221601413) (lf 136353132675112) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 6789140484234552836104) (lf 16040468655) (lf 16040468655)) (node (lf 9076770979996205891734) (lf 7969786164642314584102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3506491)) (node (node (lf 3288473613) (lf 123159530078260) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629402) (lf 693631313797922828) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15772459235) (lf 3539307)) (node (node (lf 118757323341960) (lf 136353132675144) (lf 118757323341960) (lf 118757323341960)) (node (lf 8486466157489704943750) (lf 8191093040436098662420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071985919098699946) (lf 981884783653765174)) (node (node (lf 11074289796) (lf 1053967672163516516) (lf 11074289796) (lf 11074289796)) (node (lf 12396576851988690042896) (lf 6789167515727921758234) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195149) (lf 125351036780572))) (node (node (node (lf 79791760605864921497911300) (lf 136354743484456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 792708306576998408) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 8781541983078813581350) (lf 16711885013) (lf 16711885013)) (lf 3195211)) (node (node (lf 5570207763) (lf 136355146186804) (lf 5570207763) (lf 5570207763)) (node (lf 5033746499) (lf 6272640659568023879692) (lf 5033746499) (lf 5033746499)) (lf 125909249589412) (lf 3416479)) (node (node (lf 981871590588432522) (lf 16644833352) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99740291179273090748661770) (lf 882786896194338836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811091) (lf 1035940071326973963)) (node (node (lf 127005875298467) (lf 630578716770140168) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 90165322481696) (lf 14698569875) (lf 14698569875)) (lf 3293463) (lf 15032975388))))) (node (node (node (node (node (lf 90117) (lf 136353669611548) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 7305541231908302716936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522515988) (lf 96762392346656) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3375389)) (node (node (lf 106507) (lf 4832264236) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 7969822176946659196936) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 7010591503803715354666) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490125)) (node (node (lf 12013707411) (lf 963870381587365942) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 6789167508031340363788) (lf 13624729795) (lf 13624729795)) (lf 13208400242012121219110) (lf 9060024331)) (node (node (lf 1279038238836817932) (lf 136354877718600) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129206509478091) (lf 972858889278717972) (lf 129206509478091) (lf 129206509478091)) (lf 2023635) (lf 1035944469373550603))) (node (node (node (lf 1597573) (lf 4832198696) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 666607517010395144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 8191102056431446442020) (lf 48934106488855) (lf 48934106488855)) (lf 3326247)) (node (node (lf 918813498284261508) (lf 136353803845676) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091735) (lf 5534689831825006821388) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054863) (lf 8191246182614638837816) (lf 6376054863) (lf 6376054863)) (lf 3490135)) (node (node (lf 116558232961156) (lf 131956429209654) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182403) (lf 8781559983183671934988) (lf 125908377182403) (lf 125908377182403)) (lf 131407143297191) (lf 117656804573224)) (node (node (lf 14966579351) (lf 1035951073825439828) (lf 14966579351) (lf 14966579351)) (node (lf 1495237412451287052) (lf 792716003158392854) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16577781975) (lf 125359359058020))) (node (node (node (lf 1409392645) (lf 16643473448) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 8781343808202534502408) (lf 4228259887) (lf 4228259887)) (node (lf 119311441649815) (lf 891802891542118436) (lf 119311441649815) (lf 119311441649815)) (lf 3473717)) (node (node (lf 1695883) (lf 131953609588788) (lf 1695883) (lf 1695883)) (node (lf 1515577) (lf 5682272791614206427148) (lf 1515577) (lf 1515577)) (node (lf 1843422) (lf 999907975236288582) (lf 1843422) (lf 1843422)) (lf 3391845)) (node (node (lf 10134659209) (lf 123159932780602) (lf 10134659209) (lf 10134659209)) (node (lf 56630687883331) (lf 792714901499150356) (lf 56630687883331) (lf 56630687883331)) (lf 1630363545428901930) (lf 16643358731)) (node (node (lf 12013854883) (lf 1117019165787209814) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 792718200034033690) (lf 6375989319) (lf 6375989319)) (lf 3285391) (lf 136354877988966))) (node (node (node (lf 73735) (lf 136353803845672) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 8191093033839028895752) (lf 16040452263) (lf 16040452263)) (node (lf 1549287205854937160) (lf 828753596270444582) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3195205)) (node (node (lf 3288604689) (lf 136353803845684) (lf 3288604689) (lf 3288604689)) (node (lf 12819292335) (lf 792710503452639244) (lf 12819292335) (lf 12819292335)) (lf 15772442819) (lf 3342703)) (node (node (lf 1269787) (lf 1026938369496236104) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 6789167512429386874900) (lf 44535120453641) (lf 44535120453641)) (lf 132507192090831) (lf 128652189450298)) (node (node (lf 15302172804) (lf 131957100642410) (lf 15302172804) (lf 15302172804)) (node (lf 6107603027) (lf 828746999200677914) (lf 6107603027) (lf 6107603027)) (lf 3211535) (lf 125351036878876)))) (node (node (node (node (lf 548871) (lf 136353803845660) (lf 548871) (lf 548871)) (node (lf 31339370061863) (lf 8781280757807751200776) (lf 31339370061863) (lf 31339370061863)) (node (lf 119311307530437) (lf 101160438923296) (lf 119311307530437) (lf 119311307530437)) (lf 3178785)) (node (node (lf 1155211) (lf 123157516566572) (lf 1155211) (lf 1155211)) (node (lf 11363446580124630417428) (lf 855758701360300040) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610245066955) (lf 891809488611885104) (lf 122610245066955) (lf 122610245066955)) (lf 3244369)) (node (node (lf 14161207443) (lf 136351656247350) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 8191147079233580695564) (lf 15235375299) (lf 15235375299)) (lf 15504007335) (lf 100064886702108)) (node (node (lf 4228128799) (lf 1117010369022967884) (lf 4228128799) (lf 4228128799)) (node (lf 129207314800843) (lf 8191048005539336503318) (lf 129207314800843) (lf 129207314800843)) (lf 1728691) (lf 123159664713814))) (node (node (node (lf 1204363) (lf 16643358760) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 675614713043927048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 52232641372183) (lf 7305703376888051138596) (lf 52232641372183) (lf 52232641372183)) (lf 3195179)) (node (node (lf 385035) (lf 16107962412) (lf 385035) (lf 385035)) (node (lf 105015642841239) (lf 6124985642184786214924) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 8191327247407931654200) (lf 123710025195727) (lf 123710025195727)) (lf 3277145)) (node (node (lf 10256777031044682629126) (lf 1117021362663014454) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1026937276964839618) (lf 7305586274501646270484) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16711999717) (lf 128652189450280)) (node (node (lf 158331889238032) (lf 8486529211176512684116) (lf 158331889238032) (lf 158331889238032)) (node (lf 112713499443340) (lf 8191183113528157863958) (lf 112713499443340) (lf 112713499443340)) (lf 16712130777) (lf 126458870415371))) (node (node (node (lf 4630683653) (lf 15032975400) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 828737101985218568) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068487) (lf 972867685371740196) (lf 135804653068487) (lf 135804653068487)) (lf 3408183)) (node (node (lf 1433759) (lf 117653516124212) (lf 1433759) (lf 1433759)) (node (lf 1515703) (lf 6051225687487578062860) (lf 1515703) (lf 1515703)) (node (lf 6913040483) (lf 999917870841004112) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 14563860617) (lf 16107962426) (lf 14563860617) (lf 14563860617)) (node (lf 98531217821735768226848774) (lf 891794094777696276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411962027) (lf 16643424263)) (node (node (lf 8338730055520019054755) (lf 131956429504602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972619) (lf 891797393312579610) (lf 14966972619) (lf 14966972619)) (lf 3178761) (lf 136355146457194))) (node (node (node (lf 1122439) (lf 136354072313896) (lf 1122439) (lf 1122439)) (node (lf 26941055115281) (lf 7305658325498614562824) (lf 26941055115281) (lf 26941055115281)) (node (lf 136903762043093) (lf 8191210143922015158310) (lf 136903762043093) (lf 136903762043093)) (lf 3211591)) (node (node (lf 11879456909) (lf 128657893703732) (lf 11879456909) (lf 11879456909)) (node (lf 1564849) (lf 891789696731185164) (lf 1564849) (lf 1564849)) (lf 195719848542244) (lf 3424627)) (node (node (lf 50031738740763) (lf 123159932780616) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166948361) (lf 7010591491709087449108) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317913796782) (lf 112155286896647)) (node (node (lf 30239724199971) (lf 136355549839460) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698586323) (lf 8781559990880253329434) (lf 14698586323) (lf 14698586323)) (lf 3326223) (lf 123157516566556)))) (node (node (node (node (lf 286739) (lf 16107962396) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 6051198663690790535176) (lf 26940786647049) (lf 26940786647049)) (node (lf 118761551708356) (lf 108857020432416) (lf 118761551708356) (lf 118761551708356)) (lf 3293473)) (node (node (lf 1155085) (lf 16643473452) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 7969876220142187741192) (lf 34638441930791) (lf 34638441930791)) (node (lf 122060489244874) (lf 8191210153817619808312) (lf 122060489244874) (lf 122060489244874)) (lf 3391829)) (node (node (lf 1220629) (lf 1117009268034928694) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 8191183108030599725068) (lf 46734412161093) (lf 46734412161093)) (lf 16577781959) (lf 16644104220)) (node (node (lf 6375596059) (lf 1117021364139409484) (lf 6375596059) (lf 6375596059)) (node (lf 8634058124478226456714) (lf 6789140491931134230550) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974935) (lf 1035945568885194763))) (node (node (node (lf 1597587) (lf 126450682724392) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 6789077433839769534472) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038389123694614) (lf 7231952429390097743908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3457325)) (node (node (lf 81605370723245044590002182) (lf 136355146186796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322647) (lf 7010429357724455305228) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099679) (lf 8191246185913173721150) (lf 122610245099679) (lf 122610245099679)) (lf 3490139)) (node (node (lf 12282159251) (lf 125351037042746) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172895966150788) (lf 6493947549655459119124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16644882660) (lf 16643325963)) (node (node (lf 2885984291) (lf 136355549708372) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 882787995705966614) (lf 1695823) (lf 1695823)) (lf 778303) (lf 16644833287))) (node (node (node (lf 13221568645) (lf 16643588136) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 999873890375434248) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571270) (lf 6789194543922755797030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359035)) (node (node (lf 1187857) (lf 16106717236) (lf 1187857) (lf 1187857)) (node (lf 34638576115755) (lf 7010456379322219577356) (lf 34638576115755) (lf 34638576115755)) (lf 6913024035) (lf 3359083)) (node (node (lf 14564139157) (lf 136355146186810) (lf 14564139157) (lf 14564139157)) (node (lf 1035941177349128326) (lf 6789140490831622602772) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857656139946) (lf 918834388870463542)) (node (node (lf 55528894308389) (lf 1117021365078933594) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040845519) (lf 6272640667264605274138) (lf 16040845519) (lf 16040845519)) (lf 3293449) (lf 3489988636))) (node (node (node (lf 1122313) (lf 16644833320) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 6789194527430081380360) (lf 16174686383) (lf 16174686383)) (node (lf 16711885015) (lf 891803991053746214) (lf 16711885015) (lf 16711885015)) (lf 3342663)) (node (node (lf 1543675923) (lf 136354743484468) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 7231862344203410636812) (lf 1597507) (lf 1597507)) (lf 15369789637) (lf 3449251)) (node (node (lf 981871590588432522) (lf 126458870415432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663051) (lf 8781478922788425629716) (lf 1663051) (lf 1663051)) (lf 1076488969238724782) (lf 15032975371)) (node (node (lf 88859811120682653817520134) (lf 5460866824533992112136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134467) (lf 792723697592205344) (lf 14430134467) (lf 14430134467)) (lf 3211543) (lf 136351656099868)))) (node (node (node (node (lf 1106053) (lf 136354877718556) (lf 1106053) (lf 1106053)) (node (lf 10920724715757726105608) (lf 7010429355525432049672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 118761551593620) (lf 6789149506826970382372) (lf 118761551593620) (lf 118761551593620)) (lf 3211559)) (node (node (lf 81000833945388945089052676) (lf 16643588140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407855654) (lf 909801896888844296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999919527894007962) (lf 882806687403638840) (lf 999919527894007962) (lf 999919527894007962)) (lf 3539285)) (node (node (lf 10182981046450943836164) (lf 1008926175512969270) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926090784102505085681668) (lf 891789697402585100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407143526567) (lf 100064618266664)) (node (node (lf 10671579287) (lf 8486466160781729382484) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 747680006884605974) (lf 44535388921925) (lf 44535388921925)) (lf 7986667575) (lf 123159933182042))) (node (node (node (lf 872488965) (lf 131953609588776) (lf 872488965) (lf 872488965)) (node (lf 1351106279510409228) (lf 7969669054559328321544) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110881991) (lf 8191183121224739258404) (lf 122610110881991) (lf 122610110881991)) (lf 3309873)) (node (node (lf 1433745) (lf 963870381587218484) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 666609716033650700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 8781541999571487998020) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3318163)) (node (node (lf 14429905047) (lf 123159530078266) (lf 14429905047) (lf 14429905047)) (node (lf 56629748359235) (lf 7305604288900155785236) (lf 56629748359235) (lf 56629748359235)) (lf 61030076604459) (lf 126450682658827)) (node (node (lf 11476967587) (lf 1035951073959657558) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 972859988790345750) (lf 7449747535) (lf 7449747535)) (lf 3187075) (lf 1035953265466703883))) (node (node (node (lf 11074183301) (lf 123159530078248) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 7010501413119470108680) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061472918) (lf 7010591501604692099110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522875)) (node (node (lf 5435957261) (lf 1035944469373550644) (lf 5435957261) (lf 5435957261)) (node (lf 1414162721943142426) (lf 8191048000041778364428) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15369789635) (lf 3162479)) (node (node (lf 118759605059732) (lf 123159530078280) (lf 118759605059732) (lf 118759605059732)) (node (lf 44535120453701) (lf 6789149498030877360148) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 123157517230134)) (node (node (lf 15302172834) (lf 131956697989220) (lf 15302172834) (lf 15302172834)) (node (lf 1513254010252525584) (lf 7010528444612839030810) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3244301) (lf 16643325980))) (node (node (node (lf 9740205152082650513412) (lf 136354877718568) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 7969786148149640167432) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 909818389563260966) (lf 16711950553) (lf 16711950553)) (lf 3244363)) (node (node (lf 1812127763) (lf 16644964404) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 6789149493632830849036) (lf 13356277955) (lf 13356277955)) (lf 1892455) (lf 3359103)) (node (node (lf 18143888236565) (lf 1035953265466703944) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291233317385855918090) (lf 7453376399873705295892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 811059) (lf 136353132675083)) (node (node (lf 819750800901554310) (lf 6051162634893771505672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043744303020015894674) (lf 792724797103849504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326231) (lf 125351037042716))))) (node (node (node (node (node (lf 155653) (lf 123159664312348) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 7453115184498247565320) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544182333624451366932) (lf 855785088431357984) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3440925)) (node (node (lf 221195) (lf 15032811564) (lf 221195) (lf 221195)) (node (lf 100067571941522) (lf 8191183105831576469512) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558297154224275482) (lf 8781478934883053535274) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3539277)) (node (node (lf 14161191059) (lf 123157516714038) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 7010528436916257636364) (lf 14161600707) (lf 14161600707)) (lf 13208400238163494748198) (lf 100064618266635)) (node (node (lf 1302559) (lf 136355146186824) (lf 1302559) (lf 1302559)) (node (lf 120410282221763) (lf 693636808134836246) (lf 120410282221763) (lf 120410282221763)) (lf 2023603) (lf 136353670029396))) (node (node (node (lf 1204359) (lf 116553870049320) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 7969660047360073564168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641470535) (lf 6789167521225479897124) (lf 52232641470535) (lf 52232641470535)) (lf 3408169)) (node (node (lf 112159850864778) (lf 136354072313900) (lf 112159850864778) (lf 112159850864778)) (node (lf 101717107859607) (lf 5682263784414951669772) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054815) (lf 8781560007372927746104) (lf 6376054815) (lf 6376054815)) (lf 3178841)) (node (node (lf 1237015) (lf 136354475720758) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 999876089399083020) (lf 125908377247941) (lf 125908377247941)) (lf 135805189808295) (lf 15033491496)) (node (node (lf 14966841503) (lf 1053965472334954580) (lf 14966841503) (lf 14966841503)) (node (lf 1495239061920055308) (lf 8191147084731138834454) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16577781943) (lf 125359358771211))) (node (node (node (lf 2483134469) (lf 112155286896680) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 738665108095631368) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 7969885242734605287460) (lf 122609976631495) (lf 122609976631495)) (lf 3506485)) (node (node (lf 1302663) (lf 136351656099892) (lf 1302663) (lf 1302663)) (node (lf 31339772813353) (lf 6272568601973985820684) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101313240) (lf 1071965570347958342) (lf 15101313240) (lf 15101313240)) (lf 3424613)) (node (node (lf 12416376981) (lf 136354072313914) (lf 12416376981) (lf 12416376981)) (node (lf 56630687948871) (lf 828743699054985236) (lf 56630687948871) (lf 56630687948871)) (lf 1630361895557480490) (lf 16644137004)) (node (node (lf 15235080355) (lf 1117021364810498134) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 828746997589868570) (lf 7449731143) (lf 7449731143)) (lf 3318163) (lf 136354877718539))) (node (node (node (lf 188423) (lf 123159932780584) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 6494001586253917896712) (lf 16040583343) (lf 16040583343)) (node (lf 189121973370952) (lf 7969822193439333613606) (lf 189121973370952) (lf 189121973370952)) (lf 3227973)) (node (node (lf 5436088337) (lf 136354072313908) (lf 5436088337) (lf 5436088337)) (node (lf 12819292319) (lf 828739301008474124) (lf 12819292319) (lf 12819292319)) (lf 15772442787) (lf 3482023)) (node (node (lf 32437673631771) (lf 1035945568885194824) (lf 32437673631771) (lf 32437673631771)) (node (lf 48933166964745) (lf 7305676346494193844244) (lf 48933166964745) (lf 48933166964745)) (lf 132507192090799) (lf 16644104250)) (node (node (lf 1368103) (lf 136355147153514) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 8191183115727181119514) (lf 6107619411) (lf 6107619411)) (lf 3244303) (lf 16643424284)))) (node (node (node (node (lf 155659) (lf 123159932780572) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 5534689829625983565832) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530389) (lf 1071957873766367264) (lf 119311307530389) (lf 119311307530389)) (lf 3211553)) (node (node (lf 1269899) (lf 1026920777309929516) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 7305793433487435923464) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 7969885249331675054128) (lf 122610245066907) (lf 122610245066907)) (lf 3260753)) (node (node (lf 12013756563) (lf 1117004869988352054) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 7010591487311040937996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16577847527) (lf 15033491484)) (node (node (lf 6375612447) (lf 1026943874033811532) (lf 6375612447) (lf 6375612447)) (node (lf 129207314768067) (lf 855766396733489174) (lf 129207314768067) (lf 129207314768067)) (lf 135255098540210) (lf 123159664312331))) (node (node (node (lf 1335435) (lf 100059182432296) (lf 1335435) (lf 1335435)) (node (lf 128654538793098) (lf 6051207670890045292552) (lf 128654538793098) (lf 128654538793098)) (node (lf 65426780905495) (lf 792723699739787300) (lf 65426780905495) (lf 65426780905495)) (lf 3244331)) (node (node (lf 385055) (lf 16644833324) (lf 385055) (lf 385055)) (node (lf 100617327796375) (lf 6272559594774731063308) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195679) (lf 7305793463174249873470) (lf 123710025195679) (lf 123710025195679)) (lf 3359067)) (node (node (lf 10256777044238822162438) (lf 136355549462582) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 954875284410613892) (lf 675621313334919188) (lf 954875284410613892) (lf 954875284410613892)) (lf 16712081639) (lf 16106455051)) (node (node (lf 158331889221648) (lf 1117018066141347924) (lf 158331889221648) (lf 158331889221648)) (node (lf 13758972044) (lf 8191210135125922136086) (lf 13758972044) (lf 13758972044)) (lf 16711884985) (lf 128657893703691))) (node (node (node (lf 9463472261) (lf 125351037042728) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 882780298318970888) (lf 4228243495) (lf 4228243495)) (node (lf 122609976533143) (lf 8191327236412815376420) (lf 122609976533143) (lf 122609976533143)) (lf 3424567)) (node (node (lf 1695903) (lf 15032975412) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 6125012663782550487052) (lf 16711622839) (lf 16711622839)) (lf 7181475939) (lf 3359079)) (node (node (lf 14564139159) (lf 16644833338) (lf 14564139159) (lf 14564139159)) (node (lf 98531217821735768159698950) (lf 81369229426708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411765419) (lf 16644104244)) (node (node (lf 1351717) (lf 136354476015706) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 84667764310042) (lf 16040714443) (lf 16040714443)) (lf 3211529) (lf 16644964363))) (node (node (node (lf 1237127) (lf 125359358771240) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 747672310303211528) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384981) (lf 8781505954281794551846) (lf 14564384981) (lf 14564384981)) (lf 3227975)) (node (node (lf 11879456905) (lf 16107962420) (lf 11879456905) (lf 11879456905)) (node (lf 12819308721) (lf 76971182915596) (lf 12819308721) (lf 12819308721)) (lf 1603336999258325028) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 1053962166686400584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933703852041) (lf 7305739396888977145876) (lf 48933703852041) (lf 48933703852041)) (lf 8855513644349823500462) (lf 117653516124167)) (node (node (lf 56628540203047) (lf 1117021365884239974) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916739) (lf 8781623041275036631066) (lf 14295916739) (lf 14295916739)) (lf 3195157) (lf 1026920777309929500)))) (node (node (node (node (lf 548883) (lf 16644833308) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 6124985639985762959368) (lf 31338833158153) (lf 31338833158153)) (node (lf 118761551708308) (lf 972886377069330464) (lf 118761551708308) (lf 118761551708308)) (lf 3326241)) (node (node (lf 24740957888517) (lf 15032975404) (lf 24740957888517) (lf 24740957888517)) (node (lf 34638441930775) (lf 891787498379329544) (lf 34638441930775) (lf 34638441930775)) (node (lf 122060489244826) (lf 8781505964177399201848) (lf 122060489244826) (lf 122060489244826)) (lf 3424597)) (node (node (lf 29139004465171) (lf 1008923976489680950) (lf 29139004465171) (lf 29139004465171)) (node (lf 55530505183301) (lf 7231979437793722482700) (lf 55530505183301) (lf 55530505183301)) (lf 16577781927) (lf 16643227659)) (node (node (lf 4228112407) (lf 136355549642828) (lf 4228112407) (lf 4228112407)) (node (lf 8634058123378647646346) (lf 7231862349700968775702) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974903) (lf 1053959969877868630))) (node (node (node (lf 1597603) (lf 16643424296) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 7231799291609604079624) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110882003) (lf 7305739405685070168100) (lf 122610110882003) (lf 122610110882003)) (lf 3522861)) (node (node (lf 1187979) (lf 16644964396) (lf 1187979) (lf 1187979)) (node (lf 135801968320663) (lf 7231790286609372577804) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 8781650082664010203198) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3539291)) (node (node (lf 14429642899) (lf 16106717242) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276964839556) (lf 6789095454835348815892) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16644964582) (lf 16644137000)) (node (node (lf 6644080675) (lf 1008926177660452950) (lf 6644080675) (lf 6644080675)) (node (lf 5436465227) (lf 891795194960723990) (lf 5436465227) (lf 5436465227)) (lf 7449862207) (lf 16644833415))) (node (node (node (lf 10000375941) (lf 954875276826345512) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 6125057697579801018376) (lf 11879702695) (lf 11879702695)) (node (lf 8191327264458147414166) (lf 7305703377987562766374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440955)) (node (node (lf 1140957193) (lf 16643588148) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 7231817308207136849932) (lf 34638576050203) (lf 34638576050203)) (lf 7181459491) (lf 3391851)) (node (node (lf 14564139145) (lf 16644964410) (lf 14564139145) (lf 14564139145)) (node (lf 1035945575395639430) (lf 7305649324896429572116) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130857655943338) (lf 963870384875814966)) (node (node (lf 55528894341157) (lf 136355549757530) (lf 55528894341157) (lf 55528894341157)) (node (lf 1071978770998051014) (lf 6789149501329412243482) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326217) (lf 100059182333980))) (node (node (node (lf 9740061023700435124228) (lf 1035953265466703912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174686353) (lf 7231916385199915925512) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930389) (lf 7969885243834116915238) (lf 136904298930389) (lf 136904298930389)) (lf 3457353)) (node (node (lf 1812111379) (lf 131956831207476) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 7305649320498383061004) (lf 4765294659) (lf 4765294659)) (lf 15369789605) (lf 3187075)) (node (node (lf 119857371897994) (lf 128657893703752) (lf 119857371897994) (lf 119857371897994)) (node (lf 58829979623499) (lf 7305766418486741418004) (lf 58829979623499) (lf 58829979623499)) (lf 16175194289) (lf 126450682888203)) (node (node (lf 88859811120685952419553286) (lf 5534653800828964536328) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430134419) (lf 828752495148040224) (lf 14430134419) (lf 14430134419)) (lf 3227927) (lf 15032860700)))) (node (node (node (node (lf 1138821) (lf 136355146186780) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7231790284410349322248) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 7305658340891777351716) (lf 1761367) (lf 1761367)) (lf 3227943)) (node (node (lf 81000834017446539126980612) (lf 136353132675116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730988573316399126) (lf 972852292208951304) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 7453376419664914595896) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 10182981059645083369476) (lf 1117012566569861174) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681079912863791333380) (lf 8191246158425383026700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 127008828350631) (lf 100059182333963)) (node (node (lf 12819095707) (lf 1117010369559838804) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 7010528442413815775254) (lf 44535388921869) (lf 44535388921869)) (lf 16712130791) (lf 1035947767908483083))) (node (node (node (lf 1409359877) (lf 136351656099880) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 693629111553441800) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 8781478931584518651940) (lf 135804653084887) (lf 135804653084887)) (lf 3375413)) (node (node (lf 1695889) (lf 123157516566580) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 7969660049559096819724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 972885277557784644) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342687)) (node (node (lf 118209782145171) (lf 136353669611578) (lf 118209782145171) (lf 118209782145171)) (node (lf 47834058006599) (lf 693635711844433940) (lf 47834058006599) (lf 47834058006599)) (lf 58830516477995) (lf 126453166161964)) (node (node (lf 12013838499) (lf 131956429471830) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 999881586957221910) (lf 5302214727) (lf 5302214727)) (lf 3195139) (lf 136354743484427))) (node (node (node (lf 13221666949) (lf 1026937269984591912) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 7305649318299359805448) (lf 12819226795) (lf 12819226795)) (node (lf 9076798001593970114710) (lf 7231952430489609371686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277119)) (node (node (lf 2214731785) (lf 136353669611572) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 8781343810401557757964) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3244399)) (node (node (lf 972878684649324680) (lf 1026937269984591944) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 48933166964805) (lf 7305658332095684329492) (lf 48933166964805) (lf 48933166964805)) (lf 7449960551) (lf 123157517262902)) (node (node (lf 125355399856260) (lf 136354744500324) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513254010252492816) (lf 7010591495007622332442) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3260685) (lf 3490021404))) (node (node (node (lf 9740205152083120300038) (lf 136355146186792) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959857203) (lf 7231952413996934955016) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570708) (lf 972868784883367974) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3342667)) (node (node (lf 3422740499) (lf 123157516599350) (lf 3422740499) (lf 3422740499)) (node (lf 13624713411) (lf 7453232280287582666764) (lf 13624713411) (lf 13624713411)) (lf 61029808365639) (lf 3383707)) (node (node (lf 18143888236557) (lf 131956696973384) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 891794095449096212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 679987) (lf 136353133191244)) (node (node (lf 1035923583015338118) (lf 6124949611188743929864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 828753594659684384) (lf 1744981) (lf 1744981)) (lf 3162395) (lf 16643588124))))) (node (node (node (node (node (lf 286725) (lf 1026938369496236060) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 630578719991365640) (lf 31338833174565) (lf 31338833174565)) (node (lf 1531270608053633044) (lf 882806686598234144) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490077)) (node (node (lf 352267) (lf 126450682724396) (lf 352267) (lf 352267)) (node (lf 1387139475112869924) (lf 7231979435594699227144) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224209946) (lf 7305793455477668479024) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178833)) (node (node (lf 10403111059) (lf 1026920777310076982) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 7305676342096147333132) (lf 15235342531) (lf 15235342531)) (lf 16040911075) (lf 15033491467)) (node (node (lf 2214846491) (lf 16644964424) (lf 2214846491) (lf 2214846491)) (node (lf 129206375243971) (lf 6051225692985136201750) (lf 129206375243971) (lf 129206375243971)) (lf 1859795) (lf 136353669611531))) (node (node (node (lf 1335431) (lf 15032746024) (lf 1335431) (lf 1335431)) (node (lf 129204361715875) (lf 8191020976244990836744) (lf 129204361715875) (lf 129204361715875)) (node (lf 47834326425623) (lf 7453250307880231714852) (lf 47834326425623) (lf 47834326425623)) (lf 3457321)) (node (node (lf 112159649513604) (lf 125359358771244) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669479) (lf 666609712812425228) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913148743045081579550) (lf 972878680488017976) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211609)) (node (node (lf 47832447049751) (lf 1117018064128081974) (lf 47832447049751) (lf 47832447049751)) (node (lf 125907840311429) (lf 8781623033578455236620) (lf 125907840311429) (lf 125907840311429)) (lf 9076870067985174806694) (lf 126452897726504)) (node (node (lf 1297054836638056464) (lf 131956429455444) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 112713566560397) (lf 7231952421693516349462) (lf 112713566560397) (lf 112713566560397)) (lf 16577650871) (lf 125359359090788))) (node (node (node (lf 4630618117) (lf 116553870278696) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 747672307484590088) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 8781541981979301953572) (lf 122609976631447) (lf 122609976631447)) (lf 3522869)) (node (node (lf 1433735) (lf 15032860724) (lf 1433735) (lf 1433735)) (node (lf 171527639580724) (lf 675616915288408076) (lf 171527639580724) (lf 171527639580724)) (node (lf 1843416) (lf 8191327255104513048646) (lf 1843416) (lf 1843416)) (lf 3457381)) (node (node (lf 14563860629) (lf 125359358771258) (lf 14563860629) (lf 14563860629)) (node (lf 98530627489893313900199942) (lf 855765297221861396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13355938164155175485482) (lf 15033491508)) (node (node (lf 12013887651) (lf 136355549724758) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 855768595756744730) (lf 7449862223) (lf 7449862223)) (lf 3350935) (lf 136354878021734))) (node (node (node (lf 319495) (lf 1026940568519524392) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 6789149491433807593480) (lf 1450033) (lf 1450033)) (node (lf 189121973354568) (lf 8191183122324250886182) (lf 189121973354568) (lf 189121973354568)) (lf 3342661)) (node (node (lf 5436219409) (lf 125359358771252) (lf 5436219409) (lf 5436219409)) (node (lf 105015575691422) (lf 855760899175350284) (lf 105015575691422) (lf 105015575691422)) (lf 1876069) (lf 3359091)) (node (node (lf 32437539397651) (lf 131955757334600) (lf 32437539397651) (lf 32437539397651)) (node (lf 48933703852101) (lf 7305703368091958116372) (lf 48933703852101) (lf 48933703852101)) (lf 131407411994799) (lf 16643473419)) (node (node (lf 30239724216359) (lf 16644964576) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839151123) (lf 8191246166121964421146) (lf 5839151123) (lf 5839151123)) (lf 3260687) (lf 100060390408220)))) (node (node (node (node (lf 286731) (lf 125359358771228) (lf 286731) (lf 286731)) (node (lf 31338833174537) (lf 5682263782215928414216) (lf 31338833174537) (lf 31338833174537)) (node (lf 117112149942421) (lf 891820483057057824) (lf 117112149942421) (lf 117112149942421)) (lf 3244321)) (node (node (lf 1400971) (lf 131953609588780) (lf 1400971) (lf 1400971)) (node (lf 1387139475112755220) (lf 7453367386077380771848) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610245001371) (lf 909823887121399856) (lf 122610245001371) (lf 122610245001371)) (lf 3342673)) (node (node (lf 14161240211) (lf 1008922876978036790) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 7231952416195958210572) (lf 1613893) (lf 1613893)) (lf 16040911047) (lf 126450682527755)) (node (node (lf 2080595991) (lf 136354475901004) (lf 2080595991) (lf 2080595991)) (node (lf 8043708269824413548682) (lf 891795194289324054) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543) (lf 123159664746582))) (node (node (node (lf 1597579) (lf 4832264232) (lf 1597579) (lf 1597579)) (node (lf 128654337392778) (lf 6124994647185017716744) (lf 128654337392778) (lf 128654337392778)) (node (lf 103367511432038939215151174) (lf 7969786163542802956324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309867)) (node (node (lf 647199) (lf 136354743484460) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 6493920523659648335884) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162959) (lf 882809985938522174) (lf 123710025162959) (lf 123710025162959)) (lf 3440987)) (node (node (lf 10256777044239291965446) (lf 117653516124218) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1026932878448541828) (lf 6051225691885624573972) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16712081637) (lf 16107266088)) (node (node (lf 1335331) (lf 1117019165652992084) (lf 1335331) (lf 1335331)) (node (lf 112713499443340) (lf 8781505945485701529622) (lf 112713499443340) (lf 112713499443340)) (lf 136905708208312) (lf 16107962503))) (node (node (node (lf 10000343173) (lf 128649974579240) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 891787497707929608) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068439) (lf 6789167522324991524902) (lf 135804653068439) (lf 135804653068439)) (lf 3227961)) (node (node (lf 1695919) (lf 125351037042740) (lf 1695919) (lf 1695919)) (node (lf 16711622839) (lf 6272586616372495335436) (lf 16711622839) (lf 16711622839)) (lf 7181492323) (lf 3408231)) (node (node (lf 12416360585) (lf 136354743484474) (lf 12416360585) (lf 12416360585)) (node (lf 127008023044291) (lf 6125057704176870785044) (lf 127008023044291) (lf 127008023044291)) (lf 129207851638955) (lf 16643424267)) (node (node (lf 29140078370853) (lf 1117018066544001114) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972615) (lf 6125057707475405668378) (lf 14966972615) (lf 14966972615)) (lf 3227913) (lf 16644964491))) (node (node (node (lf 1368199) (lf 126458870415400) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 7969741112153366380552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930391) (lf 7305793449980110340134) (lf 136904298930391) (lf 136904298930391)) (lf 3260743)) (node (node (lf 96766755176584) (lf 16644833332) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515697) (lf 6272631652368769122316) (lf 1515697) (lf 1515697)) (lf 1603336999258325028) (lf 3539315)) (node (node (lf 85232590957989897410068490) (lf 136354072313928) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12101460473106039095364) (lf 828743700665794580) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1080995317913600174) (lf 15032975367)) (node (node (lf 88858040197222780681601030) (lf 136355549855846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 8781650062872800903194) (lf 14295916691) (lf 14295916691)) (lf 3227925) (lf 1035927976698888220)))) (node (node (node (node (lf 548899) (lf 1035953265466703900) (lf 548899) (lf 548899)) (node (lf 31339370061833) (lf 6493920521460625080328) (lf 31339370061833) (lf 31339370061833)) (node (lf 972894631594852500) (lf 111056043720736) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195173)) (node (node (lf 42334217805837) (lf 125351037042732) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 7969885227341442498568) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060489179290) (lf 7305793459875714990136) (lf 122060489179290) (lf 122060489179290)) (lf 3473749)) (node (node (lf 29139004465157) (lf 1080981570527608886) (lf 29139004465157) (lf 29139004465157)) (node (lf 55531042054213) (lf 7305793435686459179020) (lf 55531042054213) (lf 55531042054213)) (lf 15503777959) (lf 16644136988)) (node (node (lf 6375596055) (lf 1008923978502946900) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478159274122) (lf 738672807629848598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798679) (lf 136353804247126))) (node (node (node (lf 7158066364012550996100) (lf 123157516566568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510458404) (lf 7305586267904576503816) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311441748167) (lf 828752496758816804) (lf 119311441748167) (lf 119311441748167)) (lf 3178801)) (node (node (lf 1187975) (lf 100060390408244) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 7305577262904345001996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265145767599913156766) (lf 891820483728162884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162463)) (node (node (lf 12282224791) (lf 16643588154) (lf 12282224791) (lf 12282224791)) (node (lf 1630279) (lf 7010456383720266088468) (lf 1630279) (lf 1630279)) (lf 16644964580) (lf 100064886702124)) (node (node (lf 2886000675) (lf 1117012568717344854) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 7969885235038023893014) (lf 5436465223) (lf 5436465223)) (lf 1720439936224313406) (lf 16644833291))) (node (node (node (lf 11074117765) (lf 1026932871938015272) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 6493992579054663139336) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061571222) (lf 792724799251415078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473723)) (node (node (lf 2214731789) (lf 136353132675124) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814629418) (lf 7305604284502109274124) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15504023779) (lf 3457387)) (node (node (lf 101165137297544) (lf 981896874993221704) (lf 101165137297544) (lf 101165137297544)) (node (lf 1035945575865442438) (lf 738671708118220820) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 129207784521898) (lf 963870385144250422)) (node (node (lf 88255274378863047984037892) (lf 1035953273654001764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396576851988690042896) (lf 8191102050933888303130) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178765) (lf 15032713244))) (node (node (node (lf 9740205138888510980100) (lf 1053967664244621352) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131953275027600) (lf 7305703361494888349704) (lf 131953275027600) (lf 131953275027600)) (node (lf 15101272277) (lf 8191246172719034187814) (lf 15101272277) (lf 15101272277)) (lf 3162443)) (node (node (lf 3422724115) (lf 136354877718580) (lf 3422724115) (lf 3422724115)) (node (lf 5033730115) (lf 738667310071709708) (lf 5033730115) (lf 5033730115)) (lf 15369543845) (lf 3219847)) (node (node (lf 119857170497674) (lf 16107962440) (lf 119857170497674) (lf 119857170497674)) (node (lf 99739700883462732043010058) (lf 7305793440084505690132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175186096) (lf 16644104264)) (node (node (lf 88859811120685952352403462) (lf 5682227753418909384712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569923) (lf 891802890870751264) (lf 14698569923) (lf 14698569923)) (lf 3277079) (lf 16643473436)))) (node (node (node (node (lf 1204357) (lf 16644964380) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 7305577260705321746440) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775721031) (lf 747687703466000420) (lf 52232775721031) (lf 52232775721031)) (lf 3260711)) (node (node (lf 112709673787525) (lf 123159530078252) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957927) (lf 999873890375827464) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087639) (lf 891813886658396216) (lf 6376087639) (lf 6376087639)) (lf 3408215)) (node (node (lf 14295408787) (lf 1026943872557416502) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115943860034904068) (lf 8781541968785162420236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 135805726941383) (lf 9060286504)) (node (node (lf 14966579355) (lf 1117012568583127124) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 765694405394120726) (lf 42336231399437) (lf 42336231399437)) (lf 16712130775) (lf 1053962168901124186))) (node (node (node (lf 2483101701) (lf 15032860712) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 6789095448238279049224) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 855774094523088932) (lf 122610110881943) (lf 122610110881943)) (lf 3391797)) (node (node (lf 1302667) (lf 1026920777309929524) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 8191020978444014092300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1004422578034032798) (lf 999906875724660804) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3514795)) (node (node (lf 118209782210711) (lf 123159664312378) (lf 118209782210711) (lf 118209782210711)) (node (lf 56630151028807) (lf 738671705165398036) (lf 56630151028807) (lf 56630151028807)) (lf 1630363545429098570) (lf 128652189450284)) (node (node (lf 15235063971) (lf 136354475982934) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 738675003700281370) (lf 6375989323) (lf 6375989323)) (lf 3219847) (lf 136354743804004))) (node (node (node (lf 13221798021) (lf 136353669611560) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 738665111048454152) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 7305739406784581795878) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 3288473609) (lf 123159664312372) (lf 3288473609) (lf 3288473609)) (node (lf 4228341815) (lf 738667307118886924) (lf 4228341815) (lf 4228341815)) (lf 15772475619) (lf 3285391)) (node (node (lf 118759605059720) (lf 136353669611592) (lf 118759605059720) (lf 118759605059720)) (node (lf 40136939708425) (lf 747678907372978196) (lf 40136939708425) (lf 40136939708425)) (lf 13503516619794991923246) (lf 136351656796214)) (node (node (lf 125355399856260) (lf 131956832206950) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 7231952423892539605018) (lf 1728595) (lf 1728595)) (lf 3326221) (lf 125351036813340))) (node (node (node (lf 9731907717) (lf 16644964392) (lf 9731907717) (lf 9731907717)) (node (lf 3959873587) (lf 7305739390291907379208) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 999890383050244134) (lf 1794139) (lf 1794139)) (lf 3440973)) (node (node (lf 10134659219) (lf 131953609621558) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 747674509326467084) (lf 14161584323) (lf 14161584323)) (lf 61029808136231) (lf 3408255)) (node (node (lf 15944730714125) (lf 136354743484488) (lf 15944730714125) (lf 15944730714125)) (node (lf 113813212455107) (lf 7969885233938512265236) (lf 113813212455107) (lf 113813212455107)) (lf 1666396739890462770) (lf 123159530496084)) (node (node (lf 1035927981061849222) (lf 6493884492663606050824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 891803990382395424) (lf 48933972254741) (lf 48933972254741)) (lf 3195163) (lf 136353132675100))))))
set_option maxRecDepth 524288 in
private def p26541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c2bf40198b8200622dec5bd003116e62dc801885c30b540c8824905c134e60338d389abf03ec0328d5e9b3301bc6cc4d0d811e3432680c08f1a010e3e048838e814f022c05341fb80de07ea1c8c09107210e560488394840701bc10141ff80de07fa0fec06f03f9080603782008453023c114422b811e08aa116c08f045933460478cd0845f023c117435380e20d4a0a0c06d0281028e04580a28143022c05040a5811602920b9c08d02e505c6046817082ef02340bb435580e20d521abc07106ad0d46038835099d70c0c6754df989c600da6fbc6430c671b943194d5d81be35726fac14905e137ce12180e304d90d6603883589be312ec25e83f1093104a614b81288cfb197c33e4d3b9a7607da6f7c189035537b60288cde9bd715d413b4de987a6371a6f3c1b903b918ae315822499a7023c6694de584be15ca2f3c06b00a20202059c5e70165378e0768de1804e00840404ddf9ad202726eec0871b11376e33485ca8b8f018c04485c71b79376620e84be9baf1ba43674dd585f236d203ec06300f935ae6b580b29a73091c69c46798dee19e26e9c08f04a603421c9c0910725178603180b30bc21bd42e58079000e1be26e8c3b707b9373e0318dce9adb0b2c15c466d816635b409545e5816617842f286f50de2172c3368dcf80ee00241a34dcd855e0b9a6e5c471098d0e5e048839699b333641ee4dc98d0e0f726e3c06f04aa03426e2c36907ad370e14c81289b7736ec1cb4dc1841a09c26dec3b500c60be46de4dbf80c636f61b183489b7336e40594dbb805203426dcc5e51b1601e22f5c5eb016536de031812a9b6b14ec1be41a782fa069a6d9cd8b0d15173e2e786f10c7209c26d8c5e1016536be1b183dc8df334ec0f846e98df21ba42bf4dad9a8e36ae2e786f11b53183c0d54d4780c6082401f80749a67362c31c46219a6601f2094c06302521aec31081ef0026001c6a3412980c6174c2fc81289ad735ac0fa465d8dbe19726a7c0b31a9e06aa6a9c0190166354c2de462f8d7618ba332c6f10cc919ce32f86729ad335a40594da780ae06ec0ec45e38bc602ca66bc0b307ba335c2f04da59b1a069a6b0c1b91ac1368e0dc81d89b43362c2ed4d2d80de34b2110c0870441367e2fa860e8be317c437a8d9d8c1606aa6cdc68f0cbe177a6c1c08b01d6360a2e2c5c50d1d366612a81fa8c4f1b943134d2d84aa34b26c2c27d039e36122f4c5e901651a4e37c86929b2f09f41444d9584fa0b626c9c27d050d36460ce82e68c3303a430c4d8f84fa3612315c0b31aa618aa314c6f50c511876378861c9b1b183c6c5c6f10b9d3576033820d1ab9362603280b31ada04c26c3c63704e136161438d1b05b1194e37e86528bb31bdc2ec4d418afe35043604d8380ae02826b9c08700ce06dc6b982230c36360637b862a9ad735ac30e4d7f80ce35ca6b4c5e10dea175a30cc08b009a02822e3c6730b8b02cc2e385ea8b77186431085bb0b8a172c3388d689afb17940594d699ad201e26bdc2f501660d242f28d798de219b26bbc6210d7619c26bac3cb097d35ce0db81f08b8701942e1412980ea00140944d7180ca04a26b7cd6d0165170e2e180b28beb1bc42fa4d6d8bea35ae37885e48b87170c2f3463b8b8a18ea6b4c0090691359e37a85f09acb019401f80dd1ac701d4699c0b31a66172a6b0c26100de0a840fd46018dbe18022fbc60b01ca06aa2e1c5c30bee04a26a1cd430c31357e0c781289abb00f403a4d5b8dea18626a5cd4b0be117fe37b85fe8b7f17642df860d034d19a637a86689ab302cc2f085bb1aaf1a1c1eb4d55816617fc6a9c6f70bc517f66a585fc9aa302cc6a7cd330c1505d604681749a9b02cc2f08d4b8b76182c0d44d498bee1b7c30f4d47825201d46a2c5f11a871bd42e545ed8dee17b26a0c6fd0dcd078e04781e299d302446744d3f8b8a188236ac6f90da934f607281a69a77188405985c50bd1078e12e822c83b7076c01081e282f302340bc4d39836e07ba0bcc10702f134de1368d35816618dc699c6f50bc134c605c8d2f81760b9a696c1b903f534ae0378261037207f2694c023006a0762693c08d02f1346e68d86529a4b070c0e2858c9a4704ec15e463f8df218fa690c597068210ba68fc5a1059a16ba68ecced006d192637e86489a371bf431e4d1987c6100a375c6eb0afd1a5637986949a2f04342c64d1588f6131a689c48505b21ace35986bf0cb11ab637e86ac8b9310bc1ba86a1090617243574d11885e1a7634886fd0d39190637986409a1f09d413980d09a1b09741144d0b864a0ea2684c3890751341e2308d0587c21002681c01f00660cb2680c1bb045133fe2268445022112e618184b899fb02441e48303072d33ee30c86f50c6d33e61e781a3089a12da67bc07106a6168c1a84cf58cde33ce36f85f699e30d4c677c5090a261632676c1bd037e163222ac5a308aa01c41e4835299d701c41e4835099d30f2c1cb4ce787a60342672c10507f5338e2c0858708ad1ade37a86b699c316742d74cdf80d603b40404cdd80d6020266dc3d719b319a466bc6f50d0d335612c8570897302441e4838e88b7116c2c18454896b12e406684b499a7097c1164cd1838208a2667c3750a851b0e37c86c2999b162c2c1819b033a0aea37dc6fd0df505ce0878172996b0fb41f78036996732d465984ff18d5) (q (ReplayFast.packedGroup 6 0x1d625a3c1690f3d2cde0458b3715cf3ae45a3817f15cd2cde045808d166e2f1a75fc6510ba53af62cf85ae95b306040bd8ad89d773aec05f802b028230143b44ebb85a21da259bcb3703022b4a75cc17b02fa2aca602c59f08e616ba586cb0d02fa301275bc25b038207f242ecd451ae1215612a8eb0908f217442a8315108d3ad60e381c90b193ace043823f0bd13ac60dc81fc9d5f019c0d885b89d5b13fc1a54eab81f619b2754c70f072d3a9e04483bf0d7d3a9607580a29d4706740b84ea18a7208aa74fc3d106ad3a761298d009d3301b474c4e9b873a0e6c55a4b2396460d1a74cc07108b53a5e01d839d01353a561b1834a9ce712041bb4e0580963812734c08f04ba0342733c55319f935be07980fb15491f162de85cc8cdb019433647c180be00da111c23f036608c411147bb819e02f43d5cde103f91e760cd810702811e4e21d8783879e0d5a277c3c909dd1de60c48d6f025d1dd612a82768e93132c275473b8d9a1b02387c3f109291a160808170866b1f143d5847b066919fe1f584128c63097c680460985a216ba277c30306a50cd639d87750c1219fc08983350f7618c427787828c63104c73986b10c6618c2277c31709dd182639d87750cfe044c18786090d0a1e0c3d587c51cd2341c203879307c63a543ce4685861e044c19287bb09df13bc3a446318106021c733823889df020c04381d5047218c432086c5051a15ec27746098cfe1de4187808901060e8c34286090226021404181830e1d0cd63e2852f0f810cae1958023066919fe33f87aa9d2701641d382fd06593a4632382868cff1f143ba8e930f0602240428e911cca1e7433f87791d2a1e4c1f084611cd2100c38781190e9139a673486969d2b167c1f884a91c86114c1c2838106a519fe044808306260e8c33f86951a0e1e4c25484c09d2710547398e918d6239a673487c09d1f0fac20a4e8d87d61062745c32508313a262d3845c9d0f0fa420b4e8587d21052741c32509f13a0668d8d969cff169c09d82ba9cfb13642a84e7b8712124a73cc5a7027611b422b4e73810a02241ef83eb1ce539de26e84db006d39d61f584929ce712243ce4e7188ee1302737c119030539b613e82da9cd706ec11545458112021c2a24e699cd21cea2a2c4cd0a8939a604380830c6608e43e2852f0f76399e0ea87489ccb0f8c2444d9184ba3642731c0670ce235e469f8e619afa003c0f84e5f803e076272ec2fb06a1375e6eb85029cb701640514e5987260e5c17e83b09caf016c0ef4e558692376c03c4e539ace175a728c4df0aa1393e020835f06922c8e6ed807696332c8c27f8b189c9b0134051448d8336041c0b84173891a05ca725c2951ae139260768e4780a63372722c195053235c2721c3f10952124a720c141087e058270ac2fb089a38526fcc17102ea043c249451f89ca37e228cc5190a3e163271fc307060a1632315c08704920b543154e3d85fe0cb271ac1b11a8e350c0f74c9d87760edc6528e35193938ee1dc86be9c7301b40d080d09c6f00ec1b483a100ee36866d0809a9c6b143c1a94e338baa1a3c1ee4e31809e3372717c3b71a9d37ae12c8dea99cf06946734e2d8ae215bc26f85569c570bd41a34e298ac60342713c0ff0281389627d83529c4706a404d8e218bb2183270fc2ff0661387614b8d5e99cf09946734e1b89b2155a70cc5ef0bb5385e6d983d69c2b0f3c1a84e1384fa0b5a708c3a10135383e0958d4903ed006667980189c1b0bec21d83509c170bec1964e0986da01f26cfcd9f0255381e21581309c0b0ffc08d4e0385f60d62700c29105cd37fe20e84fb06b137f631d827083c333b40f04dfb9b1601e26efc3d11bab0bec1a94dc585ea0d220dfc1d9037e155a6dfc4f706611a8e35186e69b6f369403b4db5830e16fa6d8c5bf013135de6c5807c9ae70bec1984d6b8c2206aa136c5d30c7609b217fc30105fe16326b2c0751a8a357a15fcd390c3e33cc6af42b7856e161415f4cf19aee0d2237ec0831bbd1be603386f88def019c6b546f580e233c22e3c3bd0b8d16ee03485ba8de706246b2445588aa115a378c0e11b891bbe1dc83dc8ddb090c13846eb811236d2372c0891ba9020603880808dc706246db46e1876e36fa36fc2471ae501e6031807880eb018c03a407b80c601ea03bc06300ed07be03381ee813b020c04e4223810e088a0b6c08502d905be042816e869301a41a44099810602621bcc08906f10d1e0348346869b01a41a6434b80d20d2a0f9c06703e507de03381f683e3019c0f841f580ce07d2098c065026104ae032812a825b0194096412f80ca04ba1bbc08906ed0dee044837a8137020c04d4225810e08921bec08906f91b6e37986ea8d431bcc350464d8de61932362c6f30d891aa637886a88c9f1bc432745ef8de217ba35fc6f51b6116e637a85b88cef1bd436d46618dea19da32dc6610cb5191e33086468c6b198431a46098cc21822351c6bf0d451a6635f86988d071afc34146078d7e181a36bc6e50dad1b4637286d08d031b9434046758dca19d2363c6e50d8d170637e85c08da71bf436946cd8dfa1b3232fc65f0dc51af632f86bc8d1f197c34746678cbe199a35dc6bb0dc1194635d86508d731b7c35c46ab8dbe1aaa308c6df0c2116f637b85bc8cc71bdc33146178dee185a2bfc6ef0afd1b9e376857e8b83) (ReplayFast.packedGroup 6 0x6040bd8ad69c9f359c6b84e1987121542690c299049a1de2663c41d0979330e17c83769957063c7554c818246055a142c2cb004a009c1424a0f93ee28444f9817d141d27de4fb89f902fe28f24fbc18102f627da626c1d509e12eae04d8e1902351c9e50e8a7e880b005c0038e5480f70b4403d8479080a14bc3d744058e4e044c20244e9899613a234ec3e11a41101603d845f0ee21dfc3d187af08e60c5c296878b0f520f84690869d08092a8606480c5097928761b18369192d1c9e036806b02ad1c7e038871f06c60da45bb471f80e201ac25dca1f06b6287203dc4bb00f507b66a385cb03da1afa03dc72700f601c4037806b0036009c5508c81198e0d8c38f820f041232ac62682cf1986077a393c72705861d56036806b02bd1c9e038806f00da347c76182d10e4e319c2d78ca3175616742118754998714ac6614d4185ea393a654c07100de01ac5358c55983a084c62a4bbd80e201bc035836106da29aa54fc06f00d629b460f821318ad01ee5de807b097529ee102820914f51cde39b8748897732a406480c500e201b425e8a9f0975332e13d81d309961d242cc8d4099871d6c0f487a899530324062859f09792ef603d8ccb00da32a45de4cbf8cc60c6a654c0711952108c6614ca980da01ec038845b0f151e462d085ae8eab1e443aa81e90e452a7e1f884588e4f03240628ebd097901ee23980c9018a01bc25e8c7f00f6031406484bd0b5a01c40358ca9153e330c1078eba80f716b406480c500e201bc0358029003611e423984bd1d2232a454f8c7f1986083c3938331197e01041af82c91d7e01ea748c06f00da3a42766cb0d1b2d30a6106820918513aee39183410e3d3ae62cb86a31a411c9e29587269d2331fc65482971779392e2e8866f06c6373a6fdc2410df137362dd81f0992b0bd41ae8346992706c4641c24f03e131b61eb8c6b9bf61a2a628c3d106a52f9628b8eb097b709846e64bd3817a02ec2b94baf874e2eb617e838e974b04141f58122974334940fd4b9d890205ba5c5c18f01f604c25a3c065032e17a258ac19501e6392a582c0b7016a0bf402e803695b7123c25c4ad3848e07da564cebb0abd1e86194805b09f11e7e2c683cd0a920c2c1c8479b82c60dcc24b46b18dae1ac23cac6d30c791e3e036806b02b11e2603781fd005a03423c0c3e90ec3169c2c6475f862e1334274475987e2124c277845c8c63136470d86310aa11d5e1c483ae8d071a0c36444538b4e114a3a9c059014d1cfe6278c610a7631a239ec4cd09d61cde74886ca8e2311e42d7470b8e161da4385876108f60a7409280c1017e00ac00e85af0b060b9c0ad82f102be392420981228e170a7438587370eb21d4c388847b0b5e1e6c39f8539024a030c06080bf0b3a1cf42b982e70aba0b7c5d78c95052e31b2388c29d0ea6049406080bf011e1d5c3cf8711043e0b9c16f875e8eaf0a743a9846f024a030c06080bf011a1e0423f816908f616bc3cd82e7097e1d5c3c4821f093e1e523c4c08f011a2f645e9829317b51e0614e87890f02087c3c7879f968a1e6e048808f0b02155a3c7c091011a3b343cf47899d7202440468ecc8f031d4c09280c1017e023c173875f98a22e7414b8c828eb31c2c14e87450e2e309c09280c1017e0244045808f011a1df404b875f043e1f2c70d87810eb21e823c0c7bf0efa030405f808b005e0074520878906660b9c18c82df16291d7e09280c1017e022c0478b03158a0a541738b048eb305a45618ad1052a0b9c56947378f720a7460287368e73074427847378f1e1074385829d024a030c06080bf005a1cdc25b87390b3a080c173875905be324c5d6829718d51ce614e85af08f21ce23aec2f91aa51ce639c87808eaf2f945c5829717ad1ce614e870b0e6e1ce43a985af08be107406180bf096e1d5c3acc49f0f351d5e2cd827f024a030405f808b0eae1d743ac8c67052a0b9c635475d87c202d4048808f011a10c45c58ba10d3e087c11986e9168e2e942648deb0ab11d6606080bf052e0a641738c928eaf2c4c564829716011d4e060802d03f51cde06180bf012202346f884968e171d743af829d0eb211bc38587530e6d11be2378ebc8ea705a423f80c3017e022c0468757097e127c56d8097184e1d4a3acc29d012202343ac8ecd8932160c5a2c47b0b5d1b9e37384018d32100259acb45166a05f45584d9f9b3e06aa14ec2d105393b2e2758ec78d8e190a762c4691d093aee35d85e89b0b2cfc0be8aa8984f024404583ac97bb07445e7c4cd09d52d1e5a38710970f1334573c21f0a812906048808d14810a763b48125053a1c5c0b487a10ebe030405f80910116023424c83eb170e0b9c16f8ae6970f00ac00e8122966f0dd46134b0d8c8e1a6a520c3eb09310a7614e874505861cd46c28750853b1d143af80c1005a023432681fb0e6a0a740e787508c9b007401681d8853b2f3c14c8b86824b030405f8ebb1d8a0b9c01580bf028204940468ec7180a1c5c3af827f161a2f7416c86550c9a2cdc0a18a410b2a0a74107873497bb00ac05f8141012205a43d08e430f712c36045808d161a2f72763c2d11d8e1c5a283c5070b193b1e0a28b369d8b3aec01580bf02823b1c2398ec49d8f3aec05f802b1d8e0502764c21f05b6150436b86569d8f3b0c762c2df0ebd3b0e1688ebc9d8307443a44eb985be))) (q (ReplayFast.packedGroup 6 0x6c0138a1a813308d404c4285949e05641428b2d00e201b45c780f300de2ffc01e80610052006c575808301aa2c5c5b385db01360e645508bf71a8e06c42e685bd0bda0c4408d8c0f07fa0cb25b3cb1700e22bac06a806d171e03cc0378bff007a362c2f78d4702362fdc1fe8dbf181e0da46094b1780e20314012817115ad1c4e0c480dd1b490a16527815900e202dc00d8b670986131c5b78713162e0da414280a115ad2c5e0388b2d16351c4e5b38713098d0a160388029003628cc596848f162e0eb41424b6f96ce131c0ac81810e2711ec3894b6796d2293c550872505de2d9a5b4cbcb02b11c360ac81810e192d9e716807119522d7e1048c2a96bb060406b809a949f0564035807114fe293c54a80e500d601c40368a37031203cc0378a6b16ba06a430785f51c8a0ba45444b5d80e201ac0c08a03165b02dc00d80a0965706047114aa18036009c0ec4a4d8086035c5d54a258b0e1062510c07100d6287e5268a5106b6293a279c35b14d91306503835b140107b653a835b14f105660f6815900e201ac2608a7f14fa0d6c54044c1898205640f6815309e51f0e036806b146a1c7e1ad8a3889e701ac38f8a2288bb168c22e41ed8f860da40f684f316de3aaa279c7c306d213ca506c23501391f0e0f68159098201c464b815316ed1c1625386bd0bf513ce0ac80711d2107b61b1835f02b213040388aa116f105662608029003607b41968411065e1f0c0ac806d00d613dc23b846d09e63b5c50644f380de01b41b18b2d16be2d5c21584f283db07b426081530e0a1f0c0ac806d143e10ac5964a1f8e0a05643e183c303da01bc0368a1f165a2d7c0cb8a2115760e9c5c082ef16d202240308ede94430e6451082ef16d1288606a803b00de2d7c030801b004e08346d68a24943f01ac5114a118b8a0f6a382c7c306c607b4035815900da28342158399078601ac382806d141a065c0648061142203941ed86870d6e3a9c35f84a71442020c23f8baf13e51f0e0f6815900e22dfc5be807100d6287c5b3806d1656065c1dc80e100de2d74030802900361f0c5c18d7d0bd6362c3478b75065e0e641ed4b7589ee2ea23e1c07100d6287c5b383b900da2cac0378b5d0052006c5a58b75065e1f0c27b870716aa08243794b7580e201b4595806b143e2d9c0cb80e100de2d7424e806116ea2adc1d38b7b09263a9c1f585cb1b7e2ea66a38b5496eb01c40368b2b00d6287c5b381970772038403080831a9d2d9e037807116ba09041268b6705da2dd25c1c0c900e2020c0448ab7175e2dea5bfc1ed16df054c2604a33818a00946934a198d36191c14741ed898201c403581ed0822285650c8b6d06c62dba0f6c06b02b201bc0368061142a0f0c5198a811752318c0cb842b1b7e30dc605803f0412037403a85cb0cd2359c09786e3001a00540f6834c9467056450a84c1093a0d8c261806b00da28cc215878b142f11cc3da4a1580e230445b644f384121c8a260c159093a37ec2798a1516fe285c2608ed8942f2dfc24e8e99083e285a5bfc07100d6127474c806d152e28dc2108a1789821e2a50ac49d1d3201c40368b83142e28541b68bb5191610845bf4a1580e2285c24e806d004e33046468bb706d20ee410682411972395c50a84c1182a1c1c3794b83893a3a64037806d06ca0d8c63e8bbb1706324276fc0df041a090435f866d0b96001403a4edd8b9601d25c1c42b16ff083439144f380e213cc5c18b7f06da2df25c1c36506c62e0a279c07100d613cc50f4dfb85de01c46fd8edd06ca329e1b18ca69dbb328476dc36d193d3b6624e8e9900da01ac51d8ed788561e2a76ac1b70df13b4e76384f09aff091c6bf4e35841238d2716c267041a32a20acc159098e28a26fdc07100d629fc5418361150136b612081b1046a1bf404e833f0bb634ee30e81f098eb08146fd4a9b95360e7c50341599452056423b8c11803600940914c0998160d8c6044bbd981e0d8c6084aa182a63a42514c07b0f69285e038806f18ea2ef46394a15988a0db4621415982b201c40358a1f16fa2db41b68b7f0b5a1ed40ac807100d6287c5be836d16fe038438f806d165601bc5ae8b4b031211dc6df8dad16a91f0e038806b143e0db45bf87c30e3d05660ac8a1506be0d8c5bc801b004e285c512cb57143713dc0ee4a1780de2d7c1048724942b05641af836506c601bc0368b2d16be2de45c18b4d01ba062423b8dbf1b5a2d5a3e1c02900360a1623b832c82b301ac14281590e0e10740378a1500da283450c80c7018a01843828a23076e28440728d210ef2380450d415980da01ac23881588e0b01ac0378a15049a090450d82ed142d0a160358285142113ce512836114450a16035806f142a289c0368a0d143201c40308029003606240ac8aa108f611dc511871f076e03941988dbf09e6284c0d88285145213fc12787c30a4e16941748a1b05321c1469d428580d601b40ac8a230e3e11dc014801b066213cc23d8a190192031c01280270f2e0d043e18529050a0fec24582291c590a1628682850b192a860358aa1144d3b463378d7919e635f4006812a9d9f190c313821a9d87161c2c084589d7f14dc29a84d709f13aee1268dc29caf13dc72b4eab80e22df2748cc9f1cab0d7c64d4dbf8052006c6df4bcb80da01ac0898156975706045d54ad795ae2f2c0bf8aea95af) (q (ReplayFast.packedGroup 6 0xe8a413c1d303aa209a5ddc3cd01a107b618582fd03d92ee619684f8976f3b1c1464baf8d921b2c323869917570a342bec57d080d2ea608c88149747074c3a44b97817602f45cb4b9f8062349a5cec6990d912e6e3588488972f08ac01a839682f3066c0bc4b91893e0d046644b8f8aba277a5c1c3f50b192dfe32086ae96fb0f342bb47d18fa2057a5bdce6d1a36364a5bcc3410a01151e267855d0a8d2dce18b8d068dd313343744b6b96d62dcc2da8b7096ef097c2bb477980ca1de250cca1908112da60e0825b04552d7e080812296bb097c2b74b2d81c231b2595c1a31c8118ae0c8862a823b012c08e409981c60262592c0e11c9504a6107812895ff039c13845c781c2171a506c04514192bf61078c2895ef064c5ce4aeb878a3ab2569c0db1c212b1e06d8e368ddf039437746ed81c61bb2375c3c10dd51b961de86e493f3070c4fc4a9f80be1c4a383c3b50e0d294e0cf84f294a3010c5ae4a3d85a21c4251dc1a117b51dd60768774946703b404041eb8a1607aa518c25d1a0128be1688c0482e7067c0b94a2d84b63342515c4ff0f8528a604280871cd9288605d80bd045600d41c84a1787a6097c06849ff879e38324fec1d5047127ee0dc81fa8d87095410046258d86189208ec3ff023917962f2800300222c8a4fcc29f03fd27de0dc81fe93eb10140f947e381be1f0a3efc58b05791f766a280768fa701446d147d19c4e05823e2c2311be515b61e6825f0a9a15b23e1c4051b991ea60d8820703dd1e3e0db8ad28e47016c091472186320c5c422471b9a9204ba38cc0e91c991c4e27b81bb03b91c361f584948e13067c342470785ee0e6c1bb46fd8a1e314230bc10f0922349a2b5cc55041a2d7a2b4c5110401130627183870aa10cf619e84c10fba074c3ef44c1839e07443f1433d8fa21f640ea87d28623024403682b5055a34942c6830b006d0a162b480cf0ad507ae2c085871a4a075e12a81fc82b3016405040c9810a03ec0c78d5280c313fc641404980da0a14030804901920d941b18bba819301b40358a3b06c228e2024cb69009201b40358061050a05640648a2b00d60184036870d165a27d2064c06d00de00f41b180c917360c445cb8b9101ba351c2e685d903ae0bbc5d141d780da02645968ac68133060404c404980c2075c5b4828501920564036806b0052006c23b847114560cb46df8399145a01241778a30809301ac036806f145e06c4120820503d601ac0368049016e006c2eb8b5d014227d20f5cd5b03e20d0439141d7850a0184064806d16d20564063806f0052006c013803d06c62e6c5c880dd08ee0cc41968dbf09ce0e645cb82090362351c2e585cd0cc2176430b8b5d03ae2b1c1778e9317462ee411883bd05f20de47508b9e819301b43e1835f06c62eca062c1b118e901860f5802900361e3c0628477065a018459683ac818b1e3c50b82850f1610ac514406183d61e3c014801b00c20cb4197847708da0a143c587af068214a43d4406196d20bbc0f583a70f1e0324037806b00c2020c4fe89ff0e0e11dc6df89fb040a1c0a030c1eb074e0e64064828502b201ac0628a51149227e41db80e700c2065c0c78a53147a123c5194061808601ac0378a470482018437e823506222912062c1eb074e0e64064815901e60a14062806f00d6018401281890982281c4fe89ff076e0394120833b067a10ac0d48a0913ee13ce2478d26898306240ac84b78086035c595433b8312038c33641ed83b213e20f5c0c9050a01ac0f58083165a13020f5c285019207ac035833b03da090451080e3031205640798061067a0324510806b06760a140f680e31bdd0886110862f1d650cf6307860b0bea1afc19e812a86770bbc5b4433981ae36c20f5c06f00d613cc53441278106022457e40c9850a0d8c1af8159007a1e3c5b4806f024e0cec06e81eb0e1231c4064807505de0c4454f40c986c60d7c0378c7101e6032406285cb1ace19845b386e315d631fc20e8339067a0e641d384b718f611fc1bb470981ba0d7c1b180610e321c24389871b05de3222389cd470e251c6e030871906c600f407985cb1ace1b8c5758339074e0bbc6478c2d01123aba38cc18901ba03cc6ae820d0482172c6c58d671ab61b8c1a0833d1cc11c260c480dd06be0d8c079806106220bbc6448d5d041a09042e58d8b0e0635f46b3833d0dc507ae55080f303d603741b180c9018a01bc57f8af71a8e172c6b38b670dc6331c59241eb8b5a03741b1803d01e606040f5870900ea172c2e68d670bda1b8c08d841d07fa11f2384c2ef153d07ae06e8363007a03cc03081eb0e123574389c2ef18591c260c0871283d7020c0f5433b86be0d8c01e80f300e201bc0308bbd18020cec576808301aa0c445fc81eb836207ac6a383390f890cee19d831117f10cee0378c01007a01840d88aeb074e0bbc60b8c0301120be43e28d5c83d706c4104808301aa351c2e58d671ab63abc095833b015a07c2093c47706be0d8c093806f03d60bbc6448c571b7e082461641eb8e421c6408c8708824f11c423b836306be00f4079806f00c2037c5bb80750b96174416586110e361c0c391812706720cf40d585b90d7e07ac6004b7784ce01bc1068a9f1b7e31c25bac3fb0b191e3e0ac81130f1d2dbe1cc832c96cf065c58bc42b02552bae05b801b0145293e747832c8623) (ReplayFast.packedGroup 6 0x3c52572cf8915ca05fc5e2456d8aea15b27c5c101020a1252728c5611ca13e260c08ae49f0f06040bd8acc9f0b09340fa4e918b063a42515c3c514553e0e0c580e50bd52f2612f822a95d32f240bf817b15d12f2656a818117912cee59d8ab696632cc45554b3382fa2cca5a0cb3902fa2d2259dcb4b02fa2cea598cb3102fa2d02678cab515562adc1e281b105ea0d746784ae595ca05ec5684f818b3a38b2710c879106a0754415488d839e07444794881910222fc0e7888c9103074c0e88880835b035c0c08a511c4206b27b4c03f1ed13dfe01f80768adf09942b74f7d840207f41538d249ef703ec0954f799d6a08a27bbc3cb091e2eb27bac3cb17593dce0e08f718a2207f27b7c4a701e211fc693430186020cba7b6ceb51a193dae285858c9713062c5c44f69842601d27b3c24d0d7d3d9601d807680f701ec0d542d984fe0b627b1c19f02e13d8615782a505e134d61228d3515fd3d7e0c485f11ae13d76043823f1eb708c469b4f59976e31327abc1b103e1199e33385de9eab070412d81fa9ea70f2418183589ea3398c1a48011002e1be27a7c1eb10aa13e27a6c36107ad3d2e1c484989e93098c1004f47876a0f62185c587092a12641858da29e8b0f2c1c74f4396fa158c2a84f4185ca0bc279fc2cb05e13c7e02f8f068d671acc2424e8989022f523f1c2410fc5381e07383d89b73018c6dc4def9a4a07fa6dbc5171ba9363601e80f502f603740b68f1f00ed32564fc83591bde00d415381fe972b0f0c64a4b5d876e108c64a47b5811e096c06847af877a0be41a3422d81ea061c0b641c9845a08a40e485508f47041c529478b832e381a3bfc2f506ba0ffc18d47718a9a2d723adc4d90aa51cde06f80788863074c39b43e781e60f9c21847478a9a0e42392c0dd1b6d01ee6c68076809316242c082bc80531cec282401b8e4a006c02487708037006c3ad82c50e8d006e16187b500f612743d7807100de01b4014801b004e14bc68f85a10e8e077c3d182bd03a61dc42c58e8908f21e2c3bf8331062e2e5279ec5231dad02660218098964b0edc5924aff848a2bfa506c0d914192d162d082cf168934860338d20993b0ed464e4ed180ca3b42678c4ff19e2018279dc1891df93ce61b4804100ed2c8e592836319e61b8c00a800516453cde0428caa9e6b014468e4f338232365a798cd0f0aed3cbe02e832c9e5b11dc20a45278aa628b42934f2b811602441d74f29811a024424c4f27827a3c9622c8a7908ad3c8e78384989e4316242c082ba9e3f17fc2e643ef87d60fbc6934f1d98ea273226ec4dd1e050fce2d383f29e2315947888576846f087c11b4f1b89521c3a78cc05b03b11e5610f8eef0f2a150278bc32507610fb619183ed08313c562b085529e0306ec7804b838b462e0a5cfcb9f04513c1e0488f068ec33b643b04f1384a608b23b0c3f10ec13c4612982590aa53c3e12982289e1b087c16b4ad3808e2b4a785c1bb045d3c260ce8d269cbf00c472f4f0785fa00da782c39509b60bf427c4f03804200d45dc4f01819e08a277fc12b001a1afa77ec0f302553bee0758ee09df3073c4774ef79dd6222277ac309071d38de05c8e369d7309f475c4cd1857205341604c8b84c207f2644ccd109313026132857294f30f3c1a94a4b89b239f42ab81bb1dc926de53c8c8906be322a4cfcc0914951ac635889b7133d0e4e5be83929de7169476c858c9de300f403b4afd845e3b9473e4a7394e6296457e8c1a9ddf073c6c94eed857a042c2c64eeb9192087c47c4ee9886a10f46764ee78b4e2e0a772c5570aca08a2771c477098d3b661408ed89dc32f4c2bb4edf8346057a756cb77045929ce7568a729db30a0c01b4ed784c607f2769c0671dbd3abe6328c3904122a0a756c213040a299a755c5a707ea0a0c2c64d238b4e348a74cc13b056d3a462c582b894e7314c57e8a728bcb01a42f2413f827e3a2272cc103020a16325d9c27d04f623f2315c1b70c550dfe1d68e5906fe33a25d8c45f098d0a1e7698286946b2ecc51a8363176139fe45881d511ed39860ea81d31055395e17d83548eef01243bb482583a62092726cd9b07b5392e45a81d511f516562c985951231390633c86889c6f02f425f4e2d88f61822358c3e307ca267229fc53f0d62121a0eec03503b9389e13382369c47366c1eb4221847e0882708c0e7048a34da6d2cda50c791ae605986b9094d36ee0488dba9c1b13342a0450383d2140a6fdc6b10a7d0fee01a83fa9be707546014def9c7e0d626e6cb9d09e136fe2cb83e10dcd36c605e84bc9b5b0f2c1c943f387e616326d2c6ad090930a613d81cf1851368e1e583909abb0c4c6834d53859639fa68dc021006a0cb2668c3cb097933264d4897908c226fa663c4dd039532a606780bd04ed32460e78286991b0b0c1434c4187a20d425cacc4108562e52641c055014131fe763874889c31694270858c98fb015407580a098eb127c4df4c6d8b0e160c0fc852698af033469349b9893e26e262ac05d065d30b62d1858c9857268444f8ec110b51d7e0f6839488030c5c3af84010d9126de1f089b698530b141434c17862e25e260ac0211b3130462d082cd0571303e13d85990b81302e267855d16f1300e13d828697ff169415e445387e2114a5fcc057014d2f6e1f084029797062433641ed806a008c0f643a3812e)))) (q (q (ReplayFast.packedGroup 6 0x123c5cb844b1a4e153c68b5003879e069473480d300ca0ed4801484586ce211256dc051155208145578fd1040e2ac40768aa702aa019c0298ab500461bf4560824f15b62aea77ac2990e3607da56dcaa303122af4072902706ce0eec55c8ceb079213bc20e85a31e6e2a9477f83d707322b6c77a84569dff1a2c34385f51dfd409e1da808901ca391c2f38cdd156a3a6c55480230dfa2b048128aab00ce093c1038ab102aa052455e8aa306ce06246ac50258a2e1eec1a95023803a02d466e502189f615d42b8501f80d603b4068501d8d7e003c0f7501b810a404a80cc0d3016e01f47bf8077041e2aa401c8aab03723c1a80bc0730586055c805813b1576034c05e90151cba2adc6de83630ce6175403e8f7f00ee083c55480391556379e27b8de6a02b2aec0698ab51d363ce41b48e16a0231a3c1eb4ddb8316090c35f465d9bb601f2170c2af1566098c8058133026e01b41488091079a03440698aa705c2404455642e18316021c12480b30cba0b84809c1711549404613181c1201f1534115500d810e09246be500b957604ec1db83b5156e40266758ab89a8707bc6a1807ca00b08541048ab1054a2aaa3e0c2ff0f81336e03483b50112039466d835b06c22ad455e8e49155e3dcc6a78ffb8312052c5514cdb81ca01a41da808919b62abc7b990050d1635f40c48aa31f863fe266dc0e505f20ed403580ed1c923a6c7fd8abf19b6062c0c4818715662a8c552814b011a2af46738f4d15821a2c6bc87af0692107427f879d200f0abc5554cdb9c923a6c07282f9076a401c66d8348a00f0dcc72483ab1d3603b427d9007157a05542f38cdd108a2ac45548021040e075c555500781ca0ed47a68d6b0d193fee7248e9b01ca0ed41eb868b1af23fea802cf731af21ebc20e861d200a062c0c4818715662a8c552879d02920a441578ab115561ea410581ef155206bc02881d8a00b3dcc1da80e500d2400e0448d4ea00302ec05e85709fff02241ad8ab51c922abc7b98aa701ca0edc034818d0d7e3ffa7b9c23d047e09041228aad15563dcc5604fff954e06342fb4ffd84820edc03480e707a60f3455f8ab901122a9c0c68d4e9ff71ebc215841f15463fe60a58abc84df2abc10980e7048a3adc137823115593fde0a08aa29feb378405e80350a2e0d4a678cdc715563f446784fe581c201e26d7c18b154d19de07386770d0e0f146d74c15982a3372621c3cb1885185e14882e5154e185c0c48d6f1ae13f7617b8e4715693b560438ed499f72aec00bc4ff078a039c7f989f3002e082c5588155157a2a9c7e183610d1635e41a4834b05f23f7420f8ab91fca2afa00bccfb002e18e457f401789fe0f146bc861d0692005c0304cfb9fe627cc12784ff06c22af40aa814b15622a8c14b8aff19f607d27f9c0e7049e0834515c36314551b7e10282310dbd3fc61db8aba9fdf039c55d4fed891e33f27f5c3bb157528c612086f9018a06dc5548a3115593fa655f8fe7831a2a9a6e1cdc315453f960c481871546381e3d18aa48dbb0edc7f286dd0cee35e434383491c0e0bd41cc8fe715693f9612280e7076e157c29c8fe519b20d227f2c2f31fca33a27f3cf751fcb123c7f1caa51fc3061c5534fdf9eaa2ab27eec011048a039c1db806919ad3f6e75b8aac9fb33f5c4f9814b157a0d8455d4fd786c62aea6e7c149029a27cc1b28abc9b832a9c0c3818d03162a9455f8ab30f3a05240a6841d089a27cc55e8ab706ca37046bc8d8b1b9d37063ce8447089e18e46e08f95155537060a489f305da37045574fd5954e062c7e9c2ed15653f466f68aa90292081c5584fcf82922ac27e6c3511d03113465ec5b5157d14367408d948a0f14342834a9d8d0a1052549ca9d15260d8c65e4a9d86b60d7c54e4fcb975226a259acae51669110622084370b193f26222844b1a492e06228858c967f0f9459f439f9f922e041cf8aba9f930e841cd8ab898d703846358f469e0700d40e28f0306653f1e1ad88d49e7b0f4479e8523006a0d627e2c189084604ba7e1c3b706c20f727e0c05502453efe1cd8f470a761a2433c83789f7b01740914f4787363d1a7ddc0e106da0f746d980769f7319b47688f2b802a0d1a764c10d02e1344e0b48d129bf70e2471b4df788f611cc25a4d85804200d41984bc387d230b25dfc1691d912d0e1928f2a83bf007401681de967f0dd46fd848295c72d0c571817f17852cbe6c28b2e95bf2b7c5df817f167d1d761de875c96773bbc6fb823695c305fc5704ad795ae2cea7dbc41106613b3e767828a9f6b13bc1d64a25864a28947414fb380660fdc7d8c4991ec6124a7d7c3810956124a7d6c08f0122386a7d5ceb703d6154a7d4c2c512493e9e0c681aa86330c6446e4fa59a662bfa7d1c0f3032e04aa18cc31911ad3e8641888e703a22212341c827114e073c43643a5874a1a0c2784f9f81ba01da5d4cba911dd3e766ed87ae981f132c6074f9b81c23ce269ac1190fad1dfe025877e999f039c69a4b9b8a7e0dd46678579173514fe1ba853e9f3309f416dc21f05b5140e2cc85029f2f10ec6754f9584c22e82621c30909160e5a52fca5f06ca310a7c9c055014d3e4619284129deb0fc477a429b83d209fc14d4f8f80c6037c11f80b29f1b0fa42d3813b08b13e260a28e849cf30fa473c4d119a0a0f846884f1585be09fc16b4bc589be) (q (ReplayFast.packedGroup 6 0xa5655d83b7004e2aac0c28aa701ca0a542158abf034a067c5598aa51ade093414c904a852b2aec55380e5076e0a54559819d154a3cdc0138aab04822abc14a8ab315762a9c1db80e5164627cc2b48abd004e2aac6f6815515522ac41038297057d0a5655d8aa7076e039459189f30ad22af405c85e715520a543d5c155156115a65538abb030a03942f8802715563f142b487aa997b0a5c2108ab1192b055455e4be595822ae418186fc962f3ad411547ab85322aca2b4c185034206740d28aa31ade2c5c55f40278ad2009a379c3b91575009e0138cbd0de62b0455180b901962f9455b904909f61eaa5f2c0cb1fea1f1628b81fc8de7410405c802119ba009e5538aa313e6325406e86f3158241040dc81c115522ab401f80750b96174c6b3863b004e2acc3e28fd6804f06140ce80271ade04aa379c9f31fd61bcc01f8be515511bce64a86f301ba06146f08075001a21726f0c063192a061406e86f31aca358c5528251033a2aca65ec0b9019637840fd4c95992a2a8c2b4c1a103462acc55f85690b6a2b0264ad04d197a3252826c0cb03f6008405c8cdd192932f665e84fb0a22145c5608ab7209302e47238ab505222a9c55d83c505ea03941ad904906922acc337819d034a33cc6b7878b157d32f605c80cb0f55325606589f3197a3ac41008aa9200a08545518ab10542325265ec5111582413455181a1034632f4559504d8a2e27cc827904d157e069464a504f819607ec0dc8aa913e608545588213155e0bb464acc95154d413655b842b030a0a440978cf3164a2aea820c0cb1ee13f5e8268aae8ad3032c09b85688de70a447aa8aad0496021c06581fb03722aa40108201017233744f986f3078a410264ac9f301ba2acc0c280cb00c6325414889fb1eaa08045548aad0a2e144455b8ac1078a40346c58fd71efd32564f980dd156603340658be51552084c10a8aaf15624134560825120922adc28b81fd1d6e3254556841d1f92021c55f83c70ef1413605c8deaa093061412883c5209210ac55f819f154a35bc825c0850b8541267688779010e411e0088aad069a13ec75b4be593e6037406581b917ca3ac455b84fb0a222b041e28d41156a017e02f8a1aa08b3d540438aaca0870a440fd4edd8d7e001c76e50418a2e2ada81fcaa308562afc0fc8261034a0b9a81eccdd13e5009e28881c1155a06e4554841d006a00b4013903b156e10ac55f8ce7205e03ba81dc3d106b13f361258ac1047e2abc288902e9f4f06840a04de383122a9a15acabb1c922ad415a82ad03d6163455382af156640e40728de30a2e3e9c1ad8ab69bc709546f181fc9f4f13ec28b8511156e2b0403483b705ea09441a48d791afa02142da8aa502e62afa7c1c0e11f4d3bd61da82f706f137a681c81aa8ca30a5455983b7057e2aac13084fb0f5613ec15f8aab154e03940c4806901da2abc7ae8fda857f2a9c072806b1bd213ec27f8ac119b62ae415f80ed155e090432887a8857f0f34048826519ce034455f819d08562a9404282bf19562ab4120856d155d37a60d881f30ca33f3430f4617852a2acc103821115562abc13080ed182a337401081fd09f60b2655d81eb05620aa42c68e49156a0bd47f88aa719b60d6c55c83490cde33cc30b4295954e0624034829515760edc0728ef515560b241088aaf1c9203b412a8cdd156a008417a835b03fa13ec2888349158219bc339825119e6399c7c142c980d22a9c0c483b701ca3bd455582951f9a37a42fc865105913fb62888ed69bd32a9c0c48069025e35c4215800d1ade2afc059808d033e090c1288aaf158203b46f44fcd954e03940c48d6a9deb0a540d88207049a07bc759c61f0c3a33cc6be8e67801a35c232fc4fb1576096c556808704aa2abc1318ac100ca08f406780cb01ce0eec2f585e30cbe17fc2af853b0b6a2ae455f84bf08fe123c5528d6f0acf0b540b741e195820eec07384fb047a033c20e8567154601940ca8e0f1556096c28e8aad1d661aec2af853b0b6a2ae455f81e11ccd383e0ca8065053235246be8d890c3a004c0fb4d49801a003c7074b8b84c21b7e67d8aaa8acf0d3c7e641e183c210742268aa309f6123c5528567155e08f436f8aba8acf08f412a825715562acc0db82990acd1b7e0738f368acf07dc6a48b8a83c33fac56040c79546065c55f818f154a13ec20e81b70ace2acc12b8aaf04ca2b042d180cf018e030422c834f03c23fb455c853b0dbe2aa46768037021a1bd22b3c23d032a3bd20f0c4fb043a14e42b386df0eb607845544f5789f62af411e805300be27cc55480e106da3dfc2e58d5b20762ab412d8aab04123d5a81dcaa909f606cc5558255155e08c41098822a07306240c59037954640d61578ab2836706cc123820903e140ce55d83b5076e0ee41dd8ab9156e2afc5608303089a3102817c0ed13e62a9c55d80d3017640bc5559033206207f2819c0d301da27cc553902f155602ec81a8ab7206607f281ac0ed13e62aec06983631c663dfa819c035017a0d4a818c3b5076e0ee455c8ab7157e3f247a9502f8312091c10481291d7640b67e98ab09fef10742158ff68a370984018810d0a36163477385a30405146e01882610a3607f2815c44d157d335e1dc8cd6a05306942a68499097d2e5e0388b96a00704a468bc2ed15612e5e0b983cf034a39a48018ab919d6) (ReplayFast.packedGroup 6 0xf141e08abf156e2ae467f8f528a4b2b0428e8aab00ce041c7f58aa50322021405480b30c2206440d58aa68a3b04cc79e451b8a3a14942c642c99d420df2054c0a912ea2b02054c96d047a00c40fd824b155a091455782511566146c55b896d016202b4054823d01e200c414882af154607f427d8ee7059227ca773cd411ae22ad46798a9f0ba22aec55483631efd146e4b680311eb60a0c7738ab3055e146c560824b1e6f3434556451b8066148c81d83f50a360442773c2831e6e25b4019825104922b0455685230a963b9c81d4f5b92da08f479ec03103f53cde4b689751582092c5b48aac9e130d8c7ff89f292eb25b411e80311ee125b65558247155a0904557824d1566093c56080a9047a03c4018802705ce08ac1488283154e0bb42a58eed05663d7c55145c5879a152475444a1815a06646e082a3156507167848fc9157e070c0e28441157a070401a802106a62b04556824b010e378405e83c91572156429d903d0776018c1b689751c8625b41ee84a10b893c2601a83549ccf063466b4e45852e0a648164e1d80ca019c8038aa29c2f06546c580651bc2403455685cb001a1afc1268aab0a223ada708c19500ca37846bd8daf0b96362c3348d67025e35c420e800d002a35bc5608f3d156e0edc370900d09f63f6a6d7cde11e722ad417f807706c60db455b8abd03d6145c22083549af706540328de100060024002803f1ae22aa42fd85f510aa19cc27d86e1156e148c5608d6f877609446be4d5180ce378410782931a7218746d7900c9a5f382455e4cbd80ce2ab404385cb0d7e32ae6d78ab28e6f083439b4be5842a2aa25cbc3d1004e096480f801d14651f762108067011206341dc8de1004e09042f58cab0cda1af47b78aa48f6b107423f84a68c3f2aac55b81b100c2187c679861d078a093c0338aa7157637843da8abd02aa052c7fd8ab1154635f414b8e668f6b37845558ab703620184311868f1f851dae1e280690496021c31b471b86b635ea31bcde1154e06346a88f82873f009c553902319b62ae41e58dc7203e2aac12c84ff15810a562f3815501762ac4758820b155507ce7b98aa71ff613ec1db8de100d207cc55485e702aa02ec558814b1d622a8c5558271052e18e431b861d203907ce7b984fb154e336c55c83b71bc201a4035829503e62ab41cf8ac109fe3adc555439f8a9a2f4a14ac3cb01220edc6f08069004e034414a8aab09fe2b0412f8f5d15590a5601387b504c62ab45608087046238420f9c0871eb506867688346815702ac0cdc02314662abc7b98aa701c60c0c55c808905f62ad40198abb07560e7c1da819b157a0d9c1eb876b0d121a1c33c86bf1bb61c1c0c38ab308fe3c24552419b9ee62a9c07187931ff6145c555815500ce2ac435f820b1b0d02ae53c80ab0a2e2aaa0c2c027047a09140cd40ab879e0d442268aa3088a107453c84fb154e01ac0138abb030a3784284850f1582093c79b8e0f01562a945598adb011a33747798d2e8337407c55740ab94f213ec1e78351083a1134551818901562acc6f08ed51e6e2ab45cb8aa4830b2aec1dd86fd158102ae14c871b1f09009e0138aab1576378455380ab157e068c0d2819f15462acc6b782991ebd02ae55d8aa7077237840138aab00ce06140558aa30342066c5598aa5049a02146a740ab95760ee45538de1052a2adc0138aab019a02ac0ce8ab3049a0a643ee84fb06ae13bc20e8ab901121de2055cbe513e602ac55d80b903e62ac40aa8abd1c8e0d9c55a41f3804e2aac5f289f3197a09045578ded155206c45528abb07720a5455b8185019a0a5c70e82070bf217ec69f86bd03e613ec1ab84ef083a2ae424084a6997b2a940428d6f15760ee45f289f31bc2009c55581851e6e32f42e14be581562aec6f08295156e009c55580cd06da0da455e8ab51baa39744ff84fb0a1e10742218abf15822a8c379824f1c1e3cdc559819d154917861da8be48157009c5558abb01560ee455f81a51566068c5518299154e067c6b78de11ebd02ae55d8185154e02ac55981a1033a06945518d6f157e178455e8421025617ec4abc68f0ddd178655d8de1154e17844f980ab15660684551819d1ade009c555815515620a5c7af40ab957637844ab80ab154e009c5558067030a09346a747dd804e2aac0338abb1bc202ac0c2824d1afa187414c81f70026170a055cabb1bc20a5455b802715560334044808501562ae45528303033606745518ab31c1e10741a845e1957637840138aab0bc20214001800d154a066c0ce8aa315661f7472245e19576378414a8ab7004e2aac06685e11582143c6ea8ab51f8a091c1208aad155e15b479c839f1c2d3f160668295156e1784560850f1baa2ad455d8de1004e2aac03381851afa362c79c45e1957637844ab8295156e009c5558067030a03341278d7d0bc2362c1048f3900ee2aa455a8039000a0bec27b83511ae61074742866d08862a8a6f0c0e5154d255e27d8aa7052a2adc55d8027155603341a9835709de0bec182841d15720eac0448e9b02722a8c6908ab3033a0694552849b157e12044ab42bf80ee00241a44295804e2aac14a8aa303422acc126818503362a940428abb154e03940d18abf00ce0afc4f9836319ad0afe14a8aa302960afa2b4c35b1c550afe55d82951546068c55f8abd098a0d8420f813912c1))) (q (q (ReplayFast.packedGroup 6 0xd441fa841d01022a8c05480f1032e0ee46c480851a922a94555810d0a3504d67f78f391b6e2ad2085c0310216095409a413d827a01e20c9c20d0e6e04f600381ee825b020455180f1083a04b2085c0811546019405480f1006604f412a825704a62aac5598aad032a021c0858cff1af904f60408aa3015203c401980250056009c06880d3154e06242e18085154a043408786f4826b3fac560852303f904c612a80312085042e2fa861d026237fc3c740c5852207fa040c0a901e200cc083810902162a9404281930a320204560825904ca097c1318aaf15662ab45558fef05aa019c09a80c5156e3b9c55f85c515722bdc1df8d54818b064c0408ac104b22abc1318aab027a0994559825f155a3fbc05480c51a720a4c558814913e6373c2e7807c827b08341058fcf13e503160c980811582098c5558067020e2a941328ab304be2ab416a81b704b22abc7f78519019e021405480f10066186c30e8d810bfe35f4112816f077a14e4062413581022b0408581090a0d020628c8193020e2a94042810b021202a40408aaf04aa04d4164813d19de2ada09ecaab00ce0f1409e42c98326020455782551556019c28c8107154a0214054813512da04f667f85e2826b041c552819301022abc12b8ab304a62ab416a8255155606dc28c80cf015203c40198d810bfe08940b785390a76031623f8397157102060c980cf02160424019803101022aac0628ab70a360d6409e81fe818b041c55280811556146404280c513e6018c1e280310212042c09a8ccf157504d610b8ab1054a07fc28a8f6a818b064c0408aab04c2099c6fa4081832602ec00f80c5041a33ec4f98081156d03167f785190326033c0838aa5010a00cc1648abf078e04d44f98cfb156e38947f780bb018a179c55441358a32019c0838aa5010a02a42f48d3f026a2adc76e8060826b064c0678033026a0d42164cfeb00ce3fbc28c8193020e2a94042810b021202a401985e90c7634fc1648ab30dda2a9a164c0cf04ba2ab40db806105922ada28cc1071fc50b262268cef06b1064e55382c915823fac0838aa5030e064c28c8ab70066389428e8aab020e2a9404280a900560094013819301a2034c2b385250dd62aca28cc2c91582159c0158025004e064c06880d30a3a2aac0838aa5015213fc1e286f68593159c0158025004e064c06880d30a4a2acc28e8aab00ce041c55280850216042405480331b9214e42a48ab90a320b245c0858d0a960b9c5568291027a06dc69c861b0c3a360433c8d7d044a05ac33e42c9804e14941648ab28a33009c084810b0a4a2acc6e48549157213ec28c8975156d15262a482c90b1937260c985251566042c0848507181125d62b3802b004a009c0c980d101a614745558107154a02a41de86f79fc23f647a846eb9c021bda33ec53909be0df481d82f9156d159e0c9810b021200cc2b386f5156d159e015802703261494559851d1556159c5608cfb155e407c33e45678212042c0c9851d1556141c2928ab3004e15c4173857505462abc1058ab085930acc17341938a4a2acc28e8aab00ce041c55280a9076633fc2b382c9156e1bac56083d3079a2aec55f8ab903263c247538dc88dd733ec5578fd10cfb27cc1078d168593159c28e8aab19fe0b2455683b3017a14945598067020e2a9404280a9079e0f241e88abf15722b040c984810bd619f43758fdd10d327cc107820d1562188e1768aae8acf14745558cff05922ab40838aa50216188c55b83cf07920f4455f849b15722b040c984810a76159c4344623957614745558cff05922ab41d985251566019c0838aa5010a02a4013862315820f4c55f81930bd234fc7008d388c4706dc1d98107154a02a403084ff0c463b54339819312ea2afc17c83cb15710b260838aa51fc20b22315c2a31b810b261d9851d1556019c0838aa5010a02a46be85eb1af219f41648ac10c560f241e58ab7157e2aec27f897505ea2ad467d8aaf1c9218dc4f9497587660d2437083611ff227ca315c107154a021405483b30a3a2aac03385eb0cfa0b24018822b0acf2ae456083b3010a02a403385eb0cfa17a435d85391cfa159c2408abf079e2adc27f855e8acf0ecc019801f06fa0dec17b8399065e2ad2164c3b300620f441e983cd156e2afc55c848105f20b22292c51d1556019c0838aa5010a02a407880310322149467f8ea10c02159c1d983d107a60f342f58ab7157e2ae433e848115ee0be416a897506f9159e292810b0212141c75086010a4a33fc0838aa503221474555810b021203c4019803117023d743158ab91eb608ac6748aad08fe159a315c0330a4a3d747738ab719fe041c55280850152064428e8aab00ce04240858b810bd619f417c857300ce009c29c837d08fe3dbc2c6854b0c553dbe22784be9ebb149467f8107154a021405481910a3a2aac03380330212042c5c085eb0cfa3a8430080f100622afc7ae8ab909022bdc16a8aad0456152c29c858d06fa0be455b845120753d765528f5b092a0e5a7adc0670a721534315c62b15592e067ad8abf07860efc55b8ab90b8b40ec2e28b809eb73b9c79ecff1156d3b9e226903a9d43149467f8107154a064428e8aab00ce02140858109015202cc3798abf15760edc1da8ab71572113428c8f528a4b149467fcde1157525d629c822b155925b60848107078e) (ReplayFast.packedGroup 6 0x109427d87bb027a084414a8aa888bb01ac01280531c8e3c1c05e81b9027a08445544425876e0d6c6e242d3876e39240768ded182a2ad4554829106b60bd430b8651069108863078aa702962a8c0c48de1035504f655b8aa719b62ae404882450ab601ac1db80691bc2009c57f863b02962a8c0c485e91e621cb200bcab71556005c5548ffd15823fcc30f89f2802f09040348de1076602f40128027002e2b041e683d315722afc04482f91e123f9c2f486bf1afa34fc2e58d79068e3fdc148813d0bce27ca0f2cac1079a2ae41e98abf1e120be404481af00d237841d98025004e07940dc81c115522ab411f82311fce17a46be82210c5e35e41118347069214f47fb8429084a10ac6eb8aa305a640d21e3c3c707a2115e0e287c4878f0b24013878886b30854554851110a90b2616486c285ab2cac55f42c990aa2aa401f8aa71576018c06980bb20720a9c558821500ea362c0fe8eb720622ab4806902f206d0a9e14882a505420a9c14f8aa31c222aca0f9c03f1f3e2a9a0ebc20d1fde35da09acfef07b904c655a804106da083463584ef157104a655181951b85044655e83651ac227dc55982a51546108c0ca8fb8821f136427c410b831606aa078c2fb0df9031613185110f1102a612a80a9156e07f427d851115823fac67f8d40815309543e24081831a3a9a012c10b156e3fc455380c5021e2b0409a8cff004a020455180a901e22f2a087c111157e031467f802502162adc0408aa3015203c40158027021e2abc55d8aa703122c8c4f9901f07962ae4044866c821f042c55b810f0dbd0316012810f1556042c55b8081154602a467f80c5158213fc7078ab304ae2e2c55740c5804a043c5558081154602a4078826504be2acc556819505323772012ccff01022a8c6f1810f1556042c55b81311566009412b8265155e33ec5604025883a00940408aa3021e2aac0628297156204c4559810b156e108c55e8111157e01940548d7d1b16075c0f98623041a04a20f9c10f155602a40188ed51e6d075e0f4834100fa0bb44f98abb03e62aba062c41d018904c60408aa3083a043c5558299018b04c40408aa3015203c42e1802582222afc0628aa5004a00ac013808915720f2c2478e3701a104c60888abf018a2a9401380cf0262022455c816f891e12fa098c08102622a8a087caa7021e096c5568087015209545578fef01022a8c03282611566065435f860b032a06aa087c0c5154a043c019801f004a00ac01881fb03fa142c779411180620444555816f04c2410c0888aab02de09840408aa3032e042c55b842b018a2a94087810d015203c4018878b0bf619cc67f8d89010e02240088aad15720d3427d8b690406153c158858c82df2acc0858ab701e20204551816f0f1617ec33985f502222aac0cb842b00ca02a467f8d89201a411a0b7c11115560a440408aa3032e042c24e80c5154a043c01881ff03f6117432f411181022a8c0b7829902222aca0b7c10b156e05bc56084ff01022a8c0cb842b015203c467f8d491b1104460888aaf01022a8c14b8d1682df044455780811546065c0858ab7085602a4078825919fe19b409ac031010e0224556900f157104460408aa3032e042c55b842b015203c47f78111158219b4018808701122ab455c812d8a9a2f22088c10b19f62ada062c10b156e3fc40628ab302222abc0b780271c0204445578fef026904a60aa89f2818b044455780c515560204551829903ad04460888ac1018a2aac0408aa3031e02140858ab7015203c4015802704b233fc164901f13e62aec09483b7156204b42e142c982222b040408aa3031e02140858ab700ca02a41d983cd07a617ac55c8abf157619cc17c842b1e120d1a0ebcfef026a042c79e416f9fde044456080c515560204551810b156e099455982991fe204d2088ccff02162adc0628aab022233ec557411181022a8c0628aab1c8a0442096c2991fa50446085816f156d0316018812d018a3fbc0eb8aae818b058c09681110062031409a411182162adc0408025005600c401383b3078a0f0c5608abf04c6080c068828302220fe41fa8e36825b058c0858ab7010200940158031004e04b41308cff03f60a44141811107f20fd409a83b30786034471b8abe825b33fc27d8ab30a161444096810b156e2b040b7c3c5026b02045518085031e04c607880a90b8504b60858ab715820f140408aa3031e021403280a901e200cc0188027052204c45578fef03f63d542f185eb019e2ab42ff867305aa05bc23f8553072e2ae417c8af7069a376455f410b81022a8c6f180811546042c1ac8aab052e2ac414c8ab30c4602a409a812d09f60b244f9820d01022a8c085829915663fbc5188271001e34ec31c43598a2e04b2164c10b052202045518033003e00c40558cdd017602f40fd835119ee2aac1fa8457052e1eaa0c9cabb07722afa09ac12d15760eec2878ac0825b00cc1a98081154602a407883b3079e0f2455f8ab91576065c0448de10cda00cc20e83548217042c1e78abf01022a8c1d981971576378407880a907922ae404485c282172aec019835309f60d440548de105922afc21d8abd015627cc09a812d06da2abc2fc8cf3021634fc2e88aab00ee001c0fb413580660d441648abf08762af4054812d0bf233cc69f836d0ba204d40c98aaa85933784019835309f6)) (q (ReplayFast.packedGroup 6 0x2aec1298ab9018a2ab40478dd31b8e2aac0368aa3015627cc6de86730baa0d8c6f08de30b8e093455982ed1562083c03e40c5956e00bc05589f31576094c55c8dbd0ce234fc1db8de1018a2aac123878f1afe0afc2e38291041e2a8c0f5cdc11561031610e8ab7005e02ac4f98abb04a62ae46de866b0cf2018401381eb018a371c2ac8ac1011a092c29d86e5154a171c0b5876284a72aec15a8061004e02446e38aab156e00bc1298ac104b203440368aa3057e1dc455642bf876e02ac4f983631bc2018c12387c3041e2ac41768ab319560a6414ad00d0c3a1e3a129c3b7015627cc1b18de1005e018c1278295041e2ac41768aa71566062c1298aad197a40346bc82be84a7094c13b42b580c2009c0488dc715562aec55b80ab13e615d4560824f052a08245548aa11a1d0a5605589f31bc228aa030c0cf015627cc030827705de2ac410a820f15522aac0ed852910a901860178ab7015627cc55d8de106c601841e68ab90cba36f2030c3b3156e02ac4f9802f157637841b185bb080a2b040308aab052a2ae41e58abf0ed628b4556429587662adc01780ab13e62aec1b18de1080a16ec5608061155636f46bc86730d1617540e283d9007200fc74d81ff9bce2aa20e2c3631fc9066e1b48c6a81930f041b482f71f7d00be0648aab09f6066c2ba827315822aec12784ff156e009c7f580ab13e6018c01784ef079e2ae455f80890c6d066e0648aab09f637ac13b8ac1019e094c27f8aad156e375455a835309de0bcc55c8abb078202ac4f98de106d23efa017c07101a200bc1a940c9957613ec75b8aad004e37ac560824b04aa1e240cd8ab7015627cc1d981eb1bc20d8c3b58abf0796155c55c82f90a7602ac4f98855155200fc12a81fd035e1b0c031884f200a08545518ab101923df40b98aa48337095405589f3078e2aea0c2cd2503f905268158aa2827b09146be40ab9576378455381491546062403280ab155e3dcc09e8ac1030a2adc28786fd09de066c55c8abf1d4e36720c2cabb154e336c55c8149154600940c2842b157e07140428a53154907160558aaf1ee605245518065154e062455d8de11c5d0616553814915462aec6f080ab155e3dcc0c28abd076e062476881c51f720cec3bc835b002a0a4455a834d1c8e13ec0aa80bb04022ac414b8aaa838b05245518abb154e06246f0800d1b3d06161db818906c2108c0e280111f7104f60558aaf1ee62aec6f08aa702922a8c0c480650776061455b813d157a3f0c2118efe827b2adc55d813d0dbd07161b082d2830b2aec1dd855b01562abc7b98de1154e05245518189030a071455581ff010e02240428aad15722a9467584ef083a13ec6a48e0f15660a446c841ff86222aec6f083bb02922a8c03280ab155e3dcc55381890bd61af42ad8185038a2aac508839903fe2ae467587b5097107fe0558aaf157605245518aa70fba32520e2cabb0a2e40943dd89f9038a0c1c1ab83f303fd061655d83bb01562abc7b98de1154e0524551818900ca2ac414a86130c1618ec35f8aff010e00341058aad1ebe2aac1488f5481572a9c8118abb1bc20524551818900ca03b40c28ac1077602ac6f68cdd15622aa4011815b056a2adc8128aab052e093c75987a8856b2aec0a48aa3066e04f430b861e830b2aec5538027172e0c2455b8cdb157102ae7248ab501da408c55d8cdd02aa0ad40118abd06ce061455b80ab204a13141cf418595762af41b3841d0776378455381491546062419b8cdb05ea06840c2845a856b392455a81491546055455e82b50846108455b831181562afa15acabb157a0d9c55383bb1bc20524551818912c213140558ab719b60bd40d0818595720f2c0c2414982922aea14acfef0355052615a8aa7004a009c0a4818d030e2afc552844d156e336c2798ab882930ad40138149155e39240769023052a0c241888ac1157e10fc1e5844d157a33c46f68aa8852b0ad45538ab919b62adc221829515790c4624e8149155e392455a82b50622110c5198303157a13148128367073f212c56d8aaa86230ee40a48aaf1c922ad46f082b5083a2adc1ad82f519b20d1a184c3cd04b2407a15acaa7004a009c0a0900b02962af41848ab71576336c1b08ab9062205245578e49156a0bd415a8abf083e0d1c33485f6856b0094013814115760c2455b8aa719b62ae41888149155e0ad45558e49156a03b40488de120160e7c1e584251fa2407c11e8e6286232a9c0c681871c0e2afa184c14b157a2a9c0558ceb157e063455d829595722a9c0a48aaf1c9203b455a83ab1d36409c42241499ee6099c5538de1004a009c14a8ab7029202ac0d58abf0c160ee41848ceb02822ae47538e1d05e10c2655381490356182c7b982670276114422483090d7e019c5558f9505e10c260438085155a2a946c882f0852b3f3c14a83611ff10a5655383b700d23dcc6f082950022353a14acaa719b62ae40128309156a01ac0298f07035e0edc7b98027062235e430e8347083a0504148814b052a2aac10581ee862337846d4430982962a9c7b98de102922ac418481ab1556184c1058dfc86132a9c66d8ab906b60a52169c1890846068214ac2c3012201ac012822104222aa40dc85e700a200dc05d830913f60c440ad4221898e212a09ecaa719b62ae419b814b02aa2a8c55882211af20b4c557845d156a) (ReplayFast.packedGroup 6 0x27d400b80bd01760312030c01700be2adc01280270282402c14880bd017601845558071018b13fc8108ac080e3005c06980ab13e6093471a8aa9154e062c0318d41156a2a7c14a8aac80c3005c553818b00be2adc05589f315760d8c01280270282402c0698063054a0b2455884fb1a82405c55a8ab920320b846c58ac1203635ba02fc025004e05048058017017a02ac4f98e5d202a4022017caaf0156005c13380ee802f005c55b80c5005e0f3c7f4402f802e2adc05589f3005e017c555820d018a018455181951566063c552808d00e2065c55f8ce715822aec7d280c680c3018455d8017156e00bc02f8aab048202ac4f9820d004a009c0a08291018e172c6ad81ef03ea001c27d8f531c062ae40cd8ab4818f018455d8017156e02ac4f9802f00be2aac10680791cba2ad2030cabb002e2adc03880ab13e600bc02f8aab041a3fbc01380c9156639a4556806109f635fc6ad85cb018e110c69740c7815627cc017805f1556083455d8027002e2adc03880c9156639a4556806109f635fc6ad85cb00f22ad40628aa3031e065c5528abf011a111421d80d11eae031a030c0c51576005c55b80ab13e600bc02f8aab00c22a8c0cb8abf08762af46ea813080c32aec0308017156e017c555802f015627cc2218abd06da075c34581348193031400b8ab7032a06640a440c59576018400b8ab700e200bc02f8aab048202ac4f9820d1fde009c0628aad011e032455a804106d201e46dc85d3011218ec55c83c901a2097c57f8ac08193005c55b82fb018a2ab40478abb002e2adc038802f004e03241a98e6901a20d44559825f03c1032605589f300c600bc7f7805f1556090400b8ab707922ae410683cf157e3a9c6c340c59576018400b8ab7005e017c5558241015627cc1068fef00c6021c76a8d7d09f6362c03c8ab505f631446678ac080f301041b48fe480c32aec3798abf005e017c55582411fde02ac4f9820d00c204a45598017156e01c41dd83b515822ae40488ce680c3005c55b8025004e402c0a0844d0325005e55d8337005e017c5558241015627cc1068fef004e3fcc00b8363076e2b040308aad011e097c068806d1546378c381807880c3017c55580ab13e600bc1068241076e3fbc1b187c309f63fcc5608337002e06dc0308ab304ca03146f18aa31c7202340488aa515720be460481d70a7218b433d822502d60df2062c05f1556021c1db80ab13e60d8c0178241041a3fbc03cc0630c41018602f8aab036e021c1db80ab13e60d8c0178241041a3fbc0318621076e02ac4f98363005e017c5558241041a3fbc6a18195154600bc02f8aab04823fbc148829303d5017e0178fef015627cc0318061047a098c12d826115822ab4559808715760eec0648ab706c601e455481b90cee031427d855f0b6a14ec55f8ab900be1b7438d8ab4818b02ac4f9802f1fde018411e82631582096c5568abb01922adc1b180791552099c1dd8087018a2ad402081b1042e2ac408885ad0aee14d20d8c0ab036227ca064cabb00c2096c55682631582033c0178fef015627cc6db8517156a13bc0648ab883633e940e24079807e084c118826d00f103160dc805e80c32aec01780ab13e6009c0308ab7076e031427d85110a2a142c5608245036206cc109821715522ac433b8d6113f60a942af8ab3053e2a8c29c85b50b1a065455f85c715720f2c2458dba836702ac4f981c50072010401f81ff156906c61db80ab13e60d8c7f78e32818b018455b802f04ce02ac4f980271d622aa401f8213038a174c31d826f03fa07943c440618a2e115c28b802707a21e22017c0ab13e62abc0308abb005e2aac12a8517078d00be55d8aaf00c201c40138253005e0eec1da8ac11572096404880d0805f0ad412981b1155a091c04380ab13e603141078ab115763784557806100e200bc03180271afa18743c7829103662b0412c829d01a106ce557802f03622ab41238abb1bc202ac4f98063056a021c6be861d0f1e0a44129806100e2009401381b315720244068825715660a645518e81028106ce557802f03622ab41238abb1bc202ac4f9806303660ad605589f3018a083c5588fd5155d094e0d88253155906ce29d8087159106c605589f3018a083c558820915522aec6f08aaf00c201c403180271ba62a7c1e783c907a20bb455a8abf15722b045538ab306d20224127818b19ad031655d8de1155e0184038802f004e031455882b51ba606cc1d983cf07920f445548abf15722b040d880891926093c69f82d30df10ad60628ab115763784557806100e200bc05589f300c6009c5568087048e35fc30e8d3f057e0ad406883b3079e17a455f82d389422d1c55142b5955a024439482b515710afe55680871bc202ac4f9806304b2095c5608ab3195635ba062cabb155e018403880ab13e6009c0628aa903662ab412982bf15720244068825904ae2b0455983bb1aa10afe0628aa903662ab4557802f04a62aec0308071015627cc0138373076a3544559825701a21ca415ac5090a1e1564560853b0e55094e123808715762abc03080ab13e6018c1d983cf0c6e2afa0d9cabb155e018403880ab13e6009c6e98a9f07922ad455c80410335031655d8aaf00c201c401780ab13e6009c06285cb1ab606cc6498aad15820f446e940c5815627cc6f08d4680c3018455b802f004e))))) (q (q (q (ReplayFast.packedGroup 6 0x132c28142959a2a23e2063c0c719810a4e08c8408850f162c14081711e4509be2758ec704a509b62ab855104be15c212dc05d1f6d096672f872284af135c616425384fa0a32125c2bb057a09840c2424785be224a120c3f11cf508c6023831b0cce026a112c02f0b0e3d2a0ffc2cf180907ee0d184bc83ef323c624820518f507d621a84c683e70edc59141f1831206a20f7c27d050d009e26c802f021e1d5c0dd8057004d07ae2888f4883cb2a441ce8a8e83c307840f2885683cf38fc1a841e5908e0784189884c83c31c8442341d7823228620e0c3bf1ce506de044875c8367040469341b180aa028a0cdce3f06a9064e01a8229045e097c260413583a604d4147416b89ca00ba0a4c14902d629241048bfa82d7084c1028a4682932fcc522820d17e104f62b28e28826b3b1c27641318c4a2f3a094c1d30e7904461d883ad05fa0e5a037c09100de098c5dd40c98b06162c15d40c795260da454b40c5810608fc1198d36816f39f41808550816309f40ea8f99043e27f40bf828c81570fa47c840a988da3a1203ec1191d9a1022038c5ef0235018610f8f1480bf069425e402f8712155a013c0a10176342411540258b12160415c401781c604f2009c0e51c75003e02c8f06801b0a142b883cd0aad001e0068291001e2aac02f8aa3000e005c0178d2d15523f347ef400d8156005c077800f1556001c02f8aa3002e02dc05a80ab13e600941648013156600345568fcd04962aa45608d2d037214841548070801b004c559800f1556003402f8aa3015627cc00b80d3004a07047518aa51aca00e401f81d91551004e00b8abb001e2aac006805f154602ac4f98007016202b406982511af62b0403a85cb1c2e393a007c007004a0934559800f00be2a8c0098ab1052e001c1238aad002e003405589f301a63594020803f156a2a7c5544013800e093455982410c45003600380ab13e600345558241049a083c8168aae801b001c05880ab13e60034559824304a22abc55d8ac100c20a9c1ac8ab0801b001c05880ab13e6009c150800d17ca2ac2003c0071fe22adc7f585e11575003600b80bb037207f42d280b7016a02ac4f9802505420aa455887c1042e2ad40548aae800f005c05b80b5015627cc012800d000e2aac009802705420aa41588ab1042e08545578aa9037201c603880a91569009e02f8aa3002e034c05d80ab13e607ec100851715762a9c55b903f1645004e02f8aa31bc600340038aab0026017c551801701a602ac4f980631ac6001401f85c315520a440134013804a0214007cea31549001e007801701a6004c55785cf001e005c06980ab13e601d403e8003000d01f602f8de31545001e0098aaf001e017c551801701a602f405589f300c61afc6be8d631da6172c30e8007083a01f40f8834109f60d5c55b4013801a017c551801701a602ac4f98aa70312400a007c00d015621a2006c05f1546005c06980bd015627cc0318ab3032a2aec0068aab053238d40098aa8801b003c557800d1566018605589f31a5a2aa401f80170592017c5518abb032a034c0318d991eaa070c5568515201a362c6d7400f801a02ac4f9800f042608340628aa903722aaa007c01701a602ac4f9805f15462acc0ca800f1d762aaa007c00d015627cc007803f1552009e0dc8017017607ea007c05f15462acc0ca80ab13e6018c00b80d31ac60034559805f1546005c05d80870006003c5568027155206ec06280610b96356c06389fb1555031e14c81ee818b005c05d80ab13e608340fd8aaa80c3005c06980ab00ea27ca013c00d00be2a8c55980ab13e6084c0138aab05321c72013d045001b2acc0308aab004e031455a8abb004a021c55681c101122ae400b80b71e3e2aa4006829100be2a8c0ca80d3015627cc0638aaf1ae235147b440c780be02ac4f982a702ad0316013800d00060a4402f8aa3032a005c06980ab13e62aec1b4885d00ed01c60dc87c0804f005c06980ab13e6018c02f8aa3032a35f42fa8291004a009c6af901280c30a4402f8aa31566065400b80d3017a02ac4f980631c6a2aa455d801380c21afc6be85c30b96187400280131e7201dc0fb8ab506c613ec6ea8ab680c3005c55d805f1546034c05589f3010e00345568d71153e33cc55a85d11e71017e02f813b005e017c00b80ab13e6018455582c90b4601c2030c017154e017c0628ab7089a2afc0c68abb0772110c55e80ab13e60db4262806101a6018c42589050ee6079c35f40c580c219a400b802f154e2aec02f841d01a602ac4f9802506c60edc57587af06962b0455c84fb0ada2ab412385e5031a370416a407180c219a400b802f1576017c20e80bb015627cc16484fb1742112455b90331d29018600b802f00be02ac4f9806115560b242d18071157a10e46928d99002e2a9c0308aab0c16034c6f4407180be005c05589f3005e018455582c90b46172c55d80d3016e02d4012836d03e63ce45548ab51a5a06e415687c080c31a942e58017154e2aec02f841d01a602ac4f980610412083c5548ab1029a2af41b68f9f1e72118c01c8ab507fa2a7c27b8aad1ae6091c55b83b70bca18ac6554061802e2aec02f80d3015627cc7048abd08862adc1b1807c80bf00bc02f8ab7004a009c0a0900b0522005c06980ab13e62aec1b1806115660abc1518aab1562083c03e85cb1ab6) (q (ReplayFast.packedGroup 6 0x1f7e53a835b14ed1f0606e81aa89370da41af8bb4861b0c3424d42ad855a1f0472a8a808fbb1f74540836114fd1f761b28eda8f8b21641ba886a8f87087c45047c1943a0d6c53e47b5862e37345b9430d8f260c323c0c6df0d661e021f6ca25064a0fb41d88057014202f41cb8d0a8f57073411c411f96862894741811f02421b7a3d4c47d18c9105e2c384168f4315e4203479b864a3a323c7c1d31805173e3618f490aed0b6626b82d881cf039c2e7442f8b2610ba3c2c1b90f1d1286072878483e703740f94287833a05d2141c2ab094106de141828681b301a40db40c581b203123cbc3d32051038e0718dda80270634009478f80423c0a3c5c3ef15391e161db8f4c8667017419942db8b1a0bfc2078f2e84ff09fc16d477984f623fa3bbcb311f0e2b845e0472b80b600da390c72b1d1d12ce1f4849309321c842598ec88ee709f4283477184fa06821fac3f50e8d19f6191867c8ed7058c7cc4765843e3e643cd85428ec70b8c15b467d89ae0ca433e4761895a130a3aec4d91d551d6675b8ed70aa51d5e2b18bac8eab0b2c1728137056d1d3608c88de8e8f169c793415d80a605723a0c46d01550b6626d82d88e6f1c9c0ac40c981920612398c9b913911cb60e485548833055c72384188e570fac394cfb10202126209fc3f1096604fa393c0b91b611c8e66981ca8e430fac2c6467d8cfa1b9238ec2fb18811c6e080817688a712a422947038e06365a099c133006d141e1f081190a0e100a388c6531c251476234851c8e1f25ac24f896088b7116c22a834f09dd08be75a822e8e0b09d42bb470382d23692369c6c10da6383237ec1cf03a2233a37cc6f9073a0e6c58746f999320e8458841e583ca2a6c1cd83a114091bde11f8c4e8de720bc0ea88228ddb1acc15e45a381d6029200dc01b0b45178600d85e08bcb006c2f2453b803614ea272c01b09c90b8600d82e088af006c22b428780360a1a09ec01b0279003e00d800e8dd7006c3e046e980363c7a372c01b1de51b7e00d8e768dbb006c78346d580361d82359c01b1db11a9600d8ce68d3f006c68740d18036034201bc01b006d19f600d8cb48cf71b543674677814a03ac2bb46739bf2125a293c4df0a4d19c606580b904ee0d6211bc237179d19b65a28976846f08dc36543fb80620fea333c169012e060a32fc1190b8e001a32ec3290f42106202ac0a70ea6015420c4651814e1d4c02b810e8a3f006c28f463b871239ec24b83f902e107960f28a008c730d7c638463785ea0c6a145c27b051501ae10a820f1845006e035801a80db0d7c609406b8c6e0b0c31d87310c6e0b0c31d87410eaa117c31c878500d601b40ab811308e21e5c1f084030d36191c3b2874d039e094a31dc47b0ea918e623b87548c6f1ddc168806d00d6006c23d815e8c5f0edc1a3462d88fe0e3a315c4a90eb115f62be82888c4b06340d446238416295a310cc35183613fc61e461f842629ba30ec6c10d96194c31a86470161186e1f28d128c2f15442ab825f1ef1130612e84c0874b025c1d245c5899617122ffc9d9043e251a2fdc471098917e62f485f78d063e822f4c5e9165d17be2f7817f02fa2d322f7c00702f62bb22f4cadf030205ec56542378c6a08da149c097000d068614981190a0d00467dc8011034102761da839d07ae366c04e45e588ae105a2f0c58d07f20fdc01b45d387a612fa2e7c3bb07b9172607d8f5e820b041439145c78e463ef427c45c58d8e19d436884ed06e2082428242cf859e1684388419591de094c4a6419186822b5a0c7c191031e06240ca8bc6832317140c38191171917165c48b848b872e3c4f145bb879a1d1a2d1c08f142d02061da80e50102355a2b8c19d1d9115b61b187e285b30b646714569810e08fc6be456782e61c2420a4159875a05641d445599f22161c741454f87d211b42094549833e05d229ec3e908da104c1e08e7905f629e229dc3e9015211b41e0845705f6104a272ced9006e13943c045258066008c0914523843a2f1216cca791d850ac60b483e30d660b62130c0c904c20ac2290cd031f7914761f484128a3714246ea45198b12092a094c27d0251145618b807c861713e4087830a849b03cc5264249849a0924627450b88122c341294507961a0a32281c4a9098513ae189807c89c310fc246870e898316142c58b16894304247d3442f87ca127c217445d88da33ac1aa847908ee117472889e688bb117423b846d08f227946758351079e39d422f8279066e26fc1f28f1d0b261284217898f0d3e342c37489dc89430f942e4445d88da0d4467583cf1cea11e423b89cc88af047c0908036834f061c0d34439830e363221ac0e51f850e161c28fb2884b021c7c74405877a330a1f9c39b1de90f461db8568878f03547b243c188da3e321cfc41f172908b60bd822c86b30b2c7a0434d80d63cd21a5c2831dd90c461d98c9c86130a04270430786b62a2a180c7051df90bb667583ac85c3016c68e41a781ae069a16ac3a70e310b4e0c78f7a85930efc1cd87071c821bc215fc48f19d10ad612f854d1cd50ac62c187de818f031c549836506c20d7454840c7818e0ac41b5836715290ac665b836d1519031e0638cb8855b1c9c64f42a98b0216240cd42a784c20802152cb9d1a090a6e2cc829a852b0a5447542a386823442150c47508290a7e2ce8608853b) (ReplayFast.packedGroup 6 0x43c26c823b05c6003410b82811a3629ac50c437586420c9c359423b8b420bc46548cd503bf3eac54f8e9114dd057601589da81631b741d6408d86ea2c82015c23b09ce02c4046801d0056022c39a875103be074c0ae87170bd23b8c091415d84761ee4058c23b016222240ae883503a2235477188dd1b961ed44714401975e13c2058c15d0476372c40089a50b4a0aec7308ee30162208c50940b1979e1b2c05884010c3a2a5449e461d899a09bc30e88828803202c20088029427254c40e89c50ee626c24d2c4e70a6526364a9881d138a274c30dc27d0c352006730895510fe22d440f8ee31366046412986430d8e1ce418b89868163196c32386350ffa226c4c280b1126d057611d88ef131a08ec16188ad102a21cc730894d02ba26a408c82530c861b1c60b873882bb139c0ae88ad102a253430e89e509ce20024cbc9af0232206a400c8010a65006e1c4801b1e9639442c48581091a092a1f7cccd07dd263611d89e69157046442f4883914204643f048018b4a0aea11dcb4504751fe60e981d11105188e0e987b48a772dcc2e286968697237c3da88d886130fa4184853a8477188c68f85a1147a28bc22f834b0a5a08ec3a6c7f912c22334498877312b508ee11d831709e21b2434c831716e610243a688048477139c0ed88011276268c42d899711b2227c61584cb0b220d0430e86c10d9609bc4d286cd0c6a1f442828bf70416060411d462389ce17da1a5c8ab134d085e2d0803103fa0d2a064c5a101920ada10ac06b14c5084610882170c462952108c211040e0854532433d86560cf450f898d0eed15b65a88a1316aa2d5c2b68b4e953f0bac2a98fab00491cb6068813d16fa1cb254ec4ab070219ca23ac4751a3d2a6e25584c28c3b075430e4a9788c236fa200c3e108c2100254ac7b5128122ae45589bd11da25dc0ea87b4952703445be8158803739ec70c802f1e961c9c0cf801a8bcb262c1a089908a4f0e0c39645179aea056215dce5119d6149a099c5a50d66334415d81f902650d3e30c83b082bb04ec23683c10a66145c1a782810d66179422b815c9523032c0668572951f04dc0ab426d9e523ebc068426584da154212ec1a505ce09741328552951b19846ab4a898ec2309c382857702b20e0434f461d8c3a2f3a3bcc27d0ef12a1e24f8b3e950b074411c49d983aa025c57944539c8613bc229498d840e0782014c4cb00511e3e162878e87eb00cc1fa456d841a15b2453c0e51ccd15b61db856c8bff17dc453898d139227642ff8b3694832f1429944698ea63e4c0528e8d08d11e067638c4c8ebb091450845178782145c691467d94820fac33f83090cf9027606d809c8eaf3eb4087875d0f0118ae2368a848bcb0fa423685e48ad713642ab87570eb5114e2d3862b09c2114a102c56b040a297228cc5870a311d1e1f483230e8e1e0619483230f012a161f48e79078229e419184128f170fac3c54a8389f23d3c01244698986131c2348e3683eb07d426144b38b4e0fa42708519096529ee77189e694ef12f41e985768f171e2c50b4a7582c211f409d815694e33b2450b4a6f9d6a3db478782f094d70e2470c900102b129a67248ee11c8d19de0528bd30ced29864c4809711410c060cb830094af1d6c73e8229019e2eb2526c3131a21292636f85e0948f087c3694a4592720dd44a24a1d814e029400f8a1c946f11b47434a358fb6216404b882a840b15ac535820514ed28ce7a98a328da71b4c5e74a33a07615522ccc169173500a62cc81e900523b024fdc3731c351e6e26684cf10e9166e2cd89190b2e24a22cdc5990b36270a1f6c79b07d926de4518097131518c61c486308fbf26dc4fd87de9433286427c4a3180420282394c7290722368c066868509290a8e2c982a2945726744d7834112bd287e5748b41000d287605c8170838b00fc0e24a1985fe2dd247fcefb0141147e09e85528327147c0c9803684db0f4c136406d943e2ef41b4806c839713640e588fe8407033c10147d189de287401a8a188f873b7c3e844e393621f0c49e438789c6064e0c983869433138c50c430d8b12162c675830d06a9288e2ab884f0aa128761a98c5109de033c3964a199dca154205bc6dd1dca02da006c22900190e1e1c38556942f322424a496d88d2131a107cb35141e083c3bb489392da0ab2257c4b1095e1a7a284c893141d11062848440860f285c183835f06d232c250bccaf150e0d8c6564a058d4a15da4fccad7141e0d7c574800713f205f459c4a0189de314473e49fb86d20d8c64344bb8976288a4fccb4906be2d2a26fc4df178527d6078857693e700cc19849b9879e130a293c5610a4d224e2f482090eed0c1e1838a888fbb1f74449497599d63a7c73e485d9eaa07ac3ad471f90ba299a24dca3509361c7c51b496d8c72082c3f18a77136e0d6c53a48ff821e1b7470d48f9978a1d6c29948eb9d3a15da449cca1194e2a0a434cc3b150a0824633485d98be0d8c6314857840e29c2006c00d0aa5213e12f82288c3f187c53d8a61041a30ba30fcc590c3e3082423ca6118960d8c622484580ba0cc20eec4f703b909c61b58365192d01d606f820d04e234cc03a4823938a26c423089848c7318e441141dd83ba0cc2417c51303cd085e10b8215041e3062411ca6d14d20d6c53547e3841e18e631c836906c631ba31cc63918e5))) (q (q (ReplayFast.packedGroup 6 0x14940a3810f06a21ca44c3826100da126c43f82770312034c0d58f5f0c1e03f42fa864f025e0b1c45a89b3022e207a0aec775203e052c3b141118a5219c425f823b02ae12341858d2906a2261c4fc881e80ff14a416185211c92058422f830f10fe23ec45a89b312aa207c0e7877080d706e40248529032a027c161800d04763b8c33885a500d63afc6948e5f04b205c403f87d30326131a03fc1571ec221fc107881e80d73cfc1618d030a42346c03f815700d60aac375407f9c8e02f403f406b9e7e0b0c0b0806b02ad01fe26180ef097e01fc0db8a48813f0b0c00681b9009214a47718195013e044475f8d830761044626b8321064e057466f811082bb1694099ce591f7904460b082eb0265027e33884d71e7e0b8c26384c302ba2a741c2835101a204441d883a9013e122c372411189ae1694161832706ea17843728c6d03f215bc5ff863100d70aa443f4049801a372c10b82c3001a06e408881df00d609cc77181e50eaa1a7c0ca817504b214842928a9b150613e4087835505ba15d4024875f0286051c1ea80c7093a25a43fe88d5126e186c4b74175842e00340dc811103be01ac1398ee303ca1d540ca817483fb218c42c886b150e21f20f2cf4f0f0a07f20bac4c30f061274263845f0586077c77180a50d3e0f2c1e984ab041605d40f2420b8bce052c72387bb009213e20f2c27305860794175821483cb39f416184f71d62082c10787fd0ffe1f8c0f242159cfa09cc26e8a8303fa0c3c105820f1016200c40d82a30ff9082e41587db10f621f410a87c516321dda0efc1df1e7d044603581b9042e00341618195017202f413a8ee10aee0d5c79f8ee30ca2156c16e80ef098e130c0a8807f08be127405b8d291cbe1f4c27b819302e2163c2db86ff0e021a4c35081370222082c40588030d3a1ff2105cad70eee287c515820b15c60a1408c8fc715b10a1659980068223218c42f869d10a502de26c84dd177213e401980b680d7085c00682c30986044430c806b02b20abc64183cb151e1a7a035c2c3001a06e410b81110c32130c24e84c708be3b8c0ca82751dc238dc79f8d090c6201ac187821110c621ec42f82a310a5044626183ad07960a14157869f0ec2044400cc57500310abe7a08f3f05c62a4a142c2751bf63b82125c5250e5108ee5fc87531d7d085e0ca8534842b1f6c04b885883bf281426141b9801a372c006802b032a23cc4578879039e00ac4a7827d12fe27047718819135a11842834195968a00320c2ca89153615d460482f082bb38dc28b413f91ca1f9444488d711920a54775859882771e0c7a98355060a124a09bc983138626bc6ae8990822f073c283401984e63eac29387550d3d003600c800d12f1006e1c48fb08033003401589dd13ce22b447782c3102a00642d3811713c2006c439815d039e26a40c2813b023214644a681951d56190c32285c70dae1a6409f840313ca15e42ae8ae6822f0034015852913b9006e00689cd0056277440a88ad11de0b0c43981cf0c5626a40c281191a322c340ca4019801a279c01589dd102a22b447782c3137e14a400c8873039e006c4d48cc90a0e09f44a6401b8a5227844df83410b2622b44a6801b13ca157410f84cf1816045633d854080370fac47788ad10e6073c294881509b225d400d86510cba263c09b8097142e2bd472f8170803300344df89cd07ca3c742c9881511de22b43db87b313c20d0443981cf129a09f40b484850d5e1ad432086a10db6196c0ca843309a2134c6ca8115022e006458a415d87e2169c0ae84b309c207b428c865d0da904fe2d383f10276092c14085190fa2185c3ac813f071a0e2c74c869f0daa0b8c396807f14e904de05c813705ca0bc43aa8cdd08323d3c208815e830b117c09d852905b20fd42e3815a825b334c2a5812d15f9057633f867d0e8d03260dc8758801b0034296852b02b9003600680c90a5e076a064c00d03b613dc69482c31a3e168451e8a2f08be032469581931a5634a40e682eb030a21c20c9c05102961bb20c2c3550586224c3a640c9945e34a41aa867105860bc411d88551952304425e85c3050901ae64582af004200c4640400d85861684006852f1a3e00ac5178a3d0326077c175827504e6032409b8147091a052c03585c30572066c0fe80210142387c0c2880f13f217a437e8896830b21344fc87d880d7347c16180c90296168451e8a2f005637dc0c28c1104f2085c398821500d6215a10bc8770fb2210443a88290f36219c2ae8bbe830b06140fe41df832600ac006852f0b4228f45178d1f06b229dc0ef82e310da0aa410b867316fa302438280d0842f078c30e861914d20ec41c985fe83bf0b0c1784193801a1684161819305d6077a0c9c02b0586003429785a1147a28bc68f835914ee0bc4171872d10da0aa428c821702e2064c2e1863b057a322c0108123014e17e4407419385861684015886d0552146410b861d0c32054403f83fb057a0a040c9833d0bd2203a1fdcc8b030b0fec0c2461d858608440ab81850a4a3392154c2af029608420efc57503bd003668f85a1058628bc3388531001a1b7427c85870a320aa42468a170c391b76161800d0b4228f4517830f11da269c4bb89df137a252c4f184cf04fa2a5a30ecdf70509170e2c58a70850b0a144bb89cb13be170c5c889bc801b14c42d08a3d145e) (ReplayFast.packedGroup 6 0x37a0c1cc63077605ac06989ff1f2e3174630836901120e6c53380ed01d2052c5fe8c5315f62e6406f824500ca06246b4416b98c6034c38f8c5f01da03a403483b706b6314c57d8bfd18ba020c04c85d902ca31a412285e30312059e0a58b9882cb03b462980e915f6014c6318bfd0132175c31481650bbe1a3c1db80d307b5059663180bd07320e74630816385fa16ec1c8832f189e14e427b82231835026602980df07320e7463082fd01320cb42088b5a81bf29440a88b5a8133037c04c84f7183504060be8bd5020213ca097c3c714cd037e197825b073229445ad409594ce318c38f83691baa3172049c60b01be06aa03ec99d128201f4471406b87060eb2013c9e1004e14ca017c6990f41009e0b189ed09b201ac4e8812f13860f9440d802f125223dc458895102d2009c4c88651012e0254738849d090a024c357409593a2206c4a8816907ca23dc4d789971cde001c30286030e36171c34a86ad01fe346424284211585009e0b189ed025e270c017892911ee0254013416380d62744017892911ee206c458895102d209fc0498654826f08fc453412f80d627444a8881b005e24a42fd849d05be0ac477189ae812b0b1443d406b9dc622c428189c3005e24a447b827b103626bc035835d0a0d024e3208c2910f500be4a8881b005e264404a80930c8a181c0c1816913a2058c34c89e11e363b8c09b4095903623dc017800d0226265c16589e108d23cb41f78ae4812722c44a888f704fa0034648887a805f254447b827d012a27a4049881b001a0e1c73f8d930c7a194c017821d145a2dec16b816302d20b744e88f4b0b06162c6b6402f81262544006812f13a205ac112802f0712058c24685890b0215546c782dd1dae0b02097c951001a364c31e86ad0126206c0b48d8f025e155c1b985b3090d04be0068951103605a46c782dd1b2618f4356864704fa024c26485890596354c79089c3146612341f28be1090a10a42bf40279036009c1878325135e01ac03e40279036043c01381cd13a2364c0b483e50c7a2dec35680d9843a27ec244409581260e1c458887b1036254400687c711ee073c777863d0ca6025410e8eb716f6384c0b1816913a2009c7a583750b060b746b6409590f6003445888f71dde18f435681cf09b21f1c70d802f06e627440b4812f091226bc1ef83e50cba3a0c4e18e5f09c9024e43d895113da22c410f881b11ee0e2c190800d041e073c777879504d209ac5bd86430c7a133426a816302d205940b386330dae194c4f489d10472150c1c28765012602540bf837314f20ebc06c8499064e2e945b2438b93da22c44a8800d043e0d746c9863d0b621c421aec1cf10f50cf61758576864327bc7898eac8307060c04b88b0861703746a6430589ee0caa131c51104c63ac2171cd8b078d0b663f9811912250b1e08c8400857b216446b81cf11390abe20f82ae85730b1447142af86ba0e7c33786ab08c90aa62478f44854705fc02180f5010a01a41e282450166178c30085d902da026c23f8399071d0a4623f84b4850b00341488c9b17be301c5d380e50b9109de441888884c33884130888d1cc22222130c879111a22ba129c00d120a0b144254247930e085e4bb821708f608ee14f8530842f19b410b8909126a234c295898110a20854325863f1dde226210bc90911a60b1442842118422232a10ac2df053508464b48967042214bc4b142118422074c4244211842224bc10a896509963b2c6c9421592d23e044b04211909200341628902841f073c59d41fd908e297c1b6836114b907b600681fc819b07e40f683951e8a0e3c16580bd09b20244066851f019e14bc0068e911a0208a47bc810f09ba169c7238e7110e63c7443441f983f202f4105c1ed071d07e60fc84f5012234a41ca838f019e0334680851e83fb242c42982c511a907e6782810f0a5e2eb405e8e470ad613640fc8529025a071c26e82fd1eea13bc0fe840f05b610442d484551f12130c4398979124a082c47741fd975a02f472d84ef03fa0fa40c841fd9e5a07f2105c2c50fb907f64398509102907e60fc8f05021e2eb42b580cf019a2e7a0fccd291cbe315c1c741e7848e22420efc58d19da04343744191837221ec42987db0322218a0dcc5090fe61f843f2880b0ffa206c0e7834103d230720dbc9830aba26120cac2630a223df20c9c0ff05fe0b820c2c21114e505d63fc86f2825b04b452b415d888a1bd2097c11902d2094c5bf8e6481570fa4209830f01563a144ee8873022623bc0e984f10d96191c3c7828f001a249208bc50f1d3d030e1da839b0de103066b3866908560f0c7958b66811f010403b8f9b01ba3002036c9b903cd00b600f89f28057283c036836315ad007651f8be306c62f82006c00d00560074294852b0f9d0076006802b1f5a022c00e808f005a030429781d9184e1df43b487510f961cd438b8745012e087c0e78aee8183003405a801d19ba0302015c00d00561efc2d08e2d0f4d030605a80c3018202fc3c4801d005a1cbc13b81d90421044643d887d099e07f207ec8031456138c5308b06813f262c230895880ff287c56b835b00db17bc5e685ef15b22cf2035c98308c226ba024c4c311fe008c19383a9030a33a2006c00d1b9600340dc819500920b0c2948ee3013e01ac03f8ca90ce20a4426384c308be12fc0ae811104b2)) (q (ReplayFast.packedGroup 6 0x5aa099c0b314ce00ec04a8f9f0baa1a3c2e685d918c6000405c83a115a6030c5288182820304045ad40b38002025463180d3017203a457d8bfd016631741d08133030205f45ad8bd5020206cc630847f076a2a34383413381d22bec63180b318ba0e845fe809501a62b4c2ee85df0c221a3c1eb80af1a7902ce0598c5f000202f417d815d06a102ce0748afb17fa002c632800118c6034c0598c5d03be0e641ce8c6105fa3dd4154847f17aa05f40c385fd045a05b45ad80fb0265077e63183b717fa03a457d800b18ca000404a84a10d161a246bc86790bb229445ad812f00120d1c0b1c4230267050c5cc412f81d22bec5fe8a5116b6034c05c809b02c605f423f80df83662f52059cbfd01d22bec63183a109421a2c6bc866516ba1dfc5cc814316b5002e0058c5f025e2bec0ef80b318ba318c1d080de8167077c5fe80ed18a604bc57d808318c6002c62f83b700d2000406980bd00a6084c1cc839d18c20bf47ba82a9065a11fc5ea8411030e2d6c11682a30c0231a405981330ded05960b28c688427077c0978afb0016317c06fcbfd18c60edc04a80d307ae1a242ec80de83bf00040058c5f025e2ff4040cafb14ce318c1db809501a60204307868b026e31741eb81a707320e740eecbd503833ddc630416381a602e4528809b080a060a09bc3b707420f5a097c00b18be025463180d301d203ac533806518ba016409780ad00ee00f45ad841103b904be631800b18be0edc04a80d31c6501e620e843f03e62e62032c0e914ce317c04a80d3008201dc2ea868f18c60edc04a80648017000405e843b105e1e0a000cc670002317c0058afb17fa01e4041806918c60ee404a80d3017a063409780131afa178c34380811b020f5c5338399073a0e840768c6118ba314c0298162825f01e463183b9012a04bc53380ed18a608fc62780c50d161a246bc86790bb204dc63082f9073a1ebc0e0837708562f5423f81c582f22e6209bcc63017615340998a0d1cd6306a099c399074216ec17e8c5c80f331a403c8c5301da299c097cbfd012a318c377868b010302541714079810601a46318095048a229c5fe400b8002317c0348c67012a318c0758c5317fa002c630808900f231a412288a680f3318417c8bfd01d6314c0748a6700d2318c63380950ab6020403c8c5c81030ee402080c307362cb434586890102084c3328679047e0c7436983f280f331840448bfd01d6314c0348c63012a01e409b8c4e80f301645fe80eb01d2318c03c8713015b299c0c281c5183501e60c680d31b55002e00585d50d1e01e2005cc6307720254069800b07b902760048f9e80f3025463183b900c9002e5fe80e914ce318c04a80d3026603ac6298245047e31a4627854d144203ac629823f189e091463480e914ce01e4631400198c6319c1dc800100163184181809d15f603a40758a6718a6091411f80c518d2313c34585bb1b1601e61d382b518ba061403c409d98ce318c1dc809d0bbe1a3c062409d98ce00040058c61060602d404e8a6701da314c5fe8245047e31a462785bb0a9a0e6467e8a0d14a2306c5ad8f8b03761caa04ec00b18c202b463183b9012a034c05e812f0b96175435b868f07ae0e641d084b9013a3172097c095078d002e63183b9012a002c34586891b1619e40ef8c5301d603b40978afa83bf318c121824518b631a40ef820f81e231720efc70708fe12041438bd48017025463180d307ae0e741cd8afb18ba03ac6298245001500066318c670772000457d80e9018a299c5fe8c63012a034c099c0630d161a1c6c58013000601da062c09518c6019606983dc8003318c63383b9012a034c05e808300022e6403281970d7e17ac34386bd07ae0e641d0839d18ba318425c809d88fe129c20e8e5c800300045fe400b81e231a2000c08318c6319c1dc80950176031420e81330cc2004c03180010016299c0768c5319d631841ce809d06f208d41198539183639ac6274133812a318c069868707ae0e74093cceb18c10316633818d0106318c1dc809501a6049c35f86b90d0e11fc1eb8399073a0312093c0950eda1dbc22184c4812b318c05e809518ca0db41b3836114ce317462f80ed01d20bec0788c5315f62ff41a88c69083a09140ef8c670266063437a8127089201945cc41df98c60254632836d14ce03b4629836118be0d9c62e80f118d209141dd80bd05f60d4420e8bfd01d22bec04180d3017238545cc8065031228441128d4d073a060e5ad816b82023182099cc63012a31941b38c5d06da299c029836118be0bec07681df05e1049e63183b90106034c50886b907320e7423f80c58972318204ac16b18c602f406280f1022e143c62e8443087602542778b9918ce03b40748c610df2049c0328c5315f62ff406f85d70cc2004c1f9823f0a72379462740c582d6034c05e8c690306319c1078c5d1baa0bec72e851b09f61104289841d088610dc5cc8065032e088c0628c5301d62bec5fe822516b6104409942258302352c79d41df817202ec05a86b305cd031605c80bb016a099c0628afb00b21acc17382f0818b318c634824504ce319c0cb80650776034c05e8083168e16d435d8c5b0abe14e42608c4f0e7e031475481df0309088e63183bb01a603b40748c5315f62ff412280831ad20262107cc630776034c1b48a6701d22bec5fe83a11c9a) (ReplayFast.packedGroup 6 0x35e46c5809d068d01e60238c5f0082000479782fd18c2002472d8afa80e701740008cdc80cb07cc631400f84220d94007404780ba01046b982fb065a0e640238bd51f7a00c408180ff1732019426b8b831cb2167466487a880cb0bec277835506a629e46ef8a0118c2107406783b318ce0b4c24085f30cf20dec115873e808f010402e8b5e80830104023815f00bf0004718404780823194631804706da050c53340478082011c62f807302860194533805f19d501ce70a867f19f101966308c671cea25ac0bc8e8880bf01046328c6306da011c62f83fd083a113463384630d522ff4307818d0f81011e02f804707d201046328c6306c20cdc22c859f12f1017e023841d00823194631836107fa118c0a186ab164a299a023c04118ca318c1b08211083e108c6338b9903461e2c25a404180820e6423680468083318c2088c5d009e0ff4236815114ce01047cd85cd0cc618dc18d8c5f05ee049a027c36902a2299a023c41118ba318c1fe804f18be05446758a6718c20da40208f9b07360bdc023404f8822317463183fd00020d6c17a81510362299c57d80411f360e84023ccbf0b99003e66e8a6680130d947ce83c6800b036c0234003874208c2000c00515f603a453380eb18a6000c6338bfd18c6034c0048001189d00260c683b91ad61092000c0010176071c11440058006319c5fe818d18c60ee404a80d3001e0f5c3468611035200245ad8bfd000a02e40be80de801f318c1d0800f18b90026631800318ce2ff41dc809501a6010c0c0800918ba003c023ce230135003e0028c63017a0e641ce8bad18c1001600180010b16001424a400b8c221f02002c0010ae2316c0018c670332034c5fe8005035500261d08e2315a500160018c6718c602544ab86148007000404a800317fa01140028c5d0016299c0208725000638dc0078afb17fa00245ea817b16b60004081800518ba002c032809514ce023c2e5866118c611fc3838c6106063f0422e867e8013001462e80950016299c04785cb0cc2000463180b9021a349c5298008801f001462e80950016299c04785cb0cc22ff40008c63017205f40238bd518c20434693847f0e0d002e0028bfd000202e40748afb001605f40c08bd516b60434693804f0246054433f400b800a3174000800317fa011463180d301d22bec2df8ad2800b2ff40058a6700a603a457d800518ca003c0768c530002318c06982f10ae22f546da8098801f05f40c08bd516b610445af40058016299c0748afb00022ff405c800502fa3b245ea40058016299c0748afb0002000c5fe804518c634f430a868f000a003c17d82fd18be31841ce84a0800b2ff40008003008a002c53380e915f603b46298005067101160c5818918b60a0c5cc400f81d22bec00085850b1602d4022804318362d6c081834c801701cc005800f02bd011e0c08100801f2ff40058b99031201cc031800118c6034c4ff8c5f076e0204075805918a6017c6c58569189e071c0238089010a31845ea810d001d011e000807317fa27fc62f808101d6314c031800b1732062463183b701a6016402f8d8b0ad2313c001858b008e316c00b8c69098215c43cb405f80e6000463180ad037a286a023c07317fa27fc62f808101d6314c63183b700162e640c480630125002e039806317fa000c000809518c6034c05c82830212050462d828100162d6c0b0803d13fe01dc62f85cb076e0204075800f18a6318404480e28017000400180b9021205041408147160a3ef43908e36801311fc0234005800216142c580bb04660022001cc63083a000c62e800b14ce3e6c2e586691ace0f4462f844d000a2e62023c70718c1002e0018c5d083a025406980e900162bec5fe8c5f087611346328b99031208945ad804f008e176c2fa86a905a6118c5ea83fd16bd011e6318ad302fa1c245ea400b800631740748afb008e318c1d0841d07a219ac33c85d9025d000e631800307760edc63480f118bd00267bc8c4e80071074631800318ca10ec21f8b990016299c0048bfc8017317c04a80d301da314c5fe8189002209140b240038006002c22f80010b0a162c05a805300be116417d86b31a61017e02f80008017000c0008a6700162e6402fc2ab1a61002e5fe80d3031217c4002cbfd0312107404a80d30dc6001403d400397fa316c0018a6701da0bc2001c18b00062bec04a80d3007601ea001c09501a603a40758a6718a62ff40c5807b00060572004c43b00f2317a000cc63000204cc57d80af18ba017c00483bb076e0ed46348c5f18c2111422583a70f3d00260058c650166299c6318fbb00be10740578c5d17fa02cc533800118c602d401e803f16b6306c0048c69018a317c0f98b99089e111c0c940c5815e083a004c0050012000c02f841d02662bec5fe8c6301d6314c0008095048a039c19d868b173235e4226834718bd017e63180c518be0edc0998afb001602cc5338bfd01d6314c000809502163e7c001815d00be316a0aec0630316024e07180928217002c5fe800101a61744308805f0216316a02fc0bd098e017a062c0af18ba02f472e40af8166299c5fe8095011e17442ea86110d1e031405787c082672ff40598a670076000404a8c631f3e17342e885d50bb2184434781a717aa04cc62e815d07320e740e0415d812a318c06980b914a2026c1eb8b5b076a)))) (q (q (ReplayFast.packedGroup 6 0x3040e2400597fa00ec62e8c63000a0f241e58c5f18ce0d6c38c8a6700161bba002cc6317fa00ec62e8005001e2d6c0278065083a10ec21f8c5f17320edc1ad8e2b00e333d479d4065808e019438c8a6680cb318c01d8c5d1f36174430883b700d2013c5fe80e50122003c5ad80010102034411e806502de2f52032c085030e05ec185404f97fa318c0728c67031a06ac026c60b0082011c01d8c5d0c1e362c7cd8a671af2319c025c09307a1011e6758c5e80870e647524041883a00ec62e80050cd2359c1e88c5f08760104633403b801e2d6c021803b15f5010e02c8001074e028a002c04315f60014026804717aa31940078b5b0002028c1d38c6318ba0d9c1ff8467001e2d6c07a86a70bda013c702400580960014633404f82f62ff2025c00f16b6010c57d804f074e3174631841b0732011c5ea80f5000202840078b5b18ca0ffc0258367009a015c5338c1b1f36173433185ed063e04740ea8824809f003c5ad804f18ba0f2c0238bd500862bec6328065004601341c78a6708fe0dac21c8bfc80cb010c57d80010145013e0218afb0002396a023c04718ce123c2a4404780862bec631800518ca0ee40078b5b0e320e641d38c5d07fe0d9c02383d70d161aa4233404798c603945fe4043801e2d6c01dc00317f900560078b5b00070604001400598ca003c5ad8a67007a318c1dc8fba8007318c06d800f16b6010c01d8c65000a31741b383ff15a6000c2ed801500e1001601d8c6518c6003c5ad80430002011c630839d076a00141b68064808f011c17d803b18ca318c0078b5b0086013c0478c67077200147dd839914ce12e40298a4e811f011c01d800f012a056a023c03b18ca318c0078b5b0086317c1b083b7000a0e7463082fd17fa0edc0078b5b00860d84002839d18c20e6406d84350d1a18440d481a7031a2f541548c668077318c06d800f16b6010c023808f083a027462f809918ba00ec5fe814b18c22e641ce8f3b1ca6026a04cc3b70131027606d800f16b6010c21d844318ce2e6402080f30be617642f68ad30136046c62e839907fa014c705408f98c6036c0078b5b0086023c62f8ceb18c20e741da8e4d0135023e631800f16b6010c1db808f18ba02661d0835b0009023e023805f8002391a023cc6301b6003c5ad804314ce2b1c62e805f078e011c2ea839d0d1e318401d8ceb1ba2317a02fcc6314ce2b1c62e80db0e3e013c17d8c6106223a5c1ce8e4c8083003c5ad841d08863e8c5cc403b85fa10740078b5b0076013c7cb844318ce2e640cb8efd0be633cc2ec85d1078e299c0298bfd08da2dbc528403b98c600ec533846d008100ee02f8bfd001e2d6c0c0803a80833a4c57d805f05fa317c1db841d001e2d6c029832d073201046328bfd14a2366c2504041801e2d6c0a58bfd173229440c480410bad017e17e841d18be003c5ad83610e3e319402982d508da0cb457d8bfd02960e645288b990bb617d479d404f8002013c02f8064809f319c17e8ceb011e12e423f8c63083a003c5ad83b9009e0c045cc404f801e110c0278e8500a60cb2047cceb083a00041cc83a715f6023c5cc8e47009d023e0078b5b032e3bf42f985d9011d017e7cb805f18c902562268cea8127107c215816718c901ee03d82fb13720d42047ca5117f902060078b5b0346067c5cc8bfd17aa05ec0f8407b898e31746318bfd00f6299c01f812680f733ac0b38c5d18c631841cd800f16b6062425b80798c322bea01fcf9b1b66030a007c03f098e003a032ce4714cd017e1b68c62807f017c032803f18ba017420882fb1f7a35cc797810305da3ed426b8b82807f318c02f815114ce00fc1dc83b518ce3e5c63040658002320a02fc00102a2299c62f8c630e3e0edc070803f18ba104402f839907ae1a2c6c583c719062bea02fc03f18ba03840008e5b1e5e2bec17e83c718c217541ce9010807f00fc7cd8db30de100ee06a83c70076174463386110c49013e6318a6706da1c7c2218c64808f0f1c06a8da0808319a46b38347002a04aa01dc0e500760f1c2e685d10bb2184404d8e97034e0e640ee400b831a002c34640178002005c1218c690d4a316a01fc00107320e840d88afa801f2ff401f804108e600040a88a67001e3174631804f190631746318f9b0baa1a3c06e8afb026e317c6758f4718c101064bc803f001e31740278c62807f003c62e8c6500be299c1b58979001e3174000803f1d7a318c71884b508fe299c7cd85cb0cc21c1c63083cb1dbe12f201fcc671d7a31940078c5d055e317c6758c61007e299c1b5870f08fe0b24631403f801e31740a18b9918c610841b38210801f000402e804718be019401f8c650082319c20f800e808300fc020806518ca33240238c5f18c60d8410881630f221f0a01fc03f073201040328bfd028e2e640a88a6701ba11f40238c5f18c61c7c1db81f30856319c03c884505fa37dc630847f151a101203cc47d00e714bc10b403f82a2299c020806517fa03740a38b9908fa117c0238c5f00d2017418781131e5e0bcc17e8c6101120ef4631871f03e610ac216842712b6102434886ad060a16ac60d8e3d007e3dfc13c85cb0b9a1b9c3348661036a1b842de84cf01f612141be4065808e317c20e807302a2299c0a38bfd00ca2e62039c41d008e317c632807314ce01e41cc8c6317fa0edc1b284a10d16) (q (ReplayFast.packedGroup 6 0x25044a28b3f127100fe2978529004e372c020801f0006005408886771b5a12741788273098e15240e4813f08be00ec2678ee30d6200fc00681ed058a246475c8900807f329401f8c848083372c00185d30a522a4201fca45043e22743f088a502d214fa01dc99313a6254c40e88b3012e05a456e401f803e14a429780030f8e15743e5402384aa079200fc52f007612bc0018529004e007c24e80228077156c2bb4039801a007c2ae887d00570b1449540238aba16c44c6401f8aba0a5200ac52f0006130c00f8529002a310c0158efb0796028401183970ec209b411e8c83144a131c19380390c321e4c024827315120b2c16182e9029a06542ad8027003a1f7c1838639093601d414c84bb00670b64462402b803e0ec426384c300060dfc2818529075a0f2c534876105fa0afc3c98c270d3e15dc770806f0d4a0bc479f81530321007e001803a803b24dc4c2889b11aa214c26787948037133c08a85008033136c27c40038036136400180191b0603ac27c83270141006600d800309b23c447d682ef0a52007400c8200803b000c261806b1f5a1364788801d01a2068c0d284b107620c9400d8e490a5e0adc29485a902ae39642e3401d84ea006e2638471000615dc00f801b075a0e2426c84f90a5e130c26385290f263d0c7d68e37097e391c352819f003a214c178835902a621740dc401d85e20d640a9885d005600fa00dc00309b2007c741852f09f20e9c0ac84c31e22131c2ab80331c6e15dc42780310036160c7b181c708fe034c2948eb70c320c3c3c985390b8e00741088041029a0ba40c78853040a05240d5860d0c2a19e43478027068a0d0c1be83dd03ed01060c28852803b1e4c24e804104ba0ba40068a15003a267c0bd803e8083117c66882f1058600fc013807d0b360d04688820510bd00fe0228026806707d421e8f78803f000c26184c709ee34241d88057014238dc77481d88007007c001803300a2015c7d6804101de04f43b08042800700fc019852909b23d0c1ab801f0a5e00843ac802709f2014c022805900ba008c7d680ef007a000c261403d8a1200f456b401f809a011c0198cdd1dc614bc05c84d91e221c64294803f1e860d5c00f85c70986131c0aa814b1ec602dc27b82f100fe0b9c40187ff06260a12026c0471dc614bc38c84d90097256444d87fd012e257c00f865f11a9010e26c8f430085011e2618047006614a426c80c90aee3eb432880ef0d4a04f425680cd1495011e77180b6808b1f6c0098204808315dc019c0331f5a14a42ba8fab05d6130c06683cb095a1a7a019c5751cf9007e00f80331cbe2ee201fc4d9007e13e402088eb0eb5010601f85630a520104229820b09b2292c27c40418a060102021ca4b1a520e3a020c4d9007e13e429480c903f2292a01fc96d09ee140c2b584dd025900f601388630682214a01dc4f70a520ec402b88fe802f2204416882103aa20e200ac3ad1df60562009c80b06821ff2008cb5916c20824513400f8232203a005c89f134e26a4005885b11b2003c487800d0a5a24ec4d18eef1d8e30aa007c00b1342216c46c81d11852190c363852d0e92268a005c52f135100164778fa910e5000e0cf82a9027a39f2000cbfd0002005457d803b18ba000c1cc8e5a8007005457d800300c6002a001c00518c603940018c61031a022400780131b39003e01d8c5d007a2e6401f800f01e231a4122804118a5003e6318c5f001e1c7c1b08010801f000c63082f91b1635e463180e5001e2d6c31780171de2299a01fc00518c603940c68da8807b001463180e5031a00f4629804118d217c40078b5b01e600ec62e803f0009010612882eb18b500f60028c6301ca000c63083bf031a02243ae803d18d100fe79d8b67083a1c7462f403d801e2d6c079803b18ba001463180e5031a06ac078860f18be17d45b3403b802a2bec631800318c200fc005401781260012008c14b18c900160018c61000a0ed46314005800a31940078b5b18c60044533803d1f75004600a8078800b319c0028011002a01e438f4011801e2d6c633804114ce00f406e80770baa1a3c2e58d8b0076001462f8c63002a2bec02c80111732062400b401198ce00ec00a8afb00b2022c63180110422001462f800318c20ef417c800f16b60104533803d01ba01dc2e586690692165c2ea868f1b1601a422f80890002005c0c3804503162f5462d81070f3a1a941598c6905fe13f401b81af0b7203dc07c86a307cd005e045800318c20ef403480890d7e005c629804307b1010602f803b98ba000c630800518be0ef40078b5b18c603941cd803f07ae299c34485d914a201e2008c00518be000c630800f16b6107421f87af00e22e62002c43b00f610ec1e783510046003c0008cdd03f6055a001c00f16b62ff4002800315f50016631803b18ba001402085cb1f36002e30c8a66800b011c5fe800518c60e6401d8c5d00222f5404281870096002c0268091000208f406881a518b609441248c690a9a28c4115404b86b60edc03480e51ab1004602680010122002c0cf80d1047a123c631803b18ba0d6c1db8bfd01ca1e8c5cc81891bb20042005c00518c600ec62e835b076e2ff4072839918ce0f5c345800b1af2012c533404d800a318c01d8c5d06b60edc5fe80e50732003c5ad83cb0702319c026818d03520f5c0bd868717aa) (ReplayFast.packedGroup 6 0x5200ec0671ecd0056026806319c2347c00e8015003a347c41d8ebd003a347c48b803512221fc43bc888f039e141c2308246806b01ac2d78583082500762978d15003a21b4297801d1a2a018c68f805d123d00760358d1500c600746708ebd1a3e013c0218ec1111600d444a404383a61b2436586990c8e01444828043122a2dcc005404f906e09ec4138c7f051900d60e9827b03d20b1402780011d9e00d4138406b99c23af468f806d00de14bc0358e57005234540ed85f703f901be0378d151a3e248a037c06319c2347c00ac015007d01b668f8ebd00c6132c036806b19c2395c27381db002e0c3c276801d0d96191c0fe828f1a2a094a036c06309960c3c00e827b1a2a209c5db84ec80d7392472380699a620bc2032c46117b500d61aa8357006a080a031cce11a2a018c29789de80c73454026801d19c2347c0ed892110de1a0c03182c5187225cc1b38c3680c724844eb88a904f607547ac4051858a0a2a026cd15000d00760268ce1003a23d40268ce100a2007446d80630a5e20cc46888f1062e341c34b86c70e72221a00ecd1500a20134670801d1021018e02685af0226160c6708ebd00c6266c15089ba80c73af4670804d11c20464404405f858a001a026c5af0226160c20a804d1a2a002a028c11300a101766708d1f0029013668a804c802b07a400a404d800e04640268ebd1009013e0f482c503a600044fb8c38809b001c08c804d07c2204c297880f19961f5a026c04d1a3e013c02e81190fe1017602e804d1a3e244202ec5af0b06044c68f82a1009a248a027cd1f118601362d781130b1e338475e8d1f0a5e013445d88c1105a22dc45f834100a2013c45c404d82260134028c5af0b061052026c04d098e002a026c52f0b5e163c6708ebd1a3e04643ea87ef0fd201343f38341009f118418b853a809b22fc08c87ec8097290429b4049800627c2023cd970035010e23c8a3d053e160c49084150996044c137801a8083003448c402f8232074c1478135005e191201fc8711a2a21fa01ec853044211ec425403b800625e2014c029001a241c46782c5109900a649988cf0ff625fc0148d930c7a09f401d89070c920b7c4be852d12f60a6c426403b92e2347c22f82cd08ea11bc4ae8507042100a644b86fd1099001e476804111d200ec47788850a5e239c466883109963b0436086cd005200fc2ab855104be156c01e800703fe237a01fc8ef0a5e239c2fb88cd0b0200fa014c04111de13bc29781db0bee00a446688e905a228bc61a834111bd0106477852d11d900fe5178a3d069500ee01d88ec8053003445e88ef110a20c429688e9145e237c4668341005200fa01dc8ef007614b4474403b91de00ec01fc52f11cd00f62cb8b788077139c14a88850aba006c2fb8a46800f22f427384fb110a20c42fb81db040200a400381e906b6307a01cc27d03aa364c321863d0dae194c5c385b11e19008e0068004803f0034162892c803b0464005401b929a252c297894d003a006c11d401d928e00742d0801e803b20fc463894d0a5a00744a4401f8036182200ec8fd17660b14218401b945e24fc22f84791262002c00e801b12921a5c2cb8341107e007c4a3852f1295007e18b85c48037117c00583e10806044c00d401d918e24c4005801f107d006e41f82d1145e006c00e893f08f224c400588c7003e252401188fd054e00ae16281e90001008e517893f003624c441f82d108f2002c463801f12920d0400680230f262db408c87f48047007417285a1001a28bc49f801b126220fc16884790016231c00f893f126225241a087f502322db45b88e570336127c764830d12850076517893f003624c441f82d108f2002c463801f12920d0400e800d0fea04645b681170f062daa00fc52b0c46251a00ec83f118e23f416282d1129207a400086c305e1006e168883f1a3e0a7c47e894903d2231c00ac2c500021b0c15382f0802726dc4054007853a1cec2744003803e140c01180030a5e14a4013801f002a004c771801b145600ac00e83410bca238c08c86771146025c1258006803b157400e402b930a0d044e2401b8a5e14a4013803b0006005400f80130276008c33b801b1312235c04f82bd13161dcc49c401b8b2200f400685a9045e03f418980390056133c00d85011dee1b3c08c863f0d2635745d58863039e228a015c00d10fa00ac14a403d8b2200fc2ae803c807f26c4411829509d6254a01ec4cf003614042718ef70d9e0c4c08c863f0d2615f201dc52f000614a401381b7003b07b400e4013802620743f08041043e1fda011c5290a5e009c00f80030b06161c2c583f100da1644011803f09f229a401e8013103a1ff43ed80450aba15d401d8a98807b008c2978529004e007c1f88591007e000c2c384f914d20fdc1f580151772016402e858b0b0601b4024803c807f007c1f58015020a2fe400a801f0a5e00fc27b83f70086162c1f8858300da0fac2948027098e011c024c1730985011e22f8497093a01fc3ff801310062934405403f87d6161c0254023803e0fac2948015004600fc2bb4043802a000c6d184c2808316442ae801a807f14a413184dd1dad00ee63c8cc504120da462384f71975007e2618041067a14bc2948027003e000c00a8dcb022219dc020803f058612742a4813f0076133c0218795113a228c54388a48087))) (q (q (ReplayFast.packedGroup 6 0x14d424684f905b6113c04a84511f26017c2088019006e009c0a1841d028a04e4004885d0396089c173806b05e237ac439800501d1002602f80d101ee00240f5872281ef01242ae80268013002458f8b2701b2282a004ca3500120014606817d102903d6147828d000a09ec41e40db9d8a279a05fc46b002902be0578a0300ea2c6a057c0dd01b2281a004cbeb14862fb40048be880a3153c23680511b9639e41e083cf0ace1d04194832301b6368c05780bf1be1036e02885a707d21d5c67681d88153326c54080db193d014616780a90a9e11b41e080510157131c05540f39f320122078c7f7023224f2044c0d3085d020e1e6862c80c3005c4aa82df00c2127426140618b2a271c47d809907c21de44aa840301061a4437d86530b6e3c54030855b043a0222072c891012e243203fc02b051101be01d8400802f3b8c68a806f00fe046400b89b280ff345400b88fa80df345400b881e807b031c2fd40179dc634540198017098d00ce03787da802f001468a80030122076c130803317ea03c402f826705d615d461b84fb186230f4072818b077609440d586130c161aec00b803d0abd00ce238845f1a2a3b8c13b80030122055416582e9006603cc01d807f187e035452d40f3806a13c446e82a511c503c6002811305e22fd4078861915e206040d687f70fca01b40f740f182ae28ec0c240ef815a1052076c00310e503ae77c88ac81d30004310402986e200a2073c36f0051038e19f802881bf0d6c01440dd86c200a206dc35f005103661b2802881ab0da401440d3868200a2068c47f0729033623f81768073125401c40cb871200e2063c4a9007103161f880388103003404040c3800a04a2060c005042902de002821a816b001464840b3800a3aba057c3090a7902263ad804880ff244c16f893c805709f413d890080030014015807f000100ae0e7802b112101264f28ee311660a54024809103aa207404489b0809301244f240ad87d600e2052c00311dd028e40381191331027e1208038813b3a3401c409b892600e204ac70d0071024e1898028812323cc4a78819012a26b408c809b007205a41f18093012216cc381409b93ba026c28189c08137024c40c88f3012a26b408c894f1e660196322869900ca00a204cc4610051025677189dc8127001443c409182321432047c1d5051d0076192854f0052342c675801c8117031c014406d862a00a201cc0390116001c0458023005201b400a845f001a203400589cb003614bc28a89c881172d14036406786b21364165806b1e221cb201cc9d5114a2394036800d128a273400189cf03aa364c32186c70c66019c01c89d280cf000c4e788a500ce21aa036c08b00da2752044c03b058d01b6044808f0116273c045891d114a0754036886b1806190c363863303aa2f7403389d28113022c4ea808b0111023e472808b802a11ec0118a2f0052001c406891b001626d413d811900ca1a6c3238289000a2192044c003139901d61b6802880e70d8c014403d800a04c410c403b862e00a601d8d15007600a42968976805325cc01d80730076005403a8029011200f40ba8ba30d96191c6c9803b002a11ec00d4089800a00f2043c0051dde18f43298060807700ec12340858c861b1c31980668077226c49b88d503da00ec01481d51b2600e432189850d8e18cc033803c810727ac40f8e4b0a0d02060038d93003501fe46281e9106901f608f847c80f7179c72384f880330c8c00c401d818e054c1564017802e007203cc0171a4101de00b8a1080bf14cc00185348083194c356816901b239b2011c479002900160118015001a00142638023801a117c0118a2f08f211ec020805f123e001c0058905122a074c18b8b730d2e1fac36384ed0af6141a02fc02308f6017a020c02308f6017c011852f08f600344914023804601dc0f682c5001a11dc2388913008201e4311892680f3000c00f407791de11c4020847703da237403b800311f501de47982610f6901d623d800680e315341d5406f915620d2036c86b001a247416288e480d709d4178401f803e23ea020c0410572218a00fc01f10fd019e7608027178a158410e8e270aed018e46b87e5012e222202ec1cf007d01660e38f0e804b2fbc5eb84ff17cd00865808b2909fe2c7200bc0171a2a005c01080250f921d0c2a286d90c6a1ccc0418087150900963a787150e86021404180870ece28a432b86590c661a0430389fd1cde1ef43c3805d0f56043a010c7bd00061f3200bc0170f6e1e64517878d07ca02140448489000e1ad432d8a290035005e3db80630f6214bc00a85ad0a5a16ac00b8389070e0eb4684815900b202e4198863b08d61cda00bc1db010a020c0108025002e28b403383eb065601ac56a8acd159607841038ad080d7161c6c884910aa215d417840679ef209cc5bb401783b602140448083010e2b3c5818b0915de12342488017158a37bc14b8af8804b168c03480a4804302140418087001a00845818a1d17b10086516802101960b947488f78804328b40068021004a3a447888f78804302140418f6d1a1a0fe40108171014e2b42031c089010e001c00d87ad1452195c36b85470a8a0cd429587a480bb0c3c0448083010e27f43de83a3064a1dea023c047000d014617d8c54809f2c04504820d1615010e0f48c76806b1e046f9401585a2) (ReplayFast.packedGroup 6 0x2400089be800714cc0048001003e000c00880131a520d544398005003210440a9815100950066299801f00060024009864d0022006478c81bb00b6397c36f80011a520d5400e807b1bda02ec05c80bd0e4e15dc3428573012a00e40df401d89ee022a00cc0130a6600240008d2906aa0c941a7808b0a66002419280130c9a00441a78e5f000234a420682e10b52003400e40138a66007c00180090002004c03e85588027007c2998009000200641aa80110006009c7c989bf01a622b443988ef039e00cc57a4011801214cc00f8003004e00040108a2500320d5400880ef10e6004c17781550596173c10280d3137d004e00480ad00aa009c009800501d62bc2009c00500120004009806301a600c461a4011804214cc0048011004a105c27c402580120004299801f00060a4463a802100320d5451280270ea621cc00280290596009c2e78025160207a4492402580120004009803701a6010a008c009000214cc00f8003052231d4010801906aa289401380250ea6102c43980050052055416585a91bde0bbc0088045009e06040a44029801200046518b1301a6004a012c0090a66007c00180210032289408780d10cee00a2010c03500120004299801f000613dc04e829118ea34a41aa84f51cbe073401380cd14960dcc01c8e8b08360d3c1ef845f09061abc32086a1008200842a985651e2e015c0508025001a0b2c025402581720b9c0158c8d00d50086299801f09ea032400480011a520d5427b864d039a009c6d381bb00e23c3c6868021004a019c65981e7005603d405a817f0fb5010600480010112238a01ec009000231d424186af0c8200ac05a88728073020c3168f0111f100d60048533003e000c27b809d1a520fb40688bf9005301240048001052231d4019808d131d007e53d800980523f2c01a8009058600a4477807f0c7a194c32488ad10e600a400f892500360304043805e806b0b2c0044033915a205404b898e8053007c001800903b6098400b802905de15dc26385330a1e144427d81550ad900a60a984c6801300240ed8009003e09640018029039a00cc31e88ad135221cc5d48815000a00d4525801b0082032c3288293131d00d645680491e1600d45b14029803e02940ed8009801223bc0048039005200c60e788ac8053007c0048039000a26a440a8ba916a600a45788bf502fa2f443428709033a30ec2d98c30805318646418c7d1f821c140c280311fd900266e5803d0072001400f800304c2005c5a9809100b2238c02e80490a4a1f940048319066630ca004c01f0e96000c13080910732232404c80090051017601e8039003e000c130800500b22224048853911923bdc11b8c2504ce078c1784059803e000c13080030122005c037403d8072007c0018261000a005c04888dd1142023c32186c7007a2f74024403d800602444508017000a02140474039803e00e4076887304c20244421885f106a005c01d850a8073117c2638872806b087c00d401f93ce017400f8955116a23ec00b89b3103e00d4006803900821a445d88d18807324b445a89b3007a018201ac955116a005c6cb863d0ca601644e38041006a031406380490ed600e2020c65307c605a402080f280b3005c0328d96803f26cc02c8955138e024447d801f07c2005c6cb86450d3200ec203405991f626cc4aa827d0122207c03480c700760164725845f034101a64d9895507c601a424e85fa80d3207c47d8017003e1c0a02ec05d0af615e445a88fb13ce005c4d9899510fe02d432286990126101a02ec8b511f6017447d806904fa2552034c995136622d447d89e7002e0a3431e86450c0e01a44e3803d12aa199c40f406987c2164c2e040099ca20dcc06581691cca1abc362800880bf3c540138523009100a6048803b1a0a1a5c36886750b26009c26580d31a22141428080e70052128c252824f01c201da02cc0c50072026c246845a806b1364065809f1c36288c13281c7006901462018b0d008d00ce028800d000a00cc07a40519b2603c4147404b8152012c53e8073192d012e06f80d514fd00d60628256801300ec27840018002076c00480bf000202447718069017e0004771809100a2012c1618079006a0122025c05f08da012c02c8c3901ba153c61a8e4913e9016677180588097017c771846d0096016600280bf10e5012e61c807514b1001e0038924806b02fc00085330096137c2b080590aed001e0368007006a22b202fc0bf00be11b4055407991de00ac39e406991de0754456405f817e0004048805f0a3a28dc09080a7102a22b4477898f00da276202fc30f017e00040488ee3102a22b4477898f03aa0e9201bc0e50fe5000605f800101b601440008ec50a52173c23680bf006e13dc456892510e6009c0f488ef039e30a43218627016e308403a8c1e806f28dc000c00109ee153a000c009000211b41f480190a523c942c2854f00a21c2c22b803719ee377c27780cf0b9e07246634037817e0024000846d023e000c2a788730ea614a4090802700a2107401b814f05de0ba42e781490c3e081405780dd01b2038c06b8a3914da01e4545403782be39240348cdc8003047c09080010a52002605f8a7a800302fc01380510286006409280ff0dbe00dc27c841100be00240e1814510e60014059800114b201d461b4009817e014409280ff0dbe)) (q (ReplayFast.packedGroup 4 0xb440008005145e34544308001001a00140018d150026001c00a845f10de002400583e108061a44607886d0a5e00fa006c001000a000c68a801508be003c004800b106e0f840068050801f00040028d15145e2182002c011001e0004297800500063454517801508be002c02386450d32100c1f089bc8023004400780010a5e345440940118002003c29780031a2a001c08c89a6801f000400c8005145e004c003801508be000c0ed801b001e0c3c72b802d186a3ef45a9801101a6205c0eb89aa801f00040ed8015002e05440078b528037000468a85f6802f005c619401983b60004002800703a600640098a2f000630cc72b832b005a361461a8c3700e62964029861901610066000801500da00ec0ed801702a218640a58bf516a62bc41268b92802f296406a8c368027000400380030a5a14ac01f80051a2a002c40989db007600ba007c017000e000c007800a802300040038003145e028a004c017000e000c69a800a800f01340004003804600060048ee313ce000c00480010a52001c2d282bb0092024443988ef0186006a003c8ad0006001c00980491ca20dcc065801107ca00f44774013800614a4130809110e6001403c4007931e004c0488261000e01b427886cb0c8e0202003c013012221cc0028007131d004e29480028023) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26541 : (runProg 6 (evenMask 217) (s26541,get4 s26541 0) p26541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s26541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5014 u48 48) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z968 u84 84),Z6723,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7418 u80 80) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5193 u86 86) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 Z1276 121),(R Z6843 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z7627,Z2310,Z2310⟩,Z3675⟩,⟨⟨(R u65 Z418 65),(R (R Z5429 u60 60) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),Z6968,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2634 u52 52),Z3883⟩,⟨⟨Z663,(R (R Z5699 u56 56) u100 100),Z663,Z663⟩,⟨Z1899,(R Z7158 u104 104),Z1899,Z1899⟩,(R u121 Z2955 121),(R Z4564 u48 48)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z5058 u84 84) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z6742,Z1044,Z1044⟩,⟨Z2196,Z7497,Z2196,Z2196⟩,Z3505⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5275 u60 60) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1372,Z6878,Z1372,Z1372⟩,⟨(R u63 Z2417 63),Z7750,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3719⟩,⟨⟨(R u76 Z481 76),(R Z5489 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1744,Z7024,Z1744,Z1744⟩,Z2657,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5768 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z7235,Z1937,Z1937⟩,(R u121 Z3048 121),(R Z4644 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5109 u84 84) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z6770,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2223,Z7539,Z2223,Z2223⟩,Z3566⟩,⟨⟨(R u71 Z325 71),(R Z5322 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,Z6900,Z1393,Z1393⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7823 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3775⟩,⟨⟨Z545,(R (R Z5557 u60 60) u93 93),Z545,Z545⟩,⟨Z1773,(R Z7069 u80 80),Z1773,Z1773⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4246 u60 60) u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z5805 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),(R Z7294 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3323,(R Z4699 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R Z5158 u48 48) u84 84),Z88,Z88⟩,⟨(R u71 Z1172 71),Z6802,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z7591,Z2244,Z2244⟩,Z3620⟩,⟨⟨(R u7 Z341 7),(R Z5385 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1574 u32 32),(R Z6933 u80 80),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5673 u48 48) u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1823,Z7104,Z1823,Z1823⟩,Z2852,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5845 u48 48) u60 60),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u57 Z2086 57),Z7355,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382,(R (R (R Z4935 u60 60) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5024 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z6728,Z973,Z973⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7446 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5206 u60 60) u86 86) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6849,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7707 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3690⟩,⟨⟨(R u65 Z427 65),(R (R Z5451 u56 56) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),Z6976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2642 116),(R (R Z4050 u78 78) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5715 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1905,Z7179,Z1905,Z1905⟩,(R u121 Z2962 121),(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5067 u84 84) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6747,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2206,Z7512,Z2206,Z2206⟩,Z3517⟩,⟨⟨(R u7 Z305 7),(R (R Z5293 u48 48) u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1378,Z6887,Z1378,Z1378⟩,⟨Z2428,(R Z7760 u104 104),Z2428,Z2428⟩,Z3727⟩,⟨⟨(R Z514 u12 12),(R Z5501 u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1758,Z7035,Z1758,Z1758⟩,(R u116 Z2693 116),(R Z4172 u84 84)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5772 u48 48) u60 60),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z7252 u104 104),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R Z3069 u127 127),(R Z4654 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5129 u84 84) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R Z6782 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2230,(R Z7552 u104 104),Z2230,Z2230⟩,Z3572⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5338 u60 60) u90 90) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),Z6914,(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨Z2507,Z7831,Z2507,Z2507⟩,Z3782⟩,⟨⟨(R u76 Z580 76),(R (R Z5567 u48 48) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1788,(R Z7074 u80 80),Z1788,Z1788⟩,Z2757,(R Z4295 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5817 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),(R Z7299 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3333,(R Z4715 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5168 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1183,Z6810,Z1183,Z1183⟩,⟨Z2269,Z7596,Z2269,Z2269⟩,Z3642⟩,⟨⟨(R u71 Z361 71),(R (R Z5398 u48 48) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z6938 u80 80),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3835⟩,⟨⟨Z609,(R (R Z5678 u60 60) u100 100),Z609,Z609⟩,⟨Z1831,(R Z7123 u104 104),Z1831,Z1831⟩,(R Z2872 u127 127),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z926,(R Z5855 u60 60),Z926,Z926⟩,⟨(R u121 Z2112 121),Z7382,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3388,(R Z4957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5037 u48 48) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z981,(R Z6733 u80 80),Z981,Z981⟩,⟨Z2177,(R (R Z7463 u80 80) u104 104),Z2177,Z2177⟩,Z3472⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5220 u60 60) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z6858 u104 104),Z1341,Z1341⟩,⟨Z2339,(R Z7723 u104 104),Z2339,Z2339⟩,Z3707⟩,⟨⟨Z436,(R Z5470 u56 56),Z436,Z436⟩,⟨Z1713,Z6995,Z1713,Z1713⟩,(R u116 Z2646 116),(R Z4108 u78 78)⟩,⟨⟨(R u7 Z719 7),(R Z5745 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1920,(R (R Z7197 u80 80) u104 104),Z1920,Z1920⟩,(R u63 (R u57 Z3029 57) 63),Z4602⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z6753,Z1077,Z1077⟩,⟨Z2212,Z7522,Z2212,Z2212⟩,Z3530⟩,⟨⟨(R u7 Z316 7),(R (R Z5305 u60 60) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1385,Z6891,Z1385,Z1385⟩,⟨Z2434,(R Z7777 u104 104),Z2434,Z2434⟩,Z3738⟩,⟨⟨Z519,(R (R (R Z5525 u48 48) u93 93) u100 100),Z519,Z519⟩,⟨(R Z1762 u100 100),Z7055,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z4182 u60 60) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5784 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7265,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R u64 (R u63 Z3220 63) 64),(R (R Z4663 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5135 u56 56) u84 84) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R (R Z6788 u80 80) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2235,Z7569,Z2235,Z2235⟩,Z3586⟩,⟨⟨(R u71 Z333 71),(R (R Z5358 u90 90) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6922,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,(R u57 Z2521 57),Z3789⟩,⟨⟨(R u76 Z587 76),(R (R Z5579 u60 60) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1813 u100 100),Z7084,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4308 u60 60) u90 90)⟩,⟨⟨Z877,(R Z5830 u60 60),Z877,Z877⟩,⟨(R u71 Z2022 71),Z7310,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355,(R (R (R Z4904 u78 78) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5175 u48 48) u56 56) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6815,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u76 Z2275 76),(R Z7607 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3649⟩,⟨⟨Z387,(R Z5403 u90 90),Z387,Z387⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6949,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3854⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5687 u48 48) u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1842 u52 52),Z7134,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R Z2876 u127 127),(R (R Z4486 u48 48) u100 100)⟩,⟨⟨Z940,(R (R Z5869 u56 56) u60 60),Z940,Z940⟩,⟨(R u121 Z2121 121),(R Z7398 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422,(R (R Z4963 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5045 u60 60) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z992 u52 52),Z6738,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7490,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z268,(R (R (R Z5255 u56 56) u86 86) u100 100),Z268,Z268⟩,⟨Z1358,Z6868,Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),Z7742,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3713⟩,⟨⟨Z459,(R Z5479 u60 60),Z459,Z459⟩,⟨Z1729,Z7016,Z1729,Z1729⟩,Z2651,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z725 7),Z5755,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,Z7217,Z1924,Z1924⟩,(R u57 Z3033 57),(R Z4623 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z5096 u84 84),Z35,Z35⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6759 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2219,Z7527,Z2219,Z2219⟩,Z3547⟩,⟨⟨(R u71 Z320 71),(R Z5317 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,Z6895,Z1389,Z1389⟩,⟨(R Z2450 u127 127),Z7799,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3754⟩,⟨⟨(R u76 Z526 76),(R (R Z5540 u60 60) u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1767,Z7060,Z1767,Z1767⟩,Z2719,(R (R Z4228 u48 48) u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z5796 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),(R Z7278 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3317,(R (R Z4668 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5146 u60 60) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z6796,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2239,Z7584,Z2239,Z2239⟩,Z3595⟩,⟨⟨(R u7 Z337 7),(R (R Z5375 u48 48) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6927 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2538 121),Z3809⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5661 u60 60) u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1817,Z7092,Z1817,Z1817⟩,(R Z2771 u125 125),Z4340⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5839 u48 48),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z2053 u56 56),Z7333,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3373,(R (R Z4915 u78 78) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5181 u60 60) u84 84),Z164,Z164⟩,⟨Z1235,(R Z6834 u104 104),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z7617,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3663⟩,⟨⟨(R u1 Z396 1),(R (R Z5413 u60 60) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1672 1),Z6959,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2611 u118 118) u122 122),Z3875⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5691 u48 48) u60 60) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1894,(R Z7147 u104 104),Z1894,Z1894⟩,(R u57 Z2945 57),Z4535⟩,⟨⟨Z958,(R Z6716 u80 80),Z958,Z958⟩,⟨(R u121 Z2128 121),(R (R Z7406 u80 80) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428,(R (R (R Z4995 u48 48) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5019 u60 60) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z6724,Z969,Z969⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7439 u80 80) u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3451⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z6844,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7643,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u65 Z421 65),(R Z5445 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),Z6972,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2635 u52 52),(R Z3903 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5700 u60 60) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1900,(R Z7163 u104 104),Z1900,Z1900⟩,(R u121 Z2956 121),Z4571⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z5061 u84 84) u86 86) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z6743 u104 104),Z1046,Z1046⟩,⟨Z2198,Z7498,Z2198,Z2198⟩,Z3506⟩,⟨⟨(R Z295 u78 78),(R (R Z5283 u60 60) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1373,Z6884,Z1373,Z1373⟩,⟨(R u63 Z2418 63),Z7751,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3722⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5491 u48 48) u56 56),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1746,Z7026,Z1746,Z1746⟩,Z2658,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5769 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7243 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3058 121),(R Z4650 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5113 u60 60) u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z6778,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2224,(R Z7547 u104 104),Z2224,Z2224⟩,Z3568⟩,⟨⟨(R u71 Z326 71),(R (R Z5324 u56 56) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1394,Z6901,Z1394,Z1394⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z7824 u104 104),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3776⟩,⟨⟨(R u76 Z574 76),(R (R Z5559 u48 48) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1779,(R Z7071 u80 80),Z1779,Z1779⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4247 u60 60) u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z5809 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),(R Z7296 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3324,(R Z4702 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5163 u60 60) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z6803,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7592 u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3633⟩,⟨⟨(R u7 Z342 7),(R (R Z5388 u60 60) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1584 96),(R Z6935 u80 80),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u121 Z2550 121),Z3825⟩,⟨⟨Z599,(R Z5674 u100 100),Z599,Z599⟩,⟨Z1825,Z7108,Z1825,Z1825⟩,Z2854,(R Z4408 u93 93)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5847 u48 48) u56 56),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u57 Z2089 57),(R Z7357 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384,(R (R Z4946 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5027 u60 60) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z975,Z6730,Z975,Z975⟩,⟨Z2164,(R (R Z7448 u80 80) u104 104),Z2164,Z2164⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5215 u48 48) u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1312 u58 58),(R Z6851 u104 104),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2332,(R Z7713 u104 104),Z2332,Z2332⟩,Z3691⟩,⟨⟨(R u65 Z428 65),(R (R Z5452 u60 60) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),Z6989,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2643 116),(R Z4064 u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z5723 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1911,Z7185,Z1911,Z1911⟩,(R u121 Z2963 121),(R Z4594 u48 48)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5071 u60 60) u84 84) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R Z6749 u80 80),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2207,Z7515,Z2207,Z2207⟩,Z3519⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5295 u48 48) u56 56) u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1379,Z6888,Z1379,Z1379⟩,⟨Z2429,Z7763,Z2429,Z2429⟩,Z3729⟩,⟨⟨(R Z515 u12 12),(R Z5504 u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1759 u100 100),Z7046,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u116 Z2694 116),(R Z4176 u84 84)⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z5774,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7254,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u116 Z3105 116),(R Z4655 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5131 u48 48) u84 84) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R Z6783 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2232,(R Z7557 u104 104),Z2232,Z2232⟩,Z3574⟩,⟨⟨(R u71 Z330 71),(R (R Z5354 u90 90) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6918,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u57 Z2509 57),(R Z7843 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5569 u48 48) u56 56) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1790,(R Z7075 u80 80),Z1790,Z1790⟩,Z2758,(R (R Z4305 u60 60) u90 90)⟩,⟨⟨Z859,(R (R Z5820 u48 48) u56 56),Z859,Z859⟩,⟨(R u71 Z2018 71),(R Z7300 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351,(R Z4716 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5170 u60 60) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1194,Z6811,Z1194,Z1194⟩,⟨Z2271,Z7602,Z2271,Z2271⟩,Z3644⟩,⟨⟨(R u71 Z363 71),(R (R Z5399 u48 48) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z6939 u80 80),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3837⟩,⟨⟨Z615,(R (R Z5680 u48 48) u100 100),Z615,Z615⟩,⟨Z1833,Z7128,Z1833,Z1833⟩,(R Z2873 u127 127),(R Z4469 u100 100)⟩,⟨⟨Z928,(R (R Z5860 u56 56) u60 60),Z928,Z928⟩,⟨(R u121 Z2115 121),Z7387,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3390,(R (R Z4959 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5039 u48 48) u56 56) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z6734,Z982,Z982⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7469 u80 80) u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3473⟩,⟨⟨Z247,(R (R (R Z5233 u60 60) u86 86) u93 93),Z247,Z247⟩,⟨Z1346,Z6859,Z1346,Z1346⟩,⟨(R (R Z2342 u110 110) u125 125),Z7738,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3708⟩,⟨⟨Z440,(R Z5471 u60 60),Z440,Z440⟩,⟨Z1723,Z6998,Z1723,Z1723⟩,(R u116 Z2647 116),(R (R Z4114 u60 60) u78 78)⟩,⟨⟨(R u7 Z720 7),(R Z5748 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1921,Z7205,Z1921,Z1921⟩,(R u63 (R u57 Z3030 57) 63),Z4603⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5083 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z6754,Z1079,Z1079⟩,⟨Z2215,Z7523,Z2215,Z2215⟩,Z3531⟩,⟨⟨(R u7 Z317 7),(R (R Z5308 u60 60) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1386,Z6892,Z1386,Z1386⟩,⟨Z2440,Z7779,Z2440,Z2440⟩,Z3739⟩,⟨⟨(R u76 Z522 76),(R (R Z5526 u93 93) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1763,Z7057,Z1763,Z1763⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z4183 u60 60) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5786 u56 56) u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z7267 u104 104),Z1977,Z1977⟩,(R u64 (R u63 Z3221 63) 64),(R (R Z4665 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5136 u60 60) u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z6790 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2236,Z7578,Z2236,Z2236⟩,Z3589⟩,⟨⟨Z334,(R (R (R Z5360 u56 56) u90 90) u100 100),Z334,Z334⟩,⟨Z1458,Z6923,Z1458,Z1458⟩,(R u57 Z2522 57),Z3801⟩,⟨⟨(R u76 Z588 76),(R (R Z5582 u60 60) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1814 u100 100),Z7085,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2767 u118 118) u125 125),Z4328⟩,⟨⟨Z879,(R Z5833 u60 60),Z879,Z879⟩,⟨(R u71 Z2023 71),Z7320,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357,(R (R (R Z4905 u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5176 u48 48) u60 60) u84 84),Z141,Z141⟩,⟨(R u96 Z1217 96),Z6829,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u76 Z2278 76),(R Z7613 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3651⟩,⟨⟨(R u1 Z389 1),(R (R Z5406 u60 60) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,Z6951,Z1659,Z1659⟩,(R u116 Z2589 116),Z3861⟩,⟨⟨(R Z647 u78 78),(R (R Z5688 u48 48) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1871,Z7136,Z1871,Z1871⟩,(R Z2877 u127 127),(R (R Z4487 u48 48) u100 100)⟩,⟨⟨Z941,Z6713,Z941,Z941⟩,⟨(R u121 Z2123 121),(R Z7400 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3424,(R (R Z4964 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5049 u60 60) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z994 u52 52),Z6739,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7491,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3500⟩,⟨⟨Z269,(R (R (R Z5256 u60 60) u86 86) u100 100),Z269,Z269⟩,⟨Z1363,(R Z6869 u104 104),Z1363,Z1363⟩,⟨(R Z2347 u125 125),(R Z7743 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3715⟩,⟨⟨(R Z462 u12 12),(R Z5481 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1734,(R Z7017 u104 104),Z1734,Z1734⟩,Z2652,(R Z4130 u84 84)⟩,⟨⟨(R u71 Z742 71),Z5756,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R Z7222 u104 104),Z1925,Z1925⟩,(R u57 Z3034 57),(R Z4624 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5099 u56 56) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6760,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2220,Z7528,Z2220,Z2220⟩,Z3550⟩,⟨⟨(R u71 Z321 71),(R Z5318 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,(R Z6896 u104 104),Z1390,Z1390⟩,⟨(R Z2451 u127 127),Z7802,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3756⟩,⟨⟨(R u76 Z529 76),(R (R Z5544 u48 48) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1768,Z7061,Z1768,Z1768⟩,Z2735,(R Z4235 u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z5797 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),(R Z7283 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318,Z4675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5150 u48 48) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z6797,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2240,Z7588,Z2240,Z2240⟩,Z3596⟩,⟨⟨(R u7 Z338 7),(R Z5377 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6929,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2541 121),Z3818⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5665 u48 48) u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1819,Z7097,Z1819,Z1819⟩,Z2825,(R Z4342 u48 48)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5840 u48 48) u56 56),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7334,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3375,(R (R (R Z4919 u60 60) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5185 u60 60) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u57 Z1239 57),Z6835,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2287 76),(R Z7618 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3665⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5415 u56 56) u60 60) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z6961,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2613,Z3880⟩,⟨⟨Z653,(R Z5693 u100 100),Z653,Z653⟩,⟨Z1895,Z7152,Z1895,Z1895⟩,(R u57 Z2946 57),(R Z4547 u60 60)⟩,⟨⟨(R Z964 u84 84),Z6717,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2131,(R Z7412 u80 80),Z2131,Z2131⟩,Z3430,(R (R Z4996 u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5022 u48 48) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z6725,Z971,Z971⟩,⟨(R Z2160 u58 58),(R Z7444 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3454⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5201 u48 48) u86 86) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6845,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7651,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3679⟩,⟨⟨(R u65 Z422 65),(R (R Z5447 u48 48) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),Z6973,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2637 u52 52),Z3915⟩,⟨⟨Z705,(R (R Z5703 u60 60) u100 100),Z705,Z705⟩,⟨Z1902,(R Z7173 u80 80),Z1902,Z1902⟩,(R u121 Z2957 121),(R Z4582 u60 60)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5063 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,Z6744,Z1049,Z1049⟩,⟨Z2200,Z7502,Z2200,Z2200⟩,Z3509⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5290 u60 60) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1375,Z6885,Z1375,Z1375⟩,⟨(R u63 Z2420 63),Z7758,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3725⟩,⟨⟨Z493,(R (R Z5492 u48 48) u60 60),Z493,Z493⟩,⟨Z1755,(R Z7028 u104 104),Z1755,Z1755⟩,Z2659,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5770 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7245,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3059 121),(R Z4651 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5127 u84 84) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R Z6779 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,Z7548,Z2226,Z2226⟩,Z3569⟩,⟨⟨(R u71 Z327 71),(R (R Z5325 u60 60) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1396,Z6905,Z1396,Z1396⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7826 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3778⟩,⟨⟨(R u76 Z575 76),(R (R Z5564 u60 60) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1782,(R Z7072 u80 80),Z1782,Z1782⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4248 u60 60) u86 86)⟩,⟨⟨(R u65 Z853 65),(R Z5812 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),(R Z7297 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326,(R Z4703 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5165 u48 48) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z6807,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z7593,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3635⟩,⟨⟨(R u7 Z343 7),(R (R Z5395 u60 60) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1585 96),(R Z6936 u80 80),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨Z602,(R Z5675 u100 100),Z602,Z602⟩,⟨Z1827,Z7111,Z1827,Z1827⟩,Z2855,(R (R Z4414 u60 60) u93 93)⟩,⟨⟨Z917,(R (R Z5848 u48 48) u60 60),Z917,Z917⟩,⟨(R u57 Z2095 57),Z7359,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385,(R (R (R Z4950 u60 60) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5029 u48 48) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,Z6731,Z976,Z976⟩,⟨Z2166,(R Z7452 u80 80),Z2166,Z2166⟩,Z3470⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5216 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6856,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2334,Z7714,Z2334,Z2334⟩,Z3692⟩,⟨⟨(R u65 Z430 65),(R Z5462 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,Z6992,Z1706,Z1706⟩,(R u116 Z2644 116),(R (R Z4094 u48 48) u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z5732 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1914,(R Z7193 u80 80),Z1914,Z1914⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4595 u48 48)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5073 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z6750,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2209,(R Z7517 u104 104),Z2209,Z2209⟩,Z3521⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5296 u48 48) u60 60) u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1381,Z6889,Z1381,Z1381⟩,⟨Z2431,Z7769,Z2431,Z2431⟩,Z3733⟩,⟨⟨(R Z517 u12 12),(R (R Z5506 u56 56) u60 60),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1760 u100 100),(R Z7048 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u116 Z2697 116),(R (R Z4179 u56 56) u84 84)⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R Z5777 u60 60),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7262,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u116 Z3117 116),(R Z4659 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5132 u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z6785 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2233,Z7561,Z2233,Z2233⟩,Z3575⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5356 u48 48) u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1427 96),Z6919,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u57 Z2512 57),Z3784⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5570 u48 48) u60 60) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1791,(R (R Z7077 u80 80) u104 104),Z1791,Z1791⟩,Z2761,(R (R Z4306 u60 60) u90 90)⟩,⟨⟨Z864,(R (R Z5821 u48 48) u60 60),Z864,Z864⟩,⟨(R u71 Z2019 71),(R (R Z7302 u80 80) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352,(R (R Z4723 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5172 u48 48) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u32 32),(R Z6813 u104 104),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u76 Z2272 76),Z7604,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3645⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5400 u48 48) u56 56) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1637 96),(R (R Z6941 u80 80) u104 104),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R Z2584 u52 52) u58 58),Z3840⟩,⟨⟨Z621,(R Z5683 u100 100),Z621,Z621⟩,⟨Z1836,Z7130,Z1836,Z1836⟩,Z2874,(R Z4477 u100 100)⟩,⟨⟨Z935,(R Z5864 u60 60),Z935,Z935⟩,⟨(R u121 Z2117 121),Z7394,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413,(R Z4960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5040 u48 48) u60 60) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,Z6735,Z984,Z984⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7470 u80 80),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3475⟩,⟨⟨Z264,(R (R (R Z5251 u48 48) u86 86) u100 100),Z264,Z264⟩,⟨Z1347,(R Z6864 u104 104),Z1347,Z1347⟩,⟨(R (R Z2344 u110 110) u125 125),Z7740,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3710⟩,⟨⟨Z446,(R Z5474 u48 48),Z446,Z446⟩,⟨Z1724,Z7001,Z1724,Z1724⟩,(R u116 Z2648 116),(R (R Z4115 u60 60) u78 78)⟩,⟨⟨(R u7 Z722 7),(R (R Z5750 u56 56) u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1922,Z7207,Z1922,Z1922⟩,(R u63 (R u57 Z3031 57) 63),Z4608⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5086 u60 60) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z6756,Z1088,Z1088⟩,⟨Z2216,Z7524,Z2216,Z2216⟩,Z3534⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5310 u56 56) u60 60) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1387,Z6893,Z1387,Z1387⟩,⟨(R Z2448 u127 127),Z7795,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3741⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5529 u56 56) u93 93) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1764 u100 100),Z7058,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R Z4184 u60 60) u84 84)⟩,⟨⟨(R u1 Z821 1),(R Z5789 u48 48),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1981 7),(R Z7273 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z3231 63),(R (R Z4666 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5138 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),Z6793,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2237,Z7581,Z2237,Z2237⟩,Z3593⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5361 u60 60) u90 90) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z6924,Z1461,Z1461⟩,(R u57 Z2525 57),Z3803⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5584 u56 56) u60 60) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1815 u100 100),Z7088,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2769 u118 118) u125 125),Z4334⟩,⟨⟨Z882,(R (R Z5835 u56 56) u60 60),Z882,Z882⟩,⟨(R Z2024 u104 104),Z7322,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3359,(R (R Z4906 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5178 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 Z1228 96),Z6831,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2280,Z7614,Z2280,Z2280⟩,Z3656⟩,⟨⟨(R u1 Z392 1),(R (R Z5409 u56 56) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),Z6952,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2590 116),Z3866⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5689 u48 48) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1879,Z7138,Z1879,Z1879⟩,(R u116 Z2911 116),(R Z4495 u100 100)⟩,⟨⟨Z942,Z6714,Z942,Z942⟩,⟨(R u121 Z2125 121),(R Z7401 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3425,(R (R (R Z4972 u48 48) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5052 u60 60) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z6740,Z1023,Z1023⟩,⟨Z2189,Z7494,Z2189,Z2189⟩,Z3501⟩,⟨⟨Z270,(R (R Z5266 u60 60) u86 86),Z270,Z270⟩,⟨Z1367,(R Z6874 u104 104),Z1367,Z1367⟩,⟨Z2401,Z7748,Z2401,Z2401⟩,Z3716⟩,⟨⟨(R Z464 u12 12),(R Z5486 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1735,Z7019,Z1735,Z1735⟩,Z2655,(R Z4131 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5759 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,Z7229,Z1928,Z1928⟩,(R u121 Z3046 121),Z4631⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5100 u60 60) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z6764 u80 80),Z1129,Z1129⟩,⟨Z2221,Z7530,Z2221,Z2221⟩,Z3563⟩,⟨⟨(R u71 Z322 71),(R (R Z5320 u48 48) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,Z6897,Z1391,Z1391⟩,⟨(R Z2452 u127 127),(R Z7808 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3757⟩,⟨⟨Z535,(R (R Z5549 u60 60) u93 93),Z535,Z535⟩,⟨Z1770,(R Z7063 u104 104),Z1770,Z1770⟩,Z2738,(R Z4236 u86 86)⟩,⟨⟨(R u65 Z845 65),(R (R Z5799 u48 48) u56 56),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),(R Z7284 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5151 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z6799,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2241,Z7589,Z2241,Z2241⟩,Z3610⟩,⟨⟨(R u7 Z339 7),(R (R Z5380 u60 60) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,Z6931,Z1553,Z1553⟩,(R u121 Z2542 121),Z3821⟩,⟨⟨(R u76 Z596 76),(R Z5666 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1820,Z7100,Z1820,Z1820⟩,(R u63 Z2836 63),(R Z4344 u48 48)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5841 u48 48) u60 60),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7353,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3376,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5188 u60 60) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1242 57),Z6840,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2289 u100 100),(R Z7623 u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3670⟩,⟨⟨(R u1 Z401 1),(R (R Z5424 u48 48) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1692 65),Z6965,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2625,Z3881⟩,⟨⟨Z654,(R (R Z5695 u56 56) u100 100),Z654,Z654⟩,⟨Z1897,(R Z7153 u104 104),Z1897,Z1897⟩,(R u57 Z2947 57),(R Z4548 u60 60)⟩,⟨⟨(R Z966 u84 84),Z6718,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2136,(R Z7413 u80 80),Z2136,Z2136⟩,Z3441,(R (R (R Z5000 u60 60) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5023 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z972,(R Z6726 u104 104),Z972,Z972⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7445 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5203 u86 86) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6848,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7705,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u65 Z424 65),(R Z5448 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),Z6975,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2640 116),(R Z3947 u48 48)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5705 u56 56) u60 60) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1903,Z7174,Z1903,Z1903⟩,(R u121 Z2961 121),(R Z4583 u60 60)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5066 u48 48) u84 84) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1062,Z6745,Z1062,Z1062⟩,⟨Z2204,Z7506,Z2204,Z2204⟩,Z3512⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5292 u48 48) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1376,(R Z6886 u80 80),Z1376,Z1376⟩,⟨(R Z2423 u48 48),(R Z7759 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3726⟩,⟨⟨Z512,(R Z5497 u60 60),Z512,Z512⟩,⟨Z1757,Z7033,Z1757,Z1757⟩,Z2665,(R Z4170 u84 84)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5771 u48 48) u56 56),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1957,Z7249,Z1957,Z1957⟩,(R u121 Z3060 121),(R Z4652 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5128 u84 84) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z6780 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,Z7551,Z2228,Z2228⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R Z6912 u104 104),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z7827,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3780⟩,⟨⟨(R u76 Z576 76),(R (R Z5566 u48 48) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1787,(R Z7073 u80 80),Z1787,Z1787⟩,(R Z2745 u61 61),(R (R Z4286 u48 48) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5814 u56 56) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z7298 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328,(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5166 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z6808,Z1182,Z1182⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z7594,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3641⟩,⟨⟨(R u7 Z344 7),(R (R Z5397 u48 48) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6937 u80 80),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2560,Z3833⟩,⟨⟨Z605,(R (R Z5677 u56 56) u100 100),Z605,Z605⟩,⟨Z1829,Z7121,Z1829,Z1829⟩,Z2864,(R (R Z4415 u60 60) u93 93)⟩,⟨⟨Z922,(R (R (R Z5850 u48 48) u56 56) u60 60),Z922,Z922⟩,⟨(R u57 Z2099 57),Z7380,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3386,(R (R Z4954 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5036 u48 48) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z978,Z6732,Z978,Z978⟩,⟨Z2171,(R Z7461 u80 80),Z2171,Z2171⟩,Z3471⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5219 u56 56) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6857,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2336,(R Z7718 u104 104),Z2336,Z2336⟩,Z3696⟩,⟨⟨(R u65 Z431 65),(R Z5466 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z6993,Z1712,Z1712⟩,(R u116 Z2645 116),(R Z4103 u78 78)⟩,⟨⟨(R u7 Z716 7),(R (R Z5736 u48 48) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1919,(R Z7195 u80 80),Z1919,Z1919⟩,Z3018,(R Z4596 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z6751,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2210,Z7518,Z2210,Z2210⟩,Z3524⟩,⟨⟨(R u7 Z315 7),(R (R Z5301 u60 60) u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,Z6890,Z1384,Z1384⟩,⟨Z2432,(R Z7771 u104 104),Z2432,Z2432⟩,Z3737⟩,⟨⟨(R Z518 u12 12),(R (R Z5523 u93 93) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1761 u100 100),Z7054,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u116 Z2703 116),(R (R Z4180 u56 56) u84 84)⟩,⟨⟨Z811,(R Z5781 u60 60),Z811,Z811⟩,⟨(R (R Z1975 u110 110) u118 118),Z7264,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4662 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5134 u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z6786 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2234,Z7568,Z2234,Z2234⟩,Z3583⟩,⟨⟨(R u71 Z332 71),(R (R Z5357 u90 90) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1430 76),Z6920,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u57 Z2518 57),Z3786⟩,⟨⟨(R u76 Z586 76),(R (R Z5575 u60 60) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1805,Z7082,Z1805,Z1805⟩,Z2764,(R (R Z4307 u60 60) u90 90)⟩,⟨⟨Z875,(R Z5826 u60 60),Z875,Z875⟩,⟨(R u71 Z2021 71),Z7307,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353,(R (R Z4724 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5173 u48 48) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u56 56),Z6814,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2274,Z7605,Z2274,Z2274⟩,Z3647⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z5401 u48 48) u60 60) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6947,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R (R Z2585 u54 54) u58 58),Z3841⟩,⟨⟨Z625,(R (R Z5685 u60 60) u100 100),Z625,Z625⟩,⟨(R Z1839 u52 52),(R Z7132 u104 104),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2875 u127 127),(R (R Z4485 u48 48) u100 100)⟩,⟨⟨Z938,(R (R Z5866 u56 56) u60 60),Z938,Z938⟩,⟨(R u121 Z2119 121),Z7396,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3415,(R Z4961 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5042 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z987,Z6737,Z987,Z987⟩,⟨(R Z2186 u122 122),(R (R Z7474 u80 80) u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3489⟩,⟨⟨Z267,(R (R Z5252 u86 86) u100 100),Z267,Z267⟩,⟨Z1349,Z6865,Z1349,Z1349⟩,⟨(R (R Z2345 u110 110) u125 125),Z7741,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3712⟩,⟨⟨Z457,(R Z5478 u56 56),Z457,Z457⟩,⟨Z1726,Z7009,Z1726,Z1726⟩,(R u116 Z2649 116),(R (R Z4116 u60 60) u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z5754 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1923,(R Z7210 u104 104),Z1923,Z1923⟩,(R u57 Z3032 57),(R Z4614 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5095 u48 48) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6757,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2217,(R Z7526 u104 104),Z2217,Z2217⟩,Z3545⟩,⟨⟨(R u71 Z319 71),(R (R Z5315 u90 90) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,Z6894,Z1388,Z1388⟩,⟨Z2449,(R Z7798 u104 104),Z2449,Z2449⟩,Z3750⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5530 u60 60) u93 93) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1765,Z7059,Z1765,Z1765⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z4196 u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z5794 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z7274,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 (R Z3237 u61 61) 63),(R (R Z4667 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5142 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z6795,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2238,(R Z7583 u104 104),Z2238,Z2238⟩,Z3594⟩,⟨⟨(R u7 Z336 7),(R (R Z5371 u60 60) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6925,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5655 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1816 u100 100),(R Z7090 u104 104),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4336⟩,⟨⟨Z887,(R Z5838 u48 48),Z887,Z887⟩,⟨(R Z2052 u48 48),Z7329,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3372,(R (R (R Z4914 u48 48) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5179 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1231 u84 84) u86 86),Z6832,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u76 Z2281 76),Z7615,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3661⟩,⟨⟨(R u1 Z395 1),(R (R Z5410 u60 60) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u1 Z1666 1),(R Z6954 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2602 116),Z3868⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5690 u48 48) u56 56) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1893,Z7145,Z1893,Z1893⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z4506 u60 60) u100 100)⟩,⟨⟨Z943,Z6715,Z943,Z943⟩,⟨(R u121 Z2126 121),(R Z7404 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427,(R (R (R Z4977 u60 60) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5054 u56 56) u60 60) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z6741,Z1032,Z1032⟩,⟨Z2194,(R Z7496 u104 104),Z2194,Z2194⟩,Z3503⟩,⟨⟨Z286,(R (R Z5270 u48 48) u86 86),Z286,Z286⟩,⟨Z1369,(R Z6875 u104 104),Z1369,Z1369⟩,⟨(R u63 Z2413 63),(R Z7749 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3718⟩,⟨⟨(R u76 Z470 76),(R Z5488 u48 48),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1738,Z7021,Z1738,Z1738⟩,Z2656,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5766 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,(R Z7233 u104 104),Z1931,Z1931⟩,(R u121 Z3047 121),Z4636⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z6769,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,(R Z7534 u104 104),Z2222,Z2222⟩,Z3564⟩,⟨⟨(R u71 Z324 71),(R Z5321 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,Z6898,Z1392,Z1392⟩,⟨(R Z2453 u127 127),(R Z7809 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3763⟩,⟨⟨Z538,(R (R Z5552 u48 48) u93 93),Z538,Z538⟩,⟨Z1771,(R Z7068 u80 80),Z1771,Z1771⟩,(R (R Z2740 u54 54) u61 61),(R Z4240 u86 86)⟩,⟨⟨(R u65 Z847 65),(R (R Z5800 u48 48) u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),(R Z7293 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3320,(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5155 u60 60) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z6801 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z7590,Z2242,Z2242⟩,Z3613⟩,⟨⟨(R u7 Z340 7),(R (R Z5383 u48 48) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1566 63),(R Z6932 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2544 121),Z3823⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5670 u60 60) u100 100),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1822,(R Z7102 u104 104),Z1822,Z1822⟩,(R Z2848 u56 56),(R Z4364 u60 60)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5844 u48 48) u56 56),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,Z7354,Z2083,Z2083⟩,Z3380,(R (R Z4931 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5190 u56 56) u60 60) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u57 Z1248 57),Z6841,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z7624 u104 104),Z2295,Z2295⟩,Z3674⟩,⟨⟨(R u65 Z415 65),(R (R Z5428 u56 56) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z6966 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2632,Z3882⟩,⟨⟨Z657,(R (R Z5696 u60 60) u100 100),Z657,Z657⟩,⟨Z1898,Z7154,Z1898,Z1898⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4562 u48 48)⟩,⟨⟨(R Z967 u84 84),Z6720,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2151,(R Z7416 u80 80),Z2151,Z2151⟩,Z3443,(R (R Z5010 u60 60) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26541 ok26541)
