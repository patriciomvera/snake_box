import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s30492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 117661435084876) (lf 12148056197) (lf 12148056197)) (lf 14497218758) (lf 1071983720075411622)) (node (node (lf 112711552966797) (lf 12080021515) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 8855464092651374805076) (lf 103915728511117) (lf 103915728511117)) (lf 16174948557) (lf 9372026984762366017742)) (node (node (lf 14295408787) (lf 8855464061865049227292) (lf 14295408787) (lf 14295408787)) (node (lf 1098977826827436180) (lf 1103503964429336596) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 66526963769431) (lf 1693419988264484952)) (node (node (lf 8117414157133615939724) (lf 128654940913716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 860289795624386718) (lf 7969660049559096819724) (lf 860289795624386718) (lf 860289795624386718)) (lf 1843297) (lf 3293463))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 123159664394326) (lf 12282290339) (lf 12282290339)) (lf 44535388921925) (lf 13355938164155175485482)) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 9372026971011221946454) (lf 7449468967) (lf 7449468967)) (lf 1761491) (lf 140753663541456)) (node (node (lf 10256777044239291965446) (lf 8855256905078282829868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220161190) (lf 134701583761450) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16711950553) (lf 1720444884563640414)) (node (node (lf 12819112095) (lf 8855464075059188760628) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 7969786154746709934100) (lf 15235342531) (lf 15235342531)) (lf 9445746397716005191888) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 136354743648356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1695823) (lf 827469)) (node (node (lf 2214731785) (lf 1080980467862077524) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660497424) (lf 9150666053121420951658) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 9003002017000365523092) (lf 1859795)) (node (node (lf 10738647188) (lf 8486421102795223040044) (lf 10738647188) (lf 10738647188)) (node (lf 103916399583387) (lf 134705073422430) (lf 103916399583387) (lf 103916399583387)) (lf 1810645) (lf 17249067257)) (node (node (lf 10805813393) (lf 128655075131446) (lf 10805813393) (lf 10805813393)) (node (lf 13758931077) (lf 7969759136447480545306) (lf 13758931077) (lf 13758931077)) (lf 15772442819) (lf 3391797))) (node (node (node (lf 106507) (lf 98965106622475) (lf 106507) (lf 106507)) (node (lf 1053944579064422562) (lf 8634103159368411021388) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14966972619) (lf 132507192090855)) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 1103464381473275916) (lf 12148170899) (lf 12148170899)) (lf 122609976631495) (lf 7986798679)) (node (node (lf 12550660251) (lf 8855473077860397006892) (lf 12550660251) (lf 12550660251)) (node (lf 851282596235411612) (lf 999907975236206600) (lf 851282596235411612) (lf 851282596235411612)) (lf 15101321423) (lf 3260681)) (node (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (node (lf 14430036163) (lf 999890383721447462) (lf 14430036163) (lf 14430036163)) (lf 61029942616163) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 128656551526476) (lf 125906229502117) (lf 125906229502117)) (lf 99740291179273090748661770) (lf 62129454243941)) (node (node (lf 918828892453732493) (lf 1080962875676033076) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846773498580123788) (lf 9150639019429028773972) (lf 846773498580123788) (lf 846773498580123788)) (lf 132505178579089) (lf 9372026984762097385646)) (node (node (lf 12147990677) (lf 9150638988642703196188) (lf 12147990677) (lf 12147990677)) (node (lf 4228309031) (lf 1103500666028621846) (lf 4228309031) (lf 4228309031)) (lf 136903762043093) (lf 1153058410315284696)) (node (node (lf 2214846491) (lf 7822338320538517733428) (lf 2214846491) (lf 2214846491)) (node (lf 1144019320927797406) (lf 5903633720499123699724) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 53332287299617) (lf 3244315))) (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503646887) (lf 131955757547606) (lf 15503646887) (lf 15503646887)) (lf 114912724082885) (lf 129207851638955)) (node (node (lf 1302663) (lf 15301640203) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 8855491120846208843872) (lf 12819243183) (lf 12819243183)) (lf 1728659) (lf 140753663295664)) (node (node (lf 14429642899) (lf 116559775957036) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 1103512763341062206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832787659) (lf 141304358887647)) (node (node (lf 14966579355) (lf 8855491096656953032756) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 5903651740395191353366) (lf 1613893) (lf 1613893)) (lf 9445746397715736690848) (lf 3309863))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 136354877866086) (lf 129204361732267) (lf 129204361732267)) (lf 7449747535) (lf 62129856929895)) (node (node (lf 5436088337) (lf 1117010364392734806) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 134699569741832) (lf 11879686289) (lf 11879686289)) (lf 48934106488855) (lf 2040053)) (node (node (lf 14496825494) (lf 8634031084182186917932) (lf 14496825494) (lf 14496825494)) (node (lf 102816351084699) (lf 972854491231649800) (lf 102816351084699) (lf 102816351084699)) (lf 15101305037) (lf 17249018081)) (node (node (lf 1008894837821505680) (lf 7896161326730020814902) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 7010510433512864399392) (lf 125908377247941) (lf 125908377247941)) (lf 7047258211) (lf 3391803))) (node (node (node (lf 1155085) (lf 125353386082315) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8634112166567665778764) (lf 24741897609229) (lf 24741897609229)) (lf 16040845519) (lf 140203907735783)) (node (node (lf 14161191059) (lf 112160655638556) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1103478675124649996) (lf 12550824099) (lf 12550824099)) (lf 122609976533143) (lf 16712130775)) (node (node (lf 15944730714125) (lf 9150666019036560490540) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 5534689831825006821388) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 140202833862871) (lf 3244301)) (node (node (lf 55528894341157) (lf 128655343566906) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 7969876238833885413418) (lf 15503909063) (lf 15503909063)) (lf 57731273252903) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 13758980291) (lf 1621357445551800420)) (node (node (lf 647185) (lf 1026920779659116598) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8855446079352376918102) (lf 3288719403) (lf 3288719403)) (lf 132506252353681) (lf 62129856913457)) (node (node (lf 14295670933) (lf 7822230229749414133804) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841255) (lf 1103500666699710496) (lf 105015642841255) (lf 105015642841255)) (lf 16711885015) (lf 2105565)) (node (node (lf 2080595991) (lf 9371864822732938641460) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 7969759128750899150860) (lf 5033730115) (lf 5033730115)) (lf 123710025212113) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 126458870415456) (lf 11879637157) (lf 11879637157)) (lf 121509793849485) (lf 129207784521898)) (node (node (lf 1695903) (lf 16107044871) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 9150639028225121796196) (lf 16040452267) (lf 16040452267)) (lf 1531272257522516036) (lf 1666396739890462770)) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 134703328591940) (lf 1531963) (lf 1531963)) (lf 14966939803) (lf 140204310388927)) (node (node (lf 8191210140627843104918) (lf 102266795671606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931139) (lf 7010510428015306260502) (lf 13758931139) (lf 13758931139)) (lf 7181492323) (lf 3244331))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 6375989319) (lf 69826438324327)) (node (node (lf 14026940557) (lf 1053967666190827620) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 134701314785288) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 52232641372183) (lf 2023543)) (node (node (lf 10404098780955983101962) (lf 9150548925446248644652) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 846779546229620890) (lf 972862187813158920) (lf 846779546229620890) (lf 846779546229620890)) (lf 14832738461) (lf 3227907)) (node (node (lf 2886000675) (lf 9150548930943806783542) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 7969786163542802956324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6778560549) (lf 3162431))) (node (node (node (lf 95117487743109) (lf 963856091224653852) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 9150666036628746534988) (lf 97318390292645) (lf 97318390292645)) (lf 12396716473473078771728) (lf 140203907735727)) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (node (lf 3557187605) (lf 1103503963892465676) (lf 3557187605) (lf 3557187605)) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 88521223397517) (lf 102266661453876) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251522628260181950494) (lf 6124985642184786214924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 14967038159) (lf 3260687)) (node (node (lf 12148056227) (lf 8855355991966666555450) (lf 12148056227) (lf 12148056227)) (node (lf 14027382981) (lf 8781560010671462629438) (lf 14027382981) (lf 14027382981)) (lf 131407143526567) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 128657088397396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15772278987) (lf 7449960547)) (node (node (lf 385055) (lf 13691314252) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 9371981935014948159574) (lf 3154468903) (lf 3154468903)) (lf 14430150867) (lf 141303419363537)) (node (node (lf 1237015) (lf 8855247897879028072492) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 134701181108260) (lf 135802505322663) (lf 135802505322663)) (lf 1777877) (lf 1810621)) (node (node (lf 6375596055) (lf 8265105214304626065460) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 972854492306014220) (lf 14161584323) (lf 14161584323)) (lf 141302345490641) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3473779) (lf 4630814725) (lf 4630814725)) (node (lf 1360036) (lf 139653010145376) (lf 1360036) (lf 1360036)) (lf 936861435992506508) (lf 876589)) (node (node (lf 1140957193) (lf 963886877550231636) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 8855491124144743727206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117112149942421) (lf 2007219)) (node (node (lf 10805764245) (lf 139649520484396) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629402) (lf 134703731245130) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122060556288154) (lf 1153061708850118846)) (node (node (lf 1297089471455674384) (lf 117659958689846) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907840311491) (lf 855766399552307222) (lf 125907840311491) (lf 125907840311491)) (lf 15369789603) (lf 3211569))) (node (node (node (lf 1188959098322862084) (lf 3441023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837765199746654370) (lf 8486457149184428113996) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027448519) (lf 110620845065368920025317422)) (node (node (lf 936845490254913676) (lf 1080992562489983082) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3959873587) (lf 134704670638088) (lf 3959873587) (lf 3959873587)) (lf 122610110881991) (lf 8121147447)) (node (node (lf 102814874558611) (lf 8634103141776224976940) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 891817184522125320) (lf 12685107357) (lf 12685107357)) (lf 12913288357932668928030) (lf 3514795)) (node (node (lf 15235063971) (lf 8855464076158700388406) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504384708614) (lf 8781505954281794551846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 134155788370084) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 1080949681536499740) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8855401042256591503444) (lf 95119232770189) (lf 95119232770189)) (lf 132505178595533) (lf 140203773485263)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 1103486372243030036) (lf 99517816152213) (lf 99517816152213)) (lf 9076798001593970114710) (lf 9372063017957162926262)) (node (node (lf 103914654638221) (lf 117659824472116) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866543) (lf 7231790286609372577804) (lf 140200551866543) (lf 140200551866543)) (lf 17114587295) (lf 3162391)) (node (node (lf 125906229436579) (lf 9371981919621785370682) (lf 125906229436579) (lf 125906229436579)) (node (lf 118761216065732) (lf 8781650087062056714310) (lf 118761216065732) (lf 118761216065732)) (lf 131407143297191) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 123158993305676) (lf 15369412773) (lf 15369412773)) (lf 14497218756) (lf 1108012517094375590)) (node (node (lf 774704907479523460) (lf 963869285364187188) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915460010125) (lf 9150611997831264501844) (lf 103915460010125) (lf 103915460010125)) (lf 14027432081) (lf 9372026984762366017710)) (node (node (lf 99516339626131) (lf 9150611967044938924060) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 1103512760522489876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 66526963769429) (lf 141303956299993)) (node (node (lf 8117414155484147122316) (lf 131953475846196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019321196298414) (lf 8191020978444014092300) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 53332690018385) (lf 3326231))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 125358687682646) (lf 15503515811) (lf 15503515811)) (lf 42336231399437) (lf 131407411962059)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 9372062999808240975958) (lf 7449600047) (lf 7449600047)) (lf 14430134467) (lf 140753663541424)) (node (node (lf 84023517546408279781031942) (lf 9150404810258172526636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 1103500667773452336) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 2040025) (lf 1720444884563640382)) (node (node (lf 14966595743) (lf 9150611980239078457396) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8781505944386189901844) (lf 14161633475) (lf 14161633475)) (lf 8302034753247350751392) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 139653278580836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5436465227) (lf 827437)) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9372026982006338224234) (lf 11879702701) (lf 11879702701)) (lf 1761367) (lf 1859763)) (node (node (lf 118757994446996) (lf 8633995055385167888428) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911276715) (lf 134706147213416) (lf 105015911276715) (lf 105015911276715)) (lf 1810637) (lf 17249067249)) (node (node (lf 15100813469) (lf 131953610063926) (lf 15100813469) (lf 15100813469)) (node (lf 15369674949) (lf 7969786158045244817434) (lf 15369674949) (lf 15369674949)) (lf 15772442787) (lf 3522869))) (node (node (node (lf 221195) (lf 116557292929035) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 8855464088253328293964) (lf 1417261) (lf 1417261)) (lf 16040714443) (lf 140203907735787)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1103472078054785036) (lf 12550856883) (lf 12550856883)) (lf 122609976631447) (lf 7986667575)) (node (node (lf 12550627475) (lf 8855491092258906521644) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1071965570347876360) (lf 1564735) (lf 1564735)) (lf 17114603743) (lf 3293449)) (node (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 8781650069469870669862) (lf 15503777987) (lf 15503777987)) (lf 57731273482311) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 131955086458956) (lf 125905692565637) (lf 125905692565637)) (lf 12175328513094792527882) (lf 66527500755045)) (node (node (lf 918828892453707908) (lf 12214919222) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 846771849111306380) (lf 9150666041026793046100) (lf 846771849111306380) (lf 846771849111306380)) (lf 16175079633) (lf 9372022478413690945710)) (node (node (lf 14295474325) (lf 9150666010240467468316) (lf 14295474325) (lf 14295474325)) (node (lf 4228309015) (lf 1103503964563554326) (lf 4228309015) (lf 4228309015)) (lf 14564384981) (lf 136905708437720)) (node (node (lf 2214846487) (lf 7896125296833490157620) (lf 2214846487) (lf 2214846487)) (node (lf 9371806279240076607646) (lf 6493929530858903093260) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1585320401457315920) (lf 3277083))) (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 136353804124246) (lf 127005875298467) (lf 127005875298467)) (lf 121510062301387) (lf 130857656139978)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 9150639026026098540640) (lf 16040468655) (lf 16040468655)) (lf 1744981) (lf 974947)) (node (node (lf 12282224791) (lf 117659287601196) (lf 12282224791) (lf 12282224791)) (node (lf 8120623157) (lf 1103490773510832196) (lf 8120623157) (lf 8120623157)) (lf 14832722075) (lf 141304358887615)) (node (node (lf 12819095703) (lf 9150666023434607001652) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 7010456384819777716246) (lf 55531042086981) (lf 55531042086981)) (lf 9445746396616225063072) (lf 3326247))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 5302214727) (lf 69826572574827)) (node (node (lf 5436219409) (lf 1144031961552699403) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 134700106678280) (lf 16174686381) (lf 16174686381)) (lf 52232641470535) (lf 2007269)) (node (node (lf 14496825492) (lf 8855392013067104190508) (lf 14496825492) (lf 14496825492)) (node (lf 855787295844221098) (lf 972858889278226440) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101304989) (lf 17248952545)) (node (node (lf 1335331) (lf 8265096208204882935862) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 7305766425083811184672) (lf 117111747289221) (lf 117111747289221)) (lf 6778806341) (lf 3473723))) (node (node (node (lf 80999653353768227677749252) (lf 128651921014795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 9371981929517390020684) (lf 3020251149) (lf 3020251149)) (lf 1712209) (lf 132507192058063)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1103486371706159116) (lf 12550824083) (lf 12550824083)) (lf 135804653068439) (lf 16712130743)) (node (node (lf 1279039888305635348) (lf 9372026947921477763116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070832541742) (lf 5682263784414951669772) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 123710025162911) (lf 3162383)) (node (node (lf 10773132750418740527108) (lf 131953878499386) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173379) (lf 8781505959779352690736) (lf 127007486173379) (lf 127007486173379)) (lf 61029808136231) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 123159530176596) (lf 56628540203047) (lf 56628540203047)) (lf 129206375243971) (lf 1621361843598311524)) (node (node (lf 253963) (lf 1035927978913873974) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 9150593984532266614870) (lf 3288719399) (lf 3288719399)) (lf 8855446076609906966672) (lf 62129856716849)) (node (node (lf 99516339626117) (lf 7896017206044386557996) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 1103503965234642976) (lf 105015642841239) (lf 105015642841239)) (lf 1777879) (lf 2105533)) (node (node (lf 4228112411) (lf 7896161325630509187124) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 7969786150348663422988) (lf 5033746499) (lf 5033746499)) (lf 123710025179345) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 11812520100) (lf 128657893703776) (lf 11812520100) (lf 11812520100)) (lf 114912724033677) (lf 925803)) (node (node (lf 1695919) (lf 16107233392) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 9371999957110039068772) (lf 12819226791) (lf 12819226791)) (lf 1531272257522515988) (lf 2023669)) (node (node (lf 118209782145171) (lf 128654404042796) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115755) (lf 1103500669249847366) (lf 34638576115755) (lf 34638576115755)) (lf 14161633435) (lf 140204310257855)) (node (node (lf 1318945) (lf 8633913996089433210934) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 8191102048734865047574) (lf 14295802051) (lf 14295802051)) (lf 15504023779) (lf 3260715))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 136355548954736) (lf 129204361715875) (lf 129204361715875)) (lf 7449731143) (lf 69826438324303)) (node (node (lf 11879587985) (lf 1080989263955099748) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 134702925594632) (lf 1466419) (lf 1466419)) (lf 103367511432038939215151174) (lf 8523817079)) (node (node (lf 10404224882845061103626) (lf 8634085127377715462188) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855786745484361882) (lf 855771894291628040) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826911) (lf 3252619)) (node (node (lf 11208532131) (lf 9371909859828724056118) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8781505953182282924068) (lf 1630279) (lf 1630279)) (lf 13134550210374361710628) (lf 3244351))) (node (node (node (lf 112709673787525) (lf 1026906486007955484) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511147) (lf 9372026965513663807564) (lf 103915728511147) (lf 103915728511147)) (lf 12396716473473078755344) (lf 140203773485287)) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 134699570495500) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 86322065875085) (lf 8855274923874838855732) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309487) (lf 6272559594774731063308) (lf 105015911309487) (lf 105015911309487)) (lf 17114587351) (lf 3293455)) (node (node (lf 15369281699) (lf 8412670162993851039802) (lf 15369281699) (lf 15369281699)) (node (lf 14564253893) (lf 8191327255104513048646) (lf 14564253893) (lf 14564253893)) (lf 127008828350631) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 131955623329876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15772246211) (lf 7181459499)) (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8855491115348650704982) (lf 4228243499) (lf 4228243499)) (lf 1745107) (lf 141303419363505)) (node (node (lf 10256632915856606773254) (lf 9150395803058917769260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 1103500667102363686) (lf 135802505322647) (lf 135802505322647)) (lf 16711885013) (lf 140753864720572)) (node (node (lf 6375858207) (lf 9150548929844295155764) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 7969732111551181389844) (lf 15235326147) (lf 15235326147)) (lf 123710025113761) (lf 3244321))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 1441958) (lf 126459138850916) (lf 1441958) (lf 1441958)) (lf 990906280989769868) (lf 925797)) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 9150639029324633423974) (lf 1450033) (lf 1450033)) (lf 9003002018649834406084) (lf 2023651)) (node (node (lf 14563860629) (lf 7822338316140471222316) (lf 14563860629) (lf 14563860629)) (node (lf 1414162721943142426) (lf 134704133898320) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 120960373571738) (lf 1153061708849987774)) (node (node (lf 10805829789) (lf 123157516910646) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182403) (lf 8781505945485701529622) (lf 125908377182403) (lf 125908377182403)) (lf 15772475619) (lf 3244337))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053937981860438178) (lf 8634031101774372962380) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14966989007) (lf 110621361578709332567638062)) (node (node (lf 1204243) (lf 1144046255808168048) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 134705073340424) (lf 12282405043) (lf 12282405043)) (lf 122610110881943) (lf 8523800679)) (node (node (lf 10537361555) (lf 8855464070661142249516) (lf 10537361555) (lf 10537361555)) (node (lf 12685058221) (lf 972881979022753800) (lf 12685058221) (lf 12685058221)) (lf 105785658228184424395685918) (lf 3178761)) (node (node (lf 11476983971) (lf 8855491097756464660534) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 8191246172719034187814) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1099004218327990436) (lf 3547567))) (node (node (node (lf 95118293049477) (lf 1116978478555529244) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059277) (lf 8855446078252865290324) (lf 103915460059277) (lf 103915460059277)) (lf 15101206735) (lf 140203773485231)) (node (node (lf 10182836931262867980292) (lf 139648446742556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 1103489670777962516) (lf 103915996881045) (lf 103915996881045)) (lf 1777753) (lf 2039929)) (node (node (lf 6936696433977169445004) (lf 123157382692916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200551866527) (lf 7305577262904345001996) (lf 140200551866527) (lf 140200551866527)) (lf 140202699579599) (lf 3211543)) (node (node (lf 12148121765) (lf 8855491099955487916090) (lf 12148121765) (lf 12148121765)) (node (lf 118761216065732) (lf 1071975465952804952) (lf 118761216065732) (lf 118761216065732)) (lf 135805189808295) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 125358016593996) (lf 15369281669) (lf 15369281669)) (lf 1663051) (lf 1108016365720617126)) (node (node (lf 918820095555379332) (lf 1026919680147488820) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 846773498580123812) (lf 9150621005030519259220) (lf 846773498580123812) (lf 846773498580123812)) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 117110136283283) (lf 9150620974244193681436) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 1103489670912180246) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1549291054346977364) (lf 1153058410315284696)) (node (node (lf 8117414157133615890572) (lf 136351522422836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1144019321196298398) (lf 666609717644263436) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 53332690018337) (lf 3162395))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 126458199326806) (lf 12282355879) (lf 12282355879)) (lf 44535388872717) (lf 131407411962027)) (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 8855464099248444571744) (lf 11879702699) (lf 11879702699)) (lf 14430134419) (lf 132507124760752)) (node (node (lf 10671546515) (lf 102266124582956) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 134701986414640) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14967087307) (lf 1720444884563509310)) (node (node (lf 10671579287) (lf 8855473082258443518004) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 7674755343157132083220) (lf 15235375299) (lf 15235375299)) (lf 9445746397716005191840) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 128658296356966) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5436465223) (lf 630829)) (node (node (lf 5435957257) (lf 1008923973335646294) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 9372063010803357253738) (lf 132503030849709) (lf 132503030849709)) (lf 52232775721031) (lf 1728691)) (node (node (lf 118757994446996) (lf 8855355984270085161004) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911276699) (lf 666609712007053320) (lf 105015911276699) (lf 105015911276699)) (lf 1810589) (lf 17249067233)) (node (node (lf 123705863938193) (lf 136351656640566) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295801989) (lf 8781505947684724785178) (lf 14295801989) (lf 14295801989)) (lf 8634112179769926238370) (lf 3277113))) (node (node (node (lf 352267) (lf 117656804573195) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 9150611993433217990732) (lf 26941055131685) (lf 26941055131685)) (lf 14966972615) (lf 132507192090831)) (node (node (lf 10403094675) (lf 8855256896282189807644) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1103473177566429196) (lf 12282388643) (lf 12282388643)) (lf 118211661586583) (lf 17114800375)) (node (node (lf 837756402579759250) (lf 9150638997438796218412) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 69823216705591) (lf 999917870841004040) (lf 69823216705591) (lf 69823216705591)) (lf 15101321375) (lf 3326217)) (node (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101703) (lf 7969786166841337839658) (lf 14430101703) (lf 14430101703)) (lf 61029942616135) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 136353133035596) (lf 125906229436549) (lf 125906229436549)) (lf 13893214411) (lf 66528037642343)) (node (node (lf 253969) (lf 918834388602028086) (lf 253969) (lf 253969)) (node (lf 846773498580074636) (lf 8412724221582542372950) (lf 846773498580074636) (lf 846773498580074636)) (lf 15101206673) (lf 1974385)) (node (node (lf 12147925125) (lf 98967589650476) (lf 12147925125) (lf 12147925125)) (node (lf 3691307031) (lf 134700241584150) (lf 3691307031) (lf 3691307031)) (lf 15101272279) (lf 140754200461528)) (node (node (lf 4228128799) (lf 8633995059783214399540) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 7010483400919983849484) (lf 1597507) (lf 1597507)) (lf 1585320401457315872) (lf 3293467))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 114912724082829) (lf 130857656139946)) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 9372063005305799114848) (lf 11745452199) (lf 11745452199)) (lf 46734814781461) (lf 811091)) (node (node (lf 14429708439) (lf 123156845821996) (lf 14429708439) (lf 14429708439)) (node (lf 20938407988) (lf 1103496271069052996) (lf 20938407988) (lf 20938407988)) (lf 14967005387) (lf 141304358756543)) (node (node (lf 14966579351) (lf 9372026952319524274228) (lf 14966579351) (lf 14966579351)) (node (lf 11953940561512599404548) (lf 6493974572352735019030) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1859683) (lf 3162411))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 131957099724906) (lf 129204227498147) (lf 129204227498147)) (lf 6375989323) (lf 69826572574823)) (node (node (lf 10805715085) (lf 1080987064931844192) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 134700240912392) (lf 132503030833297) (lf 132503030833297)) (lf 47834326425623) (lf 2007253)) (node (node (lf 1269787) (lf 9150539918246993887276) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 855766396733407240) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832804045) (lf 1157564758855909600)) (node (node (lf 2617548835) (lf 8855392018564662329398) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 8781505950983259668512) (lf 125907840311429) (lf 125907840311429)) (lf 7047258181) (lf 3506491))) (node (node (node (lf 81000834017446539126980612) (lf 819740903148535836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 8855491109851092566092) (lf 26941055082509) (lf 26941055082509)) (lf 12396644407632502292496) (lf 132507192058031)) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 1103490769752735756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 135804116066455) (lf 17114783975)) (node (node (lf 1279038238836817932) (lf 100067638165556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719070832541726) (lf 5903624713299868942348) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 140202833862863) (lf 3211535)) (node (node (lf 10773348923200854310916) (lf 136351925076026) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 8781532989073698357310) (lf 127008023044291) (lf 127008023044291)) (lf 108203214782563847118798886) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 125358553464916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15772262603) (lf 1621361844068098150)) (node (node (lf 385035) (lf 12483354682) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 8855464093750886432854) (lf 4228259887) (lf 4228259887)) (lf 1728595) (lf 7584161873)) (node (node (lf 117110136283269) (lf 8412526040109193527340) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 1103475378200330276) (lf 100617327796375) (lf 100617327796375)) (lf 15101272277) (lf 2007261)) (node (node (lf 6375596059) (lf 8265096207105371308084) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8781505939988143390732) (lf 13356277955) (lf 13356277955)) (lf 141302345490649) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 11812520100) (lf 131956428636256) (lf 11812520100) (lf 11812520100)) (lf 990906280989769924) (lf 876645)) (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 9150666049822886068324) (lf 16040452263) (lf 16040452263)) (lf 1531270608053633044) (lf 2007267)) (node (node (lf 118209782210711) (lf 131952938975276) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 1103503967784779846) (lf 34638576050203) (lf 34638576050203)) (lf 122060556353738) (lf 140203773386943)) (node (node (lf 53328528777233) (lf 112162400469046) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369543875) (lf 747680008495218710) (lf 15369543875) (lf 15369543875)) (lf 15772459235) (lf 3309867))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 139654083887216) (lf 129205167055019) (lf 129205167055019)) (lf 7449862223) (lf 69826438291535)) (node (node (lf 14027071633) (lf 1080990363466727526) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 134703328296968) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215151126) (lf 8121147495)) (node (node (lf 87421711769747) (lf 9150593961442522431532) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107381) (lf 891803990382395400) (lf 12685107381) (lf 12685107381)) (lf 69825498701911) (lf 3318163)) (node (node (lf 11476967587) (lf 8486529194683838267446) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512300269574) (lf 972867686445547556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 125909316706469) (lf 3277119))) (node (node (node (lf 95118293082253) (lf 1035913685262712860) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 9372062994310682837068) (lf 97318390292621) (lf 97318390292621)) (lf 14027448525) (lf 131407411994831)) (node (node (lf 7748434236364146507923) (lf 128653330300956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 1103464382010146836) (lf 103915996995749) (lf 103915996995749)) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 88521223348365) (lf 112162266251316) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 6493920523659648335884) (lf 105015911309471) (lf 105015911309471)) (lf 14967038111) (lf 3326223)) (node (node (lf 99517413499043) (lf 9150548933142830039098) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335815) (lf 972886378143219782) (lf 14564335815) (lf 14564335815)) (lf 135805726941383) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 136353669906516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1053955576194228418) (lf 61030076604459)) (node (node (lf 647215) (lf 14228185172) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 9150639020528540401750) (lf 7449468971) (lf 7449468971)) (lf 14295916739) (lf 132507191877809)) (node (node (lf 10256777031044682629126) (lf 9371756731943835041836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 134701315325990) (lf 135801968320663) (lf 135801968320663)) (lf 16711950553) (lf 2089087)) (node (node (lf 10805829787) (lf 9150593965840568942644) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 6494019607249497178132) (lf 13624729795) (lf 13624729795)) (lf 141302345490593) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 1441956) (lf 128658162139236) (lf 1441956) (lf 1441956)) (lf 990904631520952460) (lf 925773)) (node (node (lf 3288473613) (lf 1026937272333533268) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 9150666050922397696102) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9003002018649834406036) (lf 2023635)) (node (node (lf 14563942551) (lf 8265060173910305767468) (lf 14563942551) (lf 14563942551)) (node (lf 105016045559979) (lf 1103503968992739416) (lf 105016045559979) (lf 105016045559979)) (lf 122059885199514) (lf 1153061708313116862)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295867589) (lf 8191327228716233981974) (lf 14295867589) (lf 14295867589)) (lf 15504007363) (lf 3309873))) (node (node (node (lf 145136138895364) (lf 3539327) (lf 145136138895364) (lf 145136138895364)) (node (lf 1053944579064430763) (lf 8855392030659290234956) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16040730831) (lf 110621361578709332299202606)) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 16442523656) (lf 12550840499) (lf 12550840499)) (lf 135804250415303) (lf 8523800663)) (node (node (lf 12550643867) (lf 9150611975841031946284) (lf 12550643867) (lf 12550643867)) (node (lf 12685058205) (lf 104460584468488) (lf 12685058205) (lf 12685058205)) (lf 12913288357382309134366) (lf 3211529)) (node (node (lf 12013854883) (lf 9372062982216054931510) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8191327237512327004198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 134155788124324) (lf 3195205))) (node (node (node (lf 112710479093893) (lf 11543830572) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 9150593983432754987092) (lf 103915728511141) (lf 103915728511141)) (lf 16174948559) (lf 140203773452495)) (node (node (lf 10537312403) (lf 9150548916650155622428) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574692) (lf 1103490770289606676) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 53332287348821) (lf 8121147497)) (node (node (lf 8117288054694580748428) (lf 125356405981236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200551833775) (lf 7453151215494289850380) (lf 140200551833775) (lf 140200551833775)) (lf 140202699579551) (lf 3227927)) (node (node (lf 11611185285) (lf 9372062984415078187066) (lf 11611185285) (lf 11611185285)) (node (lf 13960265924) (lf 1071978764487688286) (lf 13960265924) (lf 13960265924)) (lf 1108016365720846534) (lf 3375445))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 126457528238156) (lf 99517413499013) (lf 99517413499013)) (lf 12175202411205714526218) (lf 9076870067985174806694)) (node (node (lf 918828891648401540) (lf 1053941277911760948) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 8855491114249139077204) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709085556881) (lf 9372026984762365821102)) (node (node (lf 10537312389) (lf 8855491083462813499420) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 1103490770423824406) (lf 1499191) (lf 1499191)) (lf 14564384981) (lf 140754200477940)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (node (lf 1144019321196232862) (lf 8781316788803793485836) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 53332689952801) (lf 3195163))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 128657222615126) (lf 15503581351) (lf 15503581351)) (lf 5436448781) (lf 131407411765419)) (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 9150621011627589025888) (lf 11879702695) (lf 11879702695)) (lf 1728707) (lf 1153054011731607728)) (node (node (lf 12282159251) (lf 112161729380396) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 134702925938750) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14967087259) (lf 141304358953199)) (node (node (lf 12819095707) (lf 9150620987438333214772) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 8781650059574266019860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445746397716005126304) (lf 3260711))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (lf 6376005711) (lf 1957999)) (node (node (lf 3288604689) (lf 1080981567373705302) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 9372063014101892137072) (lf 16174686383) (lf 16174686383)) (lf 52232775720983) (lf 1108019663920054450)) (node (node (lf 14496743572) (lf 9150503889449974857772) (lf 14496743572) (lf 14496743572)) (node (lf 105015911211163) (lf 720652908340805640) (lf 105015911211163) (lf 105015911211163)) (lf 15101305045) (lf 17249018097)) (node (node (lf 15100813457) (lf 139650191573046) (lf 15100813457) (lf 15100813457)) (node (lf 15369543813) (lf 8191327230915257237530) (lf 15369543813) (lf 15369543813)) (lf 1876069) (lf 3359035))) (node (node (node (lf 614411) (lf 123154362793995) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 9371972922318135263308) (lf 26941055131661) (lf 26941055131661)) (lf 16040714439) (lf 132507192090799)) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1103475376589717516) (lf 12282388627) (lf 12282388627)) (lf 135804653068487) (lf 16712130791)) (node (node (lf 1286173) (lf 9371999926323713490988) (lf 1286173) (lf 1286173)) (node (lf 69823216705567) (lf 118754235842568) (lf 69823216705567) (lf 69823216705567)) (lf 123710025162959) (lf 3178765)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 8781505956480817807402) (lf 15503843527) (lf 15503843527)) (lf 61029942616103) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 139651667968076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129206509478091) (lf 66528037642341)) (node (node (lf 385041) (lf 954863185621057590) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 8486511197877514797142) (lf 1433647) (lf 1433647)) (lf 16174948497) (lf 62129856913489)) (node (node (lf 14295408773) (lf 7527082324569524437036) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 134700510019610) (lf 34638307581975) (lf 34638307581975)) (lf 15101272279) (lf 2105589)) (node (node (lf 6375612447) (lf 8855355988668131672116) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 7969732107153134878732) (lf 4765294659) (lf 4765294659)) (lf 1585320401054597152) (lf 3326235))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 125359358771296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713566560397) (lf 130857655943338)) (node (node (lf 1433759) (lf 15704580202) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 8855491123045232099428) (lf 12819226795) (lf 12819226795)) (lf 48933972254741) (lf 679987)) (node (node (lf 14429905047) (lf 125355869110316) (lf 14429905047) (lf 14429905047)) (node (lf 20938948662) (lf 1103503967650562116) (lf 20938948662) (lf 20938948662)) (lf 14967005339) (lf 140204310388959)) (node (node (lf 14966841503) (lf 9372062981116543303732) (lf 14966841503) (lf 14966841503)) (node (lf 11953940565911115702276) (lf 7010483406417541988374) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 6913040483) (lf 3195179))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 136355146301546) (lf 129205167038635) (lf 129205167038635)) (lf 7449731147) (lf 69826572574799)) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 134700912082952) (lf 16174686353) (lf 16174686353)) (lf 65427317907527) (lf 2007221)) (node (node (lf 85231410240267290920763402) (lf 8634040091381441675308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 999881586956746760) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832803997) (lf 3187075)) (node (node (lf 2885984291) (lf 8265105215404137693238) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 7969759141945038684196) (lf 125908377182341) (lf 125908377182341)) (lf 57731139018789) (lf 3522875))) (node (node (node (lf 86321394720901) (lf 10469212171) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702989) (lf 9150639015030982262860) (lf 3288702989) (lf 3288702989)) (lf 12396716465226540220432) (lf 140203907735759)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1103496267310956556) (lf 1482805) (lf 1482805)) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 88521223397525) (lf 8855256909476329340980) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719070564040734) (lf 6051198665889813790732) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 140202833862815) (lf 3244303)) (node (node (lf 11611185315) (lf 139650460008506) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 8781541996272953114686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143526599) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 126458065109076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 129206509461699) (lf 1925227)) (node (node (lf 385031) (lf 12482723851) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 9150611998930776129622) (lf 7449485359) (lf 7449485359)) (lf 5839167571) (lf 62129454063665)) (node (node (lf 7822230220957683957892) (lf 8633886968994110799916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 1103478676735262756) (lf 105015642742935) (lf 105015642742935)) (lf 16711885013) (lf 2007229)) (node (node (lf 4228112407) (lf 9150539922645040398388) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 8191327223218675843084) (lf 13624713411) (lf 13624713411)) (lf 123710025179297) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 11812520100) (lf 136354475212896) (lf 11812520100) (lf 11812520100)) (lf 8117504253868195217548) (lf 876621)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 9372026978707803340900) (lf 16040583343) (lf 16040583343)) (lf 1531272257522401300) (lf 2007251)) (node (node (lf 7896026205551422750854) (lf 136350985551916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629418) (lf 134703462809670) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 122060556353690) (lf 1153061708850118878)) (node (node (lf 1297054836638056464) (lf 116560447045686) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111747289283) (lf 7305766419586253045782) (lf 117111747289283) (lf 117111747289283)) (lf 15369789635) (lf 3178801))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167022243) (lf 139654620758136) (lf 129205167022243) (lf 129205167022243)) (lf 14027448523) (lf 69826438291503)) (node (node (lf 14027202705) (lf 1117019160485757030) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 134703462531080) (lf 3959857203) (lf 3959857203)) (lf 119311441748167) (lf 8121147479)) (node (node (lf 10671595675) (lf 9371954890327439704108) (lf 10671595675) (lf 10671595675)) (node (lf 12685107373) (lf 1071947978161569800) (lf 12685107373) (lf 12685107373)) (lf 69825498701855) (lf 3350935)) (node (node (lf 12013838499) (lf 8634103147273783115830) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 855775195645329446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 134155788370116) (lf 3309887))) (node (node (node (lf 112710479126669) (lf 1053928083772227612) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059301) (lf 8412679184486756958292) (lf 103915460059301) (lf 103915460059301)) (lf 123709085573325) (lf 131407411994799)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 1103473178103300116) (lf 103915996995733) (lf 103915996995733)) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 121506840682645) (lf 116560312827956) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200551866551) (lf 7010429357724455305228) (lf 140200551866551) (lf 140200551866551)) (lf 17114587343) (lf 3195157)) (node (node (lf 125905692565667) (lf 9150593969139103825978) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335813) (lf 999907975907491910) (lf 14564335813) (lf 14564335813)) (lf 135805726941351) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 139652204838996) (lf 11745419427) (lf 11745419427)) (lf 1679437) (lf 58830516477995)) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150666042126304673878) (lf 4228243495) (lf 4228243495)) (lf 14295916691) (lf 141303419117745)) (node (node (lf 10256777044238822162438) (lf 100067101294636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855784546461073558) (lf 1103478677137915946) (lf 855784546461073558) (lf 855784546461073558)) (lf 1843417) (lf 69826438225983)) (node (node (lf 10805829783) (lf 8634103146174271488052) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 7969759133148945661972) (lf 14161600707) (lf 14161600707)) (lf 123709622460577) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 990906280989720716) (lf 925741)) (node (node (lf 5435957261) (lf 1053958870097805396) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 9372063008604333998182) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9002984002601856041108) (lf 2023603)) (node (node (lf 14563942549) (lf 8412634126500250615852) (lf 14563942549) (lf 14563942549)) (node (lf 105016045559963) (lf 134704670769240) (lf 105016045559963) (lf 105016045559963)) (lf 1843421) (lf 1148553160883421374)) (node (node (lf 15100813471) (lf 126456051843126) (lf 15100813471) (lf 15100813471)) (node (lf 15369609413) (lf 7010483408616565243930) (lf 15369609413) (lf 15369609413)) (lf 15504007331) (lf 3326257))) (node (node (node (lf 145136608681990) (lf 85770966892555) (lf 145136608681990) (lf 145136608681990)) (node (lf 1053944578930204834) (lf 9150593979034708475980) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13893198023) (lf 110621361574202983892762670)) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 1103463281961631756) (lf 12148170915) (lf 12148170915)) (lf 119311441649815) (lf 8523800631)) (node (node (lf 10671579283) (lf 8634112148975479734316) (lf 10671579283) (lf 10671579283)) (node (lf 12684992669) (lf 1071961172301299720) (lf 12684992669) (lf 12684992669)) (lf 15101321431) (lf 3227913)) (node (node (lf 15235080355) (lf 112162668904506) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 972868785957175334) (lf 13893165251) (lf 13893165251)) (lf 1892455) (lf 3162439))) (node (node (node (lf 112711552835717) (lf 12080701492) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 8634103163766457532500) (lf 97318390243469) (lf 97318390243469)) (lf 15101206733) (lf 140203773452463)) (node (node (lf 12147925139) (lf 8634103132980131954716) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574676) (lf 1103496267847827476) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 66526426882133) (lf 8121032793)) (node (node (lf 8117414157133615939732) (lf 126455917625396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200551833759) (lf 7674512144379207122956) (lf 140200551833759) (lf 140200551833759)) (lf 9371954918370892693662) (lf 3277079)) (node (node (lf 15369347237) (lf 116561923440716) (lf 15369347237) (lf 15369347237)) (lf 14497136836) (lf 1108016365720846502) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p30492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14409b45dd8d9617722edc6cb0bb512fe36684be89771b3425d44c18d9a130217fc6cf05fd0c16367830485fb1b3c17e47078d921c1a385c6c90e1530be3678c2e97ff014c5ff41b7856e331a02bc1b700ad1e2e2c48cc082fb1704014417b82fa1c640bd47058a221ba4382414f80ca064c19a878b029d337e0c9804d061e337a02fc0c300bd0fbe02a83ee8f171e2c1224d578afe3556250853a9aa7198c66bc7430e791e2e66b878a8faf204c3eb4d5181861ea26a7c30d0f511fce3ec87f29a9b120421a4785909a1e126a5c02507a135260cf80b49a8f009c1e84d45824e03d26a1c3e909e91ebe3d782448ee30ac4345476b809a1daa04fc771013d350628f85aa9a7f035c69ec459016934ee06b875788b602d2036c75700d934e623380b49a6f122c2d54d3580923272699c69308dd34c624586a89a5f1f7c3ad4d2d8a3e1682695c0d1011134a605380829a4f03440414d25872633ca691c04900ae001410a47a18f42027a63dc29918f5348606b8d1c9a3f1f843f6c84f0fd9347615280b48ed70c2410e405b8092027c3b5884d0eb6016c0028c7c9a370b3405a4ca7807e02123f1c71f0ab91dbe04f8ca70239016604f876b0ede213441f875b0fc6016400383d49a330c5c1c54d1780a60a9c05a4d15890a1aa2660c05f198206e2686c19300c63432689c03d011534462c084709a1f0c3c3d44d0d81c2342e1878cbe9a13120c05a4d07805a01b2682c0c308961d4a65bc443009232da681c04907ad340604f876b109a1fd42374cff891202d267ec2b104c133ee1fa84f299f3012400380588eeb1dd404f4cf7807e020a67ac049023933ce30e840a8ea701243a9475589a211443aa83da99e31dac04f4cef8092017a63ecc7d042d20de42888370d6133b63af87ba98ef31dc02f4ceb81820a4c3d44ce980920162673c04900660162644c58708e11ea60248cb110261ea410a800f000a3222658c0490ec61e0465847a18f42086a3eac82d0fa91ed640987b499cb06ac1904ce385561a2a3f4c7d90fd11d5e3ab809e8edb1db404f4ce185561a820dbccc1036d01ae02480b900d601643b4c75f0ed1337e070811a99bb069c645424180ca090266dc28d05160a941304cd990ae1f2642887c899af20b43d94ca1819e09fc6504cd583b60ab41304cd38a1a16923acc75910051dce3b9809e99a3202c40d885a8fff21443ff4ccf8dba15543924ccd834e0e2a19cc2d906ca0ce2665c433010d214e42a885318cd33260d58386998f117405a4c8d8d521a1a3d7c09f191a1eba3d6c84d0f5933160d780b4998707442f5821c8f4b20fc3d24cc18f361d7e41f875e997f012c04f8ca702451f1e42a87c6997302c41c547b98f5e1ee415f4ca598f20afa650c03d01051e8665287a48ecf013465c47578ed621343b347558fd2027c3ab87748e9f1e843d4874f0eaa1d6c3f38ca0997b1dbc04f4753813e1dac3b7874f0ea61d6c3f18ca19942016a65dc83f0fc532e60e88216996f0e4c1eb4cb5872613441ee4cb3855e09823bec04b0186027c3b5876f0e9e1d4c3ad877d1963015c001811a8f73213c3dc4caf83420e1a656c4570169328e651809e995720fc3be4ca98ca2291a653c77d194b20fc3b74ca38ee230c408d47bd8eaa1ef2650c00707ad1de64268778993f012c01880c1193b015c63bc09f18ee1d6a64dc82d0f1532660d38386992f0abc1c34c85990a1e8264ac1910235324e42687a08f0f213c3c34c73814631ca648c28d03aa09823efc84d0fbd323e04f8787191b213c3b64c8b85520e1a3ccc1b7013e31dc3cc477f8efe20b43d34c898236015c643c779190b21343ad4777909e1dda641c7550f513206159832498ff03240db4c7d8f52027c3aa877298f7074410a4c79813e1edc63bc84d0ed531d605180a5071531ce052838698e31b4c3918a9195221c021c2c4650b410e0e1c280af070531be22e868a98db1d0c33487388e131b341de854d0975142636685090e1131ae0ee81df0d8d1d663ac884a98d304bc1924c678da61c923e0c8510f8131961ae810918c71b3c16d82fe98c31b243a3870498bf30ac0144c5d8dbe1c9262dc7ff10a2205262cc6cd0932142c2a7810b09791e563ca8801908e200262bc6c90dce1c1a62ac6c90e09314e26987fd100f21544034c51869a0d3c174825a989f008c01285c4989b078c158825a98970abc12c4c49855a096a623c543082a10d2622c58b108b211442388168baf1b2c2eb4c438e821c1a620c1d703aa0d4261fc34d06a2075461ec2af04b530ee0ea827704b130e627484e101e91c363a4870c986f0afc3d0884d0f6d30d61ab83508fa321343e84c338fca30c6416877e985f0d5416e82fc985b02b40144c2b83ae07643634c298d421aa41558c2788d202d2612c5490875308e35d86c109e53086373870a901f21344074c1f8a9210fa60ec0a10152072260dc93706ae27b260cc6c90e19305e36486e50e11305605781c88b33034c16844f785561a22278c4f70d7a13c22c8c5990b221c6a106c6cf040617720fcc20d03f200a2609c6b718231544607c35f0e3530362a8871a98170ac412e4c0983b6096240ec8511039301e2a4871a980b17e45ff4c0388f6123405a4a91908229ee42a885294f329e453d84ff152129e6280850314f1300624e849f00512ffe0ed82ad045d) (ReplayFast.packedGroup 6 0x3a1e0d3834702c93a160698e83834202d2740c0d31cff068c05a4bfb854a09c45fac1d504b1214e429884097bf2fec5ef85eb17e939f625184e707421b1a73dc3e1005139e60288e789b9f373c1ea4e7980aa13c273bc4670e6d39d606a80cd16fd39ce2228dcf07b539c630e8db29cdf17e41174e6d855e02d2735c0dd01c22daa3b7c04b0edd39a602280289ccf1d1439b4e65814e029439a86869cc701e41444e618522073c13282429cbf114c2f283d69cbb1a4c1604e5b834a03ac09b4e59834e0d1c15783809caf0d1c6254e55819e021a729c55101020612728c2a90715393e2a2871a9c9b14843864e4b892e13f42594e47892e391a724c58d10b7206442d4e4789fa333c259880110b1391608482fe9c87151c38d4e418dd61d1c3834e3f894214da71ec0e502c91e4e3c988149c770f0c2eb4e39855e0e2271bc49b097538d606884929c6703440434e318d86176a717c6e918a938b62a0849b097938ae24d84c09c5308241814e2785ba0bfa712c5430102388e0ae81829c431bdc27c4e1f85b6384a70ec6f70645386e06985a1034630a270cc74b0e3534de3a58d369c2f126425e4e1585b60c02709c6f7025e0c8a708c209185d383e1278c349c1b154c29b4e0b8b6a18aa704c543082a14d2700c5451c01381e37b812f1c0b144c2794e038dee04bc28584f29c03057429b4dff8b7200a26fec7130d4137ee2dc85b7005137e628184b3096203dc1d48185087e06cc235858e9bef126c29a4d1b858a346a6fac3570e3537ce33880b4837b07140de80b49be3042c25e4def81f205b219dc33b0f8e1e426f6c24f0c5937ae127834a9bd30b5c19d45178a2e31826f3c1d504b53336157834719993796377873e9bc701343f38cbb190632f400582169bc3033405a4ddf8a8614ea41ac5ed103e20d21b8c33506e1361e06a8d869bbb0e4c6e84757834603543ab483b8096134441d8c330245376e0198dd9818633a26ebc5bb0c5537562a581849ba700cc6e8c3d71b9f34bc6744dcd85561a7422e86849b9715c425085349b93069407581649b8f1a3c2f286588b530c2c08d45a38a3e16a438885a29b8b03c416e81649b871c340e44dc18d8e30ac01485b7041d36fe0c680569b7b065c187811a9b77128429f855f0a6936e609b84db029536de072819d02de059230ac6ff0c2936d60b280f30a6936ce13281cf0f710c9e14c81d1066a0c3c193417d8b8605f26d8c5ef0bea1b1a6d7c5c50d8d36b61878cc09b570aa41684da98de21cda6d3c3a1073e1b1a6d2c35d05f91ebe032829b066a1eba6d1cc85042d337e1878cdf0efe08526d0c6b1066d367e018805c9b3b0d7c1454327864e09126cdc66f0e6d366616d82fc9b2f11941f74d9580a206ac05a4d93992636226c8c6ef0e8a15a439d4d8f8eca1fec2384d8d8b6a175a6c5c6630c5d36061c3838906b236026c4c30918f535260288d488d3f1a7c38d4d878b3607226c2c1af0701360e2a6871a9b030b8c1a84d7f855206bc69d4c27835e309a6bec6890d0e16ec3184d7b8a0e12643844d79871e0f526bbc665016935d60718136836f06ac02881b69ae7004c1eb4d6d88d235b26b8c31b06261b1a613c2b7184d35be2da86309adb1cd46b24d6b861a32526b4c2d7066d30de14985e70d2230dc10b4d6789a2048a358c7cf0d61359615b86889ac70c1c1c04d5d9aba0e026b0c39507dd357e615820e8f63320c3b18cee864f0c9c3d84d5d856e1cda6adc45907dd356624086a88f730a443dc82429a7f0adc39583869a4b1e943fb417982f2020a686c735056e0e22405c80b1071341e3af8cee999703446654d05990e33a2681c39b07321b1a67acce9190e3252679c2b70e560e2260bc741182d33c63a286ef0ad21cda675c7471831053e0b4814e864f1e9463d414f81be053a18fc31f0d7e0c9a661c6ff065d32d63af8ce880bf012402f478b80921e2a036c06100d931f60268c7c8f4301343d04c9f8182348a644c0671a091d3e027874e90ab062c64f414f8536053a428c4471911213e14a82c0909b019c679484780ce34923f1c4550fc520fe14f8d0c907b013c661483b889a32d2035c06100d520ce02a8d3e9063062c67a482f831633aa416c4451a05209e0308d0680bb012402e4215809a0852121c06504850546031815082a7018c0a943d9809e0f621ebc04f07ad1026033840887ab013c1ea43dd809e0f721edc04f07b508660268218843b013410e4217809a085a10dc04d0435048e0258122823b012c08e411f8096047a090c04b0241046e025811a880f019c203424580ca0912205c06708151c1636487049013211c404479390a21e4a00ac83f0029206e4268cf08fd7213441347db909a1faa3e7c7db0f9d1f0e3ed87c29033206c40c480b9036202a401c81b10051e5e40d8796904720cc411481f9066207a3a8c8550ea11f663ec88308ff71f643fd4813902620ba410c813104120464168810901b20b440647c5905a1f123cec82d0f391f7642787dc8f3f213c3cf46b1907a1ac241cc83b0d6120d641c86b08ea320d435840158ea2005202bc0c10092015a660c33503260a6c1b44c7b809a31ea64ac0e100963252284c6e90a11310e3648c428e1b1b243864c218d9230822ecc6cb0bb10c06367830086071b3c1814c0580a63012117c053045d12f636684bc826f)) (q (ReplayFast.packedGroup 6 0xb5c19d816c9f2b091c0b080b51f27229c31a88ae9f23293c7c7c32b13813e367c38f8b8c6618d451f4f87947a323631d8a4c91b32b0431d8ab091a701541fe48d191a218cc31a88d291a3234431d88d88e4f0ac4343470384ea14cc381802302c6098415886a5133d1c0e13a8727191a1c3c7c386a510fe00a4752874d0dd21c0c37383ef07f13e2631a897c9f0f1d0c4cf4ea78a0613f44cd4c8d8d4e267a588cb110b0e2cf2393c27b04ea1c9a4d4c19d03911c9e1588e8713521c3c393868b10fe00a475285f507f91c9e3938ea710fe00a24d4c71b0d661cec646499f9352267c31989a0935318ec31a89a8910b221431a888688db03142364db9835a36e23d7c1930f5d1e2e062878a91bf031446f4f3b88c63cea77ec0c51df93e162508e069cbb032c72e4e8f809a3a3a74ec45b1d3939ce0628e729077066441d437185360dc26e3c4531b8d337e14f8cde9aa30a4c6a84f83832a054a767c5431d9d3a360188e8c9d0b0aa47424e9983463a622d4c1970b5138961ac8e249a631d2c698485181922142426c44f1099211e22588468fc7066c3f1483d853a20f27bdc5451ef5101e2218406918b033c4624f098aa23c2268cc1ab1a312d1e0618b469c8b0d747224e6f856a39ba686c1af1a193a7e0688e9e9b0f068c6c34f6385ba3d8a61dc2af18753b6e3a18eda989b18946264c09855a30227c0c03d041d3dfe2f5874e9efb096c0ea82369ef7057429c4f7982ba3dde29b86c506a13dd603180651bd13dce2348f71856202d27b7c49b021613027b6c6bf06953dae28c84ba9ed3148c60c4f678a0e12ea7b2c51309e13d8e1aa834a80b30164000800d1b9d05e6066817897fb2ff410c4f618d86180a7afc5b50bb1224e18688929ebb030c3a74f5b8d8a0c927acc2dd06aa0d327abcd7502953d5623182b10c4e1a123a7cbfd0e9d3b960e88ee49ea71bbc250857309dd3d462b98e3e9e9f1d1439d4f4d8082045a530cf4d1e9e18f431d8a609e9f3d34557864114d93d3631986370c6a298a7a5c54709793d2637086d70dba2afa7a3c0cf04fe0b427a2c35104e230fa7a1c0f91c8d238637b84e9064901ae016806a91bf162423848dd91ba23841d588de9e83126c29b4f3f835238f279ec5bf00512a463698a910e41101e1c88421080d3cee3138e909893076c6244f39853e0c243d04da9870e36a41c04e3186b638c279bc5c1082618aa79ac54b06be3862341c1d3045d1a0634080b30d053cce1278284918b09d467b48bb918a22ec28088b8918b140c27f88c49e6315440c24f2f8d6e1acc27c4f2d82e2021277cc1cd1df13cae330860098770cf461d4ea18e861cda120c2410f6a3a82794c3071cb13c9e3a1871a9e4b0664791c4d102393c862a1843a9e3f015402986f30c053c7600f80170a2a045a78dc30f105d3c6602a80510d821aec27c4f1783a231f23b3c2990ecd3c560ae82e306993c163788f049e2716cc2ec4f118d821aec27a4c0d8d9e3032787c7ed0f45181614f8d0e8c03181435d86009e1b1b4c3904f0b882a18aa784c081087d3a4e3768f089ba70e4c2034dd183223a4a62dcc431e15315662d84b697fb004c0028dd097f303dc0d98140875b00cc67483ad0fba1d725fbc49709612f8e1c78dd296cb02b4054805500a22fdc2bf4b6180aa014424c84f4969f01540288b65169e13245b04bdb8a461c2c2918be30dca1b9c60c874717b622aa5f1c0ad015201540288be30e8215fc3748bf7894213d25f1c0ad0152315471786e50afd2f8610e877f02452f6e05680ab00aa014c2ef868917ee2f845ed85e517c52fde5fe8bf70bce2fe25fec5e90bd62ff2785c0ab0152014c028831f0dd60c9417183869ca70d7c7294f0980aa014c33486049e0f0d5438d4c0d86ba3032782c05300a20ddc171832898871b946214e31841238c417e4f0380a6014416d83249e0301540298eff8b66180a77ec7610fca33e41ea4efb8be21b1a77cc29318f91d3e3a782169def098412d82e31deb0d5c1a6446d88da32d665a87f69b371d0c6cd4ef38cea16ec2fe4d1985663462778c0a7014a1cd43454799831a1e62777c6f10e713bb61ac8c0c9dd703340b880829dd30e943634ee781420e5c02180289dcb0a6410e4ee381de139409b4ee18a8610346e54cd39b2233c415b85690e8a334c0d08edf8a1a168473c8c029dbb118c31183a508393b6e3348ed98dda1cda76bc6d50e013b5637b86c69ab70ffc6ad84029da706847364ed18da61c02767c41508793b362d985d69d9716d4124862c9d931bdc2774ec78e22103c21d4ec585c204141814ec386be02041444ec1876a0f1c0144d4b8032352a75fc5151c593af601f808a9d7700b40364da39b4633a275cc80709a931b63768c6c8a3b147462a4eb79072200c2584eb5900620e2759c55108753ac60d981449d5f146425e4ead8a260fa41ff4eab8cc21a8a754c44f0cba204c3b94ddd8f862012413c44b1bb91da60168ce90ed2209a3acc75909651aae35586ad09a53a9e3878ea583c2078c3634ea38d8e078c1a84ea180ca0a443b94e9f9c660d7c0424e9d8afe028c2494e9b88960e4c1ee8d1f08153a662cb857e9d2f035c2494e95889e0e4c2f583dc9d2703843b74e91883a150c71f4e8f853e066c65e4b47817a031c5a34e8d839a07aa745c10d06093a26272839f07dd) (ReplayFast.packedGroup 6 0x9840558028904727a451988f5144e294444384fd0aaa03e436e836306ca12cc4e087fd0652201c08c84d48677260436086bd0d6e125441287431f0e208c39f82af0675208e4118f86904b150c11f871b0e761cdc13b8363104a25bc7c348258cd225bc4f48a27147a291416b86e10b5e3682411c2b10677098405fc1d512dd01a62a1853709521b1436086bd0d6e38fc1ab824b1dea1c6c034833b0e96104405f8607915e00a43818f868677092c123840d10462094393882308220cec30388c70e0600a431988c08c0f2a1c45f80290e0621e219dc823104a0d8c20888bd111e1c0c08b802900a60154303863306762332447c6351502234444780f90c662402447ce47111d234631a8633152922f65198363110d2226022843e910f23d45138f4314a120961bb874108223e4405fcf8b0e0602fc01448238e861034208854306ae21cc6ca8363104600a438188250c6a28545218a2f11e203e47238a22904b28645288a3311ea03e47238a269047014c05487cb864a0e22034c5430a6e092c25486c10f96104403480290e06267a3e5c5430a6e1adc1ab871b049612a4360874b1302104431a862112fa1c0e1e6820b0bb5188608b80290b5b307467d404789020efc1fe4035881a00d4023874b0e9201b46e48ae111aa2a942d68633081a372457088d519aa294c195831f138516b666a8a4f06560c7c4e0406d8496058c20680470e96150c208806d0a4322bc05fc633116501b653f8029090e01e405f4069910e18cc4444047904a011c5728ad10a86372466a840d135a2b8446a89a50e4e01a438d82770a66104403688d10b5a1aec18f8633029a3e2c2ed83a9085216842d3852109f606cc38188bd139916b6572814d047e10147528261015600a407886c70b5a18cc7c585b313d637a43e5882319521882468c23f11ea28640a6854301f227a46f487cd0f2e05ac0d9847f0b4d01b62a1840d15c223544d289ad14a218cc52a40698d721acc19486cb00d218d4036888f11a203e4463488f8c662ada034c6cb11fe01a444788d101f221e2468cb0115f21c7c581488f93f6276c543836501f22be2034cab30c762b0a023c543081a10441ab871b008e2344125816306ae150c03440478a860d5c38d824b02c620942068411090a16840238873814201e45648028808f1b2c1a38a7f008e014402980551e3a223c43980f916022be457a8af715fa2b2c57f819b053e114426880c500b1234636588d0904b150c2068825135a2a967ca89808a4314842d049ad95c212142d3819d02ca008c00f82611a3a0ac435349a58a86103439e8aed0562121413085a7004221de0ce80b4904b150c206841106ae058c125871b154a01a653f8029090e01e42d3843f01a626b201ac40d00d2209401a88771b922b8466a88d512f6269451b832b063e26ea4d2c747134921de389840d082221dc451824b02c6150c648802915df0f3421f4ac989120b3421f89ad808a0a3243bc877146526965198633146925be1df85da90ef18d4517482580d200d443b8825090225ba4b9c5e9152125be50d86331431209675d8483081a2b8446a8cd510ee10a4299882509023b347aa897312de1d324b9cdc90e82175c36186bb15de0ca44b9863311ee03e44e18a2914aa2b244f54973944e23d407c89e914a22b244e048259d76120c2068ae111aa33546e488770852053411f840509023b347aa8981104a25be39f86bb0bad209631989ad12e6269432885b10c4220943e78339063e25ba7cac63313053aee43b84811f1933ee02881409923092c0b18a7f0052035c105828c8907058443b840d090629fc00b8ad100a22e9e0e48140920f18cc55a487790ee241a4d4c9a90d4a2fec2ec49a98e261a6c1588c90920f2b945688ae11b9226a40a048ff91fe18ec4834b1385621a9243bc543087e0efc43b48bd81f212dc3ca816a90ef092c0b18543087e10441e08f93005121ce439863510ed223e45f8635117900d601a8ae115ca223a588ca4115f70cac4de4af185621a8a577ccfb09f12bb639e873b0dda3d52575c3f50c012b9600d801904c202bc0b24ae1814a028c130802302c92b4e372873a95a3039408b4ac986ca391a447c0351352372444780e50281223e6e48885822e050201ac0690a861034208826306ae058c1a4834704961c6c01a8a7f0052120c05fc3c1087d01b63198635120100d636586b30d92107c00b805100a6045c19480bf08522214447805500a6011c3648ac9006a03e443d832b10d900d65808af915f62bdc57e8acb033600d414f8451017201b2564c05300a22bac56f8ae115ca03e4187886c817f01540298051008e1b2420f8aa5159202fc56880f9111f230c195888e95a3014c028806b10da2b4c568830f159902fe5808aff15f22bdc5658447017e066c14f8eba95932bac5648adf15da2bbc5788ae115ca066c062845101ba134414f876e954b1b2c44240698a861034208842f085a01fc03c8068950318cc31a8aa494ff091c0b080b480d309e403485dd14fd27364e6832b151529fe50c88e58c6a285246dcb110b06162458948d5855e3a1c0d3801f0169231e3198635150121e631d8a7e80d309e42ee80688e072394195890a867721e446a88db118e03e43288555174d01a60348703029a08fc7ca8f970c6a279419d88f09f2f23d44f4833b81f2))) (q (q (ReplayFast.packedGroup 6 0xddc1a64aaf8a463082536c6e90e1524ce526863f1265259e560863f12c9258e561863f12cd250e4a18a6d0c8a258a4a1c63d0c7e250a4accaaf0c7e18ec4ac4aaf955e190c4b14fb587863dae24d85411ed5219e22b88669f670b1c1194fb18dea16fc3634faf8076033c0414c3d86a230f41a64ab381662aca7d6c6c306953eae2dc81f30bb127ee36986d514d500d601a849b13f600d424d854100da146425d8397083a115c2004fa98a82126c0228fa780821302622cc451da13e9617183529bdf1c846f7858a9f470b2c6984fa18d661ad42fe4f1d8a923c727cfc4d117053e762aa87209eaf05841bd85370d7a1cea6ffc32b123d370616786a8922b18d431c89149b4317742ec83cd1bfd00d601a8da11eae150c42f8dc099c333843544ce399c61aa26e0c5431b813e6e2eb85dd06b205743618c3e9f330b8c7cbc6f5064931863748c609b830efc24085d70d86011c02a8dc09f2b12847644f938a661b1a6e0c6cb077e10fc2eb85dd0d821aec01e8dc09f230b3c05a4f8980ee07040c04f57806a3d5c51e8f878c8624ca45fc8bf05e53de62508f758dee04bc27949d78656275a7abc635006a3d5a7b6c6351eaf18e44974f1d890a168278cc6c506a53ba616782c701693aee3238e6389021a826fcc4a109dd37be23586470d41368601a8da115ed26361d18ee8922f263432289169b4300d46094cfb8c6e18e44a34c138c72304a654cf131923180411886a4982718dc4934a8d89fe140c546490f8c7218dc4874b038e8e1a82580c48b0d412bfe35b871a95fb118c05a48ff91fe096a57cc89715ef24cc3228a0895eb00f404249cd943a27344bb4af18c6e27fa357c6af05e52bb6114860295cb0b2c0ff82848d5f1abc25a4483890628f2570c6370c6a2992569c2cb0d45271e36b8a2c912f18dc31a8a0491030cac4e3486f874a1712435c2cb047900d601a87cb85961f2a434c1ff0519219e480841c90cb115c23186a690c707fc2ec48619d82175a42fc4a902c614da3e5c1ff04791e5622b841c8c330ddc378873a817f0b2c3544035806a148405f45ad8c8229ba290c6350907190450440bf806a28f431b8a0480f71bcc2fe406d873a117c20e406180f6041c0c1403586ae150c01a8f7900c101a67b6873a80c300d4030854306ae10442068f7702c605840348055008d01a668d806d03ee0a12030c035081a150c1ab8f7702c201a403080bf002e2b442d640bf806a10342a183571eee05840b184111a3601b40f7828480c30d5c242874b1bea1ae4359834b00c2014402980ab0f95018668d8061056e1a9a036cd1b005201fc144406986ae150c20680350c3214841bc8f9300c3346c73180b4806b02fc01a80691102227c437806300c237bc3c887c71eea225a034c48300da01a2241c24b006a018c030841100d2058c434848304f210bc03f85db00523c64430886710c6217c43280f902da1e547254483890601a2434c06902c61044125803510d200a403f848290d321a431a886a959304e42784ab78dde1b1a42dc85b0b152ace0588388908b1634422870093b30cac4ec4aa59b6e169254ac74115a52a1e24d89fa950322d453fc32b111527ee28c8708939b0cac4db49ad894600a24d4c12f1ec926960dd80b4933f08a4300496f8aa2210c42587ff103237e2480c3a5072e175a47fc2a515e123d637a832091cb118c35048d5894a00a2468c60d1dad233636086bb09dd231e1df8ecc918319343068c70917f1abc25948bd83fe177236dc6db0c9a1c82443c375064521e637385fc90e71c44350482580520bac411c4a50d8d1ac625281331c4118661bd85208c0f1d2c2d345218e861cec359871a806b02fc01a42778a0612da05fc411081a150c04080bf0a420d7c0c181810a6e12a413b828d03aa0104412427784ee034c0dd8d1c8a4302fc206841102b6055c040835f0c0e1484146460784ee0b2468e452183aa07f4412433b9eae052213bc0210156098205fc0bf01020d7c2a1840d082205741258e25030214dc07486c51dea14840148e8500820a3205fc40d08220cec05f808106be150c0c181810a6e03a4083835f104a06ec13b433b8822103405f808106be056c0ab827704c22094152828d008a120478442778042075468d828c817f02041af8543048e05741258e25030214dc07481390d7a1b1460988731dea1d0c76981a100a61f2a01ac03504ee150c29b86c1095201a42088a19017e239213bc03500d2150c29b84a90d821adc24a8e3f08220cec30382770c32208a310c5550b1918662a184110c321c0c41281d50bb610a421789a90e3609cc43c46198c421d2c3a386351482288c4788a2f1486279436b80f90aaa0b5c72587fd14f61d4430c87208c43150c38d82731ab109de7ca841104ee1d2c7c487030c4207542ed8429085e26a213bc5430e3609cc13b88791f11181e03485430a6e12a436086bd0d6e125471f84110c0e1ac4411c0bf1f151ac611f87431db61c6c39d827706c625bc31a8a2313ca28ec16b8d690b621b8435846078822150c29b86c100d212a405f8f88867700d403485430a6e12a436286c10d7a125471f89810676221c66a88230822181c7c381d50bb1223e401884b1da102fe38180bf1049208e3a58822910f1b0435b85430e3609dc4b786b70e3609cc6ac8f8690f31aa421485da904b) (ReplayFast.packedGroup 6 0x328a427c2950ee61ef44274dcf9dfa30c441880110006373a6e8c0631ba1434e81b8838a1a30fa42898400a19f0b2c0fd823c8b4f1d1429f85a6a19b0d6c0fd82fca1971bb433f8738a193175c7d58ec0a18f0d6c38d50c581aa331a861c5151e9537ce3378df2a18307ec61750bf881a14d285ec2ab1d01169e2b185a699c7338c3504fc3825e144c0a34f0185ce0b9437a8f010b663eec7608fc3207929be85e8ac10c7a29ba85ec6330c6e29c2429c8531da142ee0998f10a17340f441150b7824e0c9285ac12f21673dd43628e1ca1630b1c11d90af856a1a8a856c6bd0d7e03d2855c3cd1fb142a616386670d49429e03b843a877716dc1dd85d69f7f3efc4bd50a58256052284cc54521313f267e4817aa1470c7c11885d921431b0c35d8322a13f08941c3509d8bee1b1a84dc1af070d4266810853b1b9606a405a50978dea180a84ac12d0291424e2dc81f70bb13b1e23c8ec6a12316e42ec508f805205647e3508d825203d2845c2e318d13fa637b8fe895333d2454c508985160a341628260a10f191450050858abe38fa81bc359206d420e330862ca10340fc3524be5835e0d325e8c7130d452f3e5e78be5172609a45e84bcf979e09941368b90979f2e3c1338bcea0ff40f476a507d88b615fa83dc15b030541e60ad901ca0ef0a9412e4ed589423b5283ac2a5055618b2839c5b51e2619845fd862ca0e30a9412c506f808a175a836c1d504bd41ae1cb802881bb037408e42438c3a090a834cb651cf13f467e8853aa0cf0adc345506589a23742831c5b51c1618c40ea904aa0c30b6c76a505f882210d282ec5450952056c82d8fd50a75416e2a290210a6e10740ad8c2ca0b3055c29b50578dea40f43635055872a411a829cdb90281414612f904b1c15413e07786c690471bdc411504d8bb21b0c17e504b8c62199c12c5049820600a2823c2df05c200a281ec2e52079411602980ab203d332e01f8ccaa08706b40a45041824e050a81fc0a5014e1a2a81ec2e7005140ee4f68365138933261928321055e3322762cec506060b7c014415582aa03f40dd817aa0731bdc25282e70d8d40de2a58e18a06b06ec0d84eb381023aca819c12f063d40c6084830480b3013c02c502f8df21b1a4dbc9e106ca26da816c1351c4140ae07380e90d8d40a607686c6a04f068c2bf49a583822692812c181027e060a811c551087940862a2853493bf26d41b289de8f5f07443d7501f80a202a41c3831ea03b12a429b4a998daa2a627bbc35f0b6a093c316815d0a8a3ddc1a782b70e6a06bc6c0501b894e107280cc4650801405e1f08400938f3b444e3870095431b4c36b8aa0a02b057429d5013814a028c1c450118b4216ac2b681bca01f0aa41c44f8f9f1e2602806cfcd05f9402e28f8d368dd71bac52b49d18a3e100a3a4c6dd1ff61c82375c6dd0dbe274228ec6eb0e9214727edc3790ce21ce2243c47f1a8111de2438477016929de546850114ed2bee57d897c9d5f042c757483990723f6a804c0870301400e37986c71e7b16f479e45bf8b7e088c3014fff876e13027fdccd109a934060648d009fb70d640ae8c3f06a2312411c4eb99d72210270bc5071c2d3f360f8820100513eee37a82290b7a0f8c30148819102261a700c389056e0acc30048398a8a057441c83590d8a1afc1718fbb1c0214ec2b885751fb602ac0528fff083a01b400e8fdd010e060409f900298d31bdc6344f9b890210fa7c4c6430c6a2592776c7430cd23b6c3518d7f0d410906148824090733e6c4ac883915f13ad6167848f0d4920e63a18eed0d7205742a28ffb06b230fc1a8834d187a31241bd81e31f123f32371c6e305aa20e225aceb509693cc603e8f309fff15140ae835908223ffc7e24e499c921c92803c2eb18791446374851092b3256431986390c6a256a802c5230e15400e09c84f49d473a8c61e4fbb8a8a05741ac8e010a763eec7e850018dd61c2a7ffc10700fa060a7fec3bd1edd3fee2bb840d0a7134e62bd83e509e1342623a8d08886f015469c41738aa205cc21b4ff99b4e0fba7fbc3a90bad3fd6053857e9fe718cc31c893482e705cc17f4ff18dda1ce27f7c0b109253fb61018c2e9fd70b747224def902a215c6f74fe989461b1a400c801096603dc17f4c5598aa162a6f7c6dd0aaa37ba36dc5550db53f9e01f81829c730d4471c834c9fcb0f1c2ed45118a221c2a382c7470e093f8e1df843493b70cac4ed4fdb871231427eac46108393e6e1ac815d0a8a3e6c7ea85d71fb60f1c1da86c505d20bac616841d0a753f86337847d0d41252637989489fbf0fa403d4a5b8dea25261f48602922f245c32286371291245e52d86391275243e48789169fbb05fc0c180cd010d3f6e7ea8c3f0bb13f6610285dc9faf0ee42ed4aef8aa201f45774f9b877e3e6a7eac6c30b7230f27e9c45b081a10d27e8c4610afd3f3e7e2834a9f9b00840f2825101693f2e30185fd044e1a1a7e4ce5b02813f1e1a68fc585d20bac0144fc3840a176a626c34b189a1b1a4b5c3970839258e4b186390c6625aa7b3c4991ecd250e4a186370c7218cc4a2496792ce18e4319896899f733ec4b2864514dd216e2aa850110b63c327b7c54f1edd3f0637a82290b6617fa57bcc1315ed3efe51b832b13753ef61e18ecc9f7702bc0d78c5092430cac4904fb98aaa14045484fb785c6)) (q (ReplayFast.packedGroup 6 0x13d2482c4fb0d661c3c35b917508ce0f8454584f3025a236c4d389051f221aa2482c48f0169236e35984fb0d6e13cc09680f70e2a1c5c36488db0c1202d448280d501a2123c0c2890a920b100c38786c9016a241454289a501a61aa44854a858e2a1c5c364818501b20b3c48549058d961c3c36486cd007e033c1e886a900ee242a46dc6b309f61adc279812d01ee1c5436587170e1e1b243668a85120a12bc05a8edf134a06140378077154e236c06883d116592a2e8ba80f709d2051a4d5d173134f1b2436686cf134e182454580f91355269e36486cd0d9e2a1407c89a6a2eb1acc35b84ef0802116c35b86b309de43c42b98688a2e72414304890aa18b26948b94f1fa25a13ec35b86b307d213d409690d10d6a3c7c07b90c5029545ce38a8717030a458405a512d8d9244b28b8c70f08fa1a842338400a2df0b1c112823aa2db1c543878e1aa2d742f43504e1b891634c470d8d36a2d31acc38786b7014e0f9423e8c2909dd459e24786a8a2cb0ad405a51638cda1a8a8b0c0d10801457e36486cb1481457638a870f11731234441c1c70b5521c636686cf117221c407c8882a2b71b343678a1112f203e44764c79819631e28acc6f50651455e2dd862ca2ab01d414651539e7e14d28a8c24b1869453e33985fca29b3c0419050b9a17200a285ec4692179452e20a8f7aa2931bbc2be873aa28f11a42308dd697cb06a45f251458dda19cc2ff51438a8614d28a0c0c30d2e444a89fcced224944f624c86f7025e13d289dc6cd0a821c6a7fdc6dd1ff61c92667c4970dba333c2aa84fd1ff544e601e8e329c0712647014c5397ee125c62950838b76420a89bc0e501d214da89ac6611bad44ce15890c4a2630a7c10d512f88220e9a896c6ff1455439e37985bf21ce00a2895c4531efd44a6340868508d21cea893c5a101aa1692892c03119d1448e15b8686a24316d483a8d3aa23f3a9412c511d834e0d1c6da511b9d4a312a676cced05792eae0c68baaa23303bc09b496b88ae25aa88bc1a902c944562ea90ee98f30a5c63c8e5c864f2ddc5b48b6b16e20c9c5b9511385220b02888c45f073a0fba887cde307ae4436006801318f9442e7a0853b0a6e176c884c3971fa9441e22a84490b15441622a865ea20710546ef51018a7e158c29b50ff936a0cac4ba50fd81ee052a87dc12f029143e60888304a1ef0ad43414d47808a351c10750f5a1ce40f463450f3888611ba878c4ef09ea06b405a848f080143be022820ea1db411c01480ff05fd43ae1aa8302a1d3080c78950e78b7a0fb4301501f892e13fc44784b29f33122c4e84f5d84063eac10685d906020e6c02180ff00513d0636085370a760e947ea4f058dde15cc39b4e358d8a1afc2794d798b7617fa432c8650cca18aa662c489198935a638c84bc9acf080c6cc4d33883614d260ec2b504692fce25284f497bb2ffc11a4bdb808a41aa216c42d1c692f1e1498f5c8b5b16b45584bbd84aa091c41c4b97833a03546564b4f833a0592540c0cb1a6525ce06582bf08de1fec3df48d3861a31ea461c445099235e2460c2ad01692256225839307a9224612e825903c618aa43dc191023921d60cc8d668e4f189c393486d8b6a218a3c9c5b50c591d4633186a2805b00b443688b4805b21fc450802d111a014c028832b11160c9436287928c37198c31644cd8a823d02016c86d10fe00b444688a31186014c02888b5113a0cac445832505a6186c0d9814101ee1334725461b9e0a22540298051063e0d8c87184970dae015430d8bf70752234c235858f212e205445585d7106e16bc453461b8ffa200c3ff87c70ea2212c40a8d690c361c042c7823f115e1a543168663116521b6621802c8f27146402881490a9e3072056c76119d100b6016888d10fe02ac02980510656222c056901e899b014c40287c305e6079c11c41758b7637b2016c02d116902b61718324805b148c0288147116e02b4054857f1146007c00b84cd022e22842aa8b4f17b6230c0288bbd00a62f740a4830d02de05d45e38b97017200b467a44cd815a02a42bf8a8111422f6c24d88a3099a23042a7887a899b1b7424d85410a6e053407b805500a601442808bf317ba2ef4266889110da05240d9816b0f261632436c05317ba01545f989730936150429b80a900a2007c2a7816510ea3e644364a819502228a460c16700a230740a4488d9182228c87285010a0621fc450889d0dee2232460c8c121cb228c45a8bdb0dca1ba445b8a818aaa2282460c87f1182228c37d90e51142155445b86f11501439637b8a809d5f1afc35e85370e320d32460c05500a6014443f832b11161bd4378831f115622dc1b188531182182c4598df18476229c165804710fa319e32288988a9f153c6f84bb38a9e3aba4b9c5eb12e522464488c67061a3fea448c05300a20c2c1848bb2911b0cac2858e371af60f0c44686411121438e02980510d861aec19250e185ae1d4286fc5410a691d663ac8700a1bb13446e750db8e863bba86cc6631c15435e3ff8bf69bd70d5c6f548cf9bda093c7d643ad871e0eb2461c4c31176230c27e88cea1ab0ac47528ef69cbb0a5c72e437183260dc26a8c30d1aa13f6e3a18fdaa0470204811503186ba40c280ac54520293cce1ab8f32a10b14fc84250798a8a41e277ec3551c4d38de2a08e369d53019c7544ca38096) (ReplayFast.packedGroup 6 0xa5c34980cb088a1eec3db87bf19761fac3fd8e5f07b6371c32e8a8108e20e341c985550c2e107c5be8fd517052fa65ba82970d26032c5c28be919f31f9c3b18cf91cbd2fa63de82c0979f1a3c3488b7f16ea0aa44194bc3867a0d7c6254bc1889203143498d8f19dd2e961af807503092e863a180b51be6366c22d86a697230b3c11e406b8bf20ad4233806b17220fbc8888027074208bc318837f0d152c3e1658b0e972301ac0d581a10f73144c0a44135945e140c50a406b8bf2119c5d2911100d61c3c34d87b9026a3a242768c6b1cdd13764de836513c9135e26e84d70d8d249648f892506ca24e25c7c4e109ce31aa3dcc5f922222e3c70e85130f712e3e2fc82b516a11ee62ba8e3480d72e945c782b50bf22e941ce911108ce465434586230f7201ac5c8801b045e04d416d8e1c97230ad42fc8ba5073a444423391950d16188c3dc806b00a6411c5c8868305fa1c64289812d0292068c0ce8e3e973f40ec52b4b93a07626dc28189bb93760d944f14b91873a411c8c947b980a617642eb83c70f721a0a5c7c5f92222141c24c85410aea14dc5adc19d034a05225a4c35722fd01ae2fc8ba5222215d45a4806a96a31a0c11e4b4b943a23e407c8984969313ec2fc8ba522222d2409a90b296932e9423384fb0bf20ad488880531cde006c011812d029202244d2811691bb13b436347b9826a053e81e8e1c811304b40a3406b974a119c2fc82b52222465434580a30942382482c806b05961aa41fa8b9f1cde1a0c00d8085050d01ae2fc8ba52222128482c8467056a46543458e090c2e028c346808923161aa41fa83f1173e39bc341801b0046072c5e78117025a050c0ce8b4b00d62e445a48b9322f62e3a035c06b17d22f040b488dc80d701ac5a8814f16b501ae05c806b0f7205a45e14b9f826a2e6e37b84f296972e7c5a58b9b17422e0405c8db2a31717e45d291110942119c15a91950d1638241ce869d0462466c737801b2322462a8cdc4a1026a465e37b8e04a0b3151482c51958e8645225d2c5f9056a119c8ca83ef074218c43458743232a17e415a846707de009c117868b0de210962bc873a8847154421a442188422e942118b7e884310942108b7ca32b17e415a8467232e1d0c8ca5199866a091265ac0c5196a43ca8cbc5f9056a119c8a491958d1618c436181df045e464e09a8e1ca323009c0ef85d907a1463e27e8a1ca31b15b46cd518b88c60ff4201841d0a26420c1f7476981721da28c4c03b022d461e0218116a1e7108487951858542016a8c1cc3123031d8402e4b0b899213145854f5982c23d626bcc6611af145fe61a81a7069545f60df85a4a2f7030c6d9517981e205928bbd07522eb199c3515173867e31ca8b8c54b0386402a8b4c3bf0bad45861df85dca2bf1204790515b892e13fc259514f8e86398a896c6bf0d8617f288bc229047543f6291900096c717a45b150f18d8617627b0c6bf1ec1173e5b785cf16f143162bf853f0a7542c636183209f9f1bb42dd914e9f231c4c05f4f1f89021c6438983bf087e17746508d589dbf07ec8184dc1820204a428581469acb00942538ddf1a6f445c29a427586ae09d41548351034e02d2614c3571682092c7e74b418052058c7e34b31849e0bac0b18c34965b093c1ab8f33164f0a2c0678084961f0d6c0fd8284961b144c0a54af38b0e063c0dc4aed88c63592545c6b50d660fa457649b98e1e1aa2485cc87023d232619589b891770f9427a48719a2e17fa10cc1cd0431203623084690c5514161658d58806f13ec07b8037029513be697805c895f0ffc200916101bb10cc6534059845e08ca01bc0f700b23f0c01b80dd0d921b3436789cd0d921b3c25785031f7d12be364915f00df18ec52940598d9a284401b86c91442140c5154037806e070c2af915a806f21c414781c309f6457403787150d661c3c35b85a108fe00dc1f88ca715ba2cdc5798b4109de114405c8059032a06640cd8b0f161a2c9c6e483731cb500de0378037095e2cc201bc58100de1414406876116622b7401b805c90e313ec0e18871037e1c5438788bb1192166c20148bb89f6070c0df88bb10e21c5438788c99806168245dd15d037e22ec2cd840090e3242c43848bb8e2a1c3c02a83f10b42119405a40dd89f61c5438780dd1a62122c69b85a108021a8402a90bc8c0715ec6cd40dd80de241427d917115ba00bc02e875b0ef22a2c59680dd09f61b2436680b50c0622ec46440dd830e067c06e8b0c965b1c3c8584a8b89f643f2542c0b10e1e116c61449ab8d661adc0d1819f09e5180e4859169016901be89686b50d6601bc4d583e9044e180a4d5c6c913561bfc52449ab8dfe26aa541c2b5047526ae037915f0c121c3c36489ab056a0a9c3518a5293571b2411d82c714a5269e33886a280df13ec89688db0dfe01ba482c70f1207123c6e048db8d661adc1f284ef08b61002037c4fb225a242c07b87150d961c5c36486cd0d9e236c54189a301f2240c4d28185028604b486280b507c2034403b806f07a2100a46dc4fb225a242c07b86b30d6e241454288db07d213cc0a181a30d9202d44d28eb51355236e27d8a8507ca0f841f4890b025a13a446d80b51d6a269a542c90b01ee1ad435986c90d6e13d42778401025a116c862807b21e226aa482c4fb225a242c78f890492171acc35b805100aa)))) (q (q (q (ReplayFast.packedGroup 6 0x130c5c1875b0eca1d7c40d87fb0b360a745bb8b871ada1cd43468d110afd135e05b8b4501ae2dfc0698b6d23822dc40ee81df004e062c02480a715be0fbc26b84c3171e2e048928b830b121d6c3af8779101e166c090855b16ee0c1c38e9012a3872b7c2218445088e2df45bd8b83171e44428e0c18b0532353a8dfc5e51709468626184d12341469e0c78b6d234e2d12778c2b315be008c0788ef10d8e208c379822e9de3036c01184c30566014c2f8822f060e047c3c18c310fd21d848de8b7b0d62309c7788623112a2df28dec1a708ce46ee8d880b4a3731f7c3bc91b9060e0c5c0908b68a37330145ff8b7b236b177c1ed51b389d22e0a8d8c0b70be91fe660187f908922dfa3fcc2970b02300c5bf869308e21fe432c51af835e1cd431390c4a327353c5b851338c2e0982858c011002604743bf82169f271f943f38c311906047400782169def46a45fe4d2f8e3a0c1c198837706da2dda575cb831a5e13145c0813d16da063c6498327060e012405b8aeb16ee0c5c5b88cef0ec21e7477b881b0016085277bc18f016e029c05180a11a423bdc5bf4aeb831e1f441938127060e012405b80a300ae2bac5ba80d716fe161c0dc8d070f35015e031809500022dac1b480570662059c0b24d2f970604bc19387df1a5e2db40a580b707aa001c1c78ce916f21d843ce8af307ee2dfa77bc587037134be73a81c7027a2e042c184c51441330605b8cee993f034c0a08327029602dc20383f316f60e4c3e9440781ae2dfc05b8b7919ce1d6c3ed840695d7063414a881a8fa70f5c3cccd2f19dd164e18b8b77056a0c5418e8327024e04ac028830715be118c05a80b70b262e0409e8b6d0f322dcc0ed86270fa63bdc2f88f928f330634032829b013e1e643ea816719820da45b5833102c91f4e15a81db0c4e3d5477b825b19fa464c81f459b80ca0a6c65e4593816e46b43b087c519862e12193c12b00a20c1c2208b450b2646cc1938b7b08a646c45c3916516e10c9e028812f0b2646cc5a28091088204ac1838327222235845be8b79089e339c05a8b870eb60ad41588c9316e231ec5b9432780a204bc2c9814b064e2dfc5a2809102560c1c3e98b87089e11545be8b830b361d5c1168b708fa7177c89985f916e62dc43d88ee4864f024404d84450886111c2248b7b16fa2e0c5c39111217a0c9c5ba4593968a024404e812f060e164c5bf8445088611245bd8b7d170e0fcc8888b790bbe17e467391b916e1164e5a28441025e04ac0288adf07ea2dec8da84510896114c5c18b7d170e164c3e9857f16e21bc4394852d062a0ad436380b51dba188c2f884892251166e1088307025e46ec5c187d316f644441f8859b0dea2bac5bc85ff235e42c23e9c09b013a1104235812f02560c1c8da8b77237a2db40a585930afe1c741b787d30ebe1e9464f51bd80a239d48d8459b860e04bc8dd8b83088204ac028911107ea46cc0a580b50b3619fc2bf51bb8122027422a8451170e2dec88885df0bf20fc45a28b7116f2339c8dccc8504353486149829916ea34845b951b788ba1cd42c9857ea36b04bc0958051088211442298b83170e1cd4613857f0b2646ce097814b0122026c73a80d3088a110c223844916ea2dec5be8b83170e0c9c88851b1812202742208453170e02d41588b7303a21ec410a51af825e0c1c18b831306362dc40a58051012202742208adf168a00cc674875b192631ec10d8b730bbe3b4c7fc8e75088a2dea734cd031cd146b60298adf224a33a45b7802b03a600cc0148d0316f146ae1eb91a98bd22e128d3cb75019600c4674875b0fbe2fa45c3846908c62e0c5be889509a213145b491a5827a2e028d1c031104d468609b8b689f3f309c7cf519f818a33a28cec29516ed466e065869708e1464e3a1852b1be91fbe1c988470fde32ec72f518b82560c8a63ec04d0eea31f43f9801308153c5e0328f16a30b032c8bfc2a1225525ae214896aa2f714c45be50b38d220a4c0e5800503a22dcc157825b04c60afc3dd875f207733a45a24ef9860e0e2261bc6910bce0a4c77c806500c6002c5b98b6b186e085c1a382af04c61eac12e87d90c2e196277cc293009a31f43b98ef9194a072c0e8881316de098c5b986591876395c6258617068630f2744c5e708e646126e3cb6d0312063c6e38b828ff3204c3fc4da38576084411d44738002002c6d143278bbe068c23280550bf22dc414984730eae02d45bf8b451b660c9c5be4db380ce110c02d4327968a17e45b885df03462b7c7448b771b662da4193830f16f244c46428dda9b670fa42ef8db3060e1ec48984fa58eb633ba744c3e90346119439a81c70afd39766a88b6888e72e142fc8b710526177c158867f0cee2dcc03281d10ece31f43d587fb034611941f4857f0b02166c5bf8697088611cc5be841f00d927c604685f599de2d12193c3950bf217bc2fa8b6915be27c47ea85310c2e189c72e832693e317e45b88055170a42f45ba82930bde17d456f841f08522dfc06586971cba2ddc0cb89f09cbb068c15b873507120e1c171852d0d8d27c64f88dc78a622daa4f8cb770bf22dc41cb81a315be053472e84e91b8e36cc7ea86610c4e2dcc7d2833513e139766878b449b8f17bc02a839707820fa46d9852d20ad36ce09b8ee301da36c2687cd0f16d12a0638e857e8f7f2e141c6ce5d0bca) (ReplayFast.packedGroup 6 0x107c23f842b118e03840ea85cf0c262a341d740e1830e02bc130825b066205845b5853702a61b140708ef503562da2418cea504c1003e4188b8701223cec5c1845116f6003c7d24f3b80be2dc40c381ad035e2da43028b769063024404e805f16e2061c22a8b83035a06bc1d6cd0f16ed003e64987850ef2027402f8b71075a177c3b3821704362dcc0e5800f1e762da41878b77034206bc5b68b831062131c1fa8b809e77061c05781a5035a2dac5c1844d16fa189c6e8c2610c230cc40a943ad8ef21eb4048805f16e2061c3088b77075a2e0c0d6860516d118460d081ab034e06bc5b68b691cd62e0c418844d098644445be43ad8122027402f8b71030e02c42a9844d16fa0e748888d0f034a2dac7488f3b0c2e2dcc0e8919880bf061c8f787791f3e2dd41188b85168a37448f1804900be2ddc5c187610ebe1e748f28b6d018206e48eb87910b0216145b48b7f170206945b58063075a1a745c3861108aa32f21d6c0b10146124c1fa83f7083e2dec5bc85cf075947960cf8cb1227d3e7e8f680c381862d126e8d1ef0ef247940c381ab034e3c8c5b48e6b16f6374408e8b871f3e39ba8f6d1f10f761d7c8f651f1857647948f88b7b047a074c7378b8523b62e1a8f8cb4500be1d7c02491ef0ef247940c380af1e462ddc14a91f10d06177c8f18b8308a232f400687d2a3e30aec11e4f23830e06ac0d381af16d239ac7918b82a3df1d6c8f6c05f1689476e14b91da80bf017c6cf8b74a3cb2d148f6823116ea030c8f28fa4a3db2d145b7803100ba1d6c8f2c3070ef244fc5b691d723c944fe0cf819d227d47760d581a7227f47745b4436981860a5489f836904c609945b98331181147ae618876119dd47a62238d34a3cf00c45b751e582562da28f1c1ad034647865b491dfa3ae2db2832c8110fc9193e22984490c9e2dea769c4d107b5374676981a11ba22db22d4c75b0ef216a2769cb4516ee0a8c8eb8b6d033a068c5b58b8308aa41940188b6f04623b4c0618b74a0cb067473591830b5137460d78b8308aa069c5b58063030e2d14060861120ca37445bd46118c222e128eecc9516d5476e34882c0a3b30fc45bc51d78366475608c81409da7038403181870616328a308c0b1014602bc0548b45011e0a74151829716e62ddc5ba81db1da606ac0d381af16da2da45b58e6b170608c45b7803119d233d43ad8763060e1de4410822f10623c942ef84c716f62e041f985cf0c220fd43478b7e9ba3018c6e88d35098e00cc5c091d387e62de28e8c055016a0acc1548b711b47368c5ba455785421104232845908be19745c18b7f16fa03146d9855708e113be2f284ef07b53e7e0ed8b7303a62dbc01091d10bf200447cf8b7aa3a3076c5b981d316de130c0138021239a2dec26884c917062e042348c270e6a06bc26b8e99236e03628e7c5f9239b119c1f751cb835604da8e4c09d011e0a3c06b8d171066117422b8b7b170e2df42f283930fa62d125fec5e917f9470e5c28b69060e2d14062814101a633bc3ad8779192a2dac8e191c784622dba8e1cb45054e014c0a087c710ed37a60698d488f8f1114018919f0eca1fec3b18821018a1f1c5c3868f0bca11bc32086108f8f00c48cf875b0fbe118c2348b7d1706225426284d117021f1c5b44af3827a2db23e3c031233e1d843ce813d16da1e460628af286db1a3c5c2416d82da1e4453d87c71bd20da41b682a31e1932c61858b688243137c5b491c31706066402a812116e235445ba8e8516ee1814062864f87ea2dfa090c4df16d2470c5c181990986048461887610c9e2e1c65891c580be2dd2327c199024230c43b0878100aa11548e38b751d0a2ddc32791c4a38f030c14b877d000233a28e2c19900aa47147428b76a38b1f5c151836e9b3f08c46cf8b6e8c9f193c5ba871d19622e1c38f8b832387136474c4cb181a617e411884f716de1a740188b7f018a345c67a819d16d5193e0cb8295168a030c6a78b7119621f5c3de836f06d20af4160871d0662098c3468c0916e601943be84410c9e2e1c15a85f90d11032e1568b7300ca0a9c5ba82b5170e012c14780cb08921a4c3ba876d0fb21e1c32c865d0c3a1c7c5be8b830a622dac73591c1866a054a5f0c19700960c3c0058cbd197e1e94007821c801700240058be091bf062c0c6858996d207b618b8b7680232d140e781e70bf22dec5c285df016e029c0188ce9104e1d6c3ae876316fa1eb4008879f0f7a2dd414882651cc207b415f86170b9e1a5c1cb8b7f08521072008c0d716fe0044222844916f617e45c3401181a62db406b8b7f016e028c3bc87df0062177c0328adf0b122dec739882d0986004446f809905360a745bb8b870be217dc8928b6909a2046c5c183071a19449618b813701da413a46fc04910aa206c5b48189031a2dac5bb83171cb516260698b6d01ae2dfc018919f0bbe079c3ad87630eca324c41087fb0b122dc42fc8b87170a1a3c30888df0b9e34461f98b808b13073c14c821689af2d1401880d316da035c5bf80b7014a062c8e08b7109ae110c22291c316fa2dec1179111060e130c6748c870241135e05b8b4501a62db48e08b71031600c403280a7014a2b7c2c48b7b09ae08bc1838ce910aa1d6c14d877916ee0484188831909863fe22c4c0d316da2d140c580650092035c5bf80b7014e028c6e784d1224a)) (q (ReplayFast.packedGroup 6 0x23c56f830705ce0c5c18c86c716d203cc5b5823116de2d140188cf48243004400a8adf02422df42ad8b8705460a6c5bb455b804a008c73785f90c460b9c2c3429b851e007c007812116fa117c05a8011002a009400c802315be0a7414b8b7316ea18a4742829b045e17ec1648259104a44940a0429b82422df4008829d16e618a400a8adf05ce0c6425486c68243005404c808f01b6156c18382e705362ddc18b812116d217c45c3829d052e2dcc5ba8bfb16de2d1401887859a0a046a2f8cb69004a17e48e684a51de203d214dc2e7002200540128adf05460a6c5c38b730bf218942c3c823239904865a2855b002a0c5c5b4830701320a3c06d801f001e046c618876102422dfc22c91ba824302642ad8015062e2da418380db023630c43b08efd06ee0c641738405051e009400f800f08d6161c5c384670bf202d48e68d9f237a30e425284f3024203622c3c0110032008c323829d1c162dcc127883f041e479a2adc405002200541478023045e39bc6eb4011802a0a3c06d801f001e00445c382a3053a0a5c5bb8b7316ea33546248347066209c45b58b6f05922e1405a8b45239200c45bf87c7233e2dec3ad84650f0a3e0c5c1446d895203d2121c55b0245004600a828f01b6008c008846708d2118c5bd8b8316fa090c117830708da2da426888750ab730cc44a446d804600541478243045e2b7c07580ef063a0c5c5bb90d510f5090e008846716f6118c5be839308d22e0c00a809d01b6009400c801f15be177c1eb87e10f0e090c1988fc51f06025c0798b6a8487004433e85df08c62df42348b8308ce2dec00a828f01b6008c007826116e60a6c5bb838b1a320c1c41d8b6880230054147801f0046003c05a824304c22dcc1488b75053200448e34299859e1a12121c28f003e003c05a8015004a00640118adf1f8a12a404b822f0d0a1a2c1678377233a2dd204bc5f12139025677a8c4906a5005614780250032007c011800f16e20a8414f829305322e1c5bb8b7516e61e2c5bf80151d0a02d45b68b45012a3f141a3833d012e096c7a28d1b16de3994343868500622e0c39885870952177c04e808f15be1b1c6d88b7b104e11b45be841f1db9025e5b8829916e60a7c5bb8095068e009400f80191f8a00541508b8700462b7c31280971706090c252882509d603d2121c4a9235d025e5b8829916e60a845c3862716fa185c14f8b77012a0d1c5b5833105262dd400a8b45003e3a145b6809d01b63e0c3c4878f0ebe1fcc2058007048502565b8829316ea003c1478015168a0a7c5bb801f1d0a2db43c58b7f05322dcc1508b87013a023c012802315be09843128381192e0b9c41187350ab619cc5c180ef239a2da486e8b7a802b2dc414f8b77051e003c00a838705422e1c2318b7d08ce2dec1c9846917060a645b9829f16ee027406d8331068e2dac7c18789197646aa00ac2a1170e118c5be846716f60e4c2348b8305322dcc1498b75053e2ddc04b8095051e036c011867904b609841388331068e2dbc5b581cd1f061e2400a803116891e2e1508b87001e1174690455b8e621894363455788c6188c74844db8bce0a8410b87ab0ff61f642ab436f8892114c5bf883316f50cb68f5811a83bf00c4070800f170a0cb46748d170eb61d8406982c90fa2203c3ce91e116da03840078adf03be2ddc0c687910f1606e45c18b810b02136c2bf871d0e5e156c1838d2f06de302443dc29b16e5156e15a8db9004603b40778efb045d077e15a800f15be0c5c686901317061c743988447031e161c2ad84c3224a077c2f8822e865b119c3e38b7a82db1d843e2879d0eb61f440cb8dbf0f220cbc0b6832c907f038467447dd88920a8c65e45cfa3362e121d6c2ab198d090e0608ce884271eac64987e90eb60f5c003805c834b2e143e38b6e830f0a74121405f80ca0994652400f801e2dfc070805f088e2e0c79d8b448193339c5bc405f968a003c5bf80e100be2dc40648063000200245b581a5034e2da45bb8d051b7903260078b7f01c2032402f8b71030e016c14f8b770356069c5b48b6b19de1d6c3bc8d6a81c303145a240c9968a032402f8b71053e084c5bb91eb23b903262ef80c91702173c00083ac819303245bd805f16e2061c05880af07e62e145bc83af00662e1c69a806500ce018c5b98b7d16d644447aa8627034e465434540c9801e2dfc02f8b71088a03845b481ab033e2ddc5b6829f01922d14309d1a90e9d03860078b7f088a017c5b8818701c22db4064861309a22e0c0d781a916ee2dac735829f061e018c6514613801e2dfc0708b6d088a03246e78b4481c3003c5bf844500be2dc40ce81a303422d145b58b8316ee0314268883e801f2d145c2805f16e2003c0608b6d033e06740d08b6916d62ddc187913f19be30c40029180801f003c02f8b71030e03845bd85e9221e0a7c5bb91eb1e4503860708b7d00ce3cec5c1800f0b9e2e043098ce723a5184e033805f16e21d6c3af87791d1e2ddc0d581a716d235ac5b545cf80be2dc479d8b8319de1d6c3af87791d1e2ddc0d581a716d22dac2638e6b10f5038602f8b711e76003c0c383f116f233bc019875b0eba1d8c3c287dd10420ebc5c383ad05320a4c5b98b750c4e03846e643ad80be2dc40268187193a018c5b581a5034e0eb21d7c2a11d1103861f485df07e22de41fa8b8100da) (ReplayFast.packedGroup 6 0xcc40ca8c8f1f0510162058b7b06362e1c2278405003e003c19680b5016e05445bb801516e203ac5b580ef0022036c01283ef0bbe17cc8628b8288170c6c5c3801516e217ac3a9431b803e003c19680b502a22ddc00a8b7101d603bc076802515be161c3c5878f16fa1e4418d85570d8e18941c48b73060e04cc63d87a30fda102a18dc00f02a20c6c5bb479195be003c07680ef02a22ddc3c5878f16fa177c6d8875316f51e3e311831b0d8d1e2e2c3801f001e0cb405a80b702a22ddc00a8b7101de03b40758011004a2b7c83386870bbe36c43468b7b0ea62df43b5841d083e12246868b7f060e11142378d2504351d4e00f800f065a02d405b801516e20044225874f168917ce0268063032a1e8404f830719360e2c1988f828b0f007c007832d016a02dc0a88b77002a2dc402680eb16d6018c07780ed0022036c012802315be1c7439887350d8e2e0c0ca858716fa113404f87730eea326c4088c830fe63e0c2ae83310986102c1308b731ac631ea205c6170b76102c8e6839316f5161e311876a86371cc418d83888ab31d6c2fa432d8ab203ac07780e106591566220801516e203ac5b580110ab206545c1846908ca2e1c5bd8f7f168915660758b6b002a2dc42208063002201340daccbd0ebe17d20a8c01516e201340758b6b00c603b400880db00460d8c0c9815106e217cc64d85590882119c23484630eea2dec5c18b7d0fe63e0c1c98335036a102a2acc5f3193605441b880eb16d6064c1b1801516e2018c07780ed0022008c0078adf0ab2177c6d88b7b0f162dcc2c387530c2e189c5c18b7d08a231f23c5c19301b647023a9c5870c4a189c33986c70de643122acc01f001e02d42f98c9b02a20dc40758b6b03260d8c00a8b7101de03b406d80250046155c3a98b7d0ab21e423a9c02502a21e2c3a98b7b06e203ac5b580630022064c00a8b71009a03b4077801f001e02d42ab87750fe617cc64d836301b6008c1c9878f0f23161c8e08b728f1f185c205478b82a20dc40758b6b00c600440c9801516e2013401280ed01de007c00780b50aae1dd43f985f319360d8c06d802315be2e0c3c58b7d1f060cd45b985870c4a185c363840b07262dec27691cc8f172dac2ac876b883a150c29b4559809a185c31387af16e5155e56f8559170611442268b7b16fa47342ab88dc8ab3003c56f875316f611145bf855908962df22acc559091212447ea8edd0cc61b1c275857e8ea713a48e645f382a21d840758b6b0326018c008801516e201341b8809f003e003c22091ba8ab31a1434486230e5e1b1a1b8c01f001e02dc07080b508ba2dfa0a8c0eb16d6064c1b1801516e203b400880db003e008c0078b8706e202dc07080b516fe116422d845716f62e0c5be85eb0e3e17cc2628b8102a220ac3f89105108e06d630b858716e505460708b7f08b62e0c0488c9b102205442ac81b515e517ce74a90650fc50dc65c380eb16d6064c00a8b71009a018c00885f30bf61dcc04f8cbd1906204465d837109861d4c5bd85eb07ba004c3b54753898613a43f18b8286e303ac5b580630022064c00a8b71009a17ec3b9881319061d4c5c183710f13179c5c243718e3e0d8c00a8b7101da03ac0088023220a185c2c38b731dca0c1c1b84753802a2dc402680eb16d6018c00881930bf632f465d8773190600946cb8b7b0bd60c2410ecd73043917ee07680eb08aa114c2278b8316f62df461c91108be72e1c00a8b71009a03ac00f800f0bbe17cc37986ed0dea0dc42fd844108aa11245c18b7f180615fa2fdc6170bbe2e1c5b5819300c600443b9809f10261e7432f871f1706451c0c9801f001e02d42bf8581038e06e45b6437181d62dac1b1801516e203b400880230b0e2dcc18483708be72e1c0758b6b03260d8c00a8b71009a018c07780ed0022036c0118adf0d8e16ec2c38b7303a20cd42fd82450c3a2df432985f3013d194e012801f001e1104224841d1a122dfa2fdc0db0f6617ce64d81528b0f098477a825a86e3064c1b1804d00c608fc19a8ee506a626cc3d387a50faa32f43298370802b049c00a432d96fe115c22d853c853b114c5a291bf0ea5005607780ed00462b7c117801516f60a6e2f985fb0d8d005656f80ef01da008c1178097170e177c0758b6b00220f4c00a8b45065a0a6c0ca8b8308c2116c5be8b7f053a2fa2196c45301b6008c0708b7f08ae116c5be8b83170a0e4c1eb87ef0fc22dcc3c387ed1f06102c198913285372b7c04b8b45170e114c2ef80630ea504863de91da802b2d1400f800f016a02dc56f80ef01da008c1178097170e114c2ef80eb16d6018c0088753003e003c05a819503122e0c5b68e751d022fa2008c02315be0a3c00a829b170e0cb4117801116d203b4077809680230a3c008829b170e008c00a832d045e19d4339812116f6026406d85870be3003c792811d1706130c264857f1702165c8ea4587851e008c00a832d045e177c0908b7b013a023c3c18c310fd21d841eb800720750cb6183829b170e005404c808f01b6161c5ba829516ee0c5c5b4832d1689161e007823116de2d145c281df23922dfa14dc12116f60274047829b16fa0e4c5a28b850bca1f4a14ecb7b045e08c42ef8b6f23462d1214dc2a316ee04840088015051e008c007829b045e3f3c1c4429b80220a745b98629052e2dd41518b77002a))) (q (q (ReplayFast.packedGroup 6 0x2dec00a8b6901b6007c00780b701c202d45bf845b08ae2e0c41d8b7c813f02b45bd801516d2036c00f8023001e047c04f80b701c2030c5bf8b75054e345c1d68d3b045e115c5c38b83060e2df45c285e51075027e0a6811f053a00545b482990566027c5bb4299802a053408f802305310a760568b7b002a008c2298b87056a0a6611782e708d9047e0a68015015a047c14e8b7f029a0a641598615002a2da40c88063015a2dec025801101b611742fa875b0ef2206c22885f10e6a2e0a14ec229029a0a6415986150bbe00545b4819100c602b45bd804b0022111414e8775170e1fa47698d0d17051856056801506e2047a308c01516d2018c0c885fd81b60044651429996ee05340568b7b002a2da400f800f023e0ad414c8441088a02d42fdce7523bd0a6600a80ad029a047c15a837116d2027e0c880630096004406d809f1862054408d411fa15a44b42fe86c101e902b608f80ad02a22dda056cadf015a0a645b88227023e0c1c0128019003e003c1c08fc509520a6a2f9c45916fd160600a830d16d111be15482af16ea2dcc0618f16853300545b4830d023d032600a8b69003e003c2c040ad802a2da406d802505320fbc261846f16fe2d14056809b0122047464380c8815b009414c846f16fe2d141f88b79006600541f784c316d2036c0568b830332460c08e40ad88de2dfc14c811f002a2da400f800f015a2dd42c0cd7f01ae2ddc68b830f16e102b614c846f168a00545b4800f018602b40c5819716da17cc5bb446f853200545b48011003e160404d818b032e2db45bb8e8508de2dd22c3c033196a45ea237cb4501c22e1467786970ec61d943de87fb057e19142374581804a0a641f78015168a03842618b6901b615768f5811c815b009414c83ef098600545b4801101b60474056876e88870d1c5b94299823e0c1c00a8b69004602cc117830d16e1047e00a8b690096004406d811f0882119422f845908ce2e0c5be8b7f170e066403380e10eea32fc3fd84c717020fcc5bc8b850d1e43ca08fc11f18621d845a2855d16e20a648e2436f818633ba064c3f101910a660078adf08860a9c68b883306de0a645bf455d968a047c61887610f02320c00884050aba2dd404884428abb004469144059bb2001410a411f802a2da4007855d16ee161c046809b0332062c0c88b8316da2dac07880f3080a2dc408f85810be739d48e8411f802a2da406d84c3023d16062218b75002200940078adf07de177c6d8821b170e1eac34987fb0fb211c432e85811501101604684048b0f00545b480db0235157600a8b6901b6065c08d455b88e61e82221c01516d2036c22182ab054e0aa41528b8716e22ddc5b98b850bce3b9464187811b79113e3bf8ee4888700545b4801101b6007c00780b5016e034c5a28b6d0316046c65180ad986200040564405802a2da406d802515be06640c88b8316d614bc0788b4505360fbc261890b19dd0a662218b8716fa17e42ad829882a30054658405b8f1a1f5c6d64015802a016c5c382b516e20adc5bb82b116e6362400a805b170e03ac5b582b716ee0ac45b9833502a2036c18dc31b0f45016e00a805b16ea0aa415282a716ee2dcc5b884050f46113c2ef83091dc9113e20287a3002a016c5ba82a716e20aa45bb82a516e6113c5bd83091079113e00a805b16ea0a9c5b880eb16d60aa45bb82a516e60cd407683530c8e02cc01283ef187237945c18b850e3e179c4fc440581d62dac00a805b16ea0aa45bb82a516e60cd40a880db06371e1c0a9405b86362dec02d8b71002a02cc012822702520fba18dcb45009203ac5b580c302a2018c00884530ee61ef406191db1709016e0a8801501d62dac031801100b62e0c22a878901863c5c5b982af1e722dda02dc05b0892193c22985fb16fe2e045bd85df07e22de45a28b850d22376c3b188210c29016e061815106362ddc02d8b44865b1a445c2405b82a203ac5b5806300220054059802500b62dec2f58f3880b713a41f785df00b50c6e0618c371709054600a80b3014a03ac5b58011003e02340ca819317062ddc61382b3170e2d145b8804d22562dea026c00f23a1005600a8b71065a01345b68de91b4501362278b7b080a2df418d8b87003e003c19680b5016e00542ae804d08aa11241b785fb0ca62e0c5bf8b750b76185c27487f9228a34242478e9c809b03ac5b581890aba0c6c5c3801f001e0cb405a80b7002a2dc402680630022036c011809f0ee6326c40981511e2e197c5b986171ba1157618d8b87002a1e245b8415181d62dac0c4801516e20c6c5c3871d0f1200545b8804d01d62dac0318011003e003c19680b5016e027c64d815116ee036c3d08557860e18441c5444f86362e1c00f800f065a02d400a8b710022113a202c31b170e007c007832d016a00545b88011080a2dec227c0b7081744ac5a24405880a1c7418d8b87089e007c007832d016a02dc0a88b77002a2dc402680eb16d603bc0768011004a2b7c20583ef0bbe1bb436385bb170a2f3c754865d031220a45b687a51bd2085c8598b748817101438e831b170e113c00f800f065a02d405b801516e201340758b6b00c603b400884c318722e0c0ca809f10221572202c31b170e113c00f800f065a02d405b815116ee00545b8804d01d62dac03180ed0022036c2058b7b080a04cc61c838b1706) (ReplayFast.packedGroup 6 0x2465b481971a1d023e2da85da811b39745a2401580a203045b680c316ea03845bf8091011e02dc007804b075a20cc69d8015170e2dec5c187e70bca320c04684ef000a00c410b8b6f04622dc2046c4c52349016e0618b7501c22dfc007804b10662dec048808f16d2016c2688b831a76014c5b885e9061a084c10d405b96d2030c5ba80e116fe003c025883316f60244046808f00b62e0c69d805316e217a48588f9307ad016e5b480c316ea03845bf800f009620cc5bd809100b6005476980530bd22dc202dc7e50fd230c43b28f2500060172025cb4501862dd404882ab054e0a945c38b7116e6179c3b3804b04262dea025cb4501862dd41538b7105562e1c2f382a516e61d9c649875b01c22dfc02e803323b1005600780b701c22dfc0618b75075a2e1c41980b516f6115c72f839316f900461838cc2801b035c1d6400b815a2dec02d8b6b00161144225917b1705002e064800b1706047c5c3821d001a03cc00a8b690022036c025812316d9012e0568b7b00962dc400f811f170e002c5c190bd16ea2d148d48bc68247062c3b7411f8192002c5c180ad16f6012c5b8800d0022102a064c0f300962dc40058b8300b62dac00a8b690022036c2988b7d00ce032408f8b87056e2ddc0cb8d0a823f032402d8b6b00162e0c2988b7d01e6012c5b880ad16f600545b480110bd62f8474d8b770c3a0abc5b940c9816603cc0058b83002a2da406d808d01c2030c5bf8b7501920aac1528123170e2dcc3bd87ed023d03ce0258b7100162e0c0568b7b01e60384061800d16fe2dd405980c905560a945c38b730bd63b94787811e81e702b45bd801516d213245c084c300962dc40058b83002203cc0c5819716da2ddc14c8b4522562e1a079c01516d2012c5b8830d00162e0c02d8b6b02a600542fe8b688097002c5c180f3055a2dcc15a8b8700ca00441538b75018600545b4804b05662ddc0cb87750fe6047e02d8b6b015a2dec298884716f903ce0058b8300b62dac07980f1002a2da400880db0046003c56f800d02a2047c5c38097043a08bc1838cbf032e2ddc39a831a823f054408f800b170600340568b7b002a2da45a28dcf16da2d140568b7b003e2fa411881a51d0105465a280ad16f600545b484c91702130c08f800b1706003402d8b6b0022036c01181b502a2062c0cb8b6d16ee14c45be829905390c6e0b18386853b2e1c08f80ad16f60054011829d045e470c5f4429d815a2dec1c9800b170600342ef87d2853311a439a8e98836b002c5c1805b16d6054e033917a82a3012c65187751a6a0c1c3f48007045e177c416411f80162e0c006805b16d600545b4804b0022007c5bf875716da062c2988b7d00ce06d2006c01f001e02dc07080b508b62dfa005c05b16d603cc07880ad16f600545b4802315be13440058b7102a20acc0068307045e025c5c3811f01862dd41188b6f170a2d1401884ee823f016c5b58151001a0c1c72c8b7300ca00545b48199015a2dec268801101b61dba006c00b16e20544159801516d206640568b7b09a2016c5b580f301e2004406d802315be21d43c187e9023e32fc0328067001a2dcc5be83dd068e177c66a822f0c520c64363411f815a2dec1b8811e82a3002c5b880ad16f6007c0078b7702a2054c05b80e101862dfc5ba83ad054e047e5c391bf023d054e5bb80ad16f6036c00a8b6902a221d43c187e91956002c5b8819909a2016c5b580f1009600440118cbf0b3600345b983dd055a177c10e822f170e0c8c70e86f10e3e232a005c58102a62dd40568b7b05322e1c2f5829d002a2da40cc84d10022036c08f800b197d0a760568b7b002a2da406d82a505522dcc5bb830f089e21d214cc15316ea00545b48199015a2dec268801101b60aac1b8876f043b016c5b5802300ca019c5b9821d16f9054e5a280c302a50876313816304c1054e00a8b69002206646a7409f9bc644341ee405b815a2dec00a8b6900960044031819106362dd414c80c30bbe016c3aa8b8280b7054c5bb831b16ea016c00f800f01860a7405a821d170e027c5b88015015a2dec5b48735066a111473a8b4516da3be44174335843a2e1c0a98b770e6a0c6c5ba805b001e030c00a8b690322018c025801101b61db43c3855706362dd4061861082a70c6c5ba809f16e200545b4830f02a50c6e10e8b87013e2dc400a8b690322004415583711a9e2d1214ec21d170e00545b4819100c602b45bd804b0022110423184690eea2df45c187e9072613441ea4299802a2da404f8b71061a2dd402d809f16e202b45bd801516d2007c00782990882111405a8e75168a20bc5b6429996ea054c5bb80c3043a2e1c00a8b690322018c0568b7b0022036c0078cbf098613442648b83170211a46b68735236e15fc2ca86a882a7016c061809f16e218440568b7b002a2da400f800f0882111405a8e75168a3c6c5b6405b843a2e1c04f8b71002a2da40c880db056e0ac45bb8b73066a016c0a9421d813e2dc400a8b69032202b45bd80110bd6114c14c829d16ea030c10e830f08de2dda14ec299015a2dec04f8b71002a2da40c880db054a0aa45b98b77066a0c3c18d883c853302b45bd809f16e217ac00a8b6905320c3408f4299802a2da404f8b71061a08760568b7b08a600545b481910022018c02587750fd21dcc641809f16e217ac10e411f815a)) (q (ReplayFast.packedGroup 6 0x2de4158804b170d027e5a2836f0019013604f8b77000e01345bd409f80ce001c5bd8197033607b2033c0cb16e602340038b7b00aa00340278b7105262d140618049001e027c65e806716fa117c05a82b1170e04842ef84728243013c5b887891159032e046800d009e2dc41498b45018601240328cbd013f2d14056800c812302340038b7b00aa00340278b7105262d140618049001e116404880b505622dcc03280cb197a1d7c04f40cb8122001c5bd805508b2003c05a82b716ee0ac45b9804f16e2032c63d8c8513e103860c58b6c81232e1c0068b45018602b45c287bb23b502360038b7b00aa00340278b7105262d14061800f088202340488b771cda2dcc0708b7f02422e1c1f88b79006633a43ad8b851926179c3b340e181c22e0c006804f16e20a4c0618b45011a02445bb800716f601542248c27170d04860708b83001a013c5b8829301862d14046809116ee001c5bd8055184d0386006804f16e20a4c0618b45011a02445bb800716f60154007844708aa11345bf8b8716fa0adc656409f9bb64762046c00716f601545a2800d009e2dc4061800b001e0c9c09b84e91706111c22a844d16fe2e1c5be8cad19de06dc158875b16ee364c5b940078016003c04f809b011a001c2618327026d027e0278b71235200341498b4501861d3a003c08d00a2027c225800716f9027e006804f16e20a4c06191a9013d001e0708b7f001e32b4006804f16e20a4c5a280c322562e1c5c282b10bd22dcc3b387ab19261fa43ad83d9000e3762046c00d009e02345b840e1801a013c5b88293168a030c22286128197013c1848b70809f013c15a8b87001a03845bf869308920ab45b9806505662ddc147805301862d14005800f02422dbc0e987bf16f6054c5c180110bbe0fa4116813716d2065c0654153968a0124005819b23d2206c01587f503710386027800d056a2e1c196828f056a2e1c1568b7305662ddc0a980c301c205b43db911282db01940618b4500921eb43ed87eb1036196c0cd819306ce2e0c5b582450a62004c4268b7c81c30ad45c382ad16e62d14061845316f60fc40704153968a030c30b861d16fa25ac5bc803319d21d8c3de832d22250486018826519da33a2070cb791bb61d8c3de9112809f013c0708b7a809f013c5bf8053001e34f2070c04f16fe014c5c2800d01862d1400780b508ba2e1c0908cf8809f014c00680c305762d14024800f170a1a5c05a844101c207745bd838d170e013c2348463045e2e0c5be8307036a019c0a98b69062e213c5bb415389a2090c44a8003032903865c280e107ce2dea070c5df168a0034061838d170e118c5be8799196d016e14881de801b2dd40068b84809711ac2108cb50722467c324875b0fb6102200ac5831b1e467a006cb45001e00542ef804b16e2014c0a9823116de016c5bd85e5170e00340e8405b968a05b42f9404b802a003c2f385e9170e2dec1558436802b0054028805316d22dc40258893002a012c028800f18b6235c37f8b8102823f0c28f81c918ca00b2025c01500aa014c7b08051001e05040a3851f0392144c722802c802b084c5c38b45001e00545b8805b1a3a02d45b9804b0f621d9a00ac01504262e1c5a2800f1a2e0f9c5bd80e116fe115c5be83931cbe1fa43b28d9e81c3038410e91c6832b1fa43b2919e802b2d14007819516e2054c153823116de005410e8b7b106605b45bf421d968a00c44138b7d08ae07463e38b7e832b084c5c3800f00b6347405a8b7300961d9c649855880b70a845a2800f0166110400a874f16f620cc232845f16fe2e0c5be868f1b66136c0ca819b03a22dac5bb8b73068e2fec0e68b6e802b2d1400a805a84272d14007800d05562dfc05a80e10882119c231846916f62df45c18cb700ce1f9c65d8c83104e00c45b7823116e23a3c3b3821316ee2dcc33c8bfb18760d1c1a18f4484272d140078e8f17fa3be45bb41eda3662da20dcc029072a0e740dc8b7883bf099415f41b9a1e62df202fc0c30371013e15d8b8708c62df42348b830726019c0e5804f01c21104005800f0422074c0ed8b6f16e60a4413291a700be1dcc65e82410d2e1ed465d8e6107aa0f5c30f91a1099e132c268883516d20ccc0f641dd96ea1a5c23580c308ce117c5c386a516fa07740e981db16de39c45b941dd88be2df403384651706119c5c38697088208bc0da88b118f106d60cc819b0b1105b60088b83088e03841188b6f0062054c233845f170e2df45c2868f19d232d43b28b790ff611c42c18d10802311940a9816d170211940298049001e2dd40da83ef09d22da41b7875f03ba02d40088b8483bb038415982ad056a2ddc5b98b87032e01943ee41b5872a2de4019839d16fa32d40d2c697170905b623283f309b22de4888803316fa2e140a98b750d2e32d20a9c00f0246345a0a8c60d1709048e1188b6f0062034c5b680d716fe02dc005812317fe077c5b98ce9170e135c3b2836d16d21fec4288db91705048e06b8b7f01a62db446f830704622dbc02480b70016003c677875b0ebe1f440918b69062e2ddc02b87dd03be2e1a091c0b701ae2dfc1188b6f19de1d6c3bc80d316da0c1c01884d7192a2dcc5b5816d03b62ddc1648e56802333043b087c5014a00445a8411f816e33a2079c1dd062a08ba064c00b001e130c2648b69062e04da056c0c31a0d) (ReplayFast.packedGroup 6 0x105431840158e2210d4693843c80271b0c35d8320802307fc789400f805a2234834400b856e3a0a004c2ab0d3a0b42003c543087d0016340868908c618c2000c00716d24754000800501a62dd414a8b7705222dcc14b8b8705262dc404e8099000e2da40048b7b002a1d6c8dc84c3019213445c0829917050026000829516ee0a445b98297170e0a4c5b8809d0132001405b80a7168a002c56f85f9180a0c4418c8ff9098646b48dc875a8003001c5b48005016e2d14000809b001e002473a400f800e4782004d19300122dec5a2844708922e0c5c385f9002100260038b69000a11142fd400385ba43aa000c00716d2000c0708003002a1d8c3de875b0fbe1eb40038b6903322e0c0c88b6b0026012c5b8800100ae2dd4002800b1cea00241888319001e2dec0158b6f00662dcc0ed8e871cae2f0c1464033800a02dc730805b0c2e1a343498e65170d00ae0028e75000e2da40508b4500162b7c0268b79071e230c1ea8b8109862fa414c8b86801f001473a800716d206645c1819116d62d1456f80110a5e0a6a004c0051cea000c00a87630f7a001c5b4819116d6004c000805716ea2d1472c8b7322822e12001c01300962dc4000805716ea001c5b48005016e2d140248c9d0056000c019803119462de45b7830700cd00060038b69000a02dc0528b45001e01940318093000200245b98b6b19d20d1c3ad87791ac6046a025c00716d2012c5b781cd009e1d6c649830d0429013e0258b6f168a00c4027404b80be2dd4009800716d200140528b45001e023402581910332062c5b58b8316da39d400a875b192602445bd9185170e343439a8307070e31ec2214091800a001c5b4818b16da39d40cc8b8303222dac05380a1168a002c56f852f01222de40d28586812301141ca8029039630ac10b84e70bbe3582025c04b000902360038b69000a02dc5a2806500c6024c5b98b6b1e521ea202fc00716d2001405b8b4501a62db40c58d4e80af001c5b4800501a62db40c5804b816e2d140248c768027001c5b48005016e2d145bb8197002618145b84013800e2da45a2800500262dd40698b6d16ee02dc1188b6f0062215467480090b51004e00280b7168a01240038b6916ee065c02b8cbd0f4a206c3ad801316e20c3c20240138026001c5b48b77032e2d140248005016e015c40d875b00962de402f802b00622dbc033c1d3000a02940508b45001608bc2ef802920d60e545be8c8916f5017e0038b6916ee065c5a28049000a02dc02b8c9c80972d14019804a80af2ddc0038b69000200242d4804b800a02dc81d401396ee004c0258b70809f047c002404b809600240008307000e2da40cb8005016e1e145a2404b800e2da40cb8b45060e012c3be8b74809b074c734404b800a2d1411481228027001c108831e800f001c0278b70800f001400980d3000e013402587df000a004c06b8b7f000e130c22291a907b5013e0098b4504622dbc0188005168a004c09185df01ae2dfc0698007098639cc026c14b09be2dea025c75b002b46c40024013800e004c5bd84e91706137c5c08b4516ea02b43cd87f7002a2dfc22385830b9d0056003801316f613a45c184df17022dd400280d516da063c2c2805e80272dd400a8b710526001c261804b0eb61f7c64991a9042e004c1ec404ba38a2d1200acb75000e001405b80a501422d140058adf025e01345bd84df09ca13b42748b8118d62e0c1178e6f07da2e1c0148b8508aa00ac34880150095013600280b7168a3e943ef8007025e130c0268b83000a029402785df16a1013e22887df07b5013600384c3000a02940058adf09c613ac6dc8c6b1cea08bc22291b4800f001405b80a1168a002c0078adf026e0c1c193800716f601345ba804f16e20c5c18e831516ee0a548d6875b0ec21d8c3e88aeb0f8a1ef419782bd0582015c5b781d31cd22de40a88be280af098c14a8307000a029c0528b45001e09941b48b7311be076c12c8b6d0662071c540836a809f001c5bd91a9009a2dd41498b45000e2dec005800f026e0c9c00280b70e9d01360038b7b0016003c09b8327060e001405b8b45009a2ddc18b8b7119de1d6c6498ef6809b001c5bd800b001e04dc1938307009a2dc48d48005016e2d1414f80d316da06342ad404d800a034c5b6818d168a035c5bf800b001e04dc18380b70092048c2ef8c9f16fa33042c9875b0ebe2e1c3e880570fb9001e005800f026e0c1c00280b7168a0124003813d07e62db45bc804d16fe036467384070eb61d7c5be87d1192644446e385df009e2ddc898805716e21f742c98b86809f002c0078007168a04dc193800507e604f402680d9080e2df45c291110bbe371c5bc80b719ce1d6c6498307062e0c4c5b88c7b04320ebc5b98b6f170e2fec61d8627068e3d12026c3f5000f0014003804b9cea052a003c0050096001c5ba404b968a2e04005800f026e0c9c1838005016e33bc3b087650f8a1fec2e78e2d065e003628085031421001e069814a800b2d14006800716f602445bf8067000a11942338b83170e063c0cc8b6d16d204f45c08583178100160038b7b009e2dc4033800516d2065c5bb800f00aa39b45b9809f0eb6324c4694005809a02445bf808d000e2dec02a800d009e2dc41498b450016003c09b8307013e1d6c6498c7b042a086c5b980050bbe44446b080b516fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12842dd910322f23b522f7c4a10e3205ac1af83571c7e37248cb45c5940a142631d8a0a86e31bdc25087190e2e1c4c2b98f051ea21cec309837d06fe14d42318dc9074a3b7431181651c42008c2f785c51e3e1a120b5c5130e260d6c176816b07da0dc20b5c65b0d1e18a438987170e320d5c1ad835f05da14240b584a112fa25b44b886350d2e440c4c0465b8c521284389865b22061b7c3748635065638bc52746e99c5e2c4236fc9bd0c6a270232dc68f0c523b841af871906ae1c4c38b835b05da14240b584a10dbe26f44458635138238242ba8d1b0cb51b7e13186970e0a0cac60d46978dbe0534389836506721f3c42e8ebb0e451a462408ce28d1f0d7c38c83570e261c5c1ad82ed0a1205ac32f87050721197e25085731ea21bbc6e484f28c531c4c1ad82ed06e338bc329416b8cbe18ec3198629140a128450a8371147a27944de897d082a440c10d814d1b9205ac19c46298c521a3c5214629894218a4533468f9dc215cc78286ef06261a4232fc65f0d1d18a62b98f050c52184a348c73b0c263d4c15b85ef0d091a3e52a8a0b0626197232fc4a113d6282c4e1865d06ca440c704814d0aa60ce466c8c5c8cbb28fc31a8a4c8cb71c4c35486a30912047a284cd7b0a11193e0d382908a130bb4250835b06ae1c6438b87130a12141c7b383b30c9e194c37b85a91eea0b9463588e08ca743fc5064651864a427c191464f8a16385c302810f111a2d82326cca7050d192e37b904520fe40f40a785b51e820c941128c988c932ffc11782b50f2518a676e85348c3b12dc6ee833285db187417688bd05da21b4176841f06be0d5c0ff84a10e321c4c2ec8f132216372430f8dfd1dba14d46e5857319c5187e1fb83f11e211876176863d0c6e21b452646159bba0bca309c4a10ae63d44377873b156e069c8bc42ed8a260bb226ec4dd14850bb6320863d147e0bb42b8857506b6157c2b986111a36190431b8a3d0e2618543514611911a2d920b5c7cd0f2e3ac40b542ed8c7a190420f84a10e320d7c1ad83571c7e14d46e484f1184638d45cd806d05da184430989a113b22ad2309c63d0c2639e430a819d0295185608f848f1f21184e1af83571b92308c1ad87130c5a09cc35183ae8c231c641ab835f1c7e37246db81488c0b42142af8aa48c07170c08745fd8d7e1ae436288308bf71b0c35f86c51d4a335467e85fe8bf334dc29d45f58db21b4c4e9410f8202043c01443d981aa0f620efc6f303bd17ce36e8f9c8be310446b24581804616022adc55b18d9112e2258dd288171464205409d891a02720a9c74302a5002606b80088bd315347ff45cf8b7645120ecc1d9222916a6285913c8b47147c8ae459b855232ba216c4570859165623187268b27014c46044ef8df613ba14fc745053d16262a08df68b0f1bbc30140dd81a203722c1c359211d160600c905c8ab73a4c77645598a86417a2abc6cf20c113be3698a98890f152424344e58a863f4a271c7431fc1137e2bc8f5689b70b947d844d78c5618c42338f70899f126486f44cb819a3cb2264c04118bd12fe1538e80863b0c746d344738562189c6f344718d7a3d6a237c47d0cd60f9c65444558a9211fc7f144518e963c72227cdc30675113676d829518d90cfe19f8cdc888f12543608ff7096111162b985411ea601b46fb44438aee366a220c07501b110f62018d61080110de3a38f688843126c5d9440b821e0f1425f4409a23235d425e440784960d42202ceb90e010fce234868687db07fc8b043dd8d961c6a1ecc45d001505b6366816c87af0cc45ff834a87ab03e425b416b81f205aa1d7c983075b270c1958a5287270e4c55e865115810e4e325864d15750e464408a56871f2afc56386491589063e31a8f86831b063c0c68852871b287c07c88fa86e323c431d88f686df426420c80b50aea4162176c6c90dd2128436340ed81da0bb21b6c28d050e0d5c67e436b8b6a45a21b4c6310c560ac43444367a2d61aa219ac54d09750cce16b82f286630acc117432f834e0e22196c10902950c9e2b98f7886370b6441b43158ae63e12189c57306231284704430f80561b0488142c1802617fa15fc17d0c610af634d871a85771b0c17382e510c10a7e376856d0cfa1cda14ecb9b1d9204cc73d429980aa415214ac2b31b090a4e376873a8523357439d428f830200ec0bf4245808200f40c1424381d226b2120c77120ce0d2a10ec3e10dee126436683c5207a37046348c6b0051086e8a98d54843337ec10485da842f0d6c1048ec4842b00ec04242138952129c0fc41ed8d9e411c36341df8a26350a0eec6ef0e861ce20e8c02704b2097c1588f36839b10546c541cb8bca134a0dcc5c3005506d66fd85da834b093c1ab828a8337144c1ff41958e96301a0b6c74b1c85054e331873882a31d0c16389a6824743247d58dfb1d823f62090c12b05c6221a08fc6671aed046e1ad90470605040e2d98fe481c319842408e630e2210fa065c2db021a0c02064c3e9133d030e1af817e816f08a404f40ad8082051a04fc2db18d102760e385a281370b6c86640998a1a04bc69c40938a1a13c2048c57d2059023602982b515f9019e2308e7e80cb11fc60f40638d7a1b14191405f86b60b840818e2880b7150c02bc6cf218d013e7af910a809b055c2bf404b835e15fa024c24f0c6100ce2e182570057) (ReplayFast.packedGroup 6 0xa600780288fdf003c60047ed8cc61d0c6f6824f0d861aec6c58c350a621cda3f5c37700591f9e2a9876e8fcb125c27f88008fc7003c3a290108fc3158c880901b0a711f7e2d78eb6839b198c20a81cd1e16224435d82af02a51f7633187431aa61cdc35e86bb0de214dc72c861a8fb736d429c431b8dae125c16c831b0b9317242e68eb686371b5c24b870110861ffc18d85cb17ed1f6635f86c305be054c625861a84c31d0c60886b30596008476181d50fb2098467e82af0e711f66007874318220b2c76186b50d66198c0a9886504921a9c662873682f300fc0bc47d781020a2a3eac2290b9d1f4e00786f11dde35fc39b47d1801e16d420a863104ae1f443c283cd1b191f4600784150b6a18c412b91030f9a1e5c1a083cd07722d023e7c6c305c634343164797801e440c0b08415188e12243cb811f04aa18ba3e6c00f2206058c7048415068e0afc3178c2709121f1e0398f208f8b093c7d680488f7f41d406782d08f7b1ee41a391028f7711a46ab47b9882a00ac31785bb1ad91ed6704914b0d821ed23dbc3591c9d1ed62a184150056447429c47b3801e1e1469980288f630d64711417d801e05f23d7c00f0ac6064c2ab47ab81fe0eda3d4c1c70b4d1c1e33981748aaf158c73343b7801e403219ac5430e350c3600781f11f9a17043c3430b8a6218aa184c6731db10c1e2b187450b490a862b984f283b316ec339862c83070edc19a416d801e044c82440b9801e020401082c5059a1544729818310ee11e42068eb281571d2c58040a9854202e2050c2092099015624b8eb680a71b147a540518a8238aa016c3591e2900861af80810519005e3a28ff0801f003c45980ab0142014c00b823b05a207fc31d88a6801f003c455801700a601543008661115e3d8401090cd04063db2010c87f001e22ac00b870700a60154300823b0d3a0b2c1fe81d9212e29fa00bc0530471003e3838053001e182c11d88a7059621f402a804718cd003e00780511116438c3838053002e008411c823b059621f4054820f1c7622740b683070a3e144c016430780aa014c5ef416d80aa13ec28184010916228a054c0530472080c32188a680a3003c38380ab0152014c183823900a205b41868389229e2264195887f04061904453405186121c1a007c70700a601440078363063e222c11c816d0613182c3d5416d80a6014418583091769003e323805500a601443d4888b063e11c43d7816d10fe003c3d8873510fa38847d1802c82db438c028805308e20c7c32387071e06155c39888a1116e411463883550a0213fc451816d11391ec63d78647001e198c31c88ae801f0bbc3838055116e31c427d800f091610023d7c70700aa014c3058df08f531c1c02987a90c1608e43d5c8a704060cac43f47a9860e02ac054830d0712198c457805304760b2c31c887c861b014c028830d17ad1c1e45a87471c9a439438347a79e161b0470447a589fe2fda3d1c0431fcd1e8657c879b8c5618c4158911e8f330abc2fe479788f233fa3c8c2e71c251e3e1bf91948c2b0f5407c861487b7114c1ed478d86ae0d2a2fac6f709ea3c4436280bc89831b5c2fa40c79802130205ecfe9217102ee05d8bad017a2e2205dc0c701762e2a3c5ca2109fe284a3c4c74521951e1e363878589521e12251c1df09462352061c1c30a96030a3c2c4a700511e060d081c887b303a47a641938e8a3d3c2d283d90b41064602484631bd9062e2e1824d0c5906260c481910316065c5df41898f0206240c98bae8f032eac5d4477f97fe18b23bec357049e0a223bdc35b03f60c123bcc16308d90d160d3834522f102e605c912a8c07170430147758d9a360a3b9c0350b110c361868bb88ee303f40bd476f894213ca3b6c3831f8a38e22acc739217a1cea1c9c3b10ab10e3e1c9838e8897112c68f88948ecf1d2c2a484850ecb1aa421d80cf0ec51d463a187508bdf17bc8498ec08a4f093c3c944bd8a5e3cfc29384bc8ec710ec67b84348ebf1d7c532864512b91d7e3218641128d1d567c4895d0c722ac23a9c6430c82249a3a7c35f11f11c9e38c87130a3e386a1b6c71306d91c7e37885631e9d1ba611082388d2f0b9c6a2436d859607fc7af86a306be1c4c0ff88bd0d52424c1b644bb8932385c28585a9021e0e5425d468f825e1ee232dc6731bad19462a98e068c971c4c3544629877e023a30fc1ff0596177435190931ebe1aa41b6c0dd06d911660d08290870b1c643898459070917be2f785d68c2718dc4c74117804a007408b45c58dee1712308c6771bad17be6fd820b0bb9171627a8063056611c2139d03d04e50a0e0f781fd005109ce37b8c81029d05ae2858e2c803f007c2f7857506ae0d7c0b583710dee128438c871704e6144c09784f507c20a0a176c6c305ce2182141c12f0dee192c32880ad21e109ce1418273003e17bc2ba85710abe0d5c1af816b06e21bdc250871906b61c4c289861109ea346c35486a31b0e123c0a1811f00da086a141c12f02d509ce00f82ed0b89007e2f785750ae20d5c1af816b06e2128438b871307da14147c68613220610540b2801f04e6187c790827b050601e43179165046d187e0b584a106be0d5c8818dc906e217bc2b88575082a059400f82730e2614141b4861f0c51184e46386131f1918a66848ecf044a0a0c11b427384e6346c27b862e8c27)) (q (ReplayFast.packedGroup 6 0x166c4f38a2501e6172450b85191366245425e8e2d1342269403390a50afd1726369860b0b3617244e1c64312fe026c49840f393ce31944bf85c9142e1b3428c810b1ede2ecc0a3814b078a1af4362849f01e632bc19049b39c5a13342a091371b922d3c0a445cd8b9a37bc3ff87a48f231bdc09783f30a263f0c87d8caf1c3e1e4403190b509ea1d5c1f28403106a461a4d6c53f0e3526a63fc86a8934f146420049a5899a11844d0c49b0a82263e2fc80e50a7524560518ff491c3198435048df86fe0df446e484f891611f4247884e90cb1b343f7886491bb11f424780b491ab435c42b48cf87522fda45bc5350e2a1b1a220c835016a1fe422048ad8e2210d2445c12b063d213e02581af0fe70df405a47d584960a121b9c37306ea02d208ac7f30d41041608a810480e7150c790853500e61e12358c915130119ae0df81488923124435444518e9612142288367116d0f4e38886a2819308a433580c90aea0f4a064c0c90cda234c36082290cd60fa4358902d109e02d4448848f046e01141fe466b8cd60f9c30046959d6a02d22cdc0910dea08a46bc9117059615a60c788dc89a7126c46f43d39122445a04ec1af0169002e286812f131e36442b48cf11a7243ec04e800a812302441e9869487e7141c24c85a918b2380c6e0840b21f60f941f08029113a203c110823a87a7183c18ec60b148d024618e851311a61b0411483e91ec2032454583f32176235433f8091111602d420083ff01ae22b218ec6950c16183c523831d07a6233c18e43d391c2166a18ec6950c16183c1e98a4681e7089411080f300520ecc18e83fe897344441fe43d38dea08a47dd890b222e08e416082830b320b4406b83d30d9a14640a58403097213221e9c6950c1e28d434a860f14521a5430782290faa295450d84970aaa140437a83d30d86004c19283630232333a1e9c6d30dea425c2ff83d30c8e134c6688f0c8b930b5c24b85c8933f08a411c47d58faa25624c7c50d025e43ec0e381bf131e089418f908b191608ea4c7c50d0fe202d41f28400919b071c00545bf8a1a070c87d43f387d21bdc1148fbb11a603242df85bb2176233401483f305560ffc456c045046d15ae2af8f94845b04bc0ef83e90d8226a484b856b045a1fc4868485b8b8218aa082c10500511a5651f869510b5220e28f8745115a1fc444147af8a7e1eba405c3b3021d0b0637a82c08d2b202c34a88cf9f7608a437a851f222e08e4467890b104a0a0c7a6814b0b320b0615482ab0581242e17390b6919f1b3424d8ebf020213220c9c7450325202e4678695101623863c480c78e8a152c28f80c7115a1fc2405c6950b37070c11486f51f76147c0a581490472041c07e812b1052223401483210bfe075415b859b02ba36023a4c15b08d9178616b86d5092e1d2408c814101ee392c3fe8a7b21c2178478647498e9213542f0880a91bf1b347d48d5e8b3708a47dd91170b3608e246ec92f0c7228f22cdcc730552166c66e82d11e8e1dc414146fd8dfa1bfc07c84971c961ff453d880703963c3246bc88d0f0d23561f3867d133d1a5651f86950c6628f2467ca3f10b7183451d4695945e28fc467860d0d2a16ec51d46958c1a28ec37a822911a617fc323869510b5234e1148a5a919f18343ea8a3a91971b0428c86030816051c093817c918708840f8823881970804065485b9486216c51148c186ae233a459c2e1116522de3a584850a9216aa45ac41b0c5522ce2a581c31baa3cd40ca913920a6181a458c35f010215440c046778cea19dc05a48af8cea3bcc22f8dd686530b8c0d681a9012a0ca2185c66302a6354c35f86bb06160d32456c56f22f922ae43f8300914f198c35048a3a2521ce2441c8830169064e0c9873691430b0c16480b48bd30d6c87c82ff040e07d436285e9107922760528c1491331cf40d08da88e7f1bb4339873e8af715ec05a478986fa1e2244ac14b028e06ec09b47d786be1f5a3f1c1ab09f1031e2a587e2801f003c0634893801e3dca43bc00f10ed17d600785f48f0f003c3c34785801e1e120c9c00f032502f600780bc8947003c2514603801e180a25dc00f0975132600784c88ab3003c2ac44bf801e12fa141c00f0505043e007810e8bdf003c2f74727801e1c9a139c00f04e51db6007876c89af003c26b42ed801e0bb21b7c00f06dd0d9e00783669123003c77442bf801e0afa10ec00f0439085e0078216836b003c0da42bb801e0aea08dc00f0235084e00782128433003c10c4067801e019a121c00f048522360078f3c9117003c801429d801e0a72443c00f21e907b600781ec823f003c08f4881801e32b243fc00f1cd121f60078bda8017003c005414f801e053a43dc00f174109d6007827490eb003c6144865801e415a430c00f168121760078dfa90ab003c5424851801e4482427c00f21cd2136007916c908f003c5cb483f801e3d7241ec00f21d920ee0078df28247003c0914583801e160a41ac00f134920ce007906a905f003c83f482d801e411a23bc00f08ed20a6007903c904f003c6844825801e3f32411c00f1f8920860078fc69037003c6d04813801e3b02408c00f1a39203e0078e809003003c73647fb801e3a123fcc00f1a351fde0078de0837b003c0de4757801e1d5a3fac00f184d1fce0078d7e83f3003c0fc40b5801e02d23f8c00f1805) (ReplayFast.packedGroup 6 0x15aa2f1c9830b1f18344bf458d8c6618fc4af45818c6618f4534446f8dee1b2c2da8f5f1b1a09ac4318fab07330ccc43e887f07320b8c3cd4177825e1bdc01686cb02ee08140f98fc30a26052412185f51c0a0f8441482731daa1d5c213c5d5080505de09786f7000200b436586fb00163f0c289823d047205243a682250b32034c3c88df5024205dc0e44333840a07cc01442a58d96010407e882910ba3b52137c82711960ff2048cab90c722582023c0a50166124a000c02d00021d2c2458ce11a620aec04882cf02461bd42378229008e02d210bc105042d011e0988324800300b40918127005a000471d86bb078617740918fbd004a0aec0748047064a08c435291cd07f9011e000802d0576048c01283c31c761aec19180e91b1a011c3ca884f0b1103a62a08f66800300b40918025008e0004074886d0b0109ae36585b5207103a6000802d0246006402382bb024e03f48b78141028e06ec0e088dd010e03a41ac883902b2047c439902481d332bc03189d2811703744f24001805a1f2c4f8802d024600647d582bb0d9603a42da80bd0bc6000427d843d01620a92000c5e3005a0aec09180190d963eac07485b5017a049c012833310121a9411d91cf080204fc3bc83330bc600b40918127101208ec15d80190d963eac07485b5017a009435291cf080204fc0d989f11b1a0ea440581e71186011c045916f04b209ac000838d0dfd09ae3c5800104d625d4322890c84d703e447988ed11ce163447740018002163c213892704d609bc5ce4333805a011c19989390c3b191450743338666178c4f8802d0576048c00c86cb1f5603a42da80bd09de36341d48127008e187442b87ff13c61e2e4ff8645125118760168123024e050407280190b6a011c045861d1d6a1a9431590a308320dca199c0e9101600b409181270282039407b85e313e20aec00c86cb1f5616d405e84ef1b1a0ea40f380470116230c1998a1f096e20143e189ef0dff24743228990866700b42da916f1f5609643168d8d0752187419988568c3b191c391872106c6154c85181b101b2047a2f1c02d02461b2c07485b51b1a202c461916f024e011c235847d11ba27641fb80f701ca40ac0a481b31b0e068437f8d8d07523abc0f3858f8b1e0cce3e087ff096e244419989e08b1f20542c7897b0c3a284a074c80b005a048c09388c313e2011c15d85e314621e2c07481408f1720244c540e9804a0394074878b10b230fc38c853a8f1745bc012878b21461a94354868b0e2227e2518c02d0576048c4f8880b0bc6011c09380250f2a28c40a3814901ca03a46c3853c946300b40918025008e1e548b788dd024e0fdc2eb86c12142213c0d3853c93df0ccc4f745e3824e1bdc634868f094a381411885e31b0e1a92405c02d22de048c093804713e200947d582bb0bba17647af823d21420b3c404880b02821a3c1fb80e50f1630f41b987191bfa27e623491368f170e1c0588ce3083a1c443c549f1805a048c26bc0191f560aec36586f50b661e1a152c43d0802029c20c84d684b7096c1528b1293d7204c42e85d693cf00942c048bb8a2622ea4f2cca7019e42024f1c4b701ee1de24c5c5e30d4926260958375063d24464c486451221244e4c586451225276624783f70296051c44e8d488f17012c64c8538801b00343c54047808e048a26cc4d920f1011e8b485b70d7612048b083bf0806011c48585130462473c35249d382b603d24e1c08319424202465d1110871230e16d883e90b33f5401a45e3913a40fc2f1868a902f2bd4144461d8c3a278a404c8092145202e11e814910130b3c3c044e589ca15fa3f2c48908f202d237ec0a70bc702c40e4459b9b8200a22a7c6f106fe15bc39d409180161722016c091005a166c2a785c88b9b3af420145c989161d2c28f84010806358423386a08a9f002c016c5c9012200b40e5854e8b93024401681cb0b36182c31a8a448a9f1d0c51e86371eda141450243f3989e40e20e5c6f10e86198c0a988df0d4103ce28c8e2d101638da016c02d01e602441f981cb0842024428c85cd140a166c3228637125e28f4165877d049e232c25791110c61072e28c85cd140a191449782cb047a07bc0fe87ef0a9e38b44d08e37072e043a016c0f3145e00b40798a42805b178c07985c914ee270c17186d5142a288c0e5897d0dfa23c4355836300591aae24b85550d55072e24b85550daa3bf41aa80f70fca392c42c87fd0be6201c0e546fd8aaa1bf2355cffb1c8e392407b91d68bc717244e180f30122290c4f2800d142a288c2c6897d0136032c63288c3125e3db43228a3d140a12043c28e090a8610542f0c9150ec5163624b85550daa178416b81b30b1a205440b88371012178c35545c993a6166c2e4809093a702448b78790938703cc2cd8a3a81e7182c2cd80f3149512f63c2853c81e71bfc25e80f28b9b12041de84028b930b8c8b786f707e6144c7e1908b1c26048411088dd0802100c1f283e100860dcc1e882431d6a1f3481f44bd8b36024425e860b0c82190c31a8a0712622914165824f1d8512f6305859b05c61b4c25e8a25146223cc2e48a170c822a1c50345c985c6182c2cd80911386182c7a185cd06c61c4c3218635069624c41278a44897b28c437b812f0a26384c0a4836303661f9c72440f38c16166c52586ff0da602448b787910c16))) (q (q (ReplayFast.packedGroup 6 0xf0c45e4a458296038c0a44a319e9a05024ecc3c511cf14642014087810e276447389f9859607ec58789f199aa08d24ecc8e71fd627624f7c1ad13d706ac39d48e7810e27641af800111ce0b2c00881ff046a2ffc14249cf89fe273a4f2c3f70291278e200840307c60f424ecc08713b2278600883ed0115276604390cf11cf000457d86351f1d12f60b084bc8dff058435885390d8a2f92358c1610a75000e103810d000504b60968be51ec90556377815489b32d4411d4155816a36542be84f2810f1ac42b484e30e86239c37f812302a2006426c8903016a021c0aa44d9890215441df8fe307fa100c26c91108dff1ac43a1856909c6001c0918151004a107442784a90af2057c29e41dd8e86452441d81dc800f12048b083bf1ab2328400346b18d621bfc4ec89e70245276635886ff11ce1b2c24083bf15de45a436186bb0f17100c289878a8d631bfc358811313862be24e9c513202d250608489411f91270e2408392937f25ac1ff49bd99c6119c245851f0801264681f8eb492ff26fc195897e9317058c803477985d61de241fc83f02451bfe37f8af6907f0b8441f46ff91ce15a424086ff22c200f44e1497b894238fc29a8dc900da13c24b1c345034e258671e82fe912b0f141d9882c893f3164085c10b0a322ecc24f889482db04dc0a04113822608040f8816c92830424586411386ba36941828113105905b61ae816c927306bc0d584f082db20b40b682fe923b0ec41f183fc91cf239c48cd0e90ad1113676d8c6d035e11341c082a90475244608885190296051c0cf81c891e70b741aa832f985e23cc1978c3e91e70b741aa8c2f1bce0d2a473c6b1118e2bda36fc0ad041d1ac636f832b0d611b7e00086de91a718d44de461f8902001a2e6cd2b0b9902861ad80a086db2c3c0fd82cb17b9022e165836d117a07fc30f828d0e86022a40bc8170509232e1b682cb03fe2f7457248b3934238b2451c6fb075d22661019030911b142c24c854d0306220e0878e1690b306a42bf483186aa3d8c61f81a71c01209e31c890c8bf314fc2fc47918f0a057c6ef46138e963452265c6cf1c8a0d7408488b32061124636781fb21822c3c2fd82fc87330cac4be40c7911a17fa016c3c30bb90006000802d018e0e162da8f5f1b1a218c7d582050b6a1b2c378838505ce1e1a1c2c5b50d960e6218bc13106450a9605382d0842b0db457240c793e20a9400086f1005a1b2c26587450a9e031c0f982150a3e220c1be83770fe2100c20085d510260ed48e68d972056226482042158e8a153c3788177231a124405a40c78002132c3a2854f13e20a94378802d0d960dc428f916110b208e444186c1044a0ddc18b80c70fe220c43098147080210f42f18215070a0a2a265c0010de200b436584cb040a07cc45182e70f2217543c347918002228c17386f1024e0c8c1bf890b044a00b44f884cb040a07cc3c881ff054a1b2c4138942918747346cb87369147048c01648838de2228c39c822510ff0aac11d47918de21d0c15d89eb024e242c191823111be1aa2265c02d22c20004378837110b21b0411c82250442048c3c8812721420dfc36583771062250c2f184cb01ca03f410a828b0e32442a265c019028203d42658d9d0391216611c82210f221b2c2ed86c7078e1e123e9c3b90bad184e11e85990291178e164823c86e30dc433781770de217645c886c3016a16361bf918a8b0f01e421d4185906a06120c9c8830ada064a1b8c7430d421f4c35142a5805a161c30982a506e2080c2f14371805a00042ee83c7076a20a42c68d67185e36941b8458d854a161c30985e28123163404842a5805a0bb401680010b0e0bbc152480b808e0fe2152c6cb025e3f0c28981491a720a941e383b5029e09cc3fd8835047a461c2ea9038854b144c0978d3902923f0c005819b08060f8406a849322c2202c152837f039102666c88cf106fa0264342458780021d0c3c7858702ee213e48180b48dff0efc0034613805a163e2d988d2892322442484093825e024a0bbc37d0ce2436a000c02d02ee36341e1800082ef1bfc000802d02ee0d8e1e185191ab616dc2eb42ed878603a20dad09b0a6d00060da83630002183401681b51ebe080c176897e800300b40da8f5f040600041768982836b00b446182ed0dfe163c0da8001005a0bb41e383bf109e184c4c0484f8406213a0dac02d117a06d41768981000218e448c41b58406032c70a80ff0369213e70a85d901fe2172413c8270f150bb6176884f06c600b46c685b510c618341df863f0c7a2502427c2ed0dfe18342c0860d005a0fb42c6480b8bae048c09390a08e9303f43a442ed85da00b46c68001077e16d443188099416191449a4363805a36347af82051f5616d436586f504523bfc1ca88290f0d0bb637f817705da00b4000836308ab2014526436388aa0efc23f84b885db000450d8001005a0bb456189630c6e0fb453942ed800205dc53c86ff154200b417689430246049c404886306c64282404c80515361aac55448058c6e282a3e1c7850a691e4636182e71026176a176c001005a1b2c8b083ed077e3eac1768123040a175c09386c10d760c8c1928363044a1e2c41381a701ea03f447b8a291e8628d23c5c3fd22223fe42118d2908711bfe000802d0dea08a47e08eff08ce448c01686f5045245322b5cdbb00da) (ReplayFast.packedGroup 6 0x8ca469c5f10051232e36186bf07c6225c4888400912f0f8c896480b8b821ea43188703073a0e5c405482784b21c0a2fcc41b0bf1201605a87f107ce10023d4c4130c611e567e885368927124c4f1478b8f1618fc31e863b127d1e2e3c5895b0c8a298a3c5c6410c8625123c4c63f0c862ad2392c3e3074240ba12ec25d03c9179e209829a8bcb179c5aa85e516ad03160628cee8e07001431646d985620962342c17d0c59179e2f38b62885710ac3ca465d85c204da2f4c6cf05ba1e1a2d5c6c3074d15ae0598cb889070aac342447791221aa21dcc50d0ad505962a786f10a7e0ee42b185570fb6118c20e87e1004a05921dcc3770e3d0db637885568673153c14f878908ee1ea405a431b8daa1b5c51242cd8de216aa09acfc3025e1bdc171908b186a08842c982431175046e09a811b138102ae055848b0e9626f2042c2cd010a42220bdc2b50e71053623f89d082370c6c0bd814d023604d419c411b86b6046a19cc639123d05ee09a86fb067218e431983af02f6247a19cc63515f50c6e09a863713690536469813586da20fc2b4848306da0d6c08d813506da05341dc865d1479053609a836d09061b640438a3d14661c0c4f485e91432140c18d87010c76289c4218841149a1f2453d85430942296c52883650672053470687248bd304442f44703a1820db2183c53f060d0a8625086ef0541120e24180a106d919765398c8c890704d424143b99dbe0db609a8f8e842f28640a1c49712dd04d610b813514ae050a10cc4110f55050e0a18568841312042014143828604d410b801f06da046e104811b021a03fc10c83b914d1046e104830302361b0c7eb411b84120c0c08d86c30e05157e6e2896086db3e2c1b68216899717c414d43998c86243210bc2171fe604d432e8263083e1bec1958a76842f085c1958826842f19740bdc011119504d60bd8943028604d410b84cb0a1e1d2c29f855f12f614fc6dd855f00da16945648efc842f05ec4a18143026a143c10b91710269085e29f8dbb0abe00d44bd417b826a3e8c4024135982605ec10b8399014218d409a439982221dea0bdc2170f16225c0a1832b1b8205ec2f7839882f705ac0bd863b1305225e76f814318b2085c3c5c6fb1f7e140c4e645ab8e861cea220c8dd0881085e60988970f16085c36c80870e0216ac42149998ff2455405a49958b66272a1e6c6c305c20b7c2ed83b9079a00a2045c0110115264e4cc89930a022652539c6cf06b61dec86081fb059643340ca810d051a0b34042465d8c6a0e622d5c7ff06b6082471882fd060a0ea417082df01ee043401484b707722bc20a1c143107e16ac32e49778c7628a232ec6330cb916ae86785688287050c37d85ab0fab18cc1d745ab8c6a0e642d5878b8c6e43fa2d5d1690d761b0c24088c7077e1b2c4f090ab0f1505ee08080f3004e26840a2c02705960a0c1ab87d4828725dc0e1854b028a04241ae817f1cb6050a0a2c32b12ee1b6404389790df6051424f80f7139a13fc24b87588287147c0a141458a96070c28f81451cb605fc0bd8713090e16942d581ad1d3e006409b497792ee1bec7df81090ef622642b449778656108400686d9010e1bec38088430ffe25dc53986390c6e226453bc65307da2432539c63514e63db24bbc0f702120cac4bb8e4b12f129ce3bd8398842f082410b4a69905a0bf22fecf0910663aca166c0a5059a17f4142436d89220db2402c6331009299e3a18c0c94b71d0c02b457b8afa15ea52bc20322c10f3e153822e80bf017c2f743bb8c7224aa10bc3bb212617741e782168f570b743d544cb98ca132a160c2a705810ca61ba832881730d7c05c45fb8d7217ea4d2c1d31349206e3e9881a8f6315143d847c586ae1f122f8c5430be1215605388548a9f1d142a747d38b6e1f4a3ccc3430f31221e37b888686df12841b7421b8942086a4d2c01b232124664bf8a4883370ec40cd4491923212440088f8c89230d6c24849a1934210740588e3d1349276602183d093af20d40a049b7936e287a4eacc2f1243322c11945a788fe169a488c45d1f95239e1bd83790169169e3a285630b4e116622c8f4e853720b44904299822214640a3814b033e1b3c48880d301aa445c11d89d911ce43444d3911905320a6a1e2c3c5076604143f790c2939f07c4306c223047110b641a8940865b16f41f183b1094e44ba043c42d010d024628f81c30659021e04380910c1a183c51d49cb8dda1e1a490c83d00460eda048c83f012124763898284863b100c4e983d0810f1bec0008087063a0eba2c0c51f08fe160218ec83f010e10b418e48a38762044a13fc27f1ca90c7618e8a3e885b02448748087085a228c04847ab86aa1eac77e48a394c211fc451442d812243a421680870122228e530895906b643343bd82df021a247441e442d810e02443678a6112b20d6c0fd90c1219a1dec36286c305be0b842fd810d00520a2c1f183b1085a0e9a081c2050205024645180910c662602048c32b012116061df8402812324842c088a30c1e1834000809113a924862c088a30c1e0004463863313ad1606451860d124216024e4c9c9139e272a4e4c5030a022722490c087124200444a14921810e2982048c3ed010e0004048860d1241276e376851f0f5d24864ed86391241295607c915a9333140c27f89989147000404388a2948f)) (q (ReplayFast.packedGroup 6 0x24fc83a83a70c5a166406b814107fa3b8c6d8407b807202441ad835d06020b842dd828b047a24fc03d816c812300e41aa83a506b60bec1ae8719047a08e449f822701220b44053839f07d201b448a87da874f41d416843a580720d6c17d82f70c1a0d542dd86cf047a08e4838862d0c6203fc08685f7131a00a21cfc3fd1d2e08f210fc39f0601076e3168c0903b608ca0b9c62302e600162ca8005043e07921cfc6c305be016641380a520ea01641cec77f04690c762dd861117ea18c2161c1251b921e52152d07d0bc10a2e44e876a83b741d4048cfaf05a2035c21f404d8166029c38182d103b608ca01cc04d012200e20b9c1eb00b304b460e8058809b00e402682dd0226433441c808d82ba1514253841b0a75013601c8113011a013414589f9009a0a9421b8172854b0ed41064173811a0a2c526404d854a0ec404682a500720134161831d0822129c6ef81732042055c1ef857e863b3cdc08d838307c2144418e404d807202341528f3702362e7c2888551073a0a6c1cf83df1bbe013429a439d9e6e046c5cf851102e7154420884a71bbe14d41ce815720fa05ca18ecf37071e2fbc20f84c30822112c5f842a580723b7c152831d07c200e414d83df073e272c2bf9020863b0f8c152c31d054a0094013881314c10b0e01c808d05850c7601c831d1c8a0e7636285aa863b02341d28397063a21e419bc3fd08ae3a5c02384d8863b0a9408d8a6e8587225c72242a5811a0a2e2e088b4810b26f40428ab4811b00e4089808d073e00e414d83e105150a6e1ce8112811b00e4046829b054a303434c88a308450a9601c81130072023414d82a505861a0437383b10d02154421a811308ba16f47e542c39146408c08985c103a307443d442a5807202342a886cf0e9a1c6a14dc039011a1044089428b8a8a408429d846910b1097e1b480b3104d07ae05280a70d11023601c8e450d863b7c04688990d8a1b3c35f87a0833717044a2412d85560b42050c0a1056a21fa050c689054a1362046c0391c8a3b7c0898397003a118c050812d07fa38cc004848f128208ec0dd808c825b0e5c2318689008e0ff2050cedf1ec20ff41138e330859014e313825e80731b3c41e803921821eac02980a1025a0e5400a8c0700720b7436787ab025a369c1cf80a100a643040f58f3711e602bc0cd854309ce14d20f5c12d00721eac16e86cf08ce07ac5f28e7d0afd07ae01c87ab025a0e7c050914300a504b602980390f5604b40f5847f07620fe210cc1c7029107ae28f812d8142014c01c87ab004e430416e883d025a066c5f284bc8337150c25385350afe02cc2348f3711e504b6029803903361eaa050c053043200e2029c0390f560b7436780a11c9a014a050c0392182202c01c87ab05ba1b3c029c05307c20e7c392405380a600e43d5802721820b7436781eb08020ffc23e83971a0604b41eb86f904760284448412d985e0b7409691350c02312441841eb80a600e43d5802721820b74367851303d60f5c37c823b131a340c16383fd11e61a7442d41eb8072014c61787ab004a009c86082dd107a04b43008c910462089c46e83d311e62f943d9412d8cc219b447940a187c204b2029c0391fda43043c5403980a6028402990cd0d7e401402981fb10d600e402981fb04c60e0c177851f03d6046c5cf8337219a20f4465829a847f0e741ef836883d7014c8668039107a0b7c2fc40858c7619045384057964e0a1201cc053219e20f402980850536433416f86c30d8a07ec131838305de1d3402b83b10516046c11f8b9f112e0e3c5e98bed16be00e40f5428b87621b0c36285e7074e0f7c1f18368847f1a0467e828505160b0c2188d7d07d60e9a042c05303f6433416f8263070620f4177823f023602145cf831d066f0e3c3408bd316be00c601881eb80ba1d743cf81eb1d1a073c5ec8bff17cd0c7602981fb047e433441e823d0bf62c9a11fc05303f621ac41e805305361dec07b81fb21f2433436182d30d8a106c315823f06d202c4234855f0a7908fe318823f0c56191c33a83e3047a178c1d38e9709260ea44e984fb032a137418e8857066e299431e8ab4866f1374260872314850c763e487ff066e12dc4f941958c761904505405391ca27a43cd86cf032a20f43cd805313d2278c28f848b063a17224f1c9e90f36014c41e851f0916278a4f4c9e914b720f426549e9907e1e2a2fcc29b0f0a00942fc496f85fa145616f83ce80a714540294961847a25bc11c40538222014a3cdc80b0f3520f61008e8a90172abc291851119d6272c19d844f0dfa035421e43cf847a0f3c11c479b93d207c41008a5b13d2080c57c89e9040207c441e879b13d208040f880250b82298c4f481f10f36170420d8961101618ac15888268f3727a410081f10d9e144c41e85c108361e144b086f90f35298e4a28833073a0ffa4b0c5bb0836258252dc5f11079294631886d90c5527a617e82df0d860c1408680ff13d2176411e8239058e41c41179083149b046c3aa49e985be20fc469878a91cb080c826476b8b3208f2215c5370a7a10ac472876a939702bc49f84d89383190c31d8934937b18f431d8a6480f70fa403d800907f926d646e86a092f7047c342496f854e0b42029c05305fd2586318861104b1256e5fd823a928b412c315493f815e028c168405985a20162488c62d1812) (ReplayFast.packedGroup 6 0xc407f8301040205a4342916f17e90c3601880ff060205b46328d1302d20894118830d066e19941b78699087a199409f80d906e63d6408f436f8d5223741ba8f58866f08040f882f6861b0c0401880ff040207c460482fe83374734888819a80630bd40b68301040207c40b48efd18c61c4c018830d063a0026004823a863b352c1e8887d03350c36180823102da318c38981690d523bf40f880310cce096410082db0f0a0bfc46e815f1a8900c60b4816d05b60c041008efd18c61c4c3518bfb00610c2e11886a285230b6c1928ce505210c060b68d990e32385416d8da5185e0bd40b486cf03cb032c07f81e4858712043b1428b82fa0744014425f81960b6c367809f04420a2a0f2c17d04be1af44c7841b083200a411081e504a606d418f812b058506d664c81b485ff00a420d82be85ef05f445a802885eb05a40e5816d823605b40b4811b05ee00143a186630d9e0bd417d871b05fe186c6c586bb0a4a1cda17fc15117e90bd600287d905fe1c6417a42f782d2001408d8c2f0fb20bf438c811b05eb1f742bc857711221d42161c89104650a868388750853335a4631429185b627541904013844208cc49f90771916004c0f2428b82fa02f212fc787044233240f2423f8b5e17b211bc6f511ad089e2348368843f1bd411488f51f2e124463981ab0b7619dc2ff420d882a07c452880cb05b61b3c1868785024e4284704911b0f71076e35e8db72201076637686730b7617fc60481d882f3144c0b9c5730dde197c150871113d60a420b6c355000a05a4185837b06f2198c3a189b482d305a431f8643147d05a649a863b125d04164dd8a3881f719842dd8fde81bf154420a90a706dd025e321893680f7154c32387a680bb0f04201405986960e241a581a706a100e64508236805f1e244b4863b12b9001600282031e26037a002c039000a1c9c01c8719000a0d6c1ae871300b212046ac8dfd059e1d8c231802f012d016601c835d06b6202c526800500721c4c0178059059e0d741ad880b0e3205b41aa807b05f607c410082f517f6041437c80310012352c02e4031859e1a84316868508fa03ec360812501410026004803107f904162898b0d0112072203dc2cf00f60f3c11c80ff021a2ffc4d2868512f6002403583fc805f00e41ae835b000a202c526835b06aa273c01740fb858e204434e88810c5d037e7d583ce8143057c07a4097882a338a03dc5150601017636788aa80b31a8c54184d8806344448e68467004e0e844a28ce2805f1984841907117a1001601c835507060d6c1ae82ef00f604140508e4d0a3e00140a581471b9200c408d8681071e2e7c5af8ba3178a00bc06f805d0eba1ddc07d816902f22e52018c03906aa0d74050851f000a051c6e4871902da041441f807b06b6025c0f8820102e6352c0779102800b00e4050823f1c9a041403d835507060d6c1ae82ef05ee0bec02180ff0106001408d8681071e2e7c5af8bd3172a00c4134826d17ce41dc5f5400580b205f40268369074e00141ce40a1807204141ad835d01420bec0ed821f0295076e01c835506ba0d6c40581050e32028417a820103e20bec106851303b5028601c835506ba0d6c082880b041a01ec04b804301fe05f4050416d8222385c28c814b028e067c2044105907e01ec01c835506b60d743898c5702da147c082823f12c20bec100814b028e06fc6e48805044e08ec5fd812d0c020e541e8830f041908fe28f87190e2622e20b6c0390e26315c1ad816d041b046c4b3416d80720d7414c835506b6083418e883f040205b403d420d807201ec1ad8961047a08e405280a301ae166411190d1041a0c0432e8140841b2454051835d06aa1c6407f8ee70fb505ce43e817d04bd041603d83b3112a0f140f8810482db0e5c20a83d0820b0c04306810480f700e41ad835d00f6393440540a1814218b4604895b047101ee03d803906b608344ac407b80720d541ad828b02e60bec17a81f100f61b3c28f8147047e1be40b685c11ab508fe28f8201025220940be823f07fd05ce145809700720bdc145807b06b60d5438c87130d9e0b0c37c851f01fe043402c85c3009a0da43638ff902e614b41fd862d22fa094c3f842c3807201ec1aa87190e261434302428b80721c641aa828b00f60d7428f814b13a2051c1ff819f1b0e37247718536851700e41ad807b05f608e411e8227127e1fc44e8409182be14da03dc039041a0d6c4ac828b007201ec048835d0d9e025c17a82c30df2052c0a386fd113a35247fc80d507f10b0e03d8091012e08040f8828b00720d6c1ae83550296051c44e812902fa209a145c0390e3201ec048835506b60d74289809703e2080417a81db83b6050410fc89d0b3213620edc6f90d9e05b436082c302f905b641386c7015e446204bc03906b60d5410f409180f6025c048803905f60bdc1ad835501fe043402c80270b8601341f7836907f605cc7858e971221025e01c807b05f6025c00d83ce812f024401c82fb05ee01ec1ad835d06aa1c6436780ff00b2170c026836902e61a140ed8c0904a6128411985990d8e3a5c0a484ed07f5024601c82fb00f60d541ad851301fe043402c80270b8601341b4841507de0cda02cc17d00b101ee01c820d06b625642dd803901220d541ad86cf00f607c410082f502da08ec604862d0f0a025a0b6c5bb17f6)))) (q (q (q (ReplayFast.packedGroup 6 0xbde0028d5e85c30d0c3e742758f9a1ef43da4051819e09d201dc29500760142122c4190069022e045899f0489022e2ee808b1ebe0f1c4f3885d0bb10a9e1e9884e841b20cc3e1411982320832045c02d011502ae843892a81173d7c1538f5f011602aa153c4550c7a18cc504425d871a261a10dc21b19e102ae7af894301560dc412240ab81563d7c122800504ba17642ee90910b6e0ea41e382a709de0b8427d8029047a049c52290a10dfa1fea170c70110861ffc48b890f17ee0f5447642a78d761b04289812f18461a3c45d8273101e08f2055cf5f000a147c05582e1054e052c5228117230e356a170c2451ebe0ee2153c23d04720a9c2cc42df916638b471b839713410b6e2bf907d08d21a9a159c3c7076a160a14fc6630f250a6e31e863f12790a56596803f03490a4e0d480b4826f052c0a3819f026d0a4633b82f684ff09043fc86a484bb3d7c04342459ebe046a11bc53f0a6d087e0518fee841b1b5c202420390ba1e1a100c7e50c9507ee3888f4083e31d0c45341e58ce61e4a0edc74311ba110433786a683a330ac6d741cd848a3f720cdc67b0cf202d20bcc03d04fd05c60b88a5d0c8a252a0b8c63f0c7a24ea0b6c09f1011059657085ac826312043534113929a254427e8954821b10542a191030a721b043948f0a81ff2a7455584fd1511032e18381db0f5d02de43e8d8c813f18fc31e8926803b0ea46c640139b0e0d9a004c29b128e18f44b44005802600241aa82dd000a08a47cb8c6301c63eec1db4005803a001204dca7d0756297a00ec0130dda00241aa87ab107a009c2de85e88013007400480b7002500760028013001215cc250801d1c8a41e4810903105be21f4756401d800a05e4004401798961ce2004c0130012315c61087130e82001416d82291f2e04ec63140098026002400282db043d002600482db002608a4376890b01961b3c00b81f111ad005e4cf80128013002476f800906ba15140898025094e0c3409b80130b7a007436786ed004e1e1c0848897065a050433f867d1fba05c40c2400980261bb400b800903f60d6c866877b0d8a1b0c16f82e1013e20f401485f1047a225c1f185e3047219f468b839f10660c2a004c013089a00244b381d90025005e00986cf002e0b6c37a822918ca032c485809b052207c411b409b86da0ce43398164802f005c00980050dda169a00bc013000a03fc04d87450ce6455c184801704920dba07fc013000a076404dc745053e1bb404d409f8dda3b6c6368669052a17fa04dc5630a7e1f8432782928027004c1c18c43002500c63a183348027004c16e90cd0061013646c8635120d00c60268fed0027004c1ae8031000a359c04d804d80120cda018c01302120024198801314ce0d74018806f148100c610183cd0605004e0e68005002600c441f809f000a1bdc16d86cf1c2a366414887190442066a009c33102620134098803100260734002809b05b60cc407f810d11a6088414886bb04b904c601883310026073400282db18c638540f882010b921c64389830111a61e14098846d063e0cfc6ac403180260734002809b066200c40b68013039a001416d86cf1b321c640f2416d8662004c0e68005013605b470a401386620744009804d84020bec265401383a20734026800505b6026c19885f101fe0434009802883a30734002809b001238541018336809b0cc40e680050136083407f810d02fa0acc0e88825051608cc02684f71e1508360e6800501360cc470a81f1082a294435d820c839b0cc41d0874300b607321e9c6f10b190f3e331914e839b0e841988009039a295c3aa43c58af2057c80e43a187420cc41ad8a5a874b15240c943a1907e0024017439da03210f21c0c2b703690cc61c08331070743f400241319b9204c43ca42b38442089441341dd856607721c0cc430663002441f83308327147c0c9437588c61cda198ca410c822832117c6310c5619ec5fa417b845e0cc40bd43738c1229221b7c56f07010cde04b8a4085fb06a439d429b8c8a18fc538400980120d6c0fd82fd0d8a026c08d8005066e196c37686730e0e173c7e788af053608f41648d170af21cfc76c89630e2214da19bc00901360d6c0fd896e863b00a412180e309e50c362bc905880772cb401d81a48617263c2bc87110e76258c29e4009907e05a400484910ab6001437a82291af10a66240876484bb3ecc12e421b8a9e20ea004c0090ad1044624c850b02220a6204fc1f10d9e387c04f812f044a32bc0a083f304350c061128231061631bc32542f588c61f6a10dc6f705b61b3c0658e1f025e426c05e824300520e8427c419b9daa21bc10d416d890208040f882db18c6192c6fe82cf04620a2c08f813108e20c7c19f80f48013002417a816d060208040b4803106aa1eac2f38f370cca0c344c4889103350c36118819b890235641d888ac806308040f880310336318c1458127121642b418f86bb22e6069c72b825f823e18b2018c20103e208c4018819b81fe0a2a018cc630e263562004c16d05ea00c4180820103e2002408887ef0a320a62018c2db1c3e027c097825f044a009407f84a501ea1eac64c4009860205b41008169006203fc18680090f5626240cd8665112208ea0cdc17d13121a143158255082e1a52004c30d060208040f882f502d20c7419b819b00121a641fe433782da) (ReplayFast.packedGroup 6 0x147c23f81c108a2100402e90ef07ce031c0ea81b90d0d07a654381ba83833e644e89117091a0b0416841bb80c61d4a0cac69f0875061623486a480c7001403180658dea08a44858fbb0506267a031c0630016018c7d18063032a152428f847f00ca05341ce843d076206ec11c8221030a30b20ddc19500c611fc28f839d0a9205341d88283030b049c89b814682ab0e7421e8e770801021e07e818480c706ec03181bb0002171c0e0808703d2055418a82cb0dee144c770868f1f8608f42828481167e045c1ec8f4d03fa1c4435288291c0e074407290390c46068c6ab4155810e06ec0e0823f000206ec2e381c1010e05540fe841f025e144c770868f1f8608cc1398689042d055604381bb0382055411fc5131dc21a3c1198211047905560dd808703d2070400081fd083e04bc13185131dc23f0c1398b67022e0f643b4814f173201e40aa41e9810e06ec0e0812f003e1bdc27d8ee10d1e3f0c119889d022e0884108823d03fa3d340a7831d035e1d5c05a87f7051207a418a89b90d4a2644312902a83d3171c0dd81c11f86045c37b84fb010e3b8411982210d1e084411e81fd063a04bc0a7889d0002107c0f48d6d042d084625f8210842f088408b86f704c607f47a6823115a2053c414831d195e1d5c70783f3164a2cec5a1829708920c22108c7fb216907a618a81ba810f171c0dd81c1025e1bdc00080e903ce07bc0fe81e9032a08440438701108620743ff864104c20ea4289868f1f86100c13981170eae0c72108c2cb0dee1e3c0bb874322ce21ea0f4c12f0dee13ec3478fc304e6045c4ec831d0eae100a0e0cd7b01d207bc1aa41bb80020c9c00681bb06be0bcc0f48081042207044e38635144e085c5194211859600343a889c71092210440f8a7b047d07a60f4852083b7076c1bf8579059907a600082f305961d44193800d138e212440f831b037645bc11d82110c82281c2d785ed0c8e1a9423e88dd106a04ac0a080f703d10bce0dd835f064e003418d80010e020654040863b077106ee193800d063600041e683d506160bcc4e381bb108618d42e885cb13020e9450c430b879a0b2c193800101d20c2c0fe81770e861aa446e88df02560f4c16682e70eae22121eac3cd05960c9c00680010ea2271c4248841103e29ec185823f85961d4418d8481047a08ec35281ef03fa0844323823f14961c842a987851c110c2e320830a879b0c9c006831b00021c0442187ff07990c9e2108a87064e03a2032c07f078201920a1c1430e0109862e986ad0b5e12c452c40878da61b5404341c18fd609820ddc7010c6a210c51387ff17ee286209ac37f1115018e7e1868f020e05bc0dd81c10a2604bc13986f7026a02d469c88bb070e018a139c27307c217121dcca351436050c51443a58ffe1f0440e85d3117e0bc4256883686870ee48458921206508ce34783b920661fec119406780ce089437883a480cf153c3a286f108fe152428f890b090e05342d081c7076215b4141834300ce1fdc61243cd8c76260c47b8a2914aa286a1dcc6f7000a3f0c4858f4c862f02d41bf8316876f00640ad80fd1fb90e860698876873f104c1d88422865716ec8418661226a0cac5de840f10690cae1ac855106550dd62a8807d11110d961248ec280ef3094315863100ee224a196c15906a10a06360817d02b6440a113c2270c5504360868359057e1b04140410d8aa20d640868aff057d0cae19583650659088e1118f80821b0574086436f8a8a41e43d9436582b203f40bf43358aee42fa198c06706e90cb679b862d04ae00a2195c1071e610afe20a90148503154420a8f0b2296057437f87ba810f1904535407b800a01ec043860b0c1e0cc437d83af0502246203dc2bf0df6001403d42bf800a0cd437d8005057e01ee196807b04f60cc4179c7430a0909ee37d8005072101ee0028331023601ec1b8839e80f7001403d86fb065901ee198811b074209ec20a86fb000a3efc179832b12e20d9403d84fb0a0622cc4e642f38df6046c1988005074209ec7df82f3139a046c13d871d06dd0bce2818ed110861f043ff896d1362238c07c83d505ae174417943a1800a0e7e15f833586560e6215fc643123d01ee638807b10a50a062dd86611e15097651c8a1f04ba392c5164059849e016213dc4850e96152420a8335188e10ec01f8079050209ec353830f057e057c08f438d80fe0a3219ac543082a0cd435b86b50a6a377c78581a90cce047c1c1c7e50b0d0dc620a80490f8a1b0413a436f882a126c6bd83bd0b12440c0d484e4864f07bc07940e9811603a41938a0486b708846344327811603a4193863d10d628fa193c08b01d2191449741e99402283c80f89fe81d3001407483310c82267c1ad800111d2280c4ba8a01140e140476b88430ffe29544ff85190a1208f41658bd503d2249a074c3310a260c9c19880e90c820cc44cf89fb0d1e06cc289812f0dee0d6c00089ff1406140c3f3884486b71904198835b133e1724284430b91d227fc4ba8a010616283a1adc00b06610d562a084ba86870df41128eef055608ca19fc54f0de2066c39b8eef0ada1fca19bc6cd0936136c07943318df600143208652865b18ec1d7431f919225e210ec32b139103a610e80e8861703e480f43098d2625ca181c0190f210c062e087a8830712740c142fb8dba1aaa10ec21d0b51)) (q (ReplayFast.packedGroup 6 0x285407b81b30daa140c3ac8845092a1942033c02d001a019c09781ff0246144c2f1823d016e428a064c5a907c2043a033c00b14821444006c02d00ce3e8c064802d001a02f60ff80bc801b0324000802d00ce0b2c0058a23145e003450280e90016019c5218637039628f2074c5011f7215543238c4508d61a92064c0c900ce1f2c01640c980ce390409540bda2c2022a033c02d00ce07fc87e83ed10da022c53740b7948a051c0d080fd0391019e0058a3f00ce002c04fc63d1409019e016800b21fa0034511814d07520ef40338a431482000450a87a509fe223a006c02d00ca002c04f835f01023ff45118a3b145e1b8409a8001001a050c50a409f805a019487e800b150e288c51d86e114820004478800d142a125c3ac80f912f9024e24b818d0aaa0462016c0bd025e00b4287818f0432027c05b821b0125018e0c7809f025e143c10c822d01261d1403140bd805a02dc28f85c9222e07bc8b782cf100902de0b6802d0016160414b40ab8e961b2c39389ac813f151c25d402d8016027c055802d0dee28bc2c7818f025e1a3c28981e90d960aec05b8e1d064a1bf405e82430422308c4c88eb50e52459a016c0ab013e002c51782bb22de00b43a184e3054d00b6110809f001628bc0168a13001a28840558001138e210c3ff8123024e135c00c916f22b62fdc22380f707521a5c0a08d8d033a3bac1378af6815703a436581df044203a404f802d01920004055800d146a03fc0aa8701108229ec30b863f0536255c1b5816881d3027c0058a2e813f027c074874302ee1bc4119809f01d2072c2b440e9853a027c055c38501fd027e074809f1f5602ac2c780b7026502ae0748221000202ac51682bb024600b40938501138e210c3ff874904b902ae11080e9013e1a3409184d700020d8c0068127022206340c18d8d077e02aa0c6c6d30aaa407c5fc884482231b4c5088929142e226c44f85551f7219144228c450caa195c0c6409f813e03a423780fe813f08840748001005a00344e388430ffe027c07f8a291436233c6c6409f81fe0dac04f40c98d961bd47dd88c71e0208a42d980c9011503a6110829d059a063c09781110a2607a436f823f01d10b36005800114861a344548a23114a14042aa89c710962064521885315220a8c369892f108a162c883864503190a760058297947e18fc497418d831a3402099c123132200640128133029e090e34781e90f0108ce15d89030246138c18b4221a1fa04d411089370c72293a112c64514e908866c683bf126e191450641df8dee1a3c0c7812f0a263f0c0f4889d0b3208f410285f504860f8470384c91b0e109c81c41038b62293a064c1df06420ccc0778d70805b0d8c0168fbb020616cc0f98864816f3eac36585b5019202da0a9c7430d961bc43318153053e1cdc70583770a5a446a0edcfab21561f4c01440b79f563d7c13580b720c507062da870283070eec513405398161894029905082ab1b5c36a8a8e826b43f4095c00b148104862da8f0a81ff3fcc49940c985c602f62eb85d9008a02f2063c20f21de3e9a056c7e5087d026e20d822706dd025e48480f9151101be1e0807d1d9d01761b98a528017025c0c185c70136017400585c90e8a1bc428f81ef02aa1fc423d848d06fa089419f8eef090608ea02ec5c70306025c04d851d00ba024c2e4806e812716fc049409b800a01944cf81c11a8e0ce4063409785ca060c00285c722de025c097818f01923f0c347851303d2045c37e8233042208f405683d90dbe0a740a781a30026361c3968387052e1a941b8868a812f0b948b78183000a025c3a1809b05961aa411e88dd11be04ac1e982cd03b60b9c0d18a3081370b9404b87430de208842408d59229e0b3c41d813507a60484604806b07fa0ec41e08828812f0b948b78e410306001402e80970596019450e82f1133a2a4c7a480ff07520c2404d40ff954e16bc54984970c6a19045558a5f09021a9407f8eb705ae0dc44fb42f185e20ea41d58a0d061314142408711097210d2178c2cb047a079c00286350c82283424086a50c8e03fc178899b05e626ba178c64706120bc207fc4fb01fe199421e430985e62a7418482d706e227d2184c61511fa105475942f391aa17ca178caa3157e2b1424b84fd1e9216bc3328eb705a60b5c4fe824f0efa2d2403c80b4812f01741728e41012d08d61658229110e07f411a42e5a1fa18ec02e8a528583125c3708eb6852f100c4e989d884e72674753899683df04ac33540a996a62e345e48bcb01522f320c1c18301e607bc37442619d4a015a0a2c1450051060e1108519077a35ec0c183371ab508ae28d8c20844301742e3878b1c821d7a0efc2291f2d06ee020820e82d3257c4a986db129d026609781df094608ac2384063867e026202ec0050376171c03181690222088402e854919a6024e097850f04321a3c0df8343044a02d42b383e501250176031822102d2063c0dd85c702221a3c28986fd046608444e08481047a0174107422182d2085e0c781e9825e1bdc7e1851301fa041c014824307c213d20c7c2e506b504466bd8c5902221bdc26980e882d300140f48063000205a40c785c91381063e1cc831b001a1c0442187ff0c8624a449689311256392c2d7849705e220da0b4c0630dea08a42e381691af2063a063d11705821bd4114890b133e) (ReplayFast.packedGroup 6 0x16c38d86ff0006026412382790265026616586b906ae0a243c680790fea04c202dc357015a1c3c00c854300b61bfc06c87f9050a01fc04c816313860a0a06cc0190a8611e405987430e1e016c03f83570dfe00041c4839310e902b600c85430e1e016c03f809902c60d5c37f824b048e00a43f2839281330d5c6ef86c5080e1e1200cc00306ae150c298840d003202b404c871a815b0d5c35c82cb17ca3bd41a8880100f212240c4409985960064208828306ae0a3448e807f049600a200cc415000614b4208840d0a62150c1ab802300320bac4308be506a220043fc824700f2122414680ad1ab203643a582eb17ca006401188610e1e1d0c3b69027105e1bdc2ea809903a1000e00185430a6a129c35b805b00fe217c0a2405b8a860d5c37f8f21032a04443f240038a86217c1b88357006a1034208805b000605843fc818d040e0e320c6c87500520d1c0fa891c83130d5c144828d087e092c43e40038a860dc401a82dd0822217c1ab83510496000c01441878dba125c25a41758cee05d20c1c23b044608f2024c5b5009207dc1058b31083600a2095c6fb01bf00041d7407d825610547908eb301be01f40be828b04a600aa0bcc8dd135105de0de816d8ac6155c15b8f4e82d30294155887082bf11a439a906682ab0d1c659414f839e061a0a6c01905d6383c0414041808230ba0a1c99304e504d617c8f4c82671f94790412f800200144e6412b82b612a48814127821a20e2092c891040100363e9855101020d7c00680fd20f5047683a8816823300045594111848e0a22082c1eb09ee205a077c16305fd03b600089cc81d7000457d40db80020c7c515409188b60272047ce6f004e473a044c2270a69014e2da8f77049e023c0158294809f2404029804f0d4a118c76e841d0bb2198404481d300021922044c23b009f022402785311202024483c83328143082c0fb802881230b2c044804f0a562404050809102be0cca048cdc91c7a0244365800506c20af475a8ba681430224027852b0a62240442f83328113014c2ec8edd12023d7c20e8dfd160616e402785330a62022c7af80a70bba0f1c82d8861194e336c67d404f81421764050890101121c4c38c804f01d5028648086c10b6a3f540fd842a8113014c06d869b1202118c20e88e122761b2c15e85291c9e024402786470bae011441083a903ce02f400288630666224409290a30112249430e864513bd02260d880a10e0a144c3b780890da203dc1c88fbf139a1c8c42b87c10ffe1abc13b8984814310f427d8523027e028416980ed07223efc4e682f30c2a244a076c8ed11d623ec17988ee81b7240402986a101b61c4423080eb8a6e12a419940db883a16d46c6862d008a20845fd404f800a014c3508edd0bae14c42968525009e0f7413e8473072e0d9c2eb8045015209f40bc83330ee20d82054c82306a50246029874b0d521a8467084631dba175c2ec80450a7e02a404883671a8102a629f85310742181a048c23703e61e12029c00110ce36341fb83f100a602446fc88670b6a3d7c6c68397008a024407580a907ee036c071833281b736347af80450b6a036a075c21303d9036e06d88230181036e36586c701de04da060c1d701d902a64338d8d07ee0244029848f0b6a38ec05440bb97f61a8a054cd8d1ebe051c02283970b6a1b2c81581f9005213248c381d50a6640d412f4091891e219c2da8d8d1ebe115c02980bd0d7a02440f983f11e561af41fb887d015214dc388917711ba04942788ceb0df102a60af80eb11ba13c48bb87470df1024611881d30c9221f475590830e2202442c94053822221446c685311ebe01141cb83a90b6a14b42a9846b017a1b2c1f883f71c76122c24788dd20fa047c12f82ad04a63b2c12a8c61105e21f402985cd039202a427590288153036c2618bf3031242b407b80a9124a26dc0828c55136e04145c98503044902a60548beb16be2eec5a3855c815302a405d811d0f0630c43f4876101822d645ae85e507b503060608cee81772d345db8bb1017645fa088cd8d034606b44f240bd8e8602f46a986630d421a8c2bc8850817b240420e8fd508c6335a04fc1d5090202f404f83c1007a10e421f847310e502f624080bc81ff0754029848106ea027c05ed1690b6a096a029c053013e010401e87b117f6302411d40538d96014c3a59037016d014e0ea80bd1b1a204c02980ff177a0acc46e81af20f103fe0ea80bd1b1a204c05b87110e260eda029c0bd1b1a075407f82b317f6014c35240ff817a07546c688131cae2f0c07f85451b1a204c02285b50d961c6c0e682bd2056044405181a1201104466798319047503fe350871101fa0732074c0011c710336000811a8193000448c40bd907241b205bc1d504b22fec8ba906c813f0754002820e80ef0d642a28415057e452c37f86b70d82164403b406789ce138461540659b4e230a031c597169e08da000c005000100b68c78a2a801b424c014820b1035002e54380f30936006c6158260800300b40008fa30016085c006400b805a000400581ff1ebe2782005c02d00020b2c00686f7025e063c11a85131f861a3c11e80c9022e07f47a6814f063a02dc0d08013120a3ad40668d3f0efa0fca000c00d00c600b403380bd0016000404f8a3e800300340c78067000200b4005888d00ca3f0c3478a3b145e))) (q (q (ReplayFast.packedGroup 6 0x364070809301b6144c104863b02550386000807b000a033c37d80ed00fa0eac06c83a902360124281809f0c86182c30780c901be3ab4070832b01b6020449282fa80fb001437d8001019e03b40248503013e1b4c08d861700f6059c03e860b0c1e032406f80fb01b6125c2aa82fb17ee0bcc62982a30ffa1ffc2298659100e205441584d50c42162c3ce819718fd01f600286fb0002033c07680490a06027c08d807b0c823b4404980d91086036c3ff84b70c7603dc06f8111090201f2067c001084201ea036c0050df6182c30780e90ab6037a02bc0eb019e268a01cc50714d9002e0058f6a803f01ec075400b8a8200e41d98499081631642838d7b0002007c366806d1e4e220c126818b00ae199c15e800b03ae0a2402984af09ce26ca036ce170d9a007c01c871b076612642058c590a0e00043018883031601b4395887502e501b601c8c591af6007c366824d031618c420c800b0de6041201cc03907661264205887518b2141c08f40399af6141c222803880cf00a44119150807331642838d7b000200e449c806700da15ac099406d8766141c01c893900ce01b42838939076631646bd8001021e092c809900f0c9901b624c840b18b235ec000801f00ae33343cc82af0716092c846802880cf05ac1d98101050500e601c8d7b00da0ecc36680f500ce133a07ac4990816166a01cc0011af631641f2813102660ecc24c840b003e208c01c810f005204a407a815500ad00e61f28d7b00da1b342678b8f007104ce63a8e51194e200414341319af601b40d78588824f1d0c35441258ff6156208ec5b50c5a07040f5811c823f126c38482de82233894093410d80020c7a077c461048903a6000897e81cf00041c840d9800243fa067c0011621032e073813480ef01dc08640bb8a860cd204fc00104f502660118302810729b422740798d962652039c35f1331018e0ff800d0115004e0098f5e80b316c4160405386ae0162024c0011f7d01161bb82e3189a14bc7db40418092014a01fc9db007e147c183403f8ac61d1429f803f008207140b791010a721af40b6833102ed010629f8563007e44dc3a28041008a116406586bd00c5011629f85630e8a137c02286bd0dde14d4880911100e61684893884706f21cf40cd89be80e704fc01f4045807e04fc3d740418e3e0db42b187450c32153c29f81c305ea233201fc0010ac61d1429f803f1e9e1cf46c886bd0a6a4404888819d038e066c020859f137d01063a285630a7e34b201fc53f007e0adc3988192807f33c42ab86bd2202396c29f8563007e167c0a3403f8e8a34b200cd06f0bb100560008652802702ec3c94007a0e63aaa001c003000e1c4c0208013002a006400d82e3187a00fc2988034807f150c01f8d4c802700fc00180070e96049c2a187430e26105400987970dfe12841524019800e000c389804503b61d1c5264015808200fc00180070e96049c00c8014808300fc00180070e96049c2a180010082005420a87430e263e6c16e8083014a0cba020c0070e260104713403f8006001c3a581270a861d0c389870f00f2105489a80e90026095c0398255199600fc46287630f0a245413a910310c20d241cd8ed509b101e62a180070e2601e400280030e96049c022874303b612047908763019e1a940c1903e80f300141e0801880e7150c0038713082a03a437f843b04aa1f92022c02313150066003874b0e861c4c3878003006a10342088531003212842ba8415082214c44118ea30dee38e200cc04b1041004e2a180070e26105407487a70dfe095c34c8073023d001e0018013000e150c093815d06b201dc00c40078026000c003809f01d1006638d86b9187d001e00c80ef0a5a004c00185430132001c298840d0222036438d807905ee00f4022861e8223075447f40ef8006150c14c40198006150c04c80350531004e001854300261b2c3e885d90bba42ac36086c30d7616e447f820302c6217c6ef8353081a25ac0d784768027006400980e9882a0c3c0dc862f01de0584333811f0fca1f1a009c0190006150c00980e90222054426f87e50ec904460098003003203a43b3854302220b3c16387630fca11e40b081250a72355402541118032150c00986a30d5204440928c1d0fc904960b08f190d61044624485430fea0adc29c81610fc903a60ae80d921a502a64488d5880f300d435f8353035e2244074815f0d45004e2a18019013200d429880d90e361edc208840d00f2004c07481af035a0d4c05482eb02220f2c8c381408223120435083fd00d608e2074c1251122458a06cc7170d720d4203cc543013200d4206871b00f2103434840798af2016e0a881248033006420a854300f2016a056cbe501d102663678f0680f30d04298871b0d9e00d202dc0030032105447f825103c60784208840d0a86016c296809900f215944488612813315e43f286a10e6a1cbc1a687170d8d01e60018019082a150c208805b0a5a23fc0f181e1189210342408ce312921e540258be5035a1c5c8ac8ea502361b9c3aa405b885600d435b8f068033457c2a1800300321edc16180190a861c6c06784890c9500668af86b70a8614d4358801908f2122440888930d45006635b90150006150c3b180cf1ab1000e2a183570006006437f805b05960264146828500f2091c44987e50d4d026600c854306ae) (ReplayFast.packedGroup 6 0x16e36486cf01b50126046808509020fdc037403787ea3cba012cadb0e2a1c3c36486cf01262b6401284c3006e2b2c09c8acf0b4a16140244025811a024c0008adb0e2a1acc38780251596038c6ba91cb22fa1cec02d4025810a024c56c847d000200bc38780f7006e052c09b84c501aa067c0128ad7016a458c1f7409380021c5436587170d921b34367813b027a2b2c02b85131cb605fc03d8b4a811b021401789b8810b1b2c3648084811700bc0568ae915c60994573407980ba2cba037cad500bb1b2c36486cd0d9e015c07683ab002900be38a86b7005e017422f84650a69017602e80cd00de00ba02ec02f00ba01be03786b5101901be35a86b30d721adc20c88b680bb00bc359870f00de118c23084570d423e8439b805d011501be01780a701661b2403c885508b611a41688fa104c6292402e8fa115ba2cec5a18b39166e03142f5875b163a1eb4118806f1632053c590405d8d961b2402e8a4080f31c5435b853480bb1b2402e4063910214d2017c6b50d661ae401785a30a3e2134031808d127e36ac1d38d1700f10236017851f0e2a1c3c0464063805e147c42685a30e2a1c3c031808d914206fc821917c80c71ad435986b90e2e1c3c364893f05a236ac09683a71a2e20440b4808c80b71b243678096805f1b2436586cf00c61b2402d889111421b2c017405b8002016c359870f01261094054c6cb0d721c5c36486cd0d9e02a406d805701da039c27e806d05f62e7c0b0834c81531b243678048812f012436486cf01b615540734093835e1c5435b81a70a6d0236190834b0e722e7c1c78b2881171b24340838f1685016e364805b0d96021636780570c76037a03cc321023500c6289803111b9018e036805680b7144c01888db112100c64d59094803f0d5c049401d858a0d9200bc0cd002e007c37d803f019e0014018804901da037c064850311a2007442187ff0a06033c00286fb01be18f45fb801506260432018c031019a07947898ecd03aa0f1c40981ff00f1007e0028001003d005e000811b002e00fc036800506d603aa00bc0550002046c00b806300b60d6462080310d9616d4102808d10461e1a031c03f00da001404580ea80b7005c0ac81230061005e002803f00da03ac000811b0b6a018c00b8415045e18a200bc0550002018c08d85b50d961514045822f0836106419981f3040a056c81580c11fba1c4c02d86d9002d016e08d87930cf6275a018c03f00da00c202ac03f001100b62a58c0e8027001406c40098026002401680050c7a0362016c00900da1bc408d86e5000a00b4018c00501d500b606780de80271bc400480ff0235002637286bb001203fc009802d0c6645a4558402d8c76004e372800501da002400986bd0a8603fc05d86e50dda292435985b102022b040ed8031078a016a009c0fb00261af400480ff017600b437286ef00aa2a7456084970dc61d0c40184b3012e0c34054405581f6004c16a800901fe1b9401686ef0da21aec35986350c72021454f804d1fee0152042c2d50062021424b80550dc60ea440185d709661d5407c874e810b2a5c431895080130024009c6e50de22712004c10f0012042c37286ed14921aec04285d700260ea408180b6810b1b940428164816f125c07d82d5005a1b4475b408580121d0c37686f10d76198c30d862b17fe106475a8751059620442bc8d5311ce02dc11c40098dca0024042410f8dca04ba004c10f0dca21b4004410f8dca29ba085c6ef0dca041600280da820316bc2d88ab08027218c00940ff8d761af4785872f1c1103ee00286e5130903761658750819f198c0098527019d00b6372802d0dde1b9400281430de20872016c6ef005a1b9451b40c1800a030482740d18e7611a439c40738342403a01ac215059607fc4f8401181f60d5c068803517ca004445e8215059607fc123828d00e6061407f407388b601cc06e40ff86ae09fa07dc2eb0bdd00d601a886281c3217c1064035806a1b0c77a81630bdd00d606881190d8200d407080f58e2214d2070c5b301a20d5c361824115a503461ab874310c61b0c35d844301c21cec1bd88e70ff2049c068886881c30d5c070874317ca05e2077c7430d461ce408a873680f30764175807881d303bc50d800501da148c38586bb01d218ec50a40e981de03a4431817081df10dc09740bd8afa1f8c8a4405992a201644b2409b88861d0c05a883b0d460aa439c409183520d4a021c7430d3a035c39c873705520242009c0131b1a0f240a9829f21b202f472c82af0a82133404d8d84802716d42eb8663000a4364480829f0e8603d407d80431ebe03fc19983d915a2004c3a880e3220603bc44881490342013a07dd0d91202198c86c85b50e863d7c2eb86a100261d44199842908ae1de444881ab009d03d62da85d707ee07c2074c3bf0bae1aec38540e18e8619c416286a2819f1d0c3318012815b02b4134826d163d02b658a8267162d027e22d829281371b2c793829f21b20cf405e4093849e0dc408e407d82c602b203bc15b02fa055c0138291013501be0008bfe80db1bec000811b00fa001403680db0c820c4c06c406d80fa001437d8049000201b408d807b09861b5c280870110861ffc08580ed17ee19041d480d900de01dc20a8ecf0502408c117823d079e1efa03ec0cf0df6001407680490a06027c03e83a90756)) (q (ReplayFast.packedGroup 6 0x152c0c08019001a009416e8020804b003400c8c3504f23694010c06f00ed00662a2806b002a1d32006c00d004a0d640ae854500420f743a685650ac21674147818100ea02d4123801906a2217436282e90a7620cc2eb40278aea15c405a400d9eee00341ac815d0a8a0f74010872d069a1b14361853b2212175a010c54502ba0d647bd90790a6e1b041d1806701421e8c2ed401b8092008200cc35900bd00268008082800700640018743006a02fa001c01b000600fc28c80088037000c01f8009006a1bbc0f880050ab60e743b940038e8600d422186a9024a1d0c01a86a9059e156c02180030d8a00ac17582e9007e07c441c8239003605044f7809a803700140dd8fb51e99000e01a81f10006096c3a184430d520b3c448804506f60242001cfab1fb6010c2ad84d91fb600d42ad8743059e01142bd80650006009c00d83fd134e0f42022c7430e6e1cec1bd883a808700d40f887430de20ddc30c8eef01a20ca402288910c9500d600080350ab61d0c03f80431fb605ec174804b06f60bf404a404b8ab61a0c5c8809a808700d403f855b0d7e1d0c0a8868311ba0dec04a81a90e7a1a7411e403580960d5c01a837b00aa016c34e804319ae1afc5f2405b8e860d5c3ba837b0fda001400886a300b62a54044405b8e5e145c0444055806a0dec3a180550849012e01a805b00961c643a184de80971d4405787431efa012a02dc03506f6028c057869d01de335c35f809f06a6016c6f3823880b700d41bd869d19ae03bc35f8be50e32028c057809f06a600fc0048fb50d7a001412b80c70471012e1bd80af18a206a4034403591ba0b1c7ed803f001219c41bc82b904a203ca015c04b02f500666218035003e023c01586bb003100ae30d82a10cc618ac20c861b0e86094c0158d530af2213a015c61b04a6198c315802b0e6614b402d402b807e00ac00485410fb9023e01a80dd003d00d601a863900b902360028076806b185c01a808c80ff156c5ff87430c361aec2e1817a80772bd401d400f806601fc2178029001e03940a64015800a000c04780410029017e175832c802b0054016402580be0092047c005003e0044046c6350059004e00986ea8117004c524408980260592042c0130ebd01f6009874e809b004c026407b802627b203cc01314a501de009898480db004c4e2405d802624da02bc0131559013e00989dc8063004c47c401f8026293a00cc66301dd005e3e5801e800f16ec00c8ecd226a0e5c789908303aa00a433080cf0a4e092413880070d4a115c2148031009d004e00080170df600b408d836b0026191400280770002046c00b86fb10da00b200bc079000201b408d807b002e1d141af80571c8a042402e830480af000403d806d0df6015a007c54d001d01262a8835f0fae02e4024824d01fa041c2fe40798c86001403bc90d000237fa00ac641002901762a581c3174a030c103835d00ba01dc416406f805a0bbc02bc1c30a9618ec80580de805b001402b4023820a01e42ef810500de288c2918c19004600b4513406f80de25da03ccaaf144901be21b8104805b041421b86331451005e00b802c808b005c022406b802e303a032c01700c9017600b8e1880b7005c88f4059802e3042025c01718d5012600b869e806f005c38d402f800a0052015c6631d41008e09180171b1a0f0c0158055076a1c442da80191ebe008c25487870576208c07886490a6e1ca4017402b9b1a0ed438985b500323d7c015862d03aa00dc4308bfb00920ab411d40498b6a18b47af886d17e900de7af85b5005618b40ea80190f0a1c4415781b51b1a0ed47af85b5005618b40ea88130032208c38881d501c21c4c03e40318b6a00643c287130e22363405581b501c2058c4118be51c7209ac2bf402b8e2216d400c8d8d00563eac0918785006e02ac332803101c20e0201bcaed011100ae6c683b500561c4c2da80191ebe00dc02786671ade0754430886d04b100de6c683b50e2616d400c8fab10c621844139075150500c6686826b009500ae38885b500323d7c3e98415024200ac15881d50f0a00a48818e090132058c2348729112629441c18368805f256c31640259eee004200bc017005e08ea00bc6cd010a02342458481005e1b2c35a86b30e2e1c3c36486cf0002009400b80310ab605ec5ff8a490036074c30d82851c66022c491894d128e257448d811305aa0eac02c4031804a0214046848f00621acc38786b7017a077446e402580020214046848f004a116c018802f0d661c3c35b80370a2613d40d690af016900de042848b004a116c83e804b015100c6017823b004a1194042802f0e1e1aa424786a3006e00c435986b9056a23740358323180900de15b809c8063009427481ad010a00bc359870f091e122c04d82da804b0094000808d010a00bc387848f091608f4351823b21ee06dc15a8edb11ba00c40544025811a1acc35b8025006e13ca012c08d010a00940248b3d09020fdc03c4049804a02340428049166a0fc402d8b2e80931b3c364806e804b023404286c90d9e0094024805d160e01be58580da80bb0fc4582805b89020172024c025011a0214584848107ee01745824025804a0234042802f0e1e066402d84c709a200040248b231666354458d808f0d45012624083f507ee017459540258d661adc56d8025159a012456c84f3098e) (q (ReplayFast.packedGroup 5 0x74003821f014602bc00484ab0036004c0008003000a052c5ad8d5b09b2045c45882d08013004435e800d0e22006c0038013001e000c00e801901d22a1c02384d901ae002a000c0110d7a0034388801b0002005c001801d0032002406a800b08ea409c29a911108520ffa005c047043e3a74031400980160022000ca6d000100766758000803740040004019982e000200bc70d00010056291800080231c2c000400b800208ac28d800b0021002600084370a2200042918aaf200a100435d8403087a44441ca80b3014e02c426c800905a2218c7598d4b13b204da009c5110001003e0008523001d004624f843d014e02c4004400f80021444610870b080230641ce86bd222203d2006cc190001001e726800080073084000c0070006291c00040078002001c543802e800f191402e4003805a001c5438001801a000400180790f9600b4003c641005d000e02e8645005d00060068003002200b4321805d0002001c03d40018026000403e800f002200b431a801f002e00c2009cfa3001d00060078001002a1204008802d004603a400984970032015c02784fd05b218d400f8415188e44d41d487df0115006631a801f082a01b4623913505b20ea404585af030e03e404640178902154402c8081003a0e7c00d8ec7010e0a0a00ac00500ee000400683ad002200b431a801f002a120428290a90e2210541888587004d00560088019005900461b5801f0c72003c3e5805c801f01e4006c63f00ba18ec016863310da007a001c0050006037a003c0150002005c0089013001a001c1278357001e3ccc40b803d00660c04411802902c6383a007c01700222acc0068007001e00140288073201e0bac0d591890281005e008800d000e003c12781a50efa01cc8078b490356032c0a04011801a001c007824f06ae1f14460878d069e118c00881a50efa032c27b802101a614ac0a080371cb61d34287814a8023093c1ab834f0022058412788c10f8a118c1ab817509ee105440b4011849e1e3401587c4801f093c1ab80110d8618c400b834f004a003c015c0710836208a012c24f0d8618b40c8877d09ee0b24010c16102e9005e008834505c21332007c00f00750046127835700a637ac5a480a5201e0adc40b877d0c5e003e209800e800f01340038e1100ed001e00082ef004200340088007002d00863ea8041003d0066321805c80170bb401c800b150e0212006c00d003200941bd837906b205742a28577004100961ac815d0a8a14dc83c84a700c2019a00cc019048e00341ac815d0a8a0d3436285370aee15e4010c0b500ea20d40c0401986b205741a7400d82ba00640e183590032) (ReplayFast.packedGroup 1 0x5400484ab001a1c4c388801b000e004c0078001003a001419d814b16b6291410f8003086606048c34003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30492 : (runProg 6 (evenMask 217) (s30492,get4 s30492 0) p30492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h84 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R (R Z5599 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R Z2662 u116 116)⟩,⟨⟨Z293,(R (R Z4263 u32 32) u96 96),Z293,Z293⟩,⟨Z1116,Z5776,Z1116,Z1116⟩,(R u100 Z2068 100),Z2872⟩,⟨⟨(R u76 Z470 76),Z5044,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1338 u92 92),Z6158,(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2248,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z702,(R (R Z5348 u32 32) u96 96),Z702,Z702⟩,⟨(R Z1600 u96 96),Z6897,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2454,Z3428⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R (R Z5618 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1925,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z319 71),(R (R Z4434 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5815,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u109 Z2121 109) 121),(R (R Z2925 u116 116) u118 118)⟩,⟨⟨(R Z518 u12 12),Z5219,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1389 u92 92),(R Z6486 u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u76 Z2287 76),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z739 71),Z5405,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z7124,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2501,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z5641 u32 32) u96 96),Z1044,Z1044⟩,Z1977,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u7 Z339 7),Z4578,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5869,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2187,(R u121 Z2961 121)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z5263,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨Z1481,(R Z6702 u116 116),Z1481,Z1481⟩,(R u126 (R u109 Z2380 109) 126),(R u126 Z3291 126)⟩,⟨⟨(R u76 Z795 76),(R (R Z5439 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1751 100),Z7339,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2550 121),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3911,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u69 69),Z5739,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u71 Z2018 71),Z2852⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z6034,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2226,(R u57 Z3032 57)⟩,⟨⟨(R u109 Z641 109),Z5304,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1547 u96 96),(R Z6866 u68 68),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u109 Z2429 109),Z3355⟩,⟨⟨(R u65 Z854 65),(R (R Z5511 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1793 100),(R Z7630 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2614,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R (R Z5604 u32 32) u96 96),Z908,Z908⟩,Z1894,Z2667⟩,⟨⟨(R Z297 u69 69),Z4302,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1126 u118 118),Z5784,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2072,Z2876⟩,⟨⟨(R u76 Z478 76),Z5052,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1346 28),Z6218,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2271,(R Z3120 u92 92)⟩,⟨⟨(R u7 Z707 7),Z5363,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u96 96),Z6902,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2472,Z3445⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z952 84),(R (R Z5622 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1951,Z2764⟩,⟨⟨(R u71 Z327 71),(R (R Z4447 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5847,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u109 Z2128 109) 121),(R (R Z2930 u116 116) u118 118)⟩,⟨⟨(R u76 Z523 76),(R (R Z5237 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1393,Z6598,Z1393,Z1393⟩,(R u109 Z2326 109),Z3245⟩,⟨⟨(R u71 Z746 71),Z5412,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z7173,Z1712,Z1712⟩,Z2505,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R (R Z5645 u32 32) u96 96),Z1053,Z1053⟩,(R u7 Z1987 7),Z2826⟩,⟨⟨(R u7 Z343 7),Z4614,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R Z5954 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2198,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5273,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨Z1490,(R Z6727 u68 68),Z1490,Z1490⟩,(R u126 Z2388 126),(R u126 Z3302 126)⟩,⟨⟨(R Z808 u96 96),Z5464,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1755,Z7414,Z1755,Z1755⟩,(R u54 Z2561 54),Z3591⟩⟩,⟨⟨⟨Z247,Z3951,Z247,Z247⟩,⟨Z1082,Z5743,Z1082,Z1082⟩,(R u71 Z2023 71),Z2856⟩,⟨⟨(R u65 Z422 65),(R (R Z4980 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z6058,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2233,(R u121 Z3047 121)⟩,⟨⟨Z657,Z5310,Z657,Z657⟩,⟨(R Z1574 u32 32),Z6884,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2433,Z3375⟩,⟨⟨Z882,(R (R Z5517 u32 32) u96 96),Z882,Z882⟩,⟨(R u100 Z1799 100),Z7663,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2623,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5608 u32 32) u96 96),Z917,Z917⟩,(R u109 Z1902 109),(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u7 Z306 7),Z4346,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5799,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2076,Z2885⟩,⟨⟨(R u76 Z482 76),Z5198,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1378,Z6334,Z1378,Z1378⟩,(R u100 Z2276 100),(R u126 Z3202 126)⟩,⟨⟨(R u7 Z716 7),Z5372,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6978,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2482,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R (R Z5633 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1959,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z331 71),(R (R Z4457 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5858,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2157 u46 46) u58 58),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z531,(R (R Z5242 u32 32) u96 96),Z531,Z531⟩,⟨Z1447,(R Z6622 u116 116),Z1447,Z1447⟩,(R u109 Z2336 109),Z3255⟩,⟨⟨Z754,(R (R Z5418 u32 32) u96 96),Z754,Z754⟩,⟨(R u100 Z1739 100),Z7218,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2518 57),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R (R Z5649 u32 32) u96 96),Z1060,Z1060⟩,(R u7 Z1995 7),Z2836⟩,⟨⟨(R u71 Z364 71),Z4678,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u96 96),(R Z5978 u68 68),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2207,Z3018⟩,⟨⟨(R Z621 u45 45),Z5283,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1498 u125 125),(R Z6775 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2394 126),Z3321⟩,⟨⟨(R u1 Z823 1),Z5479,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z7518,Z1763,Z1763⟩,(R u54 Z2579 54),Z3606⟩⟩,⟨⟨⟨Z285,Z4086,Z285,Z285⟩,⟨Z1103,Z5750,Z1103,Z1103⟩,(R Z2055 u36 36),Z2860⟩,⟨⟨(R u65 Z430 65),(R (R Z4985 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1291 28),Z6090,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2237,(R u121 Z3057 121)⟩,⟨⟨Z680,(R (R Z5327 u32 32) u96 96),Z680,Z680⟩,⟨Z1579,Z6888,Z1579,Z1579⟩,(R u109 Z2438 109),Z3386⟩,⟨⟨(R u84 Z892 84),Z5539,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1845 100),Z7786,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2652,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R Z5613 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u109 Z1911 109),(R u54 Z2720 54)⟩,⟨⟨(R u7 Z314 7),(R (R Z4426 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5810,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2112 121),Z2912⟩,⟨⟨Z493,Z5205,Z493,Z493⟩,⟨Z1385,(R Z6394 u116 116),Z1385,Z1385⟩,(R u100 (R u76 Z2283 76) 100),(R u126 Z3209 126)⟩,⟨⟨(R u7 Z723 7),Z5383,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z7032 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2488,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R Z5637 u32 32) u96 96),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,(R Z1973 u118 118),(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u7 Z335 7),Z4554,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z5863,Z1177,Z1177⟩,Z2171,(R u121 Z2953 121)⟩,⟨⟨(R u76 Z573 76),(R (R Z5246 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6666 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R u109 Z2345 109) u125 125),(R Z3259 u125 125)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5434 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1744,(R Z7263 u116 116),Z1744,Z1744⟩,(R u121 Z2542 121),Z3546⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3883,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1070 u69 69),Z5712,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2010 71),Z2848⟩,⟨⟨(R Z386 u68 68),Z4710,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1248 57),(R Z6014 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2220,(R u57 Z3022 57)⟩,⟨⟨Z631,Z5299,Z631,Z631⟩,⟨(R u126 Z1536 126),(R Z6849 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2425 u45 45),Z3337⟩,⟨⟨(R u65 Z847 65),Z5496,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u36 36),Z7604,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2608 u116 116) u118 118),Z3613⟩⟩,⟨⟨⟨Z289,Z4110,Z289,Z289⟩,⟨Z1108,Z5758,Z1108,Z1108⟩,Z2059,Z2865⟩,⟨⟨Z459,(R (R Z4989 u32 32) u96 96),Z459,Z459⟩,⟨Z1322,Z6134,Z1322,Z1322⟩,Z2241,Z3069⟩,⟨⟨Z692,(R (R Z5343 u32 32) u96 96),Z692,Z692⟩,⟨Z1594,Z6893,Z1594,Z1594⟩,(R u109 Z2443 109),Z3422⟩,⟨⟨Z899,Z5580,Z899,Z899⟩,⟨(R (R u100 Z1865 100) u116 116),Z7831,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2658,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R (R Z5601 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R Z2663 u116 116)⟩,⟨⟨(R Z294 u69 69),Z4278,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1119,Z5777,Z1119,Z1119⟩,(R u100 Z2069 100),Z2873⟩,⟨⟨Z472,Z5045,Z472,Z472⟩,⟨Z1339,Z6166,Z1339,Z1339⟩,Z2254,Z3103⟩,⟨⟨Z703,(R (R Z5349 u32 32) u96 96),Z703,Z703⟩,⟨(R Z1601 u96 96),Z6898,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2459,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R Z5619 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1931,Z2757⟩,⟨⟨(R u71 Z320 71),(R (R Z4442 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5816,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2123 121),(R (R Z2926 u116 116) u118 118)⟩,⟨⟨Z519,Z5220,Z519,Z519⟩,⟨(R Z1390 u92 92),Z6518,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u100 (R u76 Z2288 76) 100),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z740 71),Z5406,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z7144,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2502,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z5642 u32 32) u96 96),Z1046,Z1046⟩,(R u7 Z1981 7),(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5870,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2189,(R u121 Z2962 121)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5264,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1484,(R Z6710 u116 116),Z1484,Z1484⟩,(R u126 (R u109 Z2382 109) 126),(R u126 Z3292 126)⟩,⟨⟨(R u76 Z797 76),(R (R Z5440 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1752 100),Z7349,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2551 121),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5740,Z1076,Z1076⟩,(R u71 Z2019 71),Z2853⟩,⟨⟨(R u65 Z415 65),(R (R Z4953 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z6046,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2228,(R u57 Z3034 57)⟩,⟨⟨(R u109 Z644 109),Z5307,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1553,(R Z6868 u68 68),Z1553,Z1553⟩,(R u109 Z2430 109),Z3357⟩,⟨⟨(R u65 Z856 65),(R (R Z5514 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1794 100),Z7631,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2616,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R Z5605 u32 32) u96 96),Z909,Z909⟩,(R Z1897 u45 45),Z2668⟩,⟨⟨(R Z298 u69 69),(R (R Z4318 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1127 u118 118),Z5786,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u100 Z2073 100),Z2877⟩,⟨⟨(R u76 Z479 76),Z5054,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1347 28),Z6222,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u76 Z2272 76),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u7 Z710 7),Z5364,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1605,Z6906,Z1605,Z1605⟩,(R (R Z2475 u46 46) u64 64),Z3446⟩⟩,⟨⟨⟨Z35,Z3822,Z35,Z35⟩,⟨Z958,(R (R Z5623 u32 32) u96 96),Z958,Z958⟩,Z1952,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z328 71),(R (R Z4450 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5848,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2136,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z525 76),(R (R Z5238 u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1398 28),Z6602,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u109 Z2330 109),Z3246⟩,⟨⟨(R u71 Z748 71),Z5415,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z7179,Z1729,Z1729⟩,Z2506,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R Z5646 u32 32) u96 96),Z1054,Z1054⟩,(R u7 Z1990 7),Z2827⟩,⟨⟨(R u7 Z344 7),Z4619,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),(R Z5958 u68 68),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2200,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5274,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R Z1495 u125 125),(R Z6744 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2390 126),(R u126 Z3304 126)⟩,⟨⟨Z811,Z5466,Z811,Z811⟩,⟨Z1756,Z7454,Z1756,Z1756⟩,(R u54 Z2566 54),Z3594⟩⟩,⟨⟨⟨Z268,Z3959,Z268,Z268⟩,⟨(R u54 Z1086 54),Z5746,(R u54 Z1086 54),(R u54 Z1086 54)⟩,Z2030,Z2857⟩,⟨⟨(R u65 Z424 65),(R (R Z4981 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6066,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2234,(R u121 Z3048 121)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5311,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1575 u32 32),Z6885,(R Z1575 u32 32),(R Z1575 u32 32)⟩,Z2434,Z3382⟩,⟨⟨(R Z885 u20 20),(R (R Z5518 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1803,Z7704,Z1803,Z1803⟩,Z2632,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R (R Z5610 u32 32) u96 96),Z935,Z935⟩,Z1903,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u7 Z308 7),Z4350,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z5800,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2080,Z2888⟩,⟨⟨Z483,Z5199,Z483,Z483⟩,⟨Z1379,Z6338,Z1379,Z1379⟩,(R u100 (R u76 Z2277 76) 100),(R u126 Z3203 126)⟩,⟨⟨(R u7 Z719 7),Z5373,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6988,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2485,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R Z5634 u32 32) u96 96),(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,Z1963,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z4458 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5859,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2159 u46 46) u58 58),(R u121 Z2949 121)⟩,⟨⟨Z535,(R (R Z5243 u32 32) u96 96),Z535,Z535⟩,⟨Z1458,Z6638,Z1458,Z1458⟩,(R u109 Z2339 109),Z3256⟩,⟨⟨Z758,Z5427,Z758,Z758⟩,⟨(R u100 Z1740 100),Z7224,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2535 121),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,(R (R Z5650 u32 32) u96 96),Z1062,Z1062⟩,(R u7 Z1996 7),Z2839⟩,⟨⟨(R u71 Z368 71),Z4682,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5994 u68 68),Z1235,Z1235⟩,Z2210,(R u57 Z3019 57)⟩,⟨⟨(R Z625 u45 45),Z5294,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1499 u125 125),(R Z6784 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2401,Z3322⟩,⟨⟨(R u65 Z840 65),Z5480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z7538,Z1765,Z1765⟩,(R Z2584 u58 58),Z3609⟩⟩,⟨⟨⟨Z286,Z4098,Z286,Z286⟩,⟨Z1104,Z5751,Z1104,Z1104⟩,(R Z2056 u36 36),Z2862⟩,⟨⟨(R u65 Z431 65),(R (R Z4986 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6094 u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2238,(R u121 Z3058 121)⟩,⟨⟨Z683,Z5337,Z683,Z683⟩,⟨Z1590,Z6889,Z1590,Z1590⟩,(R u109 Z2439 109),Z3388⟩,⟨⟨(R u84 Z894 84),Z5545,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1846 100),Z7827,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2655,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R Z5614 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u109 Z1914 109),(R u54 Z2726 54)⟩,⟨⟨(R u7 Z315 7),(R (R Z4429 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5811,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 (R u109 Z2115 109) 121),Z2913⟩,⟨⟨(R Z514 u12 12),Z5206,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1386,Z6434,Z1386,Z1386⟩,(R u76 Z2284 76),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z725 7),Z5388,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z7091,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2489,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R Z5638 u32 32) u96 96),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,(R Z1974 u118 118),(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u7 Z336 7),Z4562,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5864,Z1182,Z1182⟩,Z2183,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z576 76),Z5258,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6682 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R u109 Z2346 109) u125 125),(R Z3260 u125 125)⟩,⟨⟨(R u76 Z785 76),(R (R Z5436 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1746,Z7264,Z1746,Z1746⟩,(R u121 Z2544 121),Z3547⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3885,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1072 u69 69),Z5713,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u71 Z2012 71),Z2849⟩,⟨⟨Z387,Z4726,Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z6018 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2222,(R u57 Z3029 57)⟩,⟨⟨(R u109 Z632 109),Z5300,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u126 Z1544 126),(R Z6852 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2426,Z3351⟩,⟨⟨(R u65 Z849 65),Z5503,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),Z7615,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2611 u118 118),Z3620⟩⟩,⟨⟨⟨Z290,Z4114,Z290,Z290⟩,⟨Z1110,Z5771,Z1110,Z1110⟩,(R u100 Z2061 100),Z2866⟩,⟨⟨(R Z461 u12 12),(R (R Z4990 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1331,Z6138,Z1331,Z1331⟩,Z2242,Z3071⟩,⟨⟨Z699,(R (R Z5345 u32 32) u96 96),Z699,Z699⟩,⟨Z1595,Z6894,Z1595,Z1595⟩,Z2444,Z3424⟩,⟨⟨(R u84 Z901 84),Z5581,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z7851 u116 116),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,Z2659,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R (R Z5602 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1871,(R Z2664 u116 116)⟩,⟨⟨(R Z295 u69 69),Z4290,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1124 u118 118),Z5781,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2070,Z2874⟩,⟨⟨Z476,Z5049,Z476,Z476⟩,⟨(R Z1340 u92 92),Z6202,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R (R Z2264 u12 12) u36 36),(R Z3118 u116 116)⟩,⟨⟨Z704,(R (R Z5350 u32 32) u96 96),Z704,Z704⟩,⟨(R Z1602 u96 96),(R Z6899 u116 116),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2461,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R Z5620 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1937,Z2758⟩,⟨⟨(R u71 Z321 71),(R (R Z4445 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z5840,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2125 121),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u76 Z520 76),(R (R Z5222 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1391 u92 92),(R Z6526 u116 116),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u109 Z2323 109),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z742 71),Z5409,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z7158,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2503,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z5643 u32 32) u96 96),Z1049,Z1049⟩,(R u7 Z1984 7),(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u7 Z341 7),Z4594,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,Z5871,Z1212,Z1212⟩,Z2194,(R u121 Z2963 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5265,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1485,(R Z6713 u68 68),Z1485,Z1485⟩,(R u126 (R u109 Z2384 109) 126),(R u126 Z3293 126)⟩,⟨⟨Z799,(R (R Z5441 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1753 100),Z7369,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2556,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3939,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5741,Z1077,Z1077⟩,(R u71 Z2021 71),Z2854⟩,⟨⟨(R u65 Z418 65),Z4963,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z6050,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2230,(R u121 Z3045 121)⟩,⟨⟨(R Z646 u69 69),Z5308,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1566,(R Z6878 u68 68),Z1566,Z1566⟩,(R u109 Z2431 109),Z3359⟩,⟨⟨Z859,(R (R Z5515 u32 32) u96 96),Z859,Z859⟩,⟨(R u100 Z1796 100),Z7639,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2619,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R (R Z5606 u32 32) u96 96),Z910,Z910⟩,(R u109 Z1899 109),Z2671⟩,⟨⟨(R u7 Z304 7),Z4326,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u118 118),Z5796,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u100 Z2074 100),Z2878⟩,⟨⟨(R u76 Z480 76),(R (R Z5195 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1349 28),(R Z6226 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2273 100),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z713 7),Z5369,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6937,Z1659,Z1659⟩,(R (R Z2477 u46 46) u64 64),Z3447⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R (R Z5624 u32 32) u96 96),Z961,Z961⟩,Z1954,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z329 71),(R (R Z4451 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5852,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2145,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z526 76),(R (R Z5240 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z6610,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,(R u109 Z2332 109),Z3247⟩,⟨⟨(R u71 Z749 71),Z5416,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u36 36),Z7191,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2507,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R Z5647 u32 32) u96 96),Z1056,Z1056⟩,(R u7 Z1992 7),Z2830⟩,⟨⟨(R u71 Z362 71),Z4662,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,(R Z5962 u68 68),Z1224,Z1224⟩,Z2204,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨(R Z1496 u125 125),(R Z6755 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2391 126),(R Z3315 u96 96)⟩,⟨⟨(R u1 Z814 1),Z5470,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z7460,Z1757,Z1757⟩,(R u54 Z2572 54),Z3595⟩⟩,⟨⟨⟨Z270,Z4062,Z270,Z270⟩,⟨Z1088,Z5747,Z1088,Z1088⟩,(R Z2052 u36 36),Z2858⟩,⟨⟨(R u65 Z427 65),(R (R Z4982 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,Z6074,Z1282,Z1282⟩,Z2235,(R u121 Z3055 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5314 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1576 u32 32),Z6886,(R Z1576 u32 32),(R Z1576 u32 32)⟩,Z2435,Z3384⟩,⟨⟨(R Z887 u20 20),(R (R Z5519 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1805,Z7775,Z1805,Z1805⟩,Z2635,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5611 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u109 Z1905 109),(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u7 Z309 7),(R (R Z4370 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5804,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2083,(R u54 Z2890 54)⟩,⟨⟨Z486,Z5202,Z486,Z486⟩,⟨Z1381,Z6354,Z1381,Z1381⟩,(R u76 Z2281 76),(R u126 Z3205 126)⟩,⟨⟨(R u7 Z720 7),Z5375,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z7008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2486,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5635 u32 32) u96 96),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R Z1971 u118 118),(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4462 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),Z5860,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2161 u46 46) u58 58),(R u121 Z2951 121)⟩,⟨⟨Z538,(R (R Z5244 u32 32) u96 96),Z538,Z538⟩,⟨Z1461,Z6642,Z1461,Z1461⟩,(R (R u109 Z2342 109) u125 125),Z3257⟩,⟨⟨Z773,(R (R Z5432 u32 32) u96 96),Z773,Z773⟩,⟨(R u100 Z1741 100),(R Z7225 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2538 121),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,(R (R Z5651 u32 32) u96 96),Z1064,Z1064⟩,(R u7 Z1997 7),Z2842⟩,⟨⟨(R u71 Z369 71),Z4698,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z5998 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2212,(R u57 Z3020 57)⟩,⟨⟨Z626,Z5296,Z626,Z626⟩,⟨(R u126 Z1533 126),(R Z6811 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2407,Z3326⟩,⟨⟨(R u65 Z843 65),Z5494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u36 36),(R Z7562 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2596,Z3610⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,⟨Z1105,Z5752,Z1105,Z1105⟩,(R u100 Z2057 100),Z2863⟩,⟨⟨Z436,(R (R Z4987 u32 32) u96 96),Z436,Z436⟩,⟨Z1319,Z6102,Z1319,Z1319⟩,Z2239,(R u121 Z3059 121)⟩,⟨⟨Z689,(R (R Z5341 u32 32) u96 96),Z689,Z689⟩,⟨Z1591,Z6890,Z1591,Z1591⟩,(R u109 Z2440 109),Z3390⟩,⟨⟨Z895,Z5557,Z895,Z895⟩,⟨(R u100 Z1849 100),(R Z7828 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2656,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5615 u32 32) u96 96),Z943,Z943⟩,(R Z1920 u69 69),Z2735⟩,⟨⟨(R u7 Z316 7),(R (R Z4430 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5812,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2117 121),Z2914⟩,⟨⟨(R Z515 u12 12),Z5207,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1387,(R Z6442 u116 116),Z1387,Z1387⟩,(R u100 Z2285 100),Z3211⟩,⟨⟨(R u71 Z733 71),Z5401,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z7107,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2490,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R Z5639 u32 32) u96 96),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,(R Z1975 u118 118),(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u7 Z337 7),Z4566,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5866,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2185,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z579 76),Z5261,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1475,Z6690,Z1475,Z1475⟩,(R (R u109 Z2347 109) u125 125),(R Z3261 u125 125)⟩,⟨⟨Z788,(R (R Z5437 u32 32) u96 96),Z788,Z788⟩,⟨(R u100 Z1749 100),Z7287,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2547 121),Z3550⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3886,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1073 u69 69),Z5714,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u71 Z2013 71),Z2850⟩,⟨⟨(R u1 Z389 1),Z4926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z6022 u68 68) u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2223,(R u57 Z3030 57)⟩,⟨⟨(R u109 Z635 109),Z5301,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u126 Z1545 126),(R (R Z6854 u68 68) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2427 u45 45),Z3352⟩,⟨⟨(R u65 Z851 65),Z5508,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z7627,Z1791,Z1791⟩,(R (R Z2612 u116 116) u118 118),Z3633⟩⟩,⟨⟨⟨Z291,(R (R Z4202 u32 32) u96 96),Z291,Z291⟩,⟨Z1113,Z5772,Z1113,Z1113⟩,(R u100 Z2062 100),Z2868⟩,⟨⟨(R u76 Z467 76),Z5027,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1336 u92 92),Z6142,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2243,(R u28 Z3080 28)⟩,⟨⟨Z700,(R (R Z5346 u32 32) u96 96),Z700,Z700⟩,⟨Z1597,Z6895,Z1597,Z1597⟩,Z2446,Z3425⟩,⟨⟨(R u84 Z902 84),Z5586,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z7852 u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,(R Z2660 u116 116),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R (R Z5603 u32 32) u96 96),Z907,Z907⟩,(R Z1893 u45 45),Z2665⟩,⟨⟨(R Z296 u69 69),Z4298,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1125 u118 118),Z5783,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2071,Z2875⟩,⟨⟨(R u76 Z477 76),Z5051,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,Z6206,Z1341,Z1341⟩,(R u100 Z2270 100),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z705,(R (R Z5351 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1603 u96 96),Z6900,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2463,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R (R Z5621 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u54 Z1940 54),Z2761⟩,⟨⟨(R u71 Z322 71),(R (R Z4446 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5845,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u109 Z2126 109) 121),(R Z2928 u118 118)⟩,⟨⟨(R u76 Z522 76),(R (R Z5236 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1392 u92 92),(R Z6594 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u109 Z2325 109),Z3242⟩,⟨⟨(R u71 Z745 71),Z5410,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z7171,Z1706,Z1706⟩,Z2504,Z3503⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1051,(R (R Z5644 u32 32) u96 96),Z1051,Z1051⟩,(R u7 Z1986 7),Z2825⟩,⟨⟨(R u7 Z342 7),Z4610,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),Z5872,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2196,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z5266,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨Z1487,(R Z6716 u68 68),Z1487,Z1487⟩,(R u126 Z2386 126),(R u126 Z3301 126)⟩,⟨⟨(R u76 Z802 76),(R (R Z5442 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1754 100),Z7392,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2560,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5742,Z1079,Z1079⟩,(R u71 Z2022 71),Z2855⟩,⟨⟨(R u65 Z421 65),(R (R Z4966 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z6054,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2232,(R u121 Z3046 121)⟩,⟨⟨Z652,Z5309,Z652,Z652⟩,⟨Z1569,(R (R Z6879 u68 68) u116 116),Z1569,Z1569⟩,Z2432,Z3372⟩,⟨⟨Z864,(R (R Z5516 u32 32) u96 96),Z864,Z864⟩,⟨(R u100 Z1797 100),Z7659,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2620,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5607 u32 32) u96 96),Z915,Z915⟩,Z1900,Z2677⟩,⟨⟨(R u7 Z305 7),Z4330,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,Z5797,Z1129,Z1129⟩,(R u100 Z2075 100),Z2884⟩,⟨⟨(R u76 Z481 76),Z5197,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R Z6286 u116 116),Z1358,Z1358⟩,(R u76 Z2275 76),(R u126 Z3200 126)⟩,⟨⟨(R u7 Z714 7),Z5370,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z6955,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2480 u46 46) u64 64),Z3449⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5632 u32 32) u96 96),Z969,Z969⟩,Z1957,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z330 71),(R (R Z4454 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5857,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2151,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z529 76),(R (R Z5241 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),Z6618,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,(R u109 Z2334 109),Z3254⟩,⟨⟨(R u71 Z751 71),Z5417,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1738 u36 36),Z7193,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u57 Z2509 57),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,(R (R Z5648 u32 32) u96 96),Z1058,Z1058⟩,(R u7 Z1993 7),Z2833⟩,⟨⟨(R u71 Z363 71),Z4666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R Z5970 u68 68),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2206,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z620,Z5281,Z620,Z620⟩,⟨(R Z1497 u125 125),(R Z6761 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2393 126),Z3318⟩,⟨⟨(R u1 Z817 1),Z5474,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z7508,Z1758,Z1758⟩,Z2576,Z3596⟩⟩,⟨⟨⟨Z284,(R (R Z4071 u32 32) u96 96),Z284,Z284⟩,⟨(R u54 Z1092 54),Z5748,(R u54 Z1092 54),(R u54 Z1092 54)⟩,(R Z2053 u36 36),Z2859⟩,⟨⟨(R u65 Z428 65),(R (R Z4984 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z6082,Z1288,Z1288⟩,Z2236,(R u121 Z3056 121)⟩,⟨⟨Z679,Z5324,Z679,Z679⟩,⟨(R Z1578 u32 32),Z6887,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2437,Z3385⟩,⟨⟨(R u84 Z891 84),(R (R Z5520 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1817,Z7781,Z1817,Z1817⟩,Z2651,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R Z5612 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1909,Z2719⟩,⟨⟨(R u7 Z312 7),(R (R Z4371 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5805,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2086 57),Z2897⟩,⟨⟨Z491,Z5204,Z491,Z491⟩,⟨Z1384,Z6358,Z1384,Z1384⟩,(R u100 Z2282 100),(R u126 Z3206 126)⟩,⟨⟨(R u7 Z722 7),Z5380,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z7031,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2487,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R Z5636 u32 32) u96 96),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,Z1972,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z334,(R (R Z4466 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1175 71),Z5861,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2162 u46 46) u58 58),(R u121 Z2952 121)⟩,⟨⟨Z545,(R (R Z5245 u32 32) u96 96),Z545,Z545⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6646 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R u109 Z2344 109) u125 125),(R Z3258 u125 125)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5433 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1743,Z7258,Z1743,Z1743⟩,(R u121 Z2541 121),Z3545⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3882,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1067,(R (R Z5652 u32 32) u96 96),Z1067,Z1067⟩,(R u71 Z2007 71),Z2843⟩,⟨⟨(R u71 Z370 71),Z4702,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z6002 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2217,(R u57 Z3021 57)⟩,⟨⟨(R u109 Z629 109),Z5297,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1535 126),(R Z6817 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2411,Z3328⟩,⟨⟨(R u65 Z845 65),Z5495,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),(R Z7603 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2607 u116 116) u118 118),Z3611⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,⟨Z1107,Z5755,Z1107,Z1107⟩,Z2058,Z2864⟩,⟨⟨Z440,(R (R Z4988 u32 32) u96 96),Z440,Z440⟩,⟨Z1320,Z6118,Z1320,Z1320⟩,Z2240,(R u121 Z3060 121)⟩,⟨⟨Z691,(R (R Z5342 u32 32) u96 96),Z691,Z691⟩,⟨Z1592,Z6892,Z1592,Z1592⟩,(R u109 Z2441 109),Z3413⟩,⟨⟨Z897,Z5570,Z897,Z897⟩,⟨(R u100 Z1855 100),(R Z7830 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2657,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z944 84),(R (R Z5616 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1924,Z2738⟩,⟨⟨(R u7 Z317 7),(R (R Z4431 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5814,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2119 121),Z2924⟩,⟨⟨(R Z517 u12 12),(R (R Z5209 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1388 u92 92),Z6450,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u100 (R u76 Z2286 76) 100),Z3231⟩,⟨⟨(R u71 Z736 71),Z5404,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z7114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2498,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5640 u32 32) u96 96),Z1023,Z1023⟩,(R Z1976 u118 118),(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u7 Z338 7),Z4574,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z5868,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2186,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z585 76),Z5262,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1476,(R Z6694 u116 116),Z1476,Z1476⟩,(R u126 (R u109 Z2377 109) 126),(R Z3263 u125 125)⟩,⟨⟨(R u76 Z791 76),(R (R Z5438 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1750 100),Z7298,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2548 121),Z3551⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3899,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1074 u69 69),Z5736,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u71 Z2016 71),Z2851⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z6030,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2224,(R u57 Z3031 57)⟩,⟨⟨(R u109 Z638 109),Z5303,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u126 Z1546 126),(R Z6855 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u109 Z2428 109),Z3353⟩,⟨⟨(R u65 Z853 65),(R (R Z5510 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1792 100),(R Z7628 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2613,Z3642⟩⟩,⟨⟨⟨Z292,(R (R Z4262 u32 32) u96 96),Z292,Z292⟩,⟨Z1114,Z5775,Z1114,Z1114⟩,(R u100 Z2067 100),Z2869⟩,⟨⟨(R u76 Z469 76),Z5043,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1337 u92 92),Z6150,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2245,(R u28 Z3091 28)⟩,⟨⟨Z701,(R (R Z5347 u32 32) u96 96),Z701,Z701⟩,⟨Z1598,Z6896,Z1598,Z1598⟩,Z2452,Z3427⟩,⟨⟨(R u84 Z903 84),(R (R Z5598 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z2661 u116 116),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30492 ok30492)
