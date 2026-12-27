import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s27895 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228185172) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 1144013269855240244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840311491) (lf 7010555471708161441828) (lf 125907840311491) (lf 125907840311491)) (lf 136354878750920)) (node (node (lf 81000834017446539126980612) (lf 10469310492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1117019159479058534) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 7969885253729721565240) (lf 44535388921869) (lf 44535388921869)) (lf 16712130791)) (node (node (lf 10182836931262867980292) (lf 12483166266) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841255) (lf 8781587004781436207116) (lf 105015642841255) (lf 105015642841255)) (lf 1531272257522516036) (lf 3244315)) (node (node (lf 12819095703) (lf 9371972895929856196636) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608856825886) (lf 7305793441184017317910) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1794207) (lf 3244363))) (node (node (node (lf 1204359) (lf 85771236016156) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1144016568390123578) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 7969786164642314584102) (lf 1630279) (lf 1630279)) (lf 129207784521898)) (node (node (lf 1187975) (lf 12080021544) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 7453151215494289850380) (lf 864788446912544912) (lf 864788446912544912)) (lf 7449731147) (lf 17114718399)) (node (node (lf 152835740327954) (lf 128656283091016) (lf 152835740327954) (lf 152835740327954)) (node (lf 66524279136309) (lf 7674566191972782178324) (lf 66524279136309) (lf 66524279136309)) (lf 1777863) (lf 3309863)) (node (node (lf 1008911880453062800) (lf 1008905279020367912) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9371810785588751483038) (lf 6789149501329412243482) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 6913040483) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1053936880133685292) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 8634112164368642523208) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933703852103) (lf 7969885243834116915238) (lf 48933703852103) (lf 48933703852103)) (lf 131407411994799)) (node (node (lf 2214731789) (lf 119858310889516) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 7969687071156861091852) (lf 12550824083) (lf 12550824083)) (lf 62128917192781) (lf 3252619)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 7305658332095684329492) (lf 34638576050203) (lf 34638576050203)) (lf 66526426865737) (lf 3244337)) (node (node (lf 8338730055520019054755) (lf 1026932871938015272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953526433) (lf 7305649331493499338784) (lf 12953526433) (lf 12953526433)) (lf 195719848542244) (lf 3309935))) (node (node (node (lf 1188989886728896516) (lf 1117004867103031372) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 4228259887) (lf 9371999948313946046548) (lf 4228259887) (lf 4228259887)) (node (lf 14564335817) (lf 7305739412282139934768) (lf 14564335817) (lf 14564335817)) (lf 811059)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7969759128750899150860) (lf 1499191) (lf 1499191)) (lf 1008921229322190992) (lf 3244303)) (node (node (lf 10537312397) (lf 17046683760) (lf 10537312397) (lf 10537312397)) (node (lf 1581237) (lf 7674755343157132083220) (lf 1581237) (lf 1581237)) (lf 1794139) (lf 3309887)) (node (node (lf 8412526040113556504708) (lf 1008900882047959084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 7674728328156437577760) (lf 14161633475) (lf 14161633475)) (lf 16040911015) (lf 112159246352395)))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 8265006136212335362102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 7305739405685070168100) (lf 125908377215173) (lf 125908377215173)) (lf 16644882632)) (node (node (lf 7526974222789667537028) (lf 102265050841116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 1144050653250650224) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724082829) (lf 7305793463174249873470) (lf 114912724082829) (lf 114912724082829)) (lf 2089207)) (node (node (lf 117110136283283) (lf 119859653066816) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 6051225691885624573972) (lf 135802505322663) (lf 135802505322663)) (lf 119311307530437) (lf 3490077)) (node (node (lf 35736342749213) (lf 1053928082228723740) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117051) (lf 7969930271034297679894) (lf 140200686117051) (lf 140200686117051)) (lf 2089119) (lf 3342673))) (node (node (node (lf 1335435) (lf 100059182333963) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 8634085138372831739968) (lf 129204361732267) (lf 129204361732267)) (node (lf 1468229558448218178) (lf 7305739406784581795878) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 69826572574827)) (node (node (lf 1302667) (lf 13422362664) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 5682272791614206427148) (lf 3691421747) (lf 3691421747)) (lf 1712335) (lf 1040481)) (node (node (lf 819742003734659206) (lf 116561923440716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953542185) (lf 6493992585651732906004) (lf 35737953542185) (lf 35737953542185)) (lf 14564253847) (lf 3522857)) (node (node (lf 2886000675) (lf 864793387331960872) (lf 2886000675) (lf 2886000675)) (node (lf 35738356228145) (lf 7305676349792728727578) (lf 35738356228145) (lf 35738356228145)) (lf 15504023779) (lf 3424613))) (node (node (node (lf 11074117765) (lf 837768496066019380) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 954875278705459276) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 7010555475006696325162) (lf 5436416069) (lf 5436416069)) (lf 1144045712696983758)) (node (node (lf 401425) (lf 136350985551916) (lf 401425) (lf 401425)) (node (lf 1387139475112869924) (lf 7231844329804901122060) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 101553901350691461298454544) (lf 3178761)) (node (node (lf 18143888187405) (lf 126458870415456) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325099) (lf 6789167512429386874900) (lf 12819325099) (lf 12819325099)) (lf 1549304248956297288) (lf 3391797)) (node (node (lf 55528894308389) (lf 1035951066443415592) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 7674593220167616217120) (lf 4765294659) (lf 4765294659)) (lf 15369789605) (lf 3424627))) (node (node (node (lf 106507) (lf 1117012563684425818) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 1008926170815397978) (lf 7449468971) (lf 7449468971)) (node (lf 99739700883462732043010058) (lf 8781478938181588418608) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 7969786150348663422988) (lf 34638307680295) (lf 34638307680295)) (lf 6107603027) (lf 3178773)) (node (node (lf 2214846487) (lf 1053928081825529884) (lf 2214846487) (lf 2214846487)) (node (lf 1482909) (lf 7305631311597431685142) (lf 1482909) (lf 1482909)) (lf 14698569931) (lf 3195205)) (node (node (lf 56628540153895) (lf 1144008871808729132) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336097181763) (lf 7969885240535582031904) (lf 42336097181763) (lf 42336097181763)) (lf 131407143526599) (lf 327691)))) (node (node (node (node (lf 548883) (lf 15436144742) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 8265006138411358617658) (lf 3288670247) (lf 3288670247)) (node (lf 125907840311429) (lf 7674728330355460833316) (lf 125907840311429) (lf 125907840311429)) (lf 1630363545429098538)) (node (node (lf 253969) (lf 123155772080156) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 6051198665889813790732) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114362968260748) (lf 7969885260326791331908) (lf 114362968260748) (lf 114362968260748)) (lf 2023607)) (node (node (lf 810733704834072708) (lf 12885819456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 7305604288900155785236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 118761551708356) (lf 3277089)) (node (node (lf 10625756967207516225552) (lf 864785690750451752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117039) (lf 7231844337501482516506) (lf 140200686117039) (lf 140200686117039)) (lf 6510288929) (lf 3490133))) (node (node (node (lf 1597603) (lf 109960491499560) (lf 1597603) (lf 1597603)) (node (lf 8633913991695816810634) (lf 1026926275673751616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15503794375) (lf 8781478932684030279718) (lf 15503794375) (lf 15503794375)) (lf 69826438324327)) (node (node (lf 1433735) (lf 15435874344) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 6051225687487578062860) (lf 12282405043) (lf 12282405043)) (lf 16040714443) (lf 991297)) (node (node (lf 85231410240267290920763402) (lf 119860995244116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 7453223277486374420500) (lf 106115288719541) (lf 106115288719541)) (lf 14161600663) (lf 3260715)) (node (node (lf 11476967587) (lf 1008911876090232872) (lf 11476967587) (lf 11476967587)) (node (lf 35737953509409) (lf 7969822186842263846938) (lf 35737953509409) (lf 35737953509409)) (lf 15772475619) (lf 3359079))) (node (node (node (lf 13221798021) (lf 100064887177270) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 9150593983432754987092) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614661) (lf 7305739408983605051434) (lf 114912455614661) (lf 114912455614661)) (lf 1144045712428351662)) (node (node (lf 5436219409) (lf 105565196386356) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112755220) (lf 6789140486433576091660) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 123709085573321) (lf 3293449)) (node (node (lf 88521223397517) (lf 139653010145376) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 7305739396888977145876) (lf 105015911276699) (lf 105015911276699)) (lf 15101272265) (lf 3522869)) (node (node (lf 125905692565667) (lf 1144039658134208552) (lf 125905692565667) (lf 125905692565667)) (node (lf 6644359235) (lf 7305703374689027883040) (lf 6644359235) (lf 6644359235)) (lf 61029808136231) (lf 3449251))) (node (node (node (lf 1155211) (lf 1117015862219309152) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 9371972933313251541088) (lf 11879702699) (lf 11879702699)) (node (lf 129206375243971) (lf 7674737344151785357360) (lf 129206375243971) (lf 129206375243971)) (lf 1728691)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 7969822179145682452492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14295916691) (lf 3162391)) (node (node (lf 4228112407) (lf 6862999529118679597084) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 7305658333195195957270) (lf 35738356244535) (lf 35738356244535)) (lf 120410617757850) (lf 3211591)) (node (node (lf 10847144907794660253730) (lf 864790092018352180) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 55531042054213) (lf 7305658340891777351716) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941351) (lf 12214919222)))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1008908578629353530) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 6789167522324991524902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 129207851638955)) (node (node (lf 647199) (lf 10469900316) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 6789068428839538032652) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465227) (lf 8781587036667273412678) (lf 5436465227) (lf 5436465227)) (lf 16711884985)) (node (node (lf 7822230220957683957892) (lf 116561655005256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 6125039689778361270292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 118761551593620) (lf 3162407)) (node (node (lf 1008894837821505680) (lf 1053936877918584872) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866551) (lf 6125057707475405668378) (lf 140200551866551) (lf 140200551866551)) (lf 15101206689) (lf 3277145))) (node (node (node (lf 172037) (lf 9060614184) (lf 172037) (lf 172037)) (node (lf 26941055131685) (lf 9372062987713613070400) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 7674728331454972461094) (lf 1646665) (lf 1646665)) (lf 110621361578709332299202606)) (node (node (lf 1695919) (lf 98967589650476) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 7010456379322219577356) (lf 12550856883) (lf 12550856883)) (lf 1712209) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 128657088397396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565532897460) (lf 6494001592850987663380) (lf 105565532897460) (lf 105565532897460)) (lf 1108004269683425430) (lf 3457325)) (node (node (lf 12013854883) (lf 1026930672914726952) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 7969885237237047148570) (lf 106115691389105) (lf 106115691389105)) (lf 15772442787) (lf 3506539))) (node (node (node (lf 1630343) (lf 1008911878976176192) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 8634112170965712289876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270279) (lf 7305793452179133595690) (lf 14564270279) (lf 14564270279)) (lf 974947)) (node (node (lf 11879587985) (lf 125356405981236) (lf 11879587985) (lf 11879587985)) (node (lf 12416622741) (lf 7305658327697637818380) (lf 12416622741) (lf 12416622741)) (lf 123709085524113) (lf 3244301)) (node (node (lf 10537361549) (lf 136354877866086) (lf 10537361549) (lf 10537361549)) (node (lf 1581243) (lf 7674728321559367811092) (lf 1581243) (lf 1581243)) (lf 136904298930389) (lf 3473723)) (node (node (lf 810742502000967812) (lf 9371756731943835041836) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235326147) (lf 7674674284960909033504) (lf 15235326147) (lf 15235326147)) (lf 15504007367) (lf 3416479))) (node (node (node (lf 1155085) (lf 1117021359777448042) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1144037459111051360) (lf 11745452199) (lf 11745452199)) (node (lf 8634058124478226456714) (lf 7305793459875714990136) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147447)) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 7305793435686459179020) (lf 105015777091751) (lf 105015777091751)) (lf 14698569923) (lf 3293463)) (node (node (lf 1319071) (lf 8412724189696705167388) (lf 1319071) (lf 1319071)) (node (lf 34638576148511) (lf 7305739397988488773654) (lf 34638576148511) (lf 34638576148511)) (lf 1843359) (lf 3342663)) (node (node (lf 100617059360931) (lf 9150593965840568942644) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681115943860034904068) (lf 7010528450110397169700) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16711999717) (lf 12886040640))))) (node (node (node (node (node (lf 155653) (lf 14228217940) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 9372062981116543303732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377182403) (lf 7305703376888051138596) (lf 125908377182403) (lf 125908377182403)) (lf 16644882660)) (node (node (lf 112711552868493) (lf 94568469331996) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 9372063008604333998182) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 7674755362948341383224) (lf 42336231399437) (lf 42336231399437)) (lf 2040055)) (node (node (lf 10182981046450943836164) (lf 139650460008506) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841239) (lf 5682272796012252938260) (lf 105015642841239) (lf 105015642841239)) (lf 1531272257522515988) (lf 3277083)) (node (node (lf 1302679) (lf 8634112140179386712092) (lf 1302679) (lf 1302679)) (node (lf 96114251527134608588390430) (lf 7969876227838769135638) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 17114554575) (lf 3178833))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8265096213702441074752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630151028807) (lf 8781442903887011250214) (lf 56630151028807) (lf 56630151028807)) (lf 1071985919098699946)) (node (node (lf 1302673) (lf 12214255656) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 7674512144379207122956) (lf 105564995960976) (lf 105564995960976)) (lf 7449731143) (lf 140204243271870)) (node (node (lf 152835740385303) (lf 13422690376) (lf 152835740385303) (lf 152835740385303)) (node (lf 35737953558569) (lf 7969714097152671875092) (lf 35737953558569) (lf 35737953558569)) (lf 2023641) (lf 3326247)) (node (node (lf 1335331) (lf 1144013269854748712) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 7305658335394219212826) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7181475939) (lf 3514795))) (node (node (node (lf 4630618117) (lf 94567060602924) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 9371981927318366765128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436416071) (lf 7969930279830390702118) (lf 5436416071) (lf 5436416071)) (lf 140203773485263)) (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 6051252709085342334988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 62128917192777) (lf 3318163)) (node (node (lf 18143888236565) (lf 14630649946) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 7674593213570546450452) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66526963769417) (lf 3309873)) (node (node (lf 1351717) (lf 1026937269984591912) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 6494001599448057430048) (lf 106115288670369) (lf 106115288670369)) (lf 1603336999258325028) (lf 3342703))) (node (node (node (lf 145140367032324) (lf 1144026464867303500) (lf 145140367032324) (lf 145140367032324)) (node (lf 7449485359) (lf 1117009263874408532) (lf 7449485359) (lf 7449485359)) (node (lf 972891882211819716) (lf 7453313364872084783152) (lf 972891882211819716) (lf 972891882211819716)) (lf 679987)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 6789194529629104635916) (lf 34638441930791) (lf 34638441930791)) (lf 1008921229322158224) (lf 3260687)) (node (node (lf 720662262378037388) (lf 139654620758136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581229) (lf 7969930269934786052116) (lf 1581229) (lf 1581229)) (lf 50033349713947) (lf 3350935)) (node (node (lf 1026919682631049348) (lf 9150593961442522431532) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15235375299) (lf 7969876233336327274528) (lf 15235375299) (lf 15235375299)) (lf 16577781959) (lf 10470088732)))) (node (node (node (node (lf 286731) (lf 15033524320) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 1008906379606097974) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907571875973) (lf 7674674287159932289060) (lf 125907571875973) (lf 125907571875973)) (lf 16644866248)) (node (node (lf 7527046280383705464964) (lf 105563585773596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 5534689831825006821388) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 7969876249829001691198) (lf 112713566560397) (lf 112713566560397)) (lf 17114783927)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 6125012668180596998164) (lf 135802505322647) (lf 135802505322647)) (lf 119311307530389) (lf 3178785)) (node (node (lf 53330676293661) (lf 9371999917527620468764) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372719) (lf 6051252716781923729434) (lf 106115691372719) (lf 106115691372719)) (lf 1144037465285836958) (lf 3375445))) (node (node (node (lf 1597579) (lf 102263909990440) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 1008911877164236864) (lf 129205167055019) (lf 129205167055019)) (node (lf 1468229558850879559) (lf 7453313359374526644262) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 62129856929871)) (node (node (lf 1433739) (lf 14227767336) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 6272568601973985820684) (lf 3959857203) (lf 3959857203)) (lf 16040730831) (lf 1040449)) (node (node (lf 1269787) (lf 123158993305676) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 6789140490831622602772) (lf 66524816023605) (lf 66524816023605)) (lf 16577667223) (lf 3162411)) (node (node (lf 3422871587) (lf 1053944574500093992) (lf 3422871587) (lf 3422871587)) (node (lf 35738356228129) (lf 7305703371390492999706) (lf 35738356228129) (lf 35738356228129)) (lf 15772459235) (lf 3457381))) (node (node (node (lf 13221601413) (lf 864790093830291508) (lf 13221601413) (lf 13221601413)) (node (lf 11611234469) (lf 8412724216084984234060) (lf 11611234469) (lf 11611234469)) (node (lf 5973286981) (lf 7305703380186586021930) (lf 5973286981) (lf 5973286981)) (lf 1144045712696983726)) (node (node (lf 663569) (lf 139649520484396) (lf 663569) (lf 663569)) (node (lf 1387139475112869908) (lf 7305631306099873546252) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 101553901350691461164236816) (lf 3211529)) (node (node (lf 1279039888305635348) (lf 128657893703776) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325083) (lf 7969759133148945661972) (lf 12819325083) (lf 12819325083)) (lf 15101272277) (lf 3424565)) (node (node (lf 55528894341157) (lf 1053965465221333032) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 7969741125347505913888) (lf 5033730115) (lf 5033730115)) (lf 15369543845) (lf 3252619))) (node (node (node (lf 221195) (lf 1144034161448697946) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 9150593986731289870426) (lf 4228243495) (lf 4228243495)) (node (lf 99740291179273090748661770) (lf 7305766433879904206896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023603)) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 7231952416195958210572) (lf 30239992635415) (lf 30239992635415)) (lf 1745107) (lf 3195157)) (node (node (lf 4228128799) (lf 8264916049926136627228) (lf 4228128799) (lf 4228128799)) (node (lf 1417373) (lf 7305649325995941199894) (lf 1417373) (lf 1417373)) (lf 14698569883) (lf 3227973)) (node (node (lf 30239724199971) (lf 8264961099116549947444) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734143692867) (lf 8781587015776552484896) (lf 46734143692867) (lf 46734143692867)) (lf 131407143526567) (lf 1138728)))) (node (node (node (node (lf 548899) (lf 15704612970) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 864793390553235514) (lf 3825541159) (lf 3825541159)) (node (lf 125908377182341) (lf 7674737337554715590692) (lf 125908377182341) (lf 125908377182341)) (lf 131407411962059)) (node (node (lf 647185) (lf 125354795368476) (lf 647185) (lf 647185)) (node (lf 91882494582086001678942224) (lf 6124985642184786214924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 112713499443340) (lf 8781623064364780814404) (lf 112713499443340) (lf 112713499443340)) (lf 2039929)) (node (node (lf 954848892909928580) (lf 136352327729216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 7674539170375017906196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 118761551708308) (lf 3326241)) (node (node (lf 106113677893777) (lf 900814488306286632) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200686117023) (lf 7305631313796454940698) (lf 140200686117023) (lf 140200686117023)) (lf 6510223393) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 123154362794024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 1053947873438023744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777987) (lf 7305766428382346068006) (lf 15503777987) (lf 15503777987)) (lf 69826438291535)) (node (node (lf 1695879) (lf 917544) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 6125012663782550487052) (lf 12550840499) (lf 12550840499)) (lf 1695943) (lf 925793)) (node (node (lf 85232590831888008332066826) (lf 123159530176596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 7674584206371291693076) (lf 136901614297269) (lf 136901614297269)) (lf 2023623) (lf 3309867)) (node (node (lf 12013838499) (lf 1116998268757737512) (lf 12013838499) (lf 12013838499)) (node (lf 12953575609) (lf 7305793443383040573466) (lf 12953575609) (lf 12953575609)) (lf 15504007363) (lf 3457383))) (node (node (node (lf 882795696851353733) (lf 1053944576715079738) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 97318390243469) (lf 9371954912317672259668) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 7674674290458467172394) (lf 13490512069) (lf 13490512069)) (lf 9372022478413690945710)) (node (node (lf 10805715085) (lf 109963242962996) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 7010501415318493364236) (lf 101716973740197) (lf 101716973740197)) (lf 123709085556937) (lf 3326217)) (node (node (lf 10805813403) (lf 15301738596) (lf 10805813403) (lf 10805813403)) (node (lf 105015911211163) (lf 7674674278363839266836) (lf 105015911211163) (lf 105015911211163)) (lf 16711950553) (lf 3359031)) (node (node (lf 125906229436579) (lf 136347495825448) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 7969786161343779700768) (lf 13356277955) (lf 13356277955)) (lf 13208400242012121219110) (lf 3539321))) (node (node (node (lf 1269899) (lf 1117018061242564708) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1035951067114553440) (lf 11879702695) (lf 11879702695)) (node (lf 129207314784459) (lf 7969885249331675054128) (lf 129207314784459) (lf 129207314784459)) (lf 135255098540210)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 8781478918390379118604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1794259) (lf 3211543)) (node (node (lf 10805829787) (lf 9371783744745506291740) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 7969741119849947774998) (lf 35738356244511) (lf 35738356244511)) (lf 1843419) (lf 3227975)) (node (node (lf 10847144912192706764834) (lf 954862084565925940) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 55531042086981) (lf 7674593222366639472676) (lf 55531042086981) (lf 55531042086981)) (lf 131407143297191) (lf 12214951990)))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 9150593969139103825978) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670170696942895236) (lf 6789194543922755797030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857656139978)) (node (node (lf 647215) (lf 136349911810076) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 7010429357724455305228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465223) (lf 8781623065464292442182) (lf 5436465223) (lf 5436465223)) (lf 136905708208312)) (node (node (lf 954862087519248516) (lf 119860189937736) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 6789122476433113088020) (lf 1515577) (lf 1515577)) (lf 1777875) (lf 3211559)) (node (node (lf 1008911880453079196) (lf 94565516541992) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7084410014100092207262) (lf 6789140494130157486106) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622460577) (lf 3342681))) (node (node (node (lf 303109) (lf 9329049640) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 1008916275210747976) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 7969876236634862157862) (lf 44535120453701) (lf 44535120453701)) (lf 110621361574202983892762670)) (node (node (lf 7600842271574581133446) (lf 100067101294636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 7231817308207136849932) (lf 12282388643) (lf 12282388643)) (lf 44535523156041) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 14227996756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136351858475188) (lf 6789149498030877360148) (lf 136351858475188) (lf 136351858475188)) (lf 1777753) (lf 3522861)) (node (node (lf 15235080355) (lf 1053952271081603112) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 8781587012478017601562) (lf 106115691389089) (lf 106115691389089)) (lf 8634112179769926238370) (lf 3162479))) (node (node (node (lf 4899282961) (lf 1026926277485690944) (lf 4899282961) (lf 4899282961)) (node (lf 1433647) (lf 1035944470044786772) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 7969876238833885413418) (lf 119311039013061) (lf 119311039013061)) (lf 974931)) (node (node (lf 14027071633) (lf 126455917625396) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 7969741114352389636108) (lf 101716973625493) (lf 101716973625493)) (lf 1008921229322191048) (lf 3293453)) (node (node (lf 88521223348365) (lf 15704391786) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532085) (lf 7969876226739257507860) (lf 1532085) (lf 1532085)) (lf 136903762026697) (lf 3162431)) (node (node (lf 1026919682631049378) (lf 9150449846254446313516) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13624729795) (lf 7969822190140798730272) (lf 13624729795) (lf 13624729795)) (lf 15504007335) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 136348770959472) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 9372063005305799114848) (lf 12819226795) (lf 12819226795)) (node (lf 8634058124478159274122) (lf 7674728341350577111096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 116560715481146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 7674737324360576057356) (lf 105015777091735) (lf 105015777091735)) (lf 14698569875) (lf 3326231)) (node (node (lf 10671579287) (lf 8634085118581622439964) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 7674674279463350894614) (lf 69823216705591) (lf 69823216705591)) (lf 17114603727) (lf 3408201)) (node (node (lf 127005338427555) (lf 9371954894725486215220) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111478853827) (lf 7305676355290286866468) (lf 117111478853827) (lf 117111478853827)) (lf 15504023753) (lf 13422878792))))) (node (node (node (node (node (lf 286725) (lf 14630838362) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 8264979114614571089974) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 7969786163542802956324) (lf 117111747322053) (lf 117111747322053)) (lf 15436906696)) (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1117021358502314090) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 7969903268128231079992) (lf 44535388872717) (lf 44535388872717)) (lf 16712130743)) (node (node (lf 10182981059645083369476) (lf 109964048269376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 6051207677487115059220) (lf 100617327796375) (lf 100617327796375)) (lf 1531270608053633044) (lf 3293467)) (node (node (lf 1564831) (lf 1035913683719208988) (lf 1564831) (lf 1564831)) (node (lf 96114251522628260181950494) (lf 7674737329858134196246) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17114554527) (lf 3211601))) (node (node (node (lf 1597575) (lf 94567060045864) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 954868681635692608) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1468216364308684866) (lf 7010591501604692099110) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1957999)) (node (node (lf 1433745) (lf 12482723880) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 7969660049559096819724) (lf 105564995944592) (lf 105564995944592)) (lf 14027448523) (lf 1040505)) (node (node (lf 1252030385236402194) (lf 136352864600136) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 66524816023607) (lf 6125057704176870785044) (lf 66524816023607) (lf 66524816023607)) (lf 1777815) (lf 3375401)) (node (node (lf 2617548835) (lf 1026920777309929512) (lf 2617548835) (lf 2617548835)) (node (lf 9371806279240076607646) (lf 7969741122048971030554) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7181492323) (lf 3375461))) (node (node (node (lf 4630683653) (lf 94567329038380) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 9371999941716876279880) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286983) (lf 8781587019075087368230) (lf 5973286983) (lf 5973286983)) (lf 140203773485231)) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 6125039685380314759180) (lf 1482805) (lf 1482805)) (lf 101553310987325458780586000) (lf 3350935)) (node (node (lf 18143888236557) (lf 139652607492186) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 7969741118750436147220) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1549291054346960968) (lf 3326257)) (node (node (lf 29140078370853) (lf 116555749425192) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194036617376) (lf 6789149504627947126816) (lf 869299194036617376) (lf 869299194036617376)) (lf 195719848296484) (lf 3482023))) (node (node (node (lf 145140367032336) (lf 1117009265149542484) (lf 145140367032336) (lf 145140367032336)) (node (lf 3154468903) (lf 1144030862041284692) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 7674674293757002055728) (lf 1663051) (lf 1663051)) (lf 1666396739890462770)) (node (node (lf 1812111379) (lf 105565330604086) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 7010555458514021908492) (lf 34638441930775) (lf 34638441930775)) (lf 1008921229187940496) (lf 3293455)) (node (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 1581213) (lf 6272586621870053474326) (lf 1581213) (lf 1581213)) (lf 190221619183690) (lf 3547567)) (node (node (lf 1368103) (lf 9371972904725949218860) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 7453376406470775062560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16577781927) (lf 10470121500)))) (node (node (node (node (lf 548875) (lf 15301927012) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 9150593966940080570422) (lf 2751782949) (lf 2751782949)) (node (lf 125908377247941) (lf 7969822192339821985828) (lf 125908377247941) (lf 125908377247941)) (lf 1925227)) (node (node (lf 7527046286980976582794) (lf 109961632350236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446953) (lf 5682263784414951669772) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912724033677) (lf 7969885257028256448574) (lf 114912724033677) (lf 114912724033677)) (lf 2023655)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 6789095454835348815892) (lf 135801968320663) (lf 135801968320663)) (lf 117112149942421) (lf 3211553)) (node (node (lf 10625612834976808796176) (lf 1144000075715706908) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372703) (lf 6125039693076896153626) (lf 106115691372703) (lf 106115691372703)) (lf 1843297) (lf 3391829))) (node (node (node (lf 1335443) (lf 105562176487464) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 9150593972437638709312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1468229558850871362) (lf 7674674288259443916838) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 69826572574823)) (node (node (lf 1695883) (lf 15033172008) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 7305586270103599759372) (lf 3959873587) (lf 3959873587)) (lf 13893198023) (lf 991345)) (node (node (lf 50031738724379) (lf 13691125836) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119913) (lf 7010501419716539875348) (lf 66524279119913) (lf 66524279119913)) (lf 1728711) (lf 3195179)) (node (node (lf 6644097059) (lf 1144016568389681192) (lf 6644097059) (lf 6644097059)) (node (lf 35738356162593) (lf 7969786158045244817434) (lf 35738356162593) (lf 35738356162593)) (lf 15369789635) (lf 3506533))) (node (node (node (lf 11074183301) (lf 98965375549492) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1008918474234003532) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 7969786166841337839658) (lf 5973352521) (lf 5973352521)) (lf 1076488969238724782)) (node (node (lf 3288604689) (lf 100067638165556) (lf 3288604689) (lf 3288604689)) (node (lf 11363446580124630417428) (lf 7674566187574735667212) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 114912858317001) (lf 3227913)) (node (node (lf 1279039888305586188) (lf 15033303136) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550758555) (lf 7969786154746709934100) (lf 12550758555) (lf 12550758555)) (lf 14564368585) (lf 3473717)) (node (node (lf 88255274378863047984037892) (lf 123152819290152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033746499) (lf 7305676353091263610912) (lf 5033746499) (lf 5033746499)) (lf 125909249589412) (lf 3375481))) (node (node (node (lf 352267) (lf 1026943869671735392) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8634103170363527299168) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385855918090) (lf 7305793455477668479024) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1859795)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 7305739392490930634764) (lf 34638307581975) (lf 34638307581975)) (lf 14698586323) (lf 3227925)) (node (node (lf 2080595991) (lf 774704905331245084) (lf 2080595991) (lf 2080595991)) (node (lf 864793395117523100) (lf 7969732112650693017622) (lf 864793395117523100) (lf 864793395117523100)) (lf 14698504347) (lf 3342661)) (node (node (lf 56628540203047) (lf 9371783757939645825076) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 6494001601647080685604) (lf 46734412161093) (lf 46734412161093)) (lf 127008828350631) (lf 12080701492)))) (node (node (node (node (lf 9518817198302440800260) (lf 1106032) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 3288670245) (lf 954865383100809274) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167502018) (lf 7969885242734605287460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407411962027)) (node (node (lf 253963) (lf 126454307012636) (lf 253963) (lf 253963)) (node (lf 91882494649641645491159056) (lf 6272559594774731063308) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114362968211596) (lf 7969903275824812474438) (lf 114362968211596) (lf 114362968211596)) (lf 8120901689)) (node (node (lf 954862087519248530) (lf 139650862661696) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 7969687075554907602964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 972894631594852500) (lf 3195173)) (node (node (lf 123708011454609) (lf 954857684640038952) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015911309487) (lf 7674566195271317061658) (lf 105015911309487) (lf 105015911309487)) (lf 15101272273) (lf 3178841))) (node (node (node (lf 1089541) (lf 126453166161960) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1116998268758130752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503843527) (lf 7969849215037097885734) (lf 15503843527) (lf 15503843527)) (lf 110620845065368920025317422)) (node (node (lf 1433759) (lf 16643981352) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 6272586616372495335436) (lf 12148170915) (lf 12148170915)) (lf 16040714439) (lf 925761)) (node (node (lf 85232590957989897410068490) (lf 125358553464916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 7969732111551181389844) (lf 136902151184567) (lf 136902151184567)) (lf 1630359) (lf 3375405)) (node (node (lf 15235063971) (lf 918844280247222312) (lf 15235063971) (lf 15235063971)) (node (lf 12953575601) (lf 7969876230037792391194) (lf 12953575601) (lf 12953575601)) (lf 15504007331) (lf 3359083))) (node (node (node (lf 1237127) (lf 900825487650652224) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 1026937270790029396) (lf 11879686285) (lf 11879686285)) (node (lf 119311039013063) (lf 8781478934883053535274) (lf 119311039013063) (lf 119311039013063)) (lf 7584210993)) (node (node (lf 11879456909) (lf 119858847760436) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 7969732107153134878732) (lf 101716973740181) (lf 101716973740181)) (lf 114912724066449) (lf 3178765)) (node (node (lf 86322065875085) (lf 136354743648356) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 7969822183543728963604) (lf 102816351084699) (lf 102816351084699)) (lf 16711885001) (lf 3359035)) (node (node (lf 125905692565637) (lf 139646433361960) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 7231952427191074488352) (lf 13624713411) (lf 13624713411)) (lf 13208400238163494748198) (lf 3187075))) (node (node (node (lf 1400971) (lf 1144039659006836836) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1053965465624068192) (lf 12819243183) (lf 12819243183)) (node (lf 8043708269824413548682) (lf 7969930285327948841008) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543)) (node (node (lf 14161207443) (lf 12214730806) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 7231979437793722482700) (lf 101717107957927) (lf 101717107957927)) (lf 1728707) (lf 3227927)) (node (node (lf 10805829783) (lf 864776897878818844) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956091) (lf 7305703369191469744150) (lf 69823350956091) (lf 69823350956091)) (lf 17114603739) (lf 3260743)) (node (node (lf 10847144912193109426215) (lf 8412724202890844700724) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 97926090784102505085681668) (lf 7969741127546529169444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805189808295) (lf 12483387450)))) (node (node (node (node (lf 1335429) (lf 17046757502) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1035930176393625658) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 7305703377987562766374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857656139946)) (node (node (lf 9961593105864873607178) (lf 139648446742556) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 105564995961004) (lf 7231790286609372577804) (lf 105564995961004) (lf 105564995961004)) (lf 7449747535) (lf 2089087)) (node (node (lf 1252030385236402194) (lf 123158724870216) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 35737953558581) (lf 7231844334202947633172) (lf 35737953558581) (lf 35737953558581)) (lf 14564352199) (lf 3227943)) (node (node (lf 8265006124671624773776) (lf 1116987273641295912) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588751548590) (lf 7305649328194964455450) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709555343520) (lf 3359067))) (node (node (node (lf 565253) (lf 810742500255236140) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 9150593976835685220424) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 7453376409769309945894) (lf 48933166964805) (lf 48933166964805)) (lf 140203773485287)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7305604284502109274124) (lf 12282388627) (lf 12282388627)) (lf 53331750395977) (lf 3195139)) (node (node (lf 8043618172539944263818) (lf 136353669906516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136352328261814) (lf 7010510426915794632724) (lf 136352328261814) (lf 136352328261814)) (lf 53332287332425) (lf 3178801)) (node (node (lf 12013887651) (lf 109958679560232) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 6125057710773940551712) (lf 106115691323553) (lf 106115691323553)) (lf 1876069) (lf 3244399))) (node (node (node (lf 145138219352068) (lf 1116998270033264704) (lf 145138219352068) (lf 145138219352068)) (node (lf 3288719403) (lf 9371981933915436531796) (lf 3288719403) (lf 3288719403)) (node (lf 14027399365) (lf 8781587021274110623786) (lf 14027399365) (lf 14027399365)) (lf 974899)) (node (node (lf 14027202705) (lf 128654940913716) (lf 14027202705) (lf 14027202705)) (node (lf 12148056213) (lf 6789167508031340363788) (lf 12148056213) (lf 12148056213)) (lf 8265082710607389065360) (lf 3162383)) (node (node (lf 10805813397) (lf 136355146301546) (lf 10805813397) (lf 10805813397)) (node (lf 1532077) (lf 7674737328758622568468) (lf 1532077) (lf 1532077)) (lf 136904298930377) (lf 3244351)) (node (node (lf 1026915284114751620) (lf 954857686519414828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14161600707) (lf 7305766425083811184672) (lf 14161600707) (lf 14161600707)) (lf 16577847527) (lf 1105931))) (node (node (node (lf 80999653353768227677749252) (lf 139647305891952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1144039658134306916) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 7969876246530466807864) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 7969885229540465754124) (lf 101717107859607) (lf 101717107859607)) (lf 1744981) (lf 3162395)) (node (node (lf 12819095707) (lf 1008892085954936860) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 7969822184643240591382) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17114603679) (lf 3162443)) (node (node (lf 127005875298467) (lf 9371972909123995729972) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571876035) (lf 7969759141945038684196) (lf 125907571876035) (lf 125907571876035)) (lf 16711999689) (lf 13422911560))))) (node (node (node (node (node (lf 548869) (lf 14630871130) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 837769593765707830) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840344261) (lf 7231952429390097743908) (lf 125907840344261) (lf 125907840344261)) (lf 136354878750920)) (node (node (lf 6346382602072256233604) (lf 100066027552796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 9372063010803357253738) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082885) (lf 7969930289725995352120) (lf 114912724082885) (lf 114912724082885)) (lf 17114783975)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 7674521155976508391444) (lf 105015642742935) (lf 105015642742935)) (lf 1531272257522401300) (lf 3440925)) (node (node (lf 1318945) (lf 9371981903129110954012) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 7969885235038023893014) (lf 106115691405495) (lf 106115691405495)) (lf 2089167) (lf 3244369))) (node (node (node (lf 1204363) (lf 94567328481320) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 8412724209487914467392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12027736546106405347394) (lf 7231952430489609371686) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 62129856929895)) (node (node (lf 1695889) (lf 12885426216) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 8781316788803793485836) (lf 1466419) (lf 1466419)) (lf 14027448519) (lf 1040497)) (node (node (lf 12282159251) (lf 139651399532616) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 6272631656766815633428) (lf 66524279136297) (lf 66524279136297)) (lf 16577667271) (lf 3457321)) (node (node (lf 2885984291) (lf 1053942375476805672) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 6789167515727921758234) (lf 1581121) (lf 1581121)) (lf 6913024035) (lf 3391845))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 10000375941) (lf 10000375941)) (node (lf 11879686315) (lf 9372062992111659581512) (lf 11879686315) (lf 11879686315)) (node (lf 48933703852101) (lf 6789194546121779052586) (lf 48933703852101) (lf 48933703852101)) (lf 140203773452463)) (node (node (lf 270353) (lf 11543642156) (lf 270353) (lf 270353)) (node (lf 31339638464533) (lf 6789122472035066576908) (lf 31339638464533) (lf 31339638464533)) (lf 101553901283135817486237712) (lf 3383707)) (node (node (lf 15944730714125) (lf 125359358771296) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 6494019607249497178132) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1549304248486494280) (lf 3375413)) (node (node (lf 55528357437477) (lf 1026943867054456872) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 7305658338692754096160) (lf 1597507) (lf 1597507)) (lf 15369789637) (lf 3359091))) (node (node (node (lf 1138699) (lf 119856096477274) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 9372062998708729348180) (lf 4228243499) (lf 4228243499)) (node (lf 58829979623499) (lf 7969822198936891752496) (lf 58829979623499) (lf 58829979623499)) (lf 2023651)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 7305703363693911605260) (lf 31339772698647) (lf 31339772698647)) (lf 1728595) (lf 3326223)) (node (node (lf 2214846491) (lf 1008892084880736284) (lf 2214846491) (lf 2214846491)) (node (lf 1482925) (lf 7305604289999667413014) (lf 1482925) (lf 1482925)) (lf 190221619183642) (lf 3178821)) (node (node (lf 56628003282983) (lf 1116987273641852972) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 7674737335355692335136) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 1105960)))) (node (node (node (node (lf 286739) (lf 15301959780) (lf 286739) (lf 286739)) (node (lf 31339370061863) (lf 1144014369366868022) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 7305766427282834440228) (lf 117111747289221) (lf 117111747289221)) (lf 61030076604459)) (node (node (lf 7527046286980775231620) (lf 119857237147676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695639569) (lf 5903624713299868942348) (lf 62125695639569) (lf 62125695639569)) (node (lf 114362968260804) (lf 7674737355146901635140) (lf 114362968260804) (lf 114362968260804)) (lf 16577781943)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 7231817312605183361044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 119311307415701) (lf 3244321)) (node (node (lf 10625756950164884652048) (lf 837764092583575592) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200686117047) (lf 6789122479731647971354) (lf 140200686117047) (lf 140200686117047)) (lf 53332287299617) (lf 3473749))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 9371954901322555981888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893181639) (lf 7969822193439333613606) (lf 13893181639) (lf 13893181639)) (lf 62129856897103)) (node (node (lf 1302663) (lf 15301640232) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 7969669056758351577100) (lf 3959840803) (lf 3959840803)) (lf 1695947) (lf 991329)) (node (node (lf 50031738740763) (lf 136353133035596) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023593) (lf 7305649324896429572116) (lf 66524816023593) (lf 66524816023593)) (lf 1728663) (lf 3244331)) (node (node (lf 11208532131) (lf 900825483422728232) (lf 11208532131) (lf 11208532131)) (node (lf 4362592289) (lf 7674674281662374150170) (lf 4362592289) (lf 4362592289)) (lf 15369789603) (lf 3539301))) (node (node (node (lf 13221666949) (lf 1144013270727770164) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 1008922872280514644) (lf 11611234445) (lf 11611234445)) (node (lf 12101460473106039095364) (lf 7231952432688632627242) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1144045712696787118)) (node (node (lf 5436088337) (lf 102266661453876) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 7969714092754625363980) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123709085573325) (lf 3260681)) (node (node (lf 88521223397525) (lf 136354475212896) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 7231952420594004721684) (lf 105015911276715) (lf 105015911276715)) (lf 16711885013) (lf 3506485)) (node (node (lf 88255274414891845003001860) (lf 1117015860944044072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570617411) (lf 6789194540624220913696) (lf 5570617411) (lf 5570617411)) (lf 1892455) (lf 3408249))) (node (node (node (lf 614411) (lf 123154631360608) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1026943867859796064) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233317385788735498) (lf 7969876242132420296752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859763)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 7674674273965792755724) (lf 65425170161703) (lf 65425170161703)) (lf 14295916739) (lf 3326229)) (node (node (lf 4228112411) (lf 9371720694350722990108) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 6789149499130388987926) (lf 1564735) (lf 1564735)) (lf 120410684874907) (lf 3162439)) (node (node (lf 10846928735012546469922) (lf 8265006135112823734324) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 55530505183301) (lf 6789149506826970382372) (lf 55530505183301) (lf 55530505183301)) (lf 135805726941383) (lf 12080734260)))) (node (node (node (node (lf 1106053) (lf 1138800) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 9371900854828492554298) (lf 3825541157) (lf 3825541157)) (node (lf 7822338331541218279556) (lf 6494019617145101828134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407411765419)) (node (node (lf 385055) (lf 128653330300956) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 6493920523659648335884) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 7969930297422576746566) (lf 1695823) (lf 1695823)) (lf 1693419988264353848)) (node (node (lf 954862087049461892) (lf 112163608428616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 6051252713483388846100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 117112082825364) (lf 3309861)) (node (node (lf 864779649745649808) (lf 1008900880973791272) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911309471) (lf 7969714100451206758426) (lf 105015911309471) (lf 105015911309471)) (lf 15101272225) (lf 3227993))) (node (node (node (lf 106501) (lf 128652189450280) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 1144019866925006912) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 7305793449980110340134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 110621361578709332567638062)) (node (node (lf 1695903) (lf 17046683688) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 6789095450437302304780) (lf 12148170899) (lf 12148170899)) (lf 1958095) (lf 794689)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 6272640663966070390804) (lf 136902151184565) (lf 136902151184565)) (lf 2023575) (lf 3440941)) (node (node (lf 11476983971) (lf 954873077803057192) (lf 11476983971) (lf 11476983971)) (node (lf 12953575585) (lf 7453376403172240179226) (lf 12953575585) (lf 12953575585)) (lf 15772442819) (lf 3457387))) (node (node (node (lf 1368199) (lf 900825483422728203) (lf 1368199) (lf 1368199)) (node (lf 11611185293) (lf 9371972926716181774420) (lf 11611185293) (lf 11611185293)) (node (lf 14027399367) (lf 8781505956480817807402) (lf 14027399367) (lf 14027399367)) (lf 62129856716849)) (node (node (lf 14026940557) (lf 123157382692916) (lf 14026940557) (lf 14026940557)) (node (lf 12416622757) (lf 6789149493632830849036) (lf 12416622757) (lf 12416622757)) (lf 123709085556881) (lf 3195149)) (node (node (lf 10537361557) (lf 139653278580836) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 7305793440084505690132) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709622493385) (lf 3440955)) (node (node (lf 125906229436549) (lf 8264952087519248678956) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161584323) (lf 7305739403486046912544) (lf 14161584323) (lf 14161584323)) (lf 16040911075) (lf 3219847))) (node (node (node (lf 1663115) (lf 128652189499498) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1117015860944175200) (lf 16040468655) (lf 16040468655)) (node (lf 8634004080183119200394) (lf 8781587024572645507120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147495)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 7305766414088694906892) (lf 101717107957911) (lf 101717107957911)) (lf 1728659) (lf 3277079)) (node (node (lf 12819112095) (lf 954848890426392604) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 7969786155846221561878) (lf 35738356211759) (lf 35738356211759)) (lf 2089185) (lf 3293511)) (node (node (lf 10847144912193109418018) (lf 1008905280094470196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 6789167521225479897124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870067985174806694) (lf 12886007872)))) (node (node (node (node (lf 1597573) (lf 17046790270) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 1116994970223247418) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412670172896167501956) (lf 7453277330577507614758) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 130857655943338)) (node (node (lf 1187979) (lf 11543085096) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 7305577262904345001996) (lf 97318457409680) (lf 97318457409680)) (lf 5302214727) (lf 17114783983)) (node (node (lf 152834129715218) (lf 125357748158536) (lf 152834129715218) (lf 152834129715218)) (node (lf 31339772813353) (lf 7305631310497920057364) (lf 31339772813353) (lf 31339772813353)) (lf 14564352151) (lf 3260711)) (node (node (lf 1008911880453079184) (lf 1144008871808172072) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751548574) (lf 6272640667264605274138) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1859683) (lf 3490139))) (node (node (node (lf 1409392645) (lf 864785695515344940) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 9371954905720602493000) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 7674737338654227218470) (lf 4899528773) (lf 4899528773)) (lf 131407411994831)) (node (node (lf 139277) (lf 116559775957036) (lf 139277) (lf 139277)) (node (lf 12550824099) (lf 7674539165976971395084) (lf 12550824099) (lf 12550824099)) (lf 62127843418185) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 139652204838996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 7231871355800711905300) (lf 1531963) (lf 1531963)) (lf 66526963769429) (lf 3211569)) (node (node (lf 15235113123) (lf 954875276826345512) (lf 15235113123) (lf 15235113123)) (node (lf 12953526449) (lf 6493992592248802672672) (lf 12953526449) (lf 12953526449)) (lf 195719848542276) (lf 3285391))) (node (node (node (lf 145140366835716) (lf 112159515082828) (lf 145140366835716) (lf 145140366835716)) (node (lf 3288719399) (lf 1053958868554301524) (lf 3288719399) (lf 3288719399)) (node (lf 14564270277) (lf 7231952435987167510576) (lf 14564270277) (lf 14564270277)) (lf 811091)) (node (node (lf 936845490254913676) (lf 12080513076) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 828761849185206420) (lf 7010528436916257636364) (lf 828761849185206420) (lf 828761849185206420)) (lf 941365585509941392) (lf 3211535)) (node (node (lf 10805813389) (lf 16643981424) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 7969885233938512265236) (lf 1532061) (lf 1532061)) (lf 1117015867454554312) (lf 3277119)) (node (node (lf 1026919682161262724) (lf 8412724198492798189612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15235342531) (lf 7305793446681575456800) (lf 15235342531) (lf 15235342531)) (lf 16040911047) (lf 9060024331))) (node (node (node (lf 81000833945388945089052676) (lf 1144050654123114616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 9150639029324633423974) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 7674737348549831868472) (lf 44535388921925) (lf 44535388921925)) (lf 17114800375)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 7969903243938975268876) (lf 135802102669479) (lf 135802102669479)) (lf 48933972254741) (lf 3195163)) (node (node (lf 1302683) (lf 1026906484464451612) (lf 1302683) (lf 1302683)) (node (lf 96114251527134608856891422) (lf 7305766419586253045782) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 2089179) (lf 3195211)) (node (node (lf 127005875364007) (lf 1116991671688364084) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289283) (lf 6789194542823244169252) (lf 117111747289283) (lf 117111747289283)) (lf 16711983305) (lf 13691314252))))))
set_option maxRecDepth 524288 in
private def p27895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37fe02a8175025137f613080cd075a0a42381c06d02de0d0438181309aff05bc1768d7e9bf71acc0c84df98b9610626fbc59b033537d60bc85970331342e1088d0a8e071c0c1134d958b1635de27985708e0735dc38147618f421d82685c0c90e411c76135816f1b2a1c746854df385ce1c8238ec71d0f961d7237ec7d50df937c603480c3047e010403e4def81c604726f6c07302fe378a6f5c6b50321377602b8ddc9bd305d405d4de780621072650c1af03b91cb639682268dc701d4650409d8dc602726f2c0dd094e02ea6f1c0dd1a6712a405d46f584ee0a8a370c09d0dc21f2c37a8d329bc3195c2634ddf875a06326eec5e10405376e0368d3e9bb31dbc36446c380de1b0c6da4dd788fa137a6eac3cd1b391c6638c809c9ba709946854dd18ee21dfe3eb877e9b9f01d413880ba88f301dc23c4dcd8786065a6a1c52506291dce04e8d43023d1b7604e86dd0dc21f543e586c90ee6372e02f8dc9800e10926e3c0d51b8911ee03b847a9b8b015c13980ba9b8711242624dc180ca357c0c84dbb82de01ac6dd4dbf814e02e414f4dbd85da1c826ddc0e71b730bb469f4daf9b5e11ea6dbc037010136d624c83cd1b67110c2134da99b5202726d8c783098d36be01280ba9b5b0a0c3274dab84fa193a6d4c6e11b4f1b340304da58b36138a373c6e70139368e11b829e9b43028c6cfc0b5053d3676307846e9b371b343c34d998dba0272686cd0d03e1365e106803b00b936561a0837c8e831b343a04d939a0e01926c8c0c70422097c3904d1b8d6e063a390cd4b0f421c840f7800f000a346a6a5c6d10df2352a38cc71903e91d7e3df875e9a3f027468f81909b1f08dc14d4d8d9a8e1c02692c015013a349435e47338f421cca6c5c0b909c51dae3e5876a8ef31d8c3bc4d8987720a8a674cce91ad5361e024824d0362076236fc6df0139349e1a0809d1a4e04c26c2cd5f031934de0d78d369b0702fc03e805f1b031b3436c4d7f81ce0472110c341044128fe3578a3e99fb015c67e4d7d80da08826bdc0d9078635ca6bcc0c702d2063408e8d470e1d35de3df87309aeb03641514d7384e60a8a6abc07101aa094c6ab4897927203fc44b4d7184e608026b7c74d0e4f1f143934cfd84e633f23ecc45709bd1b96372809c8f1b1f643c64d6d85560b2a666c2ab06891cae3958ccd052135ae15582c89a0b034c68246eb8dd61f5c3654d69895602ea6b3c4b70b15338e1558ce28c671b8c38f809d0c6607da396c09d1a4a1cb26b2c7d50e55358e2ca85389ac31f2c38e4d5f8e1e1b363e586cc9a5b08446964ce38592338c1a247558fb61d526aec0db0b36067a6adc0b707491cfe396873f05251b5e3eb86d69a23199468887a49aaf01240434d4180da06a46a782230e36261e3eb872c8e33350438e46c58c52261a361c779013a1b1437346bb8e321c8435d86c30d921ddc6ab4d598dc202726abcd3d00c135561e4809d084e1b846a9c7cb0ee5354639087a10eed353e0d481f09a9b056c0cb46c18192086404e86dd0dc21aec36086c90dea352e02e800302391cfe3eb873e9a9301dc25280ba9a7f34fc04e4d478f961bd26a2c0cd076234226a1c6f51a831f2c3704d3f8dc6330c08e47438d861d0a69ec007084d3416038815b1a091bc63ea86f09a7700ec0638d3980ba341e04e8d070d9134de13f805705f2080269ac7bf0e050b1e16388a09a670804170811c9a2f345c38c4d3182da0472697c27f062934b601c805c9a571f5438c46ff8fae1bfa694c18507411dbe3ea876e9a4f1bfc692c7d70dbd348e385818e9a43063404e8d1f9a0e1c2a09ec0730279347607481288def1bdc3df871e9a37047402e8d198de2345e3ea86c89a2b1c34689c7d70dd534463ed87c683c701d40f14cbb80ee32ea687c6c30e413436390809d0d861b920f1c27b0461076e0ed801d03c504fe039813e9a1706a40f7413f81e204fa684c2910e7b027439e8d078faa1b72682c047010d340e0518d01814a0e9267fc05704fe33f60d7820099f7015c13f81af040533e602c83d3073d33de00f803103b133d6039813e93d31a9435689e8873f12cc21b439d873e02d41ce4cf3816e0e82678c4050a21338e671875499df153c34d4ced837206ec3394ceb825a052a674c7cf0e931f643a44ce78d0a0cd434d4ce5836600ca086c4eb0a9e043428947538fb61d4a671c7db0e8d338627485028f931f24332479d8cfe1a8a363c6c70f3a159266fc7db0f391d2e3e8874a99bb09ec1164cdb84f208ba272c40d091d136e26d80a709c9336600d802f082d335e0d8824b0459335629a852d01f532ae1ed8caa99a701dc25683db08f533460748110999f17643394ccd8faa1cf23adc7d50eb5332e05380b70331332602c868d086d331e003800309361104212811f198b1dd4661c7bf0ded330621b8cbf8bb2178c3394cbd815a02cc01941b3836606d43394cbb895e11ea65cc6990abd32de25b80ba834303a4089419d814202bc0ce419b8342028c0cd4cb58cfe1a6a659c599196312a42714caf81b20f0c1514cad84ee1942655c077095a11d2652c07707aa3292654c4a700b211441e98436994f05e42cc84a90b15329624384a508e9328e0eb81d30065328613e82308f4f06dc11644d98fb21e9a268c4d109b202ea64fc0f9027513c627784f1006532760db82790411) (q (ReplayFast.packedGroup 6 0x1d413d80ba9e03187466946eb889613fc375805e873b03dc1a88cf50afe0e7277fc0e301ce2a32375c6eb02053bf607b8cf49df708ec0d48d7c9df301440194ef7834e08f46be4ef58b663bce34786729de3029c05286a10c9d3bbe12e81a70472088a776c6570529107e256841e9dd705f41a9827b07353ba61a98cdc9dcf1a14199869a8aa3152c2a88416854b0354045429d854a029414e4c57843e18a462b4ee58b421702771c7a10f49046e0758138822b046c00d81149dc313b42884edf8ab23b5a20fc3db086d105620a801f083d3b7606b808a9db7012c24583d5082d3b663a882c89daf13b42894ed589da145a769c69106253b4627585149d9f13ac2894ecd85620b7a765c40d0b993b262d5861a9d8f09ec1d04ec58b5e16b40194ec3836208ba760c4b70c993afe3bb8d531a1e356400581f09d7b01bc25087a29d7701c406980ba9d730b0c75bc01b03b13ad602580889d670d041c24eb185b601340ef4eaf8dae1dc2756c4271bb20182699c17901b634ca755c14900f93aa613083ad06f93a9e2d8861a9d4b09841d686e50ec20df2751c0c30906010c0404ea1807a10fc2138e9f9bb2017a636cc6f18e6112c6364c6f887e11146374e9d84ee12ac3264e9b80e615ec2ba80bb004204ea74cc17b01e204e22b5c56b193d3a5e34486a29d2b05ec0944e9382e20bb408e4e918b96106420e845f0a253a3e0758173029e04e239fc239034e1cfa682c29f0172137a12ac2551a093a362308d829c0f037414f45ef8b72381a2f4c5e90bde19ca745c25505410f761ef83dd0ce53a263bc84249a4f01b41338d269d0f0da4089472d80da099c1a0872c9d0b09d41dc8e7a9d07129c21b4e8189d6144273fc3bd1cf539f627485649b9b03646e64d17834a365c68b81ee9cf703741514e7988a610da73bc027025139d602a8181017539ce01681109ce300dc22484851cdf017c736cd8100fd37360ba8dcc9cd7060413a83b905f60e6a734c35f0741388613281a900da35643728d610e663882733c2770535399613b829e9bd301546f44e63816a065a38ec2e30e39396e1de80d91cb539861348d589b1309d46c44e5f830a0e6a72ec3bd0545396e13a82a29cb309d40c28de2996f061465b4cf18a9a13ac6784e578792109272ac7630e45394e6db841a9ca30b9c6984e27896e389a185c30b060619ca65bc283196d393e2d586209c9b1bb436c4e4b8d9e1b44388874303221acc14a4e499abe063a713c6a11c4d391e37e81329c8b17243394e439a8e047a720c03700b938fe15583429c7b121403f4e3b8b32067a71cc03103bd346e68d818c9c6f163c0c742d385a6077a71ac11f0dee07da719c5cb0d32182a718c6a10ca138be01884189b931e8c37386c90ef23722716c44d00c938ae0d981dc9b9337240304e2999c60402691c7a31a4536c63d18db09c4f0a0c3284e2589fe040a711c1a91a563594710c1ef044e0b8419f839a9c3f12d41e984369b3b03242268d9c9c3b19943a34e1b8792109a39fc25d0e7e088a0dac1d9036a188270cc3d308a6106a70bc15f010d385635082830745384e2e5841a9c230cfc1d3839a8d8f1b1c3a34e0f8d9a0192706c0d7091a022a705c3d3083537be39982228e5701b411c81a70e55379614986b5052137561708db29b8701f46ddcd410db136de1ec83d70ce536ce02e8d191a61367632b849d098d36662bb839c9b23036c26e4d838d32182218bc69106210c3e187866b062d35466a884269a831b3402e46e180ae1b82395c25d0e5518ce13686329983016466046c3893e1b0a69dc1691a751c0e1338702844301b411047db8196370a3ebc06f1b391f560378dd48fa309ac6dd47cb80d2360a1cfc059073d1f260b48dee8f8f01646f247c582d2047a3e1c1691b211f0624d8db28f7f01a46db47bb84ca3502040c0690101088e0368222826701ac099413580d604d203ec06900f911ae037846a88d301bc234446d80de11b203fc06900fd089e036822688df01bc237422580da08923dbc7d10f911ea63e887a8802b1f2c00a47978f961e5a376c7cb0dd91e8e3ea8d988d731f5435c477d8faa1eea3b2c7d50ef91d463b287508e771d9439d47298eca1ca23cfc7a30f3d1e463d187908e131e8c38447b58f8a1eda3d9c7c50f651eae3e287aa8ccb1f6c33247b18fb61ed23d0c7db0f611d8e3b187c28f371d8c3cd47898ec61e223b6c7630ed91e663d087c08e2f1e8438b47698f7e1e62388c7bf0e211af63eb86bc8e2b1f5c3b446bf8fae1c52332c7c70cc9005635f80148d7b1af400a46b98d7200526c2c0c71b0938261a0816f04ce0df2698c0e71a6104c60b381309ae3015c6b84cef8d0633ba66dc07519b5337603a8cdc99af01d466b4cb381b632ca23ac07708e9023e038808e811701c4045420180ae080223bc07708ed082602b8208840b015c102420380ae080a103c057040d08d603a8234845b01d4116422f80ea08ba118c07504611e9e03a87a6846701d4119443780b210da094c055025102260388088810f01c4043408d80e2023264fc073193d04ee039813a827301cc09c4c9d80ae3272395c72b044536166c2805c9a3b05d402a8d1c826301ac0728143026137062c7844d1b81381e2db80329c0701547014e058e9a1ce63e287389c07060c0944d2d819234b2700c363032d) (ReplayFast.packedGroup 6 0x105c2468f6d154a058c58a81ad828a1f8a0d5c1ad035619927c5c7751aa6330c6ac8009023d3e2621c8f449f0f16344044f8586c23e0e1b281109f0319b433385389eff182c30485a90b990bae10687e6839f069412f803b018e1f0c02e82eb0d921b2c1658d2b0d7e073c7b281f09efb09ac6de4eb18b963ac27afc68d1ebd3dee352881c9ef302bc050819e9eef31fc7bac43f18f5384e01280171c253d467a78f509c9b05840434c5198a208ec6304b938292393255ecabd1726051c5654abd8292050c55e4f738de204727b8c08509293dbe1e684689e4305b47904f6d815e008409d8f6b86be33d27b4c0b1015e0ecc1d14e4d80fe39340814f67802600147564f658b4216fa7b1c443089231e27b0c44308922d5a757ceaf00fd3b9626286b3098d3a866cb86c903da1e8a70ec3c91d41344602c805717e2085460e48118d063d7a406ce1d05911fd63fa8ee48fdb17f42ff87e70fe21fb44068811055207242d08ee50cfa34427afc05900aa13ac29c4f5d9e9a2dda7adc71507e93d66010801702263d5e1b481169eab067c1b281989ea71e4c6b64f5180ae306c10a8bee9e9f08441068bfe9e9b08443f34f4b8fe21f9c18f87ec9013205435988089e93005c01181df1e8f0d9c0ee4f45816602842714f4380ae01541c7830e9b971b3c3ba84431b953aa60b58ea89e77346409146bb8d7607c276cc66d0ce2070273bc23506ba08ba6d3c3c9087a1092690c1a5197b09b40f84c578a22045a611cda70f0d1dae3b58780974f32f421b4b9f896a10da5cdc5b10c452d962f38f2a963702dc053819e95eb122c55cc3d508e92ad60b583ab1a412aae34586a29553098c0618d58926b33b4100487f89ea0f8c339487b81da007415a811090f3028404f83d5009e00ca43bc56d195521ce13281f690d305c409247b982ae046a3cfc6730cef12c430983e308ed19d63d887468cb719dc33c86750cb6196435786ad0d6221cc3dc879f0aee28ac2bf8a690ace0d944be812d10d121ce2bb8a73141628ac1c786a30c4a18f453a861106c62784435c21f10d30d6450c47d38ea21f4c34b486791b2224c07f893490cb015c10180290175218e27588618d2219ca42fc65b0cba3cea428c1771e0521361fe840b0065211e025808e908b309c21f8c289077189c4094823983230ac3078c309007168c2e087f59db21eba269c60f184506d63fa8803036a0d1430f41b590060d943f981b5068a39dc05680ab015201d44238823107621ec269886909da15d47a183a510fe193c62b887889a7211c1b28823015601d40148073025a134c43c821f174e2d941738201173d134e03b807100ea393c248862109a616c4300483b9cee02ac054807700e201d4014807310c201ec41d821f10f2393c4228869025a2c6c55b8aa904120b942d88ab90c4618f41d2484590e6218405580a900e200ac00c84ed0aea219420e83a510fe0fcc1bd8af4907739dc05580a900e201d40398add156a2aac09682e510d22b7c2ba83a4880b101427148218c0a207e2aa8f328c3f154c79941b5836a1ab442841b5868a211430f8365104213b41b0883b0d5a207c03b8071003201d40398867109a21dc0968321036a2adc11e8b9a903f1ab403a8073103d20ee356807500e6087c40fc84d06422e9c09688668c3f21141b2882110de1a941a28e770c3e15d440f461f8d4a20ec30f886b10c604b47a2483b8d5a01d40398f4310ce21dc096821f174e0c9c41d461f8d5a02ac03b807100ea00a4039885f10ce01ec0968ab51636087c10488770c7a187a7a2c0ab00e200a4039807b04022c6a7a1c07700ea393c038802b00323d1262bc37b18ad2c6e55b8aa905ce2aca586cb1b161a051454c4345868a3d0c40d48458d5a21127a2c4930922134c20d4f438d5a205a2abc5570a213d062e08f3f8f561d3279ec2a9059530062a58ece96072c5c0a28a9095cb08f411c8ae495a72b4c11d8c0090431ab4410434586ca0d12401c80b0d66205a1a2c027066e006408883450fcb153c76744ed80ee01cc2764345866e1f941a287f28fcb1f943f780ff10050d163f287f5004e006419b8111015600a4100831b1cee35dc1a2480788ae10da1a2c2ad00e61fbc40382cb025a1d1c5818b0b0eaa0bb41a24f3b8a060b2c3c9c7510f2513b627685709cef02a473b47b58bae19ca3acc7b50eb13ce62d185c09e6f02ac04f829e90df1abc356886e9e6b138c24848598d5e21626bbc07700e635da438c03700be36043df485d90ba1adc4384f338d061a6a55fc14902862afa5d8c147159d2d565aa8bb1028e2bc2798c279036e080a797cd190239270e1398f2a937f012c04549b7938626fc1f789b6837f06f40df86729e5b01b412e86e49e5706bc1014edd9dba3ca61b5808888df127c1e6842d1ba211ba793c3d709d610742fd84168d73069435c4e7987a639e2792c4a1079a17442164f238ba210aa790c0e70ee53c7e06a824901153c760be835302713c6e06c817701753c661e1829c9e2f036478ac17901753c4e138829e9e23129c26f4f0f84e20914786c1b104593c2e1e183bb18d528e67858a390d4e1aac51a4a3995121ad451c4f0b8d5a1a943588a369e1301447294d999b3205dc1af81969d3f3a7c2124f0781b6034c5514f05806e120403f4d9982ee0e6c6cc80a5033d38960228e249e07))) (q (q (ReplayFast.packedGroup 6 0x361c5e086b900de1f842448be4960f01640128017082e11f4246807f15952bde02b8059178e08440648439016202840128017004612e42248be11c26105c20d8bc108fa16f40d2807f039a2b2c11b8239010e2f341af822c95b313f408143b380b2008412f826b04ca31ac78e8c4a849f2024127859d0aa62c1a127c439016602c405780a100b20154127816902ce05ac5bc8b6716fe3db41d9834b074215d4271424f887202cc050824f09c51f8e7cd80591a220834601424f835a031c01c8af70e1e1b3402e8ad9049e1f8c05880a100b2005c011836b06d20a7c0ec8ba295b306b406380390e1e1b3438686d7087202cc0508b9315b2375c03f4ba39f3634446cb8c0285af005c01182d703b12b6602c80b100ae2bb456c8d2d1f262b9a5c9c0b1015e028402c8057004205040a48abd15b204e4696835906ba2e4a57bc58d035a031c05880af01420164010818f032205040a483a7049e2af409c835d06962bdc1d68b9385362b9a127c1410142005c044848d091202840a08017010e050c0638039015e016402b80550042093c12b835d02722edc5ce8ba917662e8c5b383cb1b2e038c5c086ca96ef05245bb4b838142005c1268086970301b40d486bc96ef030403f4b6d807e051c0814aff807e03045c94af98cda145a578c55f15b713ac28b4aaf85da1f0a41cc23f010120b634c882590321ab440a4811816202841df8e8a8f73172c0ee477b8b363d121a6c445089631e216dc0c90422097c16cc7a30ee61b24001805c854301640e7c1cf088a110c64341cf9902113463f41ad835a073c05880a10042005c16c8f8505410b66010801706ce3e3a0e7c1cf088a110c0d6880905b60b647cc8c8685b3202416d81cf088a10fc05880af00ae01542cc82d917c631f45c18c3b18de031c0b487c30422097c6de82e119163da41d9839b0d420d2c1a48c93176a316c25185d100d60bae0d48d0c85b306b416d81cf088a015c02a802305d62df45bb8b7305b23ac41088b6d1f223934557823f10490bae0d6880905b6073c22285991f0e10e40578057004a005c01182eb18ce30845e982d91d62031c0b48c05007608340d28d970d921b2c3678d650d7e1c440c78191074e0d3411b835d039a1ee42de8bad083205142468ae8869b050402b8c211c9a0db4574833f028a2eb41a68c4d04ca3bda175c1ad10120b6c0e784450b323e1c02b802301920bac6178bcb1d6205a45fa803b042a01743678711031e06441d383ad186a1dec1ae834b1c9a2e940a28ada8ef702c405780570f720e6c6ea8ba485d7073c22282db035a3e5c23e84871022123411b877b05d601bc57f481185b6073c1088f97088a06b4726881110722be44168af1047e303257cc01700460b740f04acf83960b44421cf3f0b8920e60d6840d1eb120b67ca882c90230844412477b84be0844222802308fa121c1758af1159e2bfc758849f1a762b52175c211019200dc6dd41cf835a202416d80590046073c5ab877b089611346478c7f1d620bac609477b80b23e64640444f84ca353a0e7c2db00b22044404859917d2031c02b8c4119023e1c05881cf192200f4227805d0422210a227c05500b22e1c2cc8be902d2031c02b8c41016602c405780a1004a1b243678711031e06440a083a71cf631cc12f87c3075a0b8464683a31c2a15d474d8c9b17723af40a28c9515fa122423a41cf85b6015402c8811170e20240d6859917d205a406380571882320425c8f870162008c1f38eb1089e30543bd820d1b2e13643a486cf0e2206441d38e7b039e31ca408c1ad05b610e402c844b107231e47ac8b5b081a204241fc20d1a2d20e62258809035a0b6c2cc80b100b220e45ef883f10873e4c636483f80b201545c08057186e1f0c17082ed19120ecc05880af073601641ae83491c9a20fc62c823b15f120e605084390166137c23e8809035a16640118eb1091a3e0c7ca8f9b10860dac412882d90720a2c4164843835a0b644214bf19f36032402c805717e22b6401d823f1b7736ec3df4f9b850a08446884f8385b2008400b8f8300b2015c7248c1d17a22b9c60180c7006e365c36586d70f7e01fc11b823d02820514625836d069a2eaa7ccc59d0042005c16c815d02213e5e05084390166137a726c0a1002e39327cac2d90042005c7c14f93877e39ea421c021002e044241fc8430d6a20fa7c8c021002e3e3e1b581109ebf18f435148119ebe20443004e498162028415142db901206b47c38f8f0a9610fc22483e70b2a016402b80550042005c7bb8c3f170a165c08b811317ce0b6c0a080c702d239246094f8f901206b42ca80591f223e3c7b18c7a9f2306b44048021002e3d642ac881905b204441b286b10fed2f865ef844317c13e3e2878f589c9339246cb4f8d8b2a31ea7bdc4390c112d5e02c80571882113461f4833982a113460941ad901220cc02c81ad16ba113402c8b5f16a21a64583c8190aee3dea0d6c059106610e47c4859516be112c5ab80590b322c7c0128017180215cc20b8f6d091a2c440b181ad153d20ce7c38439160e3d1421f844316b220cc5998f498b963d22419c057168608344194b07887210fc2228443160d2d6e05980a109bd2c1e600805700aa15cc5ad8b0716862d645b18e130b2e2ccc7b68b211626031c0738d971a321f125adc025002e16542cc8b5b1646) (ReplayFast.packedGroup 6 0x6c0ef46dd8dba00040068e9e95fb0bd41024afb835e081257bc0c90d752bbe1e4803d04260b9c03186c90ede34ac213809b03e92b9e338831495b70eec6cc4ad9879210a2565c2391bf92b06258827d0c2e193235dcf670d75291625b81850d42162a439c1a910e5290e026811883d707ac5d88b9694832904521862714892906316862914812ab63488535062926d61f983f113691dee01b877a906711342c784c8905b1bdc0914811834a09ac0f74805848a20062e587ff8362077208dc17f02351f8e3398db70fc316d40194469879611fc23447dd874a0d641d147c98bbe2e7a3dcc1b719b5092e2e58051049607723bdc0bf1b851b6e0ba80d31a991afe063805c8d7b178410346b9895e15b42c5467b8b6e11c430d464b803e0f5443f82b118ad192607482f70251169e32480b90c951596333866d19da1406139820287d7363409a419d8096021a059c06b01ce05b4692405b8ba232f200bc055002e015c02d80b3088a2dcc2218b89033a3d721d9c1490ef50abe364805c80b7016c00bc82d002d0a862748500849f15b409d41ad82d203343b941ab85c23baa02dc8090166110c222805b002e16740d583eb18e906ae02b8f4d1885016e40481ad016610fc01c844501c603f402b805b0fba30042bb85731002207440284e90a021e2c66f85650ace127c1e6816d023e1bcc37d86ff0d7a1de4216867b0b4e06ac3328bcb055e04c20f5c14902862b0202dc5991011005e00b805b0fcd005e059844300b2015c00b81eb1eee30b46cb8f49181507ae0d68017016610fc05880a100ae07ac6138d2d015e317a0f5c1ad0072005c02e819d1e923d420cec0b1014202be73d802586c60a7a00bc6cb049e07ac1d982a10d72165c0d680b3088601545bd80e30872344c36b8039015e009401080170d7e105c56584fd15de040c5b6814103391afe057802108fa122c577807f0282051c0cec19d039e2eba35cc1ad0166110c02a8b7b01c6015c61686cb1a261b2401c8439004a005c641806f079a1ae45c08c0b18a6384c2e584fd0832040c0a08b8309210ece12786db03d71b2437886cb035a00e4059844501fa10e402b80550fba1afc1d98bdb16fa30bc55687c902d2038c642849f079a07aa35fc1ad00aa1b2437880b308862f645bd84bb82d20fa6071811e83d707ac35e43b38b2a20220f5c1eb0f45093e0598443087e111463e8f8d016610fc2218f8918f5073e1ac81388167093c0598597101102ce02c80b3049e10e40e785991e8902ce12781ad087202cc050805907d60fa425d86bf18e6113463883b30b3213721d9c0590ffe2b9c05f8057183a11f41d986cb1b2e3d2460143b3817e016402a8b7501c6015c60e803900421b5c689807f010220440a081470fc6300c5d5823d0766312c68b8f1d05da31aa35fc4bb08720fa412781ad007201640508025002e1ee407187e10ffe2d5c108825f1a5a1b243658d2b1a261afc4088833034a07c42e78ad9083616f40e682371c2d2b66565840d0c092b2e0508025002e022420b814115b12ab60128017090e329476b84168fc31ee407180c9007210e402c8cb316ae084469686c90d961bc436b8d130d7e204441987e115f6113457e47e1834a009400b87e1047e11f40e685bd08311f8602c802300fe02040a38839046e08ec3f08b9d1dd22fea408c0170046384c2e581df09fa0b1408247b9819200e402c843900ae015400b802316e22e1c108844d170a017436586d70ffe2ab45ad847d010208dc11f87b916d51ffe0508017091a3b723bdc23f00f912ee0d6824f07d610e402c83e91c661f8c01c80550ef6032c02e86c90de212ec7a68b7501c63a4c7858810897710e402c8e3307d600e402b8c1d00aa016402b8b7101961f743f1805d0d922b2c619826102e21e8c25d84990ffe2fc42458c3c95970eec408c5971ef11f8602c805516d6303c0718e928ef7093c21c80590ef60fac02b8c3f1e9a31c21f4c24f035a03f421c80590db60fa43f08adb19711f8602c824f0db6165c1f446db8b323e2216bc25105ad0fae0588cae87d30fa4226844b191d0fa66488449192d093e0d68059049e2f5c1f58bd11022016402a8b6901c6015c5e380390872009400b8acb00d202fc36d87e10db201f403f823708fa2bdc5e08d97034a1b2c35e8d1307d2040c5ef84fd082d2bde02c805516d2015c5e380b10142005c01181d905360cc41dc87f105da2f723f0c6db00b22b2c05f805516d2038c02b8bc7007210e436686ed1a8e365c0818e93178213f45ee8e131d0a2f7c2248be68db7016456580bf00aa2da40718057178e00e405880af014200840a08abd02720cfc3f08bdd02e209ac1768e931b7a1be4106876117820df41d3829b046e091436d8bcc8fc300840578139067e02c4050805907723c745e68d8f0db7015c02c8bc70352099405f80690872009400b8d7d0e5e1ccc36680150db6365c3df8bc108fa0fa46fc8bde87d706b402c8055049e2da40718057178e02bc0108d2d04be1b246b286f11d262f741f581410fc22b2c55e8f1d02722f3419f8efa8fc306b4127805907d6050402b8bc71a5a1b443a1825f042203240508017010e08dc6f243eb80b201545b480e300ae2f1c69686c90d961afc68986d7019200e421c8103020213f41628af717ce2c1c5ef83ed07d601fc5c08acb179a)) (q (ReplayFast.packedGroup 6 0x1dc2494f49824e3d227a8c12706293c8e74d8ebc9c9b19a433580fa864b2824192480b9016150c3fe4d4d8dfe1b2a65ec5f10ce5323e027811687cb13d41f24c4d8d2232f2624cc8f124b3c8c4928e4c97fb22dc35488ac8483087c1204bf989d6353233ac6750c212ba6206849495bf100c2778516946f1a3451b417782ee3b5c0cf4add988e2fdc11f8adc95a72b4c6248adf047e2fe2570c0771ea12b5656a8c4d15d208f46024ad595aa08e411f8ae095ab2b5411d8bfc9ed33a6c430429b813e02ac14d4f6784e208c2430c4f310c13d7613882770c393d66138822c9727010c5c94f4f8d4a3d3a75bc02d1d6d3d461ea80329e9f3d3c4714c7198e2235a7a7c32d116d3d3630782229e930e7c29c4f4587c211d2651cf1b1d7a328a633cc67042230ba79ac27f04053c8e49288d09e370ac443048a586822292785c68f1d3619ca77dc7b10c213bce0718e7182d21dca15bc3d3056d2e767388b9d17dd3bb60e2821a9dbb07146b54ed7814a028c1d045238a36148c0d94ebd8d2228da15bc2b5056e00ca74dc2bb1d3538360258e0c9d670bdc3394eb18a56147c3394eab814a029c3294e71842a39c274dc2bd006520be00b882e9d2b0a041014e93923214fc48e4e918d2213dc15e86729d1719c41884e71973a306a647c8e1191e244a726c32f114138f607680ef0ce5281615582a9140938ce0cf81629c2f0ca44564e1583521cb2709c693145537f66fe86b50d5625826fec9110d4e24526fcc9230d4e249a42ac8551225210e42182c8916b0c7c45a4df39c0614e26f2c65b0d2d3756349860a8ef708fc3bd4dcb814a028c1d14dc38d5a1a944b04dc18552345a6ddc6ad0d6224424cac1c9132936be35a89229b33258c6c6c6a712bd215635a895e89af005c42a44cf89ae133c05d49a5934a23623f0c68d0ce616ce2d987e09b0f0ffc28b4d4f806207726a6c68d0fc534b62a68ece992f13d477a4a7d99be325a406c2a906422032538ca710d521acc53e4cb98f261412643ccb90e8d228e0e588a2933f322464348e580ee36ba451c99f13b10c76472831d0652228a693c5a30c2134960e388a09a2f072c4014d1183d2174a527c6b5149d342e35a8a68994713d46514cdb84fa3a5a65ec4f50ce532e666f856698270aa40e28c12993712bc23b49ff93fe27e2160c6af0581322e645894e992f13a42b34c95803a00c420b4c938a5e19ca4f7c5a91de527ae29f854112390c964f7832513d532461448240924b0cac19688a68a7b253c492853d1279323e19488b4991b01c403b809f015a3cd2506c0170ff528265048a0c93ff1acc4ff42c18d5a27da15fc2bf058200ca472c8e5063e229a645c6b312bd322635b86b31221298e5318492945b124c06b84e2941b283418e8a2c990f2534642c6b51215320e356894c98eb040c68a818e98e70f5423b4c71864223b2637c6a70d522532636c1c5059131ae2d785a9174d316e275854f0a212826190832b141131660d981d898af00cc15f87e298a7011c0434bf183962fc2625c02f003e044261fc68f0b6a19ca61ec0d5010d30d6336866918692696190832d134930d60fe85f698671a343394c1d85720d5a609c31f059128f63548a3c981f014420d4c0d81a6021a4cfc1c9133d302e34283350621300e15482c897f71a3c18a4bf18392265a5f4c0dd05352f963d687af0ea21e4416786630a092f8e344867297bf12942714a7b8d0217da53cc18b128d29de34685f694c711ec252849494a3298c35986ad14a1298e52786af14c5299e53386a70d4a298a533ca650d5a299a529ca530d4e1aa45274a5394ca1acc5294a01940229e435386a514ed29e65008a790d5a29ea500c6a90d661abc54449fb940227dc35389fa94031aa43598a00945728ac35a86b10d6e29da515cbdf0d5e1ab45154bdf946a1acc5164bdd82fa0e825edc32905912f661f1847a8f1b1f3c3a4878d0596198c2814bd381b6138a5e8c5a316d5296652f862d14b1296e314863114b52f3607f889c94bb00cc1608a3789ee19ca519c62714b928be51786b50d6e2f32517ca2f0d521a9c5154a2f946e1acc51749f193e21ad435b89f693e327bc35989f0945328a435b86b514e928a651486b314652ee60b980ba94072ee435386ad140529c653886a714dd2f3653c86ab14552f2e07f8890978f0c8419688a28297062c0a54bc1836e09e411a4bb994021a944ff4bb781d604625dac6b314bd2ece35288e2976301447484baf82de349a396c16f0e592eb60658dc0820b01140824aef887e2bba419c0cb10650ece06683b29757032c6e54ae5842637ca569cae515a52aa60348aa8975303447764ba5818e063a1cec18507392e8e1338eb29073097c68546c381961b0a020c04110712e761098f4e972f128c7914b93818a38f25c4c0dd1e212e1e13a8f1a970b00fc7554b83818a39c2110c26704411f5e25087d68fab127c3ea47cb806e1f2a57ec1b915f92016028880488d3126423446bd84e61af235cc17f0d712dfe0bf824e96ef00fc5bb4b7d84ee32ba5bdc1851c292de60788e948f7f02fc3df45658bb615922b5c17f0ad51e9e13c87a696eb174435d4b73896e09f405d4b718396090a5b6c1af04012dae0e485c096d319fc2ac869a96cf15342884b5b87121a8a555c38f15552d5e1398206820b13fc0824b07805a) (ReplayFast.packedGroup 6 0x2c3655b8b0ca093149c28e8672a08f14b42998cec8bab16842ea5045818e06325e6cbcd127d410e8218b47152a08fc593504397362a5c0648fd2a0833a6c7694fbf917e220c07f88b896c33efc5b0848315453efe242847f1541308e0658c231f7d40fe24d858f08821322702c06d1c0940f624e9032a077056c08c4871817e21c208cc047023140e623f8fbf0c1e40de3c2877f08d540d602781189f7f11fc7df5033819611342648d9b00bd40c63b98f8b002210925e6cbcd11c540be45688a703162202816c0f7027140ae1018318a0530d841b28114a04f0c7c4544b15803a00c420d4ad389d630ca406c679101921f635686a510f921661ba8ad28d631ac442c41eb83d62c527b6c40d1ed93bee2048b6686571fbc19587f89dbb006401481de9c0b099c69f4b9b847a08ec5944b8b80ee01d45cd47358482087c77d873496072c0c5844ac395862e2c0a38b1698a33b747028240958b051c5624b1198a22bb255ecabd16212b4e038807515a5409605580a9036a0e6a811c145031d4086287841aa03f00c401782c295f3103457c8ecaa03b33c451d45af80ea01dc72741d18b5e0744765501b9e62159430e50198d5e1ab45055017919a405647480ff110d27d635788ac858f085c16349d787762dea0f9c1a5041a07ca4d0c9a113ea071c4eb4e3980a238e420d4bf197e2277c0e289c6a027198416450119bb23e827f1c48901ae3f8a807c8df0d4e238a3cdc6ad11bd1c4e3cd87128a8f151435785468ecf1dbc3b3500d891a3ad2757c0c51f421204757500582e20fa2800c0cb1f1d3ffe29f894c9f7303fc4b3473d81a21cf2776c68f06310d1e155821f068d29de53b84310c1538fe2d8861c9a2319f46884d6f9ade3bb26b5c5b1190b18f430e475781d62dfa198cc850c7a252c7ff833111da40044a388ad0eae40145ed88d6990b3ffc34386a306de0cc4476894d2002251c456875706361ad448583370712235c47e81c917b635ac4a587470b621d547dc4331a002251c4568757190a07241984c858eae3214198c8d706660cc45154c85929a38fc4a5863d1556321271fd001128e1d5c18d8f390f5e1d446b588fd129a0d646424757a002251c3438c83129e1a6c456900711ae07243ab894b1e721ebc3a88bdb11da38fc194890b20172aac1c785e1201314941874e3f928e22b446b81c9129a35ac47e835d06b2230c0ed829d12160a2c5ff4bdb83920c7c1548802926b24d42fb47579906253c8008947115a401c46b81c90d0e1a6c2d8863d0c3a1e7410e852106de0d2447e8f79055638fc1b1875712161d2c5ed4935926a0c04339493584fe24d2803c94d06c23212802c94d066e3212717c01d1c5d3ffe7ff894ca00718f45555001929a17e47ffc6ad129d3e1620685109e473c8c0194f83896e3e0a156c1e9055a0bc23a0cfdf042a1d0263ac0e302d231d23b5c3cb08d61dac1fb4e8b89d63b3c288804f19a12e46600854b171f013c2884b1f809e044255bcb1f156e051c5c74b6789d62d9a5bac2e316392c8e03a827d1f092c7e0a48ab6956705240a18ab2963b09ac0fa4b198cd23a2a564c4a316e92aee55d814702862b2255dcabb02922e42588cb11153d2b1e5638a92962b2a9458a814516452c3e587814516392c4658f814516212b1e585814516312ade5638143156d3ff621e83c90352128c6a84fdf80763f7a7fdc03b00bd3fe61088f8c9fef3adc0884ff5806e01f27f9c0e7023d3fc622e859c9fdb3fb444e4fef9c7a04427f6c6a711313fae0df822c9fd312bc2b68ab89fcf12bc55c4d5f82d2357a7dec5cb1f793f960df8cdc8e831d041484fe3894a137a68fc2611a3d3f862ed86729fbf085402e4fdd8e2206427edc3cd093e109a7ecc03700bd2eae5d5819098e712946394fd180363f427ebc17f02713f56028803308063ef239ec2630e7a2e227e9ca9715221cac54a4fd1805e10627e7c25d05293f360d281f09c6f033c71b4fcb836e09e41004fc99f5a081c07a80b50251343675f842712a300340098d0c922b24544a8818b11393f1e2b289c30b993f1622f8d829f870f5464d4fc188e615c279ec281040d379e07f8f3c83c301446f381e09f7f12642634fbd80a207821f1c66d0ae20f8c64d4fbb895e11d27dcc61d043a38fa7dbc38d07893ed627b85389f6701445704af784be2bda7d8c0d11bc13ebe0aa813a9f5b33b4102482780ea01c412c88269f57179c73c4fa983b20d6c66e4d4d807203940a180c70266353402f4fa785ce084c6e94fa58936369a7d1c07504f202ea7d0c49f079a1092737c44b090639ba7cfc0f116fd1bae01c86ea9b57185c6d54f9d81ae12942448089003e11d27cdc5ab0c393e6606480609f2f1b3c02f4f9584d60df20a5c74f0e12052a7c8c4a3034a354223bc61708ed357e063818d1757357c02f4ba98cde199c18a4371855a0dc417843b3807e0eca5d1c49b17552e261318ba8907305bc5d140c385ce20e2020c0c300812e1622b8b888c9703045c243e187c2192a752c16b1d49388e1328e229aa317446a8805a9f1f112401e805e9f1b1c7c367805d000a07c274fcbab0886330c3e2801100063a7a790c06b1e41191e34386470d45159e09685669f1303fc6b64f87809e105a7c2c0db1ad13e0e13b8f1687270e4c1c880ba9ef318743d385f69eef3d7414f4f6d80e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2a370c0c9075209843a0837d046e08e454a833f0f4d0b960c182e51516229455386e1218242c2862c5e704051b8654582e502ca02d485880c70dc22a940918cc30d9e019402e844500762a7c5b28a90914b2294866498f952a2a4454b82590472263a858c179151d1b8617280c70dc22a9c86681af036e2a4454a803b00ba1b2436886f10e8642c48628a9aa16305940be8eff023d1b8606382e502ca432486090d50002000c01d8d3f1522098c13486e1152e42c454a50d585ca4304063816521aa01740048f2ea1ab0b940b280c7218236cc69c8a8d04de05f454d50d380762a42868c4a3154d0b9617290cf83062a2a172c18502f20b9454750cd816a377256ccad91539229645290cb830a2a6a452c1af219606dc54a81b906de43345478173151a0d5c45250cd836e2a540d790cb152200ec063805d0da21d0c862cacb2189432e5488215218b431454b50c98946148454f4da588c23692860c2e11f962a54134806d016a08040d78a91040e34ec25185e7153d0b960638a9b02ca02d486082e105ca2db47e5820715322a4454a85e70bc2085454f8aa7152e128c83d86cd1ff6110c7c98aa2a183031c54d80b50dc22a4410a8a97218a2a9c8608a9f218f179c8238202a18b028c05a8e6521870d8c15150c182ca09bc251817f151a3bfc85fc06b1a7d1b860638a9b016a06bc5b28f2b153e1784553826f09461b8485ec17f151942ee6988a8ca1733f7c54850b79f9601b454a50b5848a0a7a370c0e700d6059405a86e0a1670b8410050b199fa0e5c78750af84d22a9c12e8a970bc2424a856c26104de2a5c55380dd09563712855c499079611aa854c0090239429e1d68190a14b0d0409a4f21954e195c24e80d10b9e096c2188535151605c471a8a9304f217b454a8f2d0f3218d43078aa11e423c0271ac17105da38d46ac8d3f1ac2003c0fb4e358012002c71a50a384fe41645494f21843a082c29a85731516173c2b68a8d105a2a5c12d80a51e4232c4551482d84b609cc13a8a93153606a4176882c9e430344790482d83ee1bdc698420b954e029424e84a309422a8c54f8aa11c7e10c46698573196102c6545816d151a173c0d4882d153609d454b8283154e1a3405c80b1015614e421990a31ed62a84307820b152206cc01980f7198120b612d817105da20b40fb50a3843a190471f50a18b9e2a9412d80511522032c2268ffb0d9234ac8508a9504f22a4c7e6c20d1f99428654885cf043a425c5498273152e264e12c8239042a264a84fc3ad0f461c2c372876105c20bf47548e0915160cfc5468d3f208a0384840509d82d205ac84dca8b060e2a6a84bc1a704ca08340f8509381b22a3c06e8aa3017a02948498a93212e42541015097817a037455180d9151e424c54980a521362a7c84b8202a1370364547816900da037455180bd08863fec36486cd0f4641ec1348a9b2133389c5535097817a037455180d9151e424c8238a92a12b126c8238a9ea12701b40b48265041a20fc69d8ae51efa0b8424e8a9915362a9c848c3b916f5423e0948a8a9c23097411c87411c2235f2846c27f005a03dc84686731d7a1a34104508d805a09fc2f58202a1171bc484582e1060e048c545508b8bc23272844c45715450e6600781f086ff1a74170833f07322a6c1d5837ea10f110c2228aa3210b16545525083867e42060a08138a0ff05ac13087a2a0fb0eac0b5806d04ce027455a875f028238241be8a8d067e04e283dc06d04ce356283cc217041a2a6417e8a92a0ef08642b28a969df336dc77c507580ae3f7c02e8a91006a06bc01e80331b6e2a72839c3a902e22a6417e8a8aa0e31494552506f952e085406882630cae3cc4149906d84722a52835cf070886085401d87bc9cbb036472e5069893a2a9a833ca9b02e2048a7e7c60d1dde2a523dec0cb00c11d1682c8a93035e03443b187450f7a354c3cc84a320a2173c7988f2b152a09fc7968a9b02e22a2c7e7820505fa2a627e7c21907523f3a828c4430f8236d48288639154141965b68a9085d701b4175506385c2418654a8eeb1519417e0788f1ca0bb01b40378a951542129478142af83ea1c646958001055d416e2e884a31aa63584213801300b54166068826d0422415e2218ac898e7121c639420b841608e43dd4f6b8ada334a72ac16f0ada2a326deca8f01be05ac65b8a9a976336f4545473f82f215b47b58b7e8c73126c31c87bd0efa354c3c184271f620f1c00983c908fa1cfc54e463982ca098c32b80d1093618d431c860d0d3a2ec42138d530f0e3ec4264847d0b1a326c35c802f151a05bc0b68a9b15160c1c0944bb182ca0f1c65d856d151a05bc0b3816d15362a3c545827f076e0c1c1d1473f84c6195c24d8fe7193615b42b4860d151a2ec40b7816d15222a6c545873f1526174410586351caa07c239fc65701a20c1c56d8a9904321cfc82acfcb152941461e68aa107922a7400683c704c6195c068849b0dce1b946d887630e6611f482886350b9e17445498fe70ad22ec45488eef1e622a52829c2151521414623e83cd15420f1c3068c9aa09f0eb454d504d8a4a1114552504b8d421f7256dc16520962a3c6ff80f1151a05bc54d83bb15b602946e5839b0aee0d7c0cd504b82ce2de454647b58ba20f24251842c8bbb17743da4e9388a61f2229ec53d13d73a4c4f585431265) (ReplayFast.packedGroup 6 0x2a7c398849f154117a61e7866501e22a340b7806b069202742f487cd89361c7e29a8a9e8bd300bc07980f5079e03c4546816f00d60d242f58a930cca0274013802102ca125c38f802d1546378c54b82110bd22a7c24f8aa10e62173c2278a950c2e39da398c64d0ca2184c34f86728bd317a48448b9e8ccb00840138165017a032c05d84ab15450f3e010802702ca0f3c2f6c0bd019602ec1e8c4a915450f3e55380f1151a05bc2f58a9300d60d242f686190dca35646878d530a6a2a7c2e88b97085a004c1e883cf03ee0b8c17782e9153219943e684450d2e2a9434c89588bdb1a3455380f1151a05bc2f58a9300d603d4079834901c200bc01686730b6239dc54a81a9068217b4113860f1542186404e8d35026a158465d461981e603c42518cd5153d17b6035834901c21cc44c38d350dbe04d425184a10ac22a7c6698aa08bd703c4546806b01ea03cc1a4903705c20c3418382fd0ce62a6c54c816f0bda2a7c30c85eb0b622a9c6ee8bc109462a541a08ebd0dca1d8470483a707520eac54b8d75151d3af65e08a950042009c0b280bd019602ec55184a5154241dc30789aa8bdb40dc07980f5061a19cc01685ed040517d62f685f50ce532f63468fe086930d2465e8aa68c3300b4101434984b63b1c01682011d7a2a841a48269152a18647484ebd86923b1c12d802d08ca435c15e8ebd15360c1c8468ea70405423627b908d01f53af615e834904de099c5538a950c2a3af286bcec704b640de016820086933b1c65e8aa704d22a545e0826f06922a6a6eec2bd01e20c1c81b4cbd9d8e096c0168ddc8bd717ac65e503786ba1ee41ab4ec784b600840138165152609b41358aa7153640dc05d8ef11526099454a826b15363b1c1a9802f004e008400d82bf04da2a9c016861509ee297429b80fa9d8f2a4c12f8a9702ca009c12d903704d62a6c01080bb04ca2a541368aa7005a337414c86a11d8d40de549826d1ffb12dc5534c3f893a12e45508b611ffa183c1e59036986b0aec61a8c3ea173127425184a115462a7c55080770f8d0e0e34e8a8f02d20b8405e809f152e0a040b280df21ae2a6417c8a9b215a0eb41c1875d0bc21b3479590b8a1af05a4170828102ca08641d88d4b0ec20dfc6c2811d19861b3c7ef8a910bc23caa6c2c16901c2000c77f90811b0943561838b7aa19f05c436680cb20f62a5436480090f4609ac54985e11e61432e0b890a91e764306065805f0886113454f8aa50aca4122854c1710196000400380030076047454886fb1a8e270c3bc85cf0f822a7c2f98aa7209f12741378d58a07f032c10982e31ba6358483d8171151638b62928dcd9c5a2a92657ca9500da2a6c3648d2b0f46054c54c821305c6374a0a9ca9b02e22a2c0b78a8d02d62a3c0a98dcc97031b243b786cb08723a1422b845d15362a7c54e826b079240f454a81a9170203846578277154e128c2e88426995f40f454a8e8515361b3c38886c91aca059473d8e07195e0e9c11b8a8f1afa08840b5833f151a42040c6503d84e243027ccc2111f3136f610b8a909a3f1de454e84390b1e032c6de8a9f093640fc1e48657084e2a9c2e78ac11c4e2a5454d806d02d60eb468f4dbd953a163c6de8aa7007a195c81e4dbd8872163c0c380cb097212d402c82850bbe39e406f8a9d1f1e1b3c36987110f123ff403b8dbd196e413c0c84ffd819612e45508b61093213126b4c2771ad135ee1e484a3087a173c21387790da600f45ba8a8f1af62a4c3dd8f1984222a5a6bdc03d0792128c21e85cf084e1de43698d7b152e032402f4d7b887a00f45ba8d7b151d2dd6063805e8f772a4c3dd8213041a2a6454882511e311eee3128a930b9e2dd454c8caf1e3209c411b8e3f152a1eec7fe860f153a31cc5504b75888a128c7a68b751a42113c54d8a91152a09d48604f4d8e4634ac3bc86c9084e001c0314d5588763552396c2691e9900963968a9304e60094151472d8b9e126c06581650ba22a9c25b82770c9a32b4713860d0d3a2a6c7248dcf01762a5403981a90e5a2a32724c26b00aa2a2c0b882ed1c920e9c1c1875d0ebe351c854809ca17f3cc45494f8b9f16109285ec5e7152518ce687887282cb05943198aa3217e42ee54f90b1889a0b962908aa482cb18cc55180cb217e2a7c1728a9302ca127424c8aa71542060c0c2817f07b62a2c54d8a8d05da34c466186cf03db3a4c0c0cf8f1539059686586331546032c0c090cf05ca2a4c3198aa3019607b40b2826b1ab2358417681f7001e34fa0f6c06b2179079e3c484c4830342c41728a9304d607b40f38a9b21760602858c5cf217e2a7c05b90b11cf22a72858c63315460b945498165007a3e3c85886c903d21bc43d1806b00122a3408e817b151542fe85f90ce9a7b34f402f50cd807a2a72864c43b1cad42fe3198aa309360b94549816502f22a3c067818502fe2a6c5468eff04d60bb485f46338c66432a6bfc03d1a7118ce86782e5152618cc6bf90bc8c670b9454982ed04d6059405b80b50df2330c3b08d0f21920834108821315222a5c54c8e071cf632bc12283a7151e2a541c180c700da06a4439869d0c66173c6568aa6a1930b9454982ed02ca02d47be88111ba603245488a95152e43061228e06a177346403250b185ca2a4c0b28d3900d62a340bd817d17622a6a452c0c91fbd06060c0817d2176)) (q (ReplayFast.packedGroup 6 0x2a3c54684b3077603dc07c8eeb170e2a5454b81a9042207c469586c90ac6019230cc09d151604843298a9305ce2a641768a9b0c3207b42e782e10692059437b8705152e0ee41cd835d05391c161a480c90c3207b42e7821105d62a5404e8a8b02420bb454d86f703da178c2ec812105c200bc00d8021004e00b40b284f714ba0e6c1b18fe48def09d413d8a97152a032410882ea8ca7179c0f646198c3207b4090809d1516179c2ef8a93154e0bb4108849d15362a5c1d78aa28c33024c04c81ed0b9e0274545834901c2047c6618f8d217918562ef8aa68bd71bc408f44c795363c0c54a4467813a2a2c010802702ca119a0f6c02f096610dc0f6908888cf396406e8a9b1b8a0bb454941ed805e12cc21b8439013a2a2c01080270972032c0f6809902d205c40b68a8f15362a345c38a9708a62a747c786d30f120fdc263847d10ee2d821fbc65721310e0601e80cb1846131c550847d10ed07b6017809d01962a2c070811f0702330c24e86cf03da2a9a1c0c02f096610dc21c809d15160d24070811f0ee6330c0008f9683030d4c54a412189660e0454b80c9005e060421b85cf069204846618ff921790e061fb8aa3005e060421b8021004e05941c080dd0f8e35a46e7820a87ef00bc0c084370b9e0d240658521154a119c090844d152e1be466183f71a1e1b3c549805f000a07da233c521154a0d2409086f91986343c22686cf0bd2119c54941818242330c367818115260fdc54b8457154617a60648f8f1f562a721fbc02d02ca0e0413983f68303048466186cf0df2343c21c834908ce060454b80930701060622b845303022a8a233c2111f3200140f74121813a2a2c070812087030274545834901c200bc233827304ea09c45498a9b152a05c403683811ab2032c5518457086e173c43486f710e5119e04e8a8b069203840178021004e059405d80bd01b22a3c0b4811d1a7e330c03580010d9e2a3402f80f701f2158a1fbd0b9154e17cc10143d184e600b485943819a8e04921abcd3f05d30b84102414d8e0a1d8439987011ac206a4176822103de0a1c704409d813a1c7a07ac19f151d02760a6809d154e0a04549827d152a06a400d8277152e08440788a8d05062a6c1a080f306ae0ba407a80e1005a263c1c081350e0a1ccc110823703ba14dc7224381829a02745538281152609dc54b821104fa2a541c081a9069207c406482e901e22a34035856107a21b2c36f849f0936108c5508aa31f32329486643d18ac2053404e8aa704ee0a0c07980f104fa0d5c5468a9b152a0d0400d8a9705022a4c108898f03520d2405c802f005a261c38a8221044e08dc30681dd08f616f42e58aa1153a0f34233843f007a0fda1c0c14d013a2a9c1408a9301e22a341418a9b04fa2a541a081a904ee2a5c06482e9017201ac1a480e1005e1c6c6b089870dfe35641138135093e18341c0409d85d205340788a8d00d603d40798349013a2a5c13a827104e62a6c54a8a9307a21c6c2f485cf10e60b8c54c85eb197e2a7a2f5c16509461b7c06580c715462a3c1e187bb1aba2a922f4c14d013a2a5c1398a9301e22a3413a8a9b04e22a541a080f306ae17a454f85d111fd17a60a682e901e22a34035834907a2186436f80cb154602e4017880687a303c4546814d013a2a5c13a8a9b04e22a541a08273152606a417480b90692038401789870dfe089c09a860d0c1e0e062b0847b1541027607a80f3005a0f44549809d153e17d40938204813b03840788a8d029a0f44549827f153609e454a834105d2032403583490946027469a81350ac21d7c01680f301ea17ac1ab82850bd22a641d483810e7a26a434e8aa3194e0f122f4c0f301ea00b42f445eb84322a642f4c2fd197a08121e8c21107a1158e21c8cc087a30f44251871e87a3032417480f1151a01ac1a48d590a6a2a7c826905a85d3053405c80a501e22a341a48021004e02440b3816f151e2a6c65b8b8704fe2a9c54b8a93042214d454f904d1591053638f83d1154e0534013802102ca0ba405d80bd0bd62a4c0788a8d0692174425185e9151e059c2b145e9817a415c7834563a09a34320a6c0270042059417480bb017a053454d85eb152603c4546806b01ea03cc1a4802f0ac62a7c660843908a6115c54e8aa3007a084c1088a99152e0bec1dc8b871b962a3c0b38b750d921e8c35090688ac7009c010816505d202ec05e814d153617ac54980f1151a01ac1a480e1005e0f4455385d10422128c54b8b8701ba2a3c551821302ce2a6404e86e50d860bec73583b91a6a1e64550833f1b9604d434e85610c76183423d43d181e603d417485dd029a38c454d43cf89662a7a174c2e901960f421d7c2131d0a2a62174c497029a2a6c2f58a9306920ba425b84b309522a9c54f8aa30ba2110c35d821315320bbe17d8ada85d312bc0788a8d00d60d2424b85eb152612dc5538d591aa62a8425984a9153e2a8c2e88db4829b0f3c25b83cf01ea03cc2ee85e91a6a0f3c33280f1151a05bc2f58a9301ea03cc070802f005a1cc40a68aa1172e39dc65d8a950ac242920a6c3cf0cca03c4546834902de17ac54980f301ea1cc42f4875f1a6a038401686151cee194c54a869d0d3e0d045d788390ce604d41c082ef05d2167c2b187b70e0e0ebc0a646158c1a14dc339861512b12e5e306861712b3385454a47318a6a) (ReplayFast.packedGroup 6 0x7b426f84e31f262a648428213088a027454e84871542127c1e684271e9a1de422786d3152a018c81e90d283db177c54f85e11526173c21c845d153a00f404e8a9916fa3a145478a9b018e2dd413586c9170234ac7e68a90813b00f41e4816504262bbc0318a8b0d9201543b7809d00b6109a095c27702563e4c54c412b89560374095814d88c204de2ca84e282570c6c2558cad154a32d40958695103104ae18d84ab195a32d474e8165013a16bc301412584e6049454f82030b9e05942f08aa72172387406580c7154639fc547412584e64312090c76f1f41024e67a8a8c80432a3c04980990136048402b802115262a5c5728a99024a2a6c1d7909105c21c82092c0930136026402b8a9315ca2a64176883f05ae2a42090c05b02ca048404ec2771bc5016e0028029003200ac03b8aa1093e2a7c2ef8457174d008601080930132026c002816500ae01645498a9f15ca1f0c5578211093e005c1708a9b154201945bd86a10d9e0e9c02d83a50e223bfc546833f0322163404e4121951e2a5c010849702ca02ec0908a93024a04ac1c185e10ca104ae54d83ad0042024c04d8b6d152217843a08c9d20d904965478121152617847134121804205943e18aaf05c2412c54d409d813229142b083eb0f89016e1b28b7e80430a041418125152500160b28027004200bc04e8a8b02422a7c0028a8d01ee03e402d84970946127c24d8aa715422a8c2b6847b08ea184c339869f194e1ae454784cf050209dc1418a93152e04965578a9a80b70014546809d15160d240708021004e0594092805b154e04ac25b80bb026e2a8c7838ded151e06b454b4137826e0534547413782422a7c09b8a930886009c010805b154e3e0c54b81ed15ee173c04e8a8b069204942f6812b1b920d5e0b882e99c4e2a6a0f6c05b154e04dc5498021004e05345478f831e310536092805b154e04ac2f6809d15160d240708e7080b704942f68005151a048454f809d1516008402d8a971bda2a8c0a68e9f151d0536092805b152e02745458137152617b41a48121153e174471a8e5d1535016e0908a9f026e2a4c2e881250bda027454583490042009c108805b02d22a3c69990591545049609b8a9302422a7c04e8a8b0692053409281ed154e174471a8a9b04ea09ec54b8a950422428c2278aa30e461de479287b51542329454e4125817204dc5498121153e027454580e10122032c0648aa3152e119c13b8271024a2a9c54a86f90ba218ca0f6c13715260274545834901c20a0c13e8a9b152a05c41768dda829b04dc5498005151a0274545834901c215b4550806f029a07b45538283153605c46dc41ed829a0014546856d1542158409b8a9302422a7c04e8a8b0692174471a846f1536183c13d8a94829b02e404e8a8b01c2024406580c915462a5c233827704e204945538a950de61dfc0a64137826e001454680f901ee32f20a6c005151a048454f85610ada1f545504137826e09cc54b80c9013a2a2c13f8a9b02e209e454a806d069203840168356826f001454680f9005e006c0108027005a080410185db1e1504d62e7820282570014546802f005a01b40378a95154212c430b8235026e11ea02dcebf12a210b2002c1351536009c1cd8a9700b600840b282e90176001455381ed152602740908a9f15161a84095849b1e0e2a3c3e182e10fb904ae0028aa7026a2a6c350802707362a5c02d802102ca0274095802f0036053417083a5057e18620a6c06b03da2a4c04e8a8b02da0e6c54b80c9029a173c1a482110e3104d61cd8135152d0e6e0028aa703da2a4c04e8a8b02da01ac0908a9f06920384010802702ca09dc33282e9017603745518ae509362a6469f82e105da424454d42e9800a3ff20a6ca97026a2a6c0029098826b016c06481ed1526027454587d102422a7c04e8a8b0042009c0b28497093602ec7838aaf151d016e0648005154e07b4549809d02563934545816d02422a7c1a480e1005e059405c828304fa2a6c54a82ed068205341e88135093e126c2b08aa1154611ec3228d6709ee358a002c1ed15260274545816d02422a7c1a485d10946001402d8a970192140417686f71535016e0028121153e07b454985d1013a2a2c138882d152900162f68121153e128c0f68a93013a2a2c0b6806b06921b9468782e9152e084402d80051a710ba604e8a8b03da2a4c28082e715320bb454d8121153e128c0b6834900d61b9c3bc86e50f321b7c37f82e90ba20384017816507720e8c1cd869d067e18ec09a860d0ac20a8c73d80a7154611ec6da8aa08a0304842b18a9e85d3048454f84a3013a2a2c0b6806b0692038417085ed1a7d07b601681ed05d203242808a9685d304ac0f68653005a0ba41e8465382422a7c04e802d09462a9c1408653041107b6095809d005a07b413f82010ca70af430cc4f701f517b6010802702ca17b20f6c09d0256393401681ed019603245518a971ae209cc73d82bd06260f0c0638a8e83db173c54d85db0bc207b40908a9f154e158e25183d1813a2a2c035816d01c20d2469f41ed82422a7c55384a3013a2a2c0b6806b06920384017802d05c20f4454b80c904023f2c36f86e701722a5437f8779068204d42b0861d08f62a841e6842c824307b42e7812105c202745458349005e0084013865315260bb41738a9b15321864048816902da))) (q (q (ReplayFast.packedGroup 6 0x33b410143bd877a2a3a2f6c535151517a611c82928ac7098c6ac44cf899e04e2280c49b0876386a237ca9f152641647fe430d82ca12cc186827308ce2192186c4b3152e14d48238a8b0bd21b24378830c8763032c13f827905022a6c54a8aa702e201b4827430d840a080c170827f20cd061e84e80c705c200140b28187152e09cc1d88a99075641f485c830d154e2a8c2558bad093611ba255c217152217844e143b1830e2a5c139909d018e0b8402b82fd07d62a2c551830d1c0a37b477f430d81ba09cc0b284972172371402d8aa6830f099c10e806d213a031c1708057000a0594142830d042a061c548909f035e125c1d8856300be12ac54e80510a01158e24b8057000a00d401e8a9d0a032b847d58aa1093e2a7a1d8c3ad0d920ec43ad84cf867e3aa2255c43f089611be1728a9e876300140b286c90d9e1d6c3888e09208a4204546430da13a0b8454b80c9000a05941d88a9b075a11bc18684ab05fa0bfc17a8a8b20ea361479744ab952e0ec40c38a9a88df2a6c54a8073151a30741a0882a876342740648005060e0c241808a8b07621fac83a43b185c23cea186d09d05c20324002833f05723aa43ae87610d9a352c83a830d1515061e54b8a99076208640c3836f078a229a233cb5713862a4401d80d9151e037455180bd014a42741f58a99042e017436682031e62425454a907b2126426a1f5c2e105fa0be417a8a8b21962a6a1e8c445014a3cac54883a30d921dbc22280a51e562a441d186cf0e221b243788d650d9a005c551849b017a3e842128aa100220f4435e80d915822a3c54a858f0f8a427483d819115162a6c1d390d487a32a4405380a5152e19345608fce874700ec05e8b7500c22a3c10a80d9152d0e6e10880c91c1d0e0e170812886ff2a7401e844d04220fdc6118aa10da61e2436486f1089a084412f80c9000a12b420f8e79153a347c547853515160abc54d83f706fe047c39f8efe86ff02640b6838115190abe5458171176104ae2518aa504c60324222812b152a01b40fa8a9304222b220facaa5088a34dc57d8a9b05fa2a2c0b890308257098c064812b1e620aba0a6c5ab0b9904de01d826301922b240308a930d92015c6b2816504c63bbc5648a951f462a4a095c445159242fa061c5df1cf21f2430083df0b99018e094851f0a563aca00bc12b00c62a5c25580c3002e0534549821104be03241c185cf0bbe2a7c09b8aa508c21a6430581f50d7610fc54e85cb152206940f88d2b0d923f7a0fac0210a4a2a2a09bc5df153e173c0958063152e12ac0618017029a2a4c108825f151e032409b80651f1a2bdc3648711013234ac1bf81f5074e0eb41708b7b15350e0e0958063152e12ac0618017029a2a4c1088a8f01920e0c7468aa500ca1b3c388839b05d10e0e21c81370c121a64552414d814a1784103865105fa0e0c545412b895605940a6812a86932a54107cf1d15190536255820f029a2a92107c0c300c62a5c107825f002e2a3c18d80c90956059409b80650d9e1c441a4845d153a00f41d1839b15361f9c05d83d100e6059c54643d18956059405d905d00b634e21d1c0c905062a6c1cdc16b075a0dfe2c8819086930324255816509c620c4417858d01760a0c54d816b214d083e2558165041d0abe1088a92802f12ac0b280db002e083e108812b813a2a4a00bc349154a036c06484ab002e0abc54a86c91aca04ac5498281041d0d2606d84ab1b490abe2558065026f112c2228a9d153e177c73c412b800a0594695844f1ba6173c1708dff15160bb454d8283077619343068e22802f0c6c0b28b2300b2005c54f80651bb23e845508ac10c2e173c6398ad88187018c54b80c90956059454c81370872115c230845d153e2a9454e821900ca0f241a486c91aca1dbc695812b01b6083c54982af152a2c8c06180991b4d0abe06d84ab1f4e2a2c6f4805b0849083e0b280570bc23e8c795864d152a2a443068eee82572a6403184ab055e2a4c107812a855f04dc2308a8f1532018c54b821901922a9421c80650d9234ac3b7834908ba2a7422b8a9f079212ac002816507362a2c02a812905c2374c2128a950132016c12f8219076203241578a9d007a392c35f42af84be0324170883f152206c410c83b1000a0144570803315420f4c0378a9f093e0abc68486e50b9e08dc3b0865106fe08b216bc00502ca04a209bc063152e2a6425c81371e0e2a3c255820f15260e6c545852505ad0e6e17387c285af12ac54c813709723c1c1078a93152e08640028165154a0e6c54a82d71ba63e9c170908e873712e409b8f07154a12ac54c820f15262a5c10c8a8f076202941cd85cf0bbe2a7c2228af7120a127c1e28aa10c2e3bc21cdc651196a1822107ca9704322a3c1d880a50192178479586510c9a2a443068fdf1fa61b2464e875b05c242741c186e1213504de54c8a970956059409b8aa506920e8c05d8075152a083c54985e10ca2193465a839a87472a9402c8a9f088a1fea107ca99041e2a941a484ab05ae2a642278dd30b9e0b8c17386510c9a2a6c5458cb51cea0e6e2d7860085af083c06482d686930324141827d05022a6c54a8a9305c6083c6e982d79a561b24032844b088a2a7454f81ed87a63a4a09bc4ab026d030e02a80c3151504ae0b2809d8502178443240638956037413b812b0b9e17842ef8a93153e) (ReplayFast.packedGroup 6 0x8c0648165013a2a8c6a48aa100de09c454f8251093e0f3410a8219002e2a4454c8aa71e5634dc5b682fd04c6173c54d8a8b02e235646a9842c84e30274551805702ca129c05d802b0bce115c7414251813a2a8c02b802302ca12a47d180bb152a005c553860f04a210e409b8a911e562e2c41b42518952138c8438830813b008c0b290c7153e126c04e85cf0bc217942ed8aa704c6195c1108235042a08645488a990e8a34dc5b682fd0c6a2a6c17a8a8b0c1a19cc0b886c3154212bc2b488e4846b03240598035000e00f401d87c1153a2a443bb85cb035e1d0c0ee823705250886364876f20a102768638a9f00460a140b28f2b152200ec10a80b30da21d0c8378ffd10c9009612e85e880472a5c01180250c262a4a012c09d15462a5c011805902ca0944012849d09322a9c550827700ee02ea012c27304a208d454a826500da08841098a99013a2a8c0658a970046016401281651ab2358443982e104e22a9c13b86f501760d641a24271952e009411a8a9504ca027455180cb04e601b46ac8d6110e60b84128802300b200140b28271154201dc05d827506f72a6c14bc2ed211d09c654b8025046a2a54132809d1546032c139806d1ab2358443986e50e661b9c3b181a904e2183c13a863b044e0dec54d42738442084c54c8a971b12054a138c06d0dca1ccc6d1872c846b088410682351521088654b802300b2059411084b31b9d08861108a99013a2a8c54b802300b200940b28a95089e35841398271096602ea138ca9500ee20d41388aa084e72a5403680cb04ee09d45538a9b02a6413a110c09d15462a5c0118059004a05941108a91046a2a542278d2b0d9209441398aa100ee02ec13b8275154e2a6c24e903e84e708845488235152a2a5c012844f1a561b24128809d1546008c02c816508ca126481f8a9b04ea02ec41a82718bb2177c3118aa70c1e20da128ca970966008a11ac619152d088604e8aa3152e008c02c802502ca08843648d2b212e348454a8aa7096a373a110c0cb1b2d027654b81650046129c04e8a93046a01646e78a950352115c00b8aa7004a0a8c14e8275046e2a6c128871b130e1cb41108aa1151a107c71f8f6a84a30a7484b8250813b09cc2f38864804702740118a93046b0d8c1b2829f04e22a5413a8a9b074e00140b283bf06b22a6409c82130e3a2a32011c023002e2a9c14b816500ae09cc4328dc51b9e2e2c03b8a951542183c409409d877a008c14b8a9f013a2a842178a9d087e2a7c14b8023013a2a842178a9d0792005c55383af046910be22e83c3890e137a1d7c20d053a09461288a90813b2a7c0118017154e128c14b8025079a02740638a8f015e109c3b8898705460a741388237152a06a43964235894635447c881a9152240f454a40af88721114271859b154902760118017154e09b454f84a3052e009404e86bb0872421c271409d80de008c00b8aa704da2a7c2518213075e0a8c14e8a9904e208dc0a98a950dca183c0d48dee80470a5c54f802502ca2a8c0118aa1013a2a5403a8dcf1b8a2a4c2178055151636d43bc86d30886032c05786c304d62a6c1dc8a9904260192057c16902e202ba04eca9f004a2a8c0118aa11b6a1ddc6878235013a2a4c1328873089e0f0c36182e104262a2c215cadb1531027611a821d153e00945518023154236d43b8877f052e05942b2809d1b8a188c1ac8aa700e609a430787d5151a1b0c0978852846b008c5508a9f154608d41decd73152508d60128db50eee343c3b889870352099422786c304261bd454c8aa702a61cb413a8d8e80472a7c551849b0886032c14b802502ca01dc6e28a93004610bc54a82650d76084c1518a9904ea2a6c0a9907b1aa610aa011c29702ca01dc6e28a93153e126c0658025077a2a9c13b80bb0046015454583c3152a185c6d582350d3a0e247248a9a8787126c22180cb04ca1aec1098a9907722a6c0a982ed20f6358443943bd8936110c065802504da0ef4106821315222a641e183b9151e2a6c0b58619152a32bc83d8d531a79186613890b4877b032c82b429781720a7c05c90c28167110c3de40af877a2a6a012c0af1526173c01286f5154e174454f80b3083e0a5c5518b851952124a14bc025052e10be13882a2852f009437a8aa7015e2a4c2e88a9f0b9e02cc20f8aa1152a03d454e8e7901720a8a07ac60f0972128401e844916c21dac2de8604816710e40578a93004a1bd4553826d08ae11642298a9d0966059402c8dcf152a00f455180cb154a02bc549849d016601dc05d8275195e017a059caa302ca30fc2c6858f01e900960578a930b9e0094732829f154e02e412d827504e2174454a8a9f1cf22a7401e80b30c12181421b841f0f3a393c1e38aa1052e2a8c2498b84852f12840658449148240e2059ca95153610e422b8aa301961274657903f16ea2a641e18a8e804b02bc5498165052e194c55180cb0c32009454f805908a62a7401e842f152a09940d484b3017601cc03b8a8d154214d424c83cb01662a2a217c05902ca10bc6e74025815e2a4c14b8653004a2a8a30cc0af15260a5c3298aa30cca18620e6c20d034a00ec3de81cd0e2e1b42332c5cf02ca12cc319c0590c6602ea329c5cf02ca005c55385d1153e129c3e384570c6700ac21b40af84e618cc0578aa28c67184c30cc025153d184e13990c68c03)) (q (ReplayFast.packedGroup 6 0x34ac55081ef095a0b84781837a825704dc54a8075002e2a8c02d8063153e016401180611526097c064816507a604ac6ac806f154212b478180bb153609f47908063153e01bc55084ad1cf104ae09b8a9500ea005c5518063153e01640118165025607d421b8f0301762a6c13e8f2083eb018c1e74137802e2a8c02d8063153e008c0308a9304be0844064816500da06a41758f2d1ab2173c39987990d9a024c54e83d30256107c5cf843715422a9c05c860f0cae1cf41138637074e0dd47108a9a8257008c0308a9308720e6a049c03d08921ef200bc01700c62a7c01180611526084406480930b9e32a454e803d025635043c0412b826e018c54f84a70126173c21b83c703ea2a84553816500b207ec0958f03152a183c02d8dd708d504be0b48a8e812707d45508aa700c62a7c253816500b204dc0fd812b1e062a543078061152606a402d802304be0844002844f0e36261c3bf8227067e137c23e846d0ac204bc04941fb83ea2a840378063153e129c02d805900460184549825f042203240b281ff05d607ec26341ff80460184549825f019207d4550806f00b6018c54f82110b9e32a46bf8a9c83f7016c01180611526097c10880c9000a059438c82e1052d04ae54d816b025504de031813683eb018c54f81ff0b9e01840318a9f004607d454d805b1526097c0648e350bd907d60318a9f094e01640118061152608440b28f03152a115c20f85cf085e113c54e8d2b007a1b247cc844b05c9016e0318a9f03ea2a8c02d81fb154e128455081ff88ae107a0fac02300c22a4c12f80c9042207d41578a9b00c62a7c02c849d09322a9c5508077196d07ee0b28063153e016402d8aa709422a846a4849700460184549825f019208440fa82af15363c0c105405b80460184549825f019208440fa82af1536018c54f805900b632da0fac0630e3d04ae6598a8e815f1744090406380c62a8c0578121802e2a9a057c02300c22a4c0318aa304be08440648ac908721114552809d8b2a32c2031c42100460184549825f042203240b2905908de110c24d8aa70d76173c0318a9500ea09f405d805515160d5c3ef8d9280c7018454980230422097c24d80c908861aec2e79059154e0ba40308a93035201b424d84430046097c10880c91b92126c221802300c22a4c12f821100c607bc3918d2b0d923e640038e8880c705c4545806115260b84171842a80c3008c064800500ae0274055825b050209e413f8aa7152a2a6c03680611546127432b80af153e110c0908a91035e1d1403185cf0bca04ac31a82190c1e2a6455082510c72355454e40638046032404e825b05022a9c13c8a9504fe2a6c0308aa3015e2a7c22181211522018c24e806d015600141388afb153a00f407a82191532360c0fa40f58886127406481fe815f018c0308aa3013a09e454a8281154e02e47d585e7153a107c07a8aa080c702741408aa7004601845518279152a01b413f8a9b04b602ac064843902422a4403181fb015e2a7a0fdc439093a032409585cf15f607ec0ffc0b31b521b448398743171107ee0d78057000a00d401e8033153a0ff40efcca106ce077a095c657044208d2031c0230192027412d8281154e09e454a827f153610e40908a91035e018455180ab00ae001410c8a99015e2a7c03181ff0bca0942057c5e70619018e54e802304322a64064809d04b60a045538279152a09fc54d843902422a440308aa3093a10841e4846300c62bec17e8a8b0762354c2124063800a05942e785db0f82018c6a983b11515018604e827f153609e454a8281154e096c01180c9015e10e40908a9100c2086454c845708c2117454f8aa5153a35ec095406188720a0455380c908ae117454f8a9d09460f2401e80610d921dbc212413788ae2a7a090c06d0076085411c81a700c21b243688d650e863bbc6be802505220dcc31587a2815f027413c8a9500da09fc54d8281154e096c01180af153e179c741841f07be2a8431184a10c1e048457d82e1189a2bf41828a99151605c43604121952a0a145488259042a0a4a057c09d04f22a54036827f15360a04553825b004603242518121015e2a8463983d5090e32943068f9b0832395402886e515221ccc77740af813a09e454a8281154e183c09081fb04fe2a6c05c80ab00460324142800503fe09c45488fd3026e0eb40578a8e84e3015c0d780510b962bec019860703be0f641eb8685056219ca0ffc057000a085410c8a91153206bc57d82ff04a104860fd809d05022a9c01180c9153a00f421f81ff154204843648061042a08645488a991d1a04aa0ffca9d087e07ec04e8279152a008c14281ff15f6264c54841ff953a10fc01e81fb013a0a0455384a304f22a54036827f1536096c0118187151e07fc10a821915222a6409586990b362bc20ffc0c91b5241cc72a89af1556329a0fdc09d05022a9c2518279152a01b413f8a9b04b602e40558057004603242e785e50bb607fc0fd8273154210bc54e803d079210fc1388eac84e72a9c2518a9500da0a14232860f079a188c13889a7137610fc54e827315220964149c239133109ce064800500a2172c77c825103be07741598a99046e26ac1d483791a1109c62e784a3019200140b2821504322a4454c8251153a10fc6bd8427154a354c0318d5902e22a2a128c0510b960b4c77c409d80ae) (ReplayFast.packedGroup 6 0x24050809f000a14b40a98163153a0e0432b861507ed058e02883d3006614cc0d94153802e008c5458169151e42c47834137802e008c5458169151e04ae78380bd00ca110c85d411d80c22a5c01182db151502560118a8b002e02f4036806b012a2a5454681ab0e410186005800900462a2c00b80bd01b22a3c0b48ae50e422a6417083b900b601b4035906080b7008c545801701b22a3c0b480bd05b1002e00480231516005c05e8211041a084c54b8a911532037406c83b915462a3c0b4805b0f461b2400580030ee5016e0118a8b002e0364547816900da01ac831805a8017005c05e80a70142027c0028f8f00be2a7422684430b9601445528a9f1c321a6473c83d3067a3a6c5fc400980462a2c00b80bd014e2a6c0b8800b152e0374551800915260bb441f8061152100260058a9700122a6c057ccfd152200ec00b8023151603745518171017a35c47e581b9152a41ec36690c0801700240058215042202bc54881af1525002e00b80bd00462a2c54d817100163df4549400b8012002c01d8a91012706bc00b80a50401002e0118a8b153605c400b80bd001634e2031c03d0125002e0048a9b00462a2c00b80a500da00040058a9500c62a440d880af01261b24695811d16da2a4a08ec2ed03dd02be00b80a5042208045494093802e02f402e40638012008c5458a9b042a018c54982ed1051018e85b800980462a2c54d8171002e02f4050800505c2018c54980af00da01bc0048a95154206dc0498a9d1f662a440958aa301ba0472095c00500da2a540db806f1542005c0508fb3152200241708023151605c405e812b023b2a5c08e8d191fbd04ae1f58a99042e1fa2049c0af001200041708023151605c400b80bd01262a5c06e8aa308923cbc02f4093815e01ac546806f154201b454a800905c2008c5458171002e00140b280931e0e2a3c1d6811d1af21be40a08761099d024e049876f036e005c0528f31218a054a049c449002e029c3648783012608647988a990bc2176c34782f5154e19cc7d8856f08fa3d12057c2e100462a2c0b88017017a02943d18d590d921c2c6a98d47026e02bc0958a97153a024c10a8a9116ca3cac0a9ca9f0b9e140209bc023151605c400b80bd000a05945518f0701ba2a3c54b8d31075a3a945469083208904ae0118a8b02e2005c05e87a30d920b8405380a1013e001425c80af152e037c3608a9905ea0bfc07a8a9120d63eac54f40f5835e3be2057c017017a008c54581711ab2351c170800502ca036454783eb1a62432c54c8a8d0572420455a406385c2008c5458a9b02e2005c05e80a71efa20fc1088a91152e0374551806180b61e8c6ac8d3f0d923584001800f1f1e017c0fb8a9d0886173c73c8a9e80b7005c06e8aa300462a2c05e806d00122a5408e880519862a743678f8e8047018c54982d70256018400b802301b22a3c05e805b041a084c5488a9905f62a6c0b5826b0f4601b454a8f0f01ea0e9c057412b802e008c06e87cd154503d60318a9300b6083454880230163091414e405b80c62a4c16b82e100c234ac3ad80170046036454780dd154602f402d87e91ba61b3454a80b1074e03d419f812b153605ac58e826b209e0e142e787a3154e1a7475584990c2e2a82095c0170046036454782fb06a62a641ad81631892187c81740f580c62a4c0308d2b05ae0b846e98a95002e008c05e8f0f152220fc408826d15362a9c3508ed68163018c54980611a560b5c1708dd3152a1a4400b802301b22a3c06e8aa3014a229c14c80af1eb23fac0d1851f03de2a9404b8bac815f018c54982d705c201843ad801700460364547833f070e2a6c0b58f9480c70b5c17080610eb6005c01180d9151e119c18382fd213a2a6c54c83ab00c60cfc1be826f0bc22a9a031c0170046036454782d7060e2a6c0c38a9505fa2a641d5846703fa3d647878299152241e44534061a0e2005c01180611526119c34686c901ba2a8c05e80a1013e001422683a31f1e2a4454e8cfd035e0c1477c40618f2a1b2400b802301b22a3c06e8aa3017a016c106821315222a642928aa5089a163c5ba8f8f0a8a00d454e84fd100a172c54a8e1904ca2a7c24d86dd05de054a02dc0170046037455180bd1c59008e38f8a9700462a4c12f821100b61b243b78d2b209a018405781f1002610a2030c05b0d921dbc8268a9700462a4c12f82111a5600140b28aa309361094009838303dd016e54b80231526084400b80bd0a4a2a94222806480472a5c00b80bd013e00140b281290d220bf41828a990432008c3649074804714d454f8a9702ca001409483050d22008c2ed8c9280471d6c0b2800502520bf454c83071536005c0528f2b152241c401d821904c20b8400b83d10dc22a9c04a909d01ea3c1c547401780c62a7c25980171546018c54f8059004601845498211019205940958a9b1e062a5409b85cf089e34ac364805b0a52373202dc02300c22a4c1088017154605940318a9f00b204ac54d8f03152a04dc2e7844f1a561b240498a9d0862016c545816d151a01cc296852101764284058413782562a6c00b8aa300c62a7c0118061152608440648521154a11340328e7906fd04ae02d8063153e05c42f6405b802e2a8c02d8063153e016401180611526097c10880c9000a059409b8a9502562a7401e8449012636a4364806f0016))))) (q (q (q (ReplayFast.packedGroup 6 0x9fe31e879c84f3149465a427386260c5413f860084e330641a08c2484db09fc104425f89d63b3c288804f083200bc1ec83d30a72060c094864910c509461588ca281633a5c30e836f0161091e0e584d90e92404c2e042458646234211ac6a513a908863498a00841f118426d420b89363a7a100c169031d07fe350818505060d9473441fb8556210a0fbc5e11e7906e602c82b6835706ac0dc89c083eb01e411d8adc83e7239c191890483e30074016811283df09fc72f41cf814a398a0dcc9b703560fb44dc41b7809e394a0d5c9b5136d069644a893701fe236a0d1c0d30119061e71b8d151c49060607286ea82cb18443ac834282c703ac09d415381d605cc09d413781a604d60238088825f0c9450489f8825700c4116823304fa19ea057c1c9015e0b42092cc650892317a090c121042a08345e14121977e08445de411d805a006c0ee40f5881e145a058c21d068502be79f85c281430724401409b80ee12bc78a40958cd219c4189409386ca073a02bc05701e9018e15581cb068e087c5b88147059d018607f8f530a0d017606b808680b719bc3338310804b189c2d28734804703ac7d74021819a158a00bc51f0a5633b2005c5a70ca212c4310400989120232002c00505c2009454980231516002400b800b19fa2a44857905480170084004800b002d00160108009002e0014005ca9701be098c0904005804a2a4c00480231516005c050809f000a119c02d8a9b00162a54857826915222a9c67e81af0be20c04049400b80b62a6c0128a930016008c5458017017a00140db8061151a36cc01a803b152209147d4405b802e037455180251526002c0118a8b0012026c04b80bd04de42a4553805d0d92433c7b940258016008c5458009012e005c05e825f04da09ac1328a97154e2a6c54a802515320b9c6a58d0f00b62a341a98f0f152207cc2e78e2680b7008c545802515320b9c0048265152a005c12f8a97001602f46d9803d00762a744028a90804b00241358a9b04be2a5c1dc8265152a091c14e400b8012002c549825f04d609941068213152e2a6c54a8a9115320ee4058400b8012026c00b809f02ca002c54d8261215a09bc54b8aa3154e02bc1f584ab1531002e004809b00b60be40058dbd15310086004809b002e036454b825f04c22a4c54d802100b608540058a908043002400b80d9152e098454d825d152a098c553825f1526025c010812b002d008684586c88013008c5458017017a002404c8125004a0084783849d023a2a9c5498ae5055e2a644eb8a9a804b04bc54b8211004a2a4a010c009025e005c06f802115422a3c04a8a9f00462a2c09a8a9300c61b243788d2b08ae107c2e783990f8900860118a8b09420082031ca8f026a2a4c0118a8b025e005c06f8a970012025454f80bd00ba018c0018a9d1952173c7fc8cc30f8904d60928017014a41940978a97024a005c05e80a502ca3f7c36486d11aca1d0c09a8a951596054c54d4135824a002404a8a9f0bce3272012c12f152e00240129052825f04940048095153e02640118a8b002e02f405380a502ca037406c90b915462a3c5538499023a2a8454983db15ca2a648488a9b05da177c3e48459195a2a942bb858f11d904960048095153e02640118a8b002e02f41708125152604bc24e8499154e2a841ed8e93153a3cec7c7412f80462a2c00b8aa31e0e037454787c3152d0496170809900462a2c00b80bd004a2a4408e8aa301ba2a5c79d8fde823b025454f849d154e17cc186409580462a2c00b849b09462a8c783802180422a9a012c1af002e02941018b650bc2434454f400b802e02940d782030d1e028404f800505f20c0454c8ef904322a740928a968013005c050809f000a00240058a93004a016c17c830106122a6410c8217152e2a440d7809381ea049454e405b80462a2c00b80bd014a081c67f8a91042a2a5c06e80d90bce2a8c5478e9f153d00960118a8b012604bc04981370da21d0c364876f1aca008c545816d151a00240058a93023a016c54b8017000a3c1c0b183010612060454f81351522009404a8a94804b005c05e8eef004a183432b8ef1154d04d600b8f07014a028404f8005035e03d454e81350a01060600b8f07061a14b42fa4163802e024c09b86c91aca008c545816d151a00240058a93023a016c54b80bd014a00140b28163152a054c67f8a9082c73c740c98eea82a7069c70840938012002c549811d00462a2c00b80bd1a72000c01d8d3f15220b84049411d800a01b40358a95151a02560db80619e3a0dac774400b8012008c5458017017a029400281650016054c54881a5023a1b243678d651a561c440f782e105ce2a640308a971c222a5404a83a707762a3c0b490451a760504035820e812b05940a98a91034a005c05e80a50012002c08e86c91a5607bc1708d6500c22a5c7088a9503e2008c54580951dd63a840b68a8c82a7002c00480231516005c05e8061152e054c1d3811d0d921b3c36881630e221d0c547829502d237ea08ec00b002e02f402e8137000204720b1cd2b0de2008c5458017000a0eec0c98a991f4e39441a4415380c22a5c005800900462a2c00b80a502ca025408e816d02d22a345478f07026e1b243698d2b0f12054c54f9059154e2dec35082e10742374c0c04153802e008c5458169151e3c1c0b68a8d0016) (q (ReplayFast.packedGroup 6 0x18c2e046e785521fd22f6c9230aee17b2372c12d190d1b8676086a28dbb1e943d88d2681eb03ec07a80328baf175c43146c39e621882360c58701751afe1c79025072506560ca859c89af0354046405580aa135a236c05508d913ee02a84fa898f015426344c980aa1322216c05508590c3602a830c87bf01541ef42f980aa0be216bc05505ad026e02a809a8b6701542d946bd80aa1f8235dc0551a911a7602a8ef88cf701547d9466980aa3c2a332c0551d89194e02a8fd4872701541c9464980aa3e0a31dc05515c118e602a8f6884a30154128463580aa3a6a15fc055057d18c602a8c568c5701543f1462980aa213230cc05510a1185602a8dce8c27015478b461180aa3c0a307c055170d181e02a8eba8beb015465b45f380aa396205dc0550175134602a84d08067015401944f180aa13c22f8c62506de3a5a2f7c5b11ef1087610e861c8bdb1acc48e42419e7209043d745e58d0e3d7a047c08f108e01240a644ed8bca19ca1f1c4ed0bca0f8a2f4c18b1239179602a85ee8b4f01540388119006613c42b7c3ff0a2115a61e483f4866b2ce41068b2880b310fc5f340558b4e015418d80590ade3d0c3f8405980b20d842b7405985c23d2c02ac825141a01542b48cb50b4d0156404856f066e0cd402c80550aa61a0c29c84e70fda28322b7c56f1029170e24d84248b73158409945a7902a1a9c40e45918122017a2c2cd19060d15be35a87f68ad3157440440638f4a1ebc3aa873b0ea2018a2b3c6af1475158e3598a1e8a572fc44d042e785ce2c0a28bc517028e05145904517800a050c56645018c1e318a27dc07317710b9e561814902862ac2120c73b048108e611c8ad0859f0b9c07f82ce801b40c40068f8a89f315a42578f4489b302a41ad83a0850f0a1c14689e689af13c428b44c9989a3c8a263c67309f613e401941df835e077a145c9d3133a0a2c4d944b1893a195c26444ad9cf602e41714497948640d42e644918a1e045223bc7a703c60c42237c4b108ed11b603a8b7282fb05f41a8902c88cf110c57b442f814602dc27143d199d21a5a1a2c3451346071c0e489d88787265c357899c8777226407f88de87032e6c00242e381ba138a16dc2e305b50b661c08dd11f410676248819d091d065e05380b7032d09ae203860882970f44217814b129e1adc16c414b85b21adc1dd83d106d60d741b3814b05b2125c685826b11fa11b4499812d09d2385c6438f8885b30f441b1890b05b20eec1b1890885b30d8c21782d90d6628d216cc6b306c60d9c1b5814b05b209ac51242d9892e0dac1ae836305b20f0c44542d98d66125c1b5835d06c614ec16c8f33063625d45098375825a3e2453e874685b310bc1b1891284d713ac2a787e518b609ac6258453073d09fe0bf813c82970d8c0a583d11455052e23383d106d60d8c2378497095a0b6429d8f33063609fc0a580fd01fe1f94527836307a2119c2378497095a0b6435b827e829704b41ba814b1ad909fe29d85f91e660c6c09684c71ada1d343a3874f0f561d543848ccd19d60dbc2c889b1144e2f44517827f1451131e07e80ff0fca135c51142d9895a125c233846f07a20dac1b38363098e0b6407e80ff0fca241a16cc2d91215135e3598a2485b317f426784d7079a241c3fc854f0fca316c74582d91896013c076887b0065133e35983ae898f11bc23384ad092e0f441b58363098e1adc1bac3751c2e35b21bac12d0e8e1d3c3aa870906ea33ac1988914898f119c24b83d101fa03fc3f286b7126512b61e8835d06c612b435b84aa895b28443598a1289571ad450c449786c60d9c1e889f088df0eec1b1890907a20eec35b894088cf0f441b58467112111b635a897c88cf0d8c1b586b71115113e19c8cee885f0f441b18e12885b3a6c01985b910c510ae1cf8f80885307240fd43eb87d61c3a213ccab1e8a14e21efc0ab1d360f7a207c9ed12e603fc50b43f780a2172c70c43eb9a8e0c1a1f0ccd920690f7e3488d2f20810f6605f8e4085b313ac56985d905b10f5e49880ff11a90eae1d588ce87a30d8c2bb8dfc879f176473c43cd9ea633821e1c0ff09d233843c58cdf0ace23e21dec93d113603fc47043bb8ae615fc1b18a2e876319bc13942f785ee14e21d1c3a312190ebe48888b30652237a1d5c88901fe23ea135c6831d1614e2133c26b04ce30621d4c94d1222062c44c42cf8f260b3a1d1c8af065223621bac37519990c260b383088737059c6a6439982d2048a1c2c1791c750e0e24e8fb08703127c7b7437f88fe42aa1bec49b21910dee06e8e6686f301c46e34373817e3f6209bc15b026d054e0a7815282f713ac5c8413f82f604fa1abc0d720190d2634883e0849706c4125434781c6390a1a2c2c511450d0e1c88cda86570cac40d433d864222d2192c5ad18d50c360268ce486130304811430782da3fca182c23b1fe90c0625283c285ff09f430b8ec285fb19a457342fb9ec631fa17cc10b020e16ca177c54f04be33ba156c67d05590bb62b58538838307f40e042eb8b423442174c2dd02290b9e07f850685cb3154579823b18d10b8e1718a810c622a12171c6290c5a29fa16dca831512189c54342d98d1a14e216bc5830b0a02ea169c63d1d4d0ade310861b04fa1942159c59b1b210abe027902085333adc52142978b5230ca14ad01f07b90a4e29c80e91be5) (ReplayFast.packedGroup 6 0x16bc20181d08c77053431d8413080616ac2d781d100f518ee1b1863a84871a4c3568a0314ce0eec121463b829a16bc03d83590eb22aac25b857d0aea18ec322845f03291d661ac8573064d1ce62b986208c83117c7f843278d26053431085fb0b5620a405c87f70f4e0c9a310c5ab0c123254486863f0c822ae41168620864f0c9c11a45678d5a159a193c6091052117c6df87f080f736ec1b2807b11ca1d64193807b11ca24c2193c07b0642239419388a0881303fc121c85f0f1a1a5a03dc6ad11ea1024356892f1b7623943b089c513e629241b1897714be2774609807b038a1d3439c8243043e0d6450a47618d5a1f4c3b0480d8b4a20323b0c6ad125e36ec47287190ec2379c357874d139a293453a873906c6278403d81c510d6090a497c8e5126e1ab449786a5141e1abc2bb8a0a925f05341f3840911ca1a4c35786ad10a22944500871913ee24bc274857f14d124be07f8cb91bcd214635687d38d4a15dc4b042d38af60b4c2ba8ab88813102442846798d5e1ab44f045578cf21f4c6094409925e10242ab866d0b9924de3ac832712630cb4466492f91ca24542d4817b18021a347f7492d8556281a2b3c5430acd24ae08a83bb000924a60df8fe51eb20f12408c6af18e118ee0a685ab192a33644868645102208b431d492786c228e226cc6a509b2249a48ac6930c11244e59e820d165924367cd8ec9045a02e455c432f915e0cbc486428b80e2027c7194287850e0a2a42ec5b10c7a29da358c6b110b9241e34583198a5e0c6247fc63d1f3523ee2d7864287872b543f883c291f31a2c29283188dbb1ad44c84287850e28d414388f88c8f1b7479c46438c8a190c05d42538092094a2f8c6ad0e650ab615685f105d50e461c8864691f30a244ed48e586c236ea46ac6ad14e5158e2b18a1a91a31ab43578a188ed71ab44a940558ed60152135c26b0299233e0a68fc50fe10d0e1a18f0c90ab0d846dd8854916b13cc5f148a7803a021a451c2831a51226e44d86b50d6e29ba44dca270d6628c230dc6210c361914786465f8d6a1acc485426d95762c3c0024209841209b432f46a38dc6078c3514811803e00743228643045a11d431044bd897a204244aca63008e0174043848f014e2f62059c03b0165224e1c08b2680b32f84224805890f7107c70f861a90e72f7c24945b790e62f52238c87b14b62962095c5b7025611c2444c0a5014e194243dca651466298213ec62104fa186a439c43f17ad1d0633887410a2117a62f4890490d3245435383a890c7178430e4853845a1fda238c4710c4121463578c82909b23b435988f49087246448b83f3123d20fe30f86088a03148453d44d38a02134c10c8822907336fc17147fb842e084c5f9475b84261d6a383c707147e291a383c70714791f9e3fd87e6906f24ac357892e906b12a426f483192a60fc449d482f8bb24122416c68d199e0a4a415c1e9112920a655c82b6904b3d845ac843f16b920762d88ad2903300bc20d481591661acc4564813894e138a408c923122e130448e44bf85ce08343ad44bd897a253425f892a901309d4703480780a21062402c7c3078912f625e84c3125918ee0a6863b1c9d1fee226844b18711fe6614844318591fde005861c81b303647bb427d84fa08b23f8c7f1041a084460247f1984208545fa47ed809e1cea3f4c04f08351f9e61d844918851f462e587d08fc72fbc56b823d183114061088213188e140463447e198ce084c10c8c208fbf318421f8c5e8fbb25743eac6af12951f466a7841a822700bc00f81128f9b1ab445947c7987610fc62047c3814a1f0a3c5c78b085e340427147c3816a06623e0c0d91b3e06623dec9e70d66278a3ddc219042e084c5f647b7807200dc00244d3982e134c60f47b58bda37e23d8c0c703211e6606e8d0485f70bec7b18f748f27290449147778eee31f2362c6270d891e2e05c8d5a8f0309dc3264777887e32023b9cccb17a519a62ae84eb1a5a1a0c62d84530525199633281d18c6a218a02acaf91eda103456f8a63009201540e88087014e035c23d84e48b673bd42d986688cbf0a0435145058cbe14123b8c0cb00bd1dae2068ed48cbb0b2432e86968d8316a456943bb877624ea2c4c5890d811d8e0678c748e3b224c53c890c850b02fc14246bf8b521c7235ec3890d7d12c606884b0860b02fc182420b818e082a1c2c0db070912d62778d86869300bc1a442ef8d060bba061c4b501850a160218e6e83eb0a140fa44f5819a41fa1f7c3f107de24a226cc541127d10ce05584d8837306e435e4393805e10cc27a42a59d2e161c1c9425384a60a9238cc6ad0e311d8635789f68ebf0aa4503475d8a9a3b423adcac715662b145c64759978e228227ac4f51be51d1608a8b2a8a87150c4a6474188060ad438b473f809e044a39ecf9b1c9e190c23a473b9c7a044a39ac4f70e3d0e5e20183968e673ffc49d42358d5a08d2398c5291da50e5e2d48413072d1c8e0c2858a8e433cc474a861c8e3f1a447a4471d8b5a10aa0eec031003e077204ac0950c010e5e2788668872b0e541cb80ba8e2f043c38b471b971e144a268c185017506562688195017512de25b8aaa8e331abc4be46e58dca35b238bc10900651c2607581128e0f1a9451f47058a963a0237cc63f0c8202ea37bc1bf04651bce1ee8cc08b830ca446940638b46))) (q (q (ReplayFast.packedGroup 6 0x67660681a301a6007c23d819c859f0aec16741ab87ce12540d542cf9156220416788a0861716f4354852a838f0d940e342fd84262ef215dc5070c05071e2c4900319ce16242d8831b0d0a0aec18d858919ce16c42fe8e91038e33bc1ac8da1027220e46df8f590b4e0c9c16382fd0e463f041854327863640220fcc5c50f5a294c3c881f8838f16242d88ce70d0a0c6c0e382bb857607f4116ceb10629071e18d8cef19ce16242d885fd1d220d6434281c7071a337409c85a7045a18fc16382fd0e463f04107830b8b7a10540ed84bd0786179460842c78a3e0c2a116c5b10a4217da0e3c1150b62173c2de81db074e0c6c1e287c3199608b45e9861d0bbe17840bc8607038e13645948b2f16660c9c59241c7822a18342de81db058e071c301c89f039222e22f2c5bd03b612f428387fb113d169e2d888628b1316f418d88208af709e4187405b876a187480d805a838f071c821456f857a3d4225acc4b0969155e555838f096e1b843c0880480c7072c031454b809201722a0ced90a2114f67438ecc8a0f072c69244ef8ece15a226ccbcd0d4e0eea26bc9bd07e22712263c2bb0629125e1b18c4888e310cc2ed805a87df1a4c42a83d685af1a34279893483f70d940fd427383b606520fdc8e5126e36ec472836304e607ec16b86ad0d5e40646e089e085af0b04139c36306b21ab40fd847108ce09cc68b899a83f70d8c0fd84970faa08841ac867903961ab4357901907de28642338c0305ae1d1c2d8863d0eaa02c224bc2c103f7125c3cd86a506b215dc4f481cb0d5a28840fd83e70e09125e428879b0d2616f43ea86af0e322804528840905ae35ac7e5885c88e315dc5d9446785561d7a1f9c36303b50f861f08dba85af1a54356901913c20b5c53943ef8d5a286432d881107a10f861b0819507af1e6c19687cc87870fbc42143b1805e1cd2193c211064d07062da81c0875713bc2b740f5896a03d21c3c0470b4d0c9e24d846685a705041d5419586ca0d8c0ca427383922f6c4968802836b150420441958d26370c42a82d3032a2aac4288359058227d40e486ad0d5e278450c82ab1a2e1fd43ea863d14e506561698dc3032a06d44fa8693039209cc1b783890d5a1abc38c9019149a28644f0855703f6338c29d83e707e604b45288ee114d109ce0e486ad0d5e40645ed82a90faa1fd42f28a72836b1a4c42a82c0832b0d640da8273064e370c2bd839100f61a4c16986ad118e091c3e78de50a7615f40ca860a864f1a4c42a879a85af072c37342d380f61daa150d01f10fd09ce03d86930c05090e093827280f701ec6dd41f98a0e0a841eb888e83a311c42a08792818702e4679407b86ca01ea047c66d076101ee03d808f071e370a047c0c31df6023c42885f0811f030c2fd8851011e01ec4728dc3155612dc34987810c9a1f0c1e2831b039b1ab4357871914a210244fb40df8c5a262a061c3630d2601ec04780c301be14f429d81d081bf15dc1b28363039a030c29d808f00f61a4c06f81d190160d64275860903f2144206fc8e500f6023c0e68359180205ec38280df0222009c0fc41cd89b2030e1b28363122a16a40e8808f00f61a4c1ac8f6703823cdc16b81d1122a01ec1218799011e135c1698aab06b23d9c47285bd0d2604542af86ad018617841dd892b166a2d2c5b18b4516be08f422181cc85eb38f424b42d38aee090e3498a01048601ec48a85a903a2023c1ac8f6703823cdc1cb8704848723947a78242846b17347e3805a83f316a41cb81f9038107461b2836305a601ec48a85a9046a1a3c04783590d4607040e8869310de0b5e1cb8f7e85a715dc11ac69314020744382891503a2023c1ac807b0b5207e40e0887d072d074603d808f122a0d6434781d11b860e3c55586a3078a068c2f0830f0a4a2b5435785770fc2265a0e8c07b011e24541ac868f0d26074455586a30aee157c2d485cd0bc2211c1e141c1857607020fcc68f03c61ee411986e30dee06f461a85311dd9074648a85a906b2239418d86930b9a0f9c3528bb30d5a299c5108061131903662758ecf0e36036206fcc0102f613ac2a580d998961c7c088408f80f605340e8808f05a617c2047c363011d03463f889f4811f0d940a680d1081616bc03d83fd0c6a16ac04780d9076a18ea06cc08f029a034420585af00f60ff431a85ab0eb2023c0a680d10bf6117c2d5807b078a0e2c1c3838f01b2214a047c3bf078207e4047814d01a216bc03d845d01be0d641938aab0c8a16220fcc3c1029a16bc068807b03f218a4047845d0bf6117c06f835901b22aac32282d681b316ac06c807a83f316bc2d5814d07fa01ec20586350bf600b439084c7119e1a2c11a40d9846a1fc43d381f90fed03461b1836505ea053466c8c9505a616ac03d88e50d260f84047891509b60d640688f5d01b20a7c1da8f5901463e6c64281390bc20c3c292862081a3157c1ac860d074e1be43e1822d1f362b542f08fbf0fc22d345b18b351696034439546f98b5e3edc1e280df19ba1be47cd46218d4a07ac44e42f586c60efc0a6807b0d260b4c2af83590c4227d42d587f105ea2182169c14d00f607441b182d30d2601ec0a683590ec217ec39c47618b5616bc349860908160ff432086350eb30edc31dc69119263b4a169c14d05a60f0432042d38d2618ec0a6860905a613620e8c5ab0826) (ReplayFast.packedGroup 6 0x2dbc08b84a11856121c652857309b5045e0b483d3017a027c69c81ad05460384128811683231e0c38580c90b1e06441468832832f005c0fd89a481f7065c0e784fb1bd203ea1c5c635062d0e0632888fb0c990de63c8850486db005c47b434d890e329418084db1c5e10547e888791dbd0cc62e58414865f15b47dd432b89521342194c509083500160028892864f0074739406d80da39820f9c1f306c2234c813801711cd07ce6d7801703e626ba18ec28903d235bc6094311843e19d46b6430b85120c2a187c1c919221cdc3a587a918da19845b5430b838a3142122c017063a233412288a085fb05741b642e98f6e017a16bc63902510b3e33981b301ee19ea163c0e91b6e0c320ebc1f703ad0a8e3dd8b9c853f0ccc766428b8a5a3302132c4310d1a0a4a12cc52f0a6e06ca128c5330a5a06ca121c49908fe1f6a11ac3511df908c601e805f2002031c5e442038f3a15f432141ef8d6622ca0efc6b30751075e0f7879c838f20ac44341ab9f962d5c12c41a3803620620cfcb1b17a5025614584431579024e1a6877680cf2bb421f8aea80b32be403d405387762f3431681a4804f216c35b886c802f01640138855002e17e402940178562005c05680ab0152027c18d8865062e10cc42a868b1a8632d2013c059002e014c19585f900b2005c19580530b5e02b405580a9013e01c4033802b004e006403a802900e60c6c3268865046a0a8c1d7861f0bfe08c40cf84e3012a2e9c261883b1932311462e8bbb18ee2c045f5842304ca084c0b3823b1a89016600b805300b217e41b0809280b30d8402c40938fd6206c19687ee80b3005c04f8019015a02a4055886500521fac1b1829f03b21eea029c01700a6203a00bc1d70d22005c158831b00b216a436082511d9a17ec2fc82c71efd01660d1801703ae014c0d582030636187c1588c970d220da41b3871d033617f4677869b123e303c41781c700b2136c049852517f5024e1ad81df0bb61784049804905ae298a0d1c01703ae014c0d5820306361a4434d81a30bb6146c78d41d7802e215400b831b0d220ac434d8d43002e0c6c16781d706d233bc0f8861f06c209e451741d785620b7c0e981d7048613220d1c31b002e014c101861f06d21c740cd81a3115d0b3e0d580530636208410142c786d21fb2101c32f12a906ae1b08016811f199c0474017802e0b1c02983a30bfe312200bc203002e125c00b85f906c606aa101c203063620fa163c363002d080e10180168517145c5ca8517157e2c4a13ccf351d2a1e72121c66d0b5a1a4431a824300650866348856e802f005c2bb8f4f043108d6458890f0652236a10cc0170aee36641858016842f1a9c4e841ab80a60e8a00bc1ab042e005a0d5c6af002f005c4a786b30355085e46b832d115906ae00b895e822f01440194017802e0b3a04ac30f1151005e00b831b012a2aac1c785e10af5025600b85f9022d024e2d887a710c5005e0d5801703b6172475b8cf719ce1a1418d8365012a085c174821919f60e341638093062a18d45fe80490eb63fb210ccce706360f144e19008842f153c67341ab802e339c18d8365076e1f0c79590088347085c17e419d9302068c4fe40178636005c04ac38f15560d9434285570c8a09e404a4017802e0ed4673854f20520d945fe8c6f179a238c46581c50339016e6378bcc802f339c18d805b022e005c1e282351b42171c7488093043219c40df81ab1f8615c210cc6851d620c4a0dfc401082218d200bc36519ce0c6c3e087c3076e025400b87bb17f9016e1ac8ce70d0a0c6c08b85ab037e016c1c582c70fee214c3d384c680b70d6434283c51b7e32b480d805b163224a20dfc35906ca339c34287c3076e02543fb88530a3e06fa0d1c0ff14ad045e5388053822e15dc1f780531b31045e02983ef1915014e0298027003200a42de831b022e33bc7a3853c822f0c2c18885bd00a63b7404f8019015201c401380730346045c193819f0516086410b82e6864f014c6bb836300a616f418d881f015a18141888edd01523cdc3dd85e11556162a188c7eb00a50c3e2e0890480a7014c185c31b0c3d014e029836700a6080e1b182ce838323740e481c080a7014c18d881e80a7014c2de82030c0a322419842cf899e08c6456890b0652235a10cc88b06522212101c053145d07e643984da838f1a1418983110bb63ac2029c36106ca014a0e0c8dd0396266204ac685012a0c3a00bc0170405014e18d881f19ce16f418d86052016339c0d180531b7e16f430281db06361f0415d81151b42071c1ac8685035613cc29281c11b5a148449a856517510706187831306f240b417388990d6622420d5cda11b7e162a029c053034607042de82bb022a0c6c1e2838f03b606aa0e0c31b078a0e3c5fe4005800a0e0411f8b4680a70c6c40f8052835713640cec2191651014e0e38ce70636014c0ce838f201106766738ccb0f860c6c2de86050c9e14945d4850080a7068c2de81db038e0d643e182310c0a07046658bd30bc2179c2ed8aab0356085c02985810c0e06741f38495078506762e289fb14a62f945e586b30775014e6658ce70a7607e41f38e91022a0674193805308f20f9401941ab8b7a18142f08aab0bb6339c6658bd30f8614ec185858110c2181c15381ab059d0c2e45b830b03f21a9c26b4327833a12520d1c31b19dd)) (q (ReplayFast.packedGroup 6 0xeb461286a1155a372a06dc24f184e03d404f80a7014a036c5e286131836002c6178097010230b41b988710d921b4c11b823f04761d943c48bef183236747618c310c1a185c1bf8c2a849f03d404f80a7014a036c5e286131836025c1d188708497126461540f5813e029c05280db178a184c60d8037001630bc04b8081185a11f424084851856309c7e1860d01ea30c424e82630cae0dcc364877d0c6e1aa481940f588fa020461684811856121461383d5065e2e847e1860d09f2027c05380a501b62f143098c1b012e0e3433b8c190ce6097411d869f01ea0894125872e81eb0cfc1a08c25076e228a06dc037001630bc04b8081185a163c5ba86cb0d9e1b4c36b87110f120c245d080f5184e036c08bc47d09020f9206dc097010230b405e80a316ee01fc2628b3b0932036a07ac00b185e00dc04b8b750da61e2436586d7010230b42c780a3090a2e4c1218b77022d020e1278b3a8017020c56b8081185a14846148097014e028c052809f06622f142cb8613001602cc1948c2708be03d461585ed0b16158416c4329978a020461683290db2354c1be4329813e029c05286131836165c01b80bd0f7e01fc11b823b028230640cd83591e1902ce60d8bef0166360402040f587aa117c2cb80510b96303c15785ed0652106435c85250a4603d2005c09f014e02942908c2901060cc45e2861315ae0204616847d090212146158c2707aa002c36683af0165002e0418ad7010230b42428c27013e029c052852118520cc45e286131836025c3c3800b09820f62005c47d01062b5c0408c2d090230ac27c8097014a12c46188677071a1774339869f00150cc656b8081185a126c04b80bd069a1c3c3c38331184e0f0c262830908fa1204200cba107cb3fa461543c38102164c61643318936121477240838a4230a404b8081185a02f406a83b5184e012c1e180b300be00e459d845f0a1e0cc404187d0878714841da8c270d920f0c1f243ef8a4a082c5b743e5812e0f6622f892287871dbc29080d3076a309c5e280d5183602046168c290936025c32b8c3108be0f0c6128e270b9e17746da85091db630aa1e1c36f075a13d41e28856876b30a404b80bd007a017c3648081185a1dbc1be43b388b2149c28e86f2875f172c22f8806874708dc11f823b17de30640288800871b11f4242846f07aa309a1a6c09704971b341b941ff8d920dca059c2a301662fba0a2c1451741077604b8081185a02f4262847d1956025c0408c2d096230c42ef8677116a22220e7c1ed184d025e0408c2d012e113461741179676036e1278c2a812f14843fc8081817a037406b80db18362b5c5e28069006e045c6188081114a017c1ec8bef087207fc14887e1012e30a442281cf0b96092c36b860b18320d3412e8c2b093e1b7a04bc1171862035c56b8081006e02f41c6805e8103045c61880db178a035c56b80dd183602f436586d7012e07fc0ee8b3b052230bc01b8595071a2114027820f08fa01040408bef046e08ec2e587ff18310e361d7829188961114613825983da30a20ffc169071a2dbc617844505fd025e36586d70d92359408b8c3101ae2b5c01b80db178a037460d80bd0522025c0b5816702d230945d08b6f03fe3a6482f80f11f3e0cfc60c83a318563bdc2418bef04b2309a17fc53518510a4636787110d961b5c36486fd01b62f1406b8ad701ba306c05e80a505222cec0a483b30c9606341828bef046e0eb460c8f0d0362309419f8ee902622e82148c6cb0dae045c61880d715ae00dc06d8bc501ba306c05e80a30522093c03e8df1060a08dc17f424f828205145d080eb049d0d3e4388041046e08ec17fcbef05fe3062148cc2b069e30a422b8c2b069e0a44614434f8d921dbc08b8c3101ae2b5c03480db178a037460d849f1fb613d42e78e2718490a4661586cb0dae045c61880d715ae037460d88a903da309c1a7892283bb1b3c38881491a35045e06b8ad7006e02f408b81dd108a017c0ee8c290946037460d826301ae2b5c03480db178a02f436482910f46059c5d041dd83ba0ebe2908c2e869f0a2475141dd817a037406b8ad701b62f1408b8c27006e112c5ba81dd0d9e1c4436586d70d9a306c05380a505222e840a28167050a0c1403f807d031a2aa46158c1908fa08dc1d684a309f23c346128c29069e0f6c1a9c45719810a4636586d70d92045c61380dd1836098c06b8ad7006e01a406d8bc5017a0a4427a87a3184a05a45b780f10746120c615856d1f3e04fc0a0830506a630621d1c08100fe08ec0a08f1d18310a4606e80d715ae036c5e28117184e077436586d7014e027c25184a1185230ac1ed887708fa13545bb841f19922cec29685d91c7a0c320eec6cb0dae306c5f783b3008237c459d84830282051461581898eae2e8208bc0dd1836098c06b8ad7006e01a406d8bc5017a045c61484a303ba30bc2228b750d921b2c36884f50f461b5c3a18c2502ce05a45d08b6f04b22fbc6f8823f03120a8c148425981e2027c70186910606096434e41dd822e30a425180dd1836098c06b8ad700d2036c5e280bd08b60e8c36f86d7075e073e02880370b96073c0ee82370102192c23e8b3b0a1e0cc21d7c069006e0a8c69c43a381b62f141c6c16904a314945b741cf88320abc23e8b771675045e22880dd1836098c06b8ad7006e01a406d8bc50a6a) (ReplayFast.packedGroup 6 0x208c60d85f5032230920a9cc2d178a028c61380bd185e025c21c814102c22b5c0aa8ba102ce38dc3878d4702a60c1c5b74161819e00dc1b986cb0d9e1b5c388807f1e0a0c2423e840082a7050405e8c2f185a05545d081671c6e1c4429a8ba3185105162298c2881b7020c38481451121028e00080db178a05e461680a30331036e1f380bd012e036c5b7853508c5036e0b48c2d017a30bc2c780cf012e10e4000803d200200ec36786d3074e1c443c48201028204dc3ed84cb115a12741468c310dea306a05ecc2d017a036c5e24137800211f4242813515ad042e0b08ad6817b30b404b80bd01a7117c61340bd800237d4051c14102b6034a04bc097178a00040bc8f54812f028c04b80bd06c217a444640bd812e020c08a4097812e309c0a080bd185a0584069cb8315ad02f60008cb08147025c6138001089221144098c2c812f025c041804f1d0e323a04bc0971852020c07480eb19b22dbc5d083071986028c61786cf088a2e8c1b98c2d091a2b5a051c0830346157c34185c71c79025e02780831c16025c39f80ed19f216a451b40978146025a053c8231241028e041804f1c16171c07780ed1c7a178c0f6887b1862149c5f18683185e074416d40978106013c7ab4083817a30b40c78c2f026e113448e80831852028c1e9850d017a30b40c78c2f026e025c5b7844d0002163c5e284b302f20e7c66480a717420c1c66186cf06e62b5c0ad8198814f013c039814f01d618c408d40a3817a30b40c78c2f012e2dbc22684fd184e3b8480086c90de2028c2c781528147400436787690a89025e17f8083826e063c61780bd185a13f40008421088213ac0ff80e90326163c5e28179014e347429b8ad70ffa06640e7803701a605040858c27012e30ac31a80a3010507fe275818f185e02f46168441084204dc29c86890d061c1a0eecba30416330c0a9cbc5060e054c5d04193831e30bc05e8c2d0882247409bc439031e30bc05e8c2d09fa33c40c98c2903ba042c0838b6707f62e8c66187690a8a163c5e2813702f2053c56b8ba101a60c1c6158b6f00ee3eec1f182d683bb02f40c78193185210e46178c2d09fa00045d187690a8a163c5e281790331073e1be8043090a13ba0c9c45316cd063e05e8c2d09fa143c6138193031e11f4224803d20021b2c38a856908b230a20c9c1cf08fa064a0e7c0bd185a143c613844909fa00f480086cb0e2a15a40d6c5211851063e05e8c2d0326156c41b850f184e00042428ad7026e04d45e2814102aa2e840b380cf20021b3c3888593031d05f6800847f079605f20c9c0bd097a30b20becf5b0d9502f605e8001095213820bbc001094a1382091c13715ad02f600080bd024630a425384051d01048e05e8e81017a30bc246848715ae03d661580d3888a03268088372817b11f427e850f184e00f405e80d3185221142b4876d0da60dcc02f8ad70192095460d40d388aa129c5e940bd984e00045e280c701a602f4409884481a7031c01e805f0d921b2c37887150ad20fd461480110a521f145b740bd807a10e422a805f18521b2c38a85688167118461640a7808e056c36d836119a1028e0278e5b0715025e1a483d318563abc614408380ee30a4027830d09da02cc23e8fc281031ccc4af4069893a1924618400b8a1e1fb2001c149010500060058081185a000461390010d921b3c369876f0de21d94388878906fa30a42908535185e2dbc0018307184a2e84802817101ee2cec0348bc502a615842b68469185501a62c78ba5048605045bf8c2a800302046168001093a126c12c8c308003002c0408c2d014600040348c2f0a4214946148b6f01b62e8c5e28cc30b2e0c1c5d0817d06a208d40c9857f02ed01a6000800b012e01a45b74097810230b40538bc50b1e02f40b480030df6351c3c4870f1bd620ca001c0a7178a05a40058097010230b405e83990f8a0c1c170800317420e741d3803a814f002c04b80a7014602943038ad706e61b2437880d316de0c1c5d0817d06a208d40c9857f17b9034e0058069860603cc7014001801619bc3358671012e020461680a7014a027c612800115ae034c5e2861318360984034816f02e22e845b7853518520dcc364876f0b863e841e38c2b065e0b3c23e80b280d301a404b80bd0f4607fa069cc2502d6000456b80690016025c0408c2d017a00dc06d8c2f0b1e00ec5ba86c90d9e1bc43d1871104ce0ddc1848ba502462e840a08b6f06aa3a62000c097010230b405e80d501a6306c5e283ad02d6036c6178bad007600040c840db8a420fbc614403b8b1e2eaa005c097010230b405e800b185e036c56b80d501a6306c5e2858f01ea309c0e7803b035a2dd461286cf075a05ac7ee41cf893a126c24c8c31185230ac296853309161e7a0d6c0db15ae03d4613804b001630bc0698bc5010230b42c780d51836025c05e803b16ea40cc36986570f1230c42628e2708fa3c9c2ee403b81ea309c06d8ad701a62f140408c2d013e00e401d8b3b17de06b461881cf1852082c5b785370a5e0b1a0e7c0f5039d06b600180070002002c61780db15ae034c5e28081185a163c06a8c1b012e098c25881ad0f0e2dbc6a98535084a30a20c8c16b09ea064207ac00b185e036c56b80d3178a0204616858f01aa306c04b83b504621b3c36987110f1212c41218c311856077404c87b1074e)))) (q (q (q (ReplayFast.packedGroup 6 0x334c78085b11d0500860b3806b09460082069cca5184e000c59d80e500ca3894374876f0a6a30a42518da6819b09dc1418c1b00823092059c0031676059c71b8c2d00ca031c0c08c270a6a32946148561088a0e6a032c16700062cec0728b6f018e0d1c0c08701184e04cc023c561194901060668dde806f11f4240841700962b5a011c0031676060c0bc817f16de2f145d081430401001e8008d9b0485000e0038023006e1c140018b6f01d2001c61380b3185e112c0204037800e309c0598c2f00461634367876908961524003803700461c1447281148007000c6148047005e03b40778065185a01a6253835280cb011c0758ba1000e309c2c29000808f001c61380b3185e112c0348ba100ca2f140038c27006e008c2c68001007a1b3c388830915ae011c6298367022101960038c27016600dc011800102f21664616813700ca039c56b849d18a604d4618836704ae11b481d8541070d010601b800106e62b5c0208c5280d3001c05980370ad6046c288835b022900f601e8b7480830d9c08c4003800200dc0018ad70296314a001c037004616340348c2d00062dbc2b985790b32058c5e280411741000e069800700f2000c24940d381a630ac0008037026a2b5c0038c27016630bc21e80c881a7000401b813515ae01a461680230b1a000c5b78599178a0624020c3eb0611000e0348c2d016630bc0038c27006e008c2cc81831f3e2f14001804080d3001c613849b01cd001e0598c2f006e001c6148069185a0d5c56b80f5000e30a40598c2f088a01a461683d5090e00dc1ab8ad706e61b3c3b480d309fa11747c340d3816630bc011858d0a8901a60038c29016630bc01b8001088201a43c386cd01a630ac085837315ad042e245813480d3001c6148069022602cc61784410936013c011858d0196042c2628ad708fa0dcc20e86cf0ed2172c1f08548822700dc08940d3816630bc2208d531f4101a60598037000201a401783d5075630ac75a8ad709020192034c4fd185202cc61784410936008c2c685450f2a1e5c3b787871f4230ac2b984af1f762bd423e8ad7018a1312003c0d3016600dc0118007185a114430f873f0a1a01a47c2860a80d31144253800109bd001e0038ad701a6008c032847d090230ac2b98caa80cb02cc617844d06e61b4c3c486cf0e221b2c36b80bf006e008c2c684c5093a12646188c2b16fe01dc1a78ba118360c240348bc4800f02cc61780370002314c09a8357091611f46168c2b0932032c226810b0f0e1e14366877f1ff6017c0328bef000e355c126846b03da134a069c0e101d203ac5b78ba102da034c56b811f0df61e24085c03706ae30b40008135016630bc011858d0196113405e40d387a6114c0748b6f01d62e840b680ef01da03840598c2f023e330c3678373089a30b42538cc0816714840008023006e163461480b301a630b43fc849b0196039c613850f021611f426287870d9a0dcc7fd8ad717de095c629410b81ce309c0658037004616340008eb51f0e2b5c1ea837318561b4c24081e681a7165401140b3985202cc24d80d301cf00dc011858d026e40046cd87da806f00dc08540bd88fa122c12584c4806f00dc091407f98320c1460d404388a23c4201bc043178a00dc05f80230282163400083090e1e1c3436686d706e601fc21c847d106a1674041c5210ff1010e01b8043184e013c0a08023029e2e840418b6f0ae61664616809701b611f42408fe71855025e616844d0ff214a461740838b32039c0b685eb185a00dc05f86d50d923c1403f8373185611f422683d50aa230ba021c0bf0046020c61780bd16de010c1f381410b1a00045c18c2d0b362f1404b8200817b020c051c525185d025e387870d0d9a1b5c1b9807f108a11f425387d8810705040ab80419742008c2c6844b17060dcc61686cf0e220c242cc8bc48047025c21c80a3017a309c01180410282020c23e848915ae010c06d412382ae2e8206dc373017e39b2041c0a302ee008a020c0230146000402084890269010604b80a308722b5c1b986cb0dae008c252800101062fbc270847d0081020e0518023094a000427080970872020c23e8871046e0b7414c404190e2010411b87e31836368430a40239856028c04b843908ae30a401180c915ad008e61580970146115c614849f017a309c0008023007a01bc21c807101b6056c0aa8bc51742031c5ba81670d921e8c254818304b602ea06dc04701060684011cc2b017a309c0518097087200045b7846108ae30bc614803d01b603247d08ad70eea1de409a8cc30da611f41838b7505b22e845e2856102e6008a06dc0bd184e00f404b843902820a1456b815b02aa2f145d0858516e902f6051845d012d028e04180a3184e013c0a98b6f185a02f461780db0b1e2f1404b843902c230a40ee8ba30ac2330c1838ba10ada30ac16c80c908fa048a06dc0a3184e30b404b8083031e2dbc06d849b0289063e027815381d23d5c0d040db81b6028c613804f01060584614815302da2e840a78e8f06b62eda0b0c0a3184e114c04b4153817a30bc61680970872331c00886c90ee100463b786f1084a004408f40db985a2f140518c27009e02f461780970872054c0b080db15ad0586067800100e2314c09a847d091630ac0378499098a1e1c3c286cd0efe2dd40328ffb000e2fbc2358d57049a) (ReplayFast.packedGroup 6 0x3040038c2504de05ac00a8c2f002630ac03784451ab230a41a3853516dd003e0078c27002a30bc01e8001089a11146168c29091a010a01ec007184a09bc0b58013185601bc0018b3b0072031c010cd0716e9003e0038c2504de05ac00a8c2f002630ac037844b018e341c01e4007802a30bc0098c2b00062cec0008185000e12a43088c19001e309c02284ff0796112c063803d0d921b2c36687650e2a0fd42418ad700e217d4618806d0fae059c0b4856117422dbc09f80f1072a380a007c1850002001c2548611183200546178013185601bc0018b3b018e003c2228291185230c429a82691de62dba007c0c700062cec01c81850002001c254861118322dd436586d7001e2b5c0a4807d060a08dc4048c1a801f1b2c68986c91aca1b340638003167600e40c280010952184460c836f002630ac0388e0d06ae17d419585f3046e0504618882304b6306c396806d044a3bbc00781671c51001e00a8c2f002630ac0018b3b000230b402380cf0b1e2b5c03885f5186200e4003844d16ea40cc61386c90da6195c0258d650f12306c05e808b1e3e094c11b8c1917de069c39640158a4200543fc802100020272023c0031676052404140158a4230a40098c2b0006005459d40218a4230a40098c2b00062cec21c80158a4a3e840428b6e8027004c0108ad6802700546148521002500560328bc5008e1224616847d00062cec00a8c2700f22e840358167028601fc04484af00ee000412d80bb030a3094137826704c230c460d86170492229c117408980062cec0328bc500f22e840a1816700d612bc0238489185a11f400a8c2700ee00047b8835f00fe096c05d8185184a09bc1338c310c2e1b8a03fc43b0936033c6d886b31a4501e60ac80010ada2dfc03f827e808f01e40234085998a12ea03cc0cd00250196009802115ae011c252848901d5011e6168015184e011c3649000808f005461380130ede0df40d6402180f2004c05f8521002a309c0098003167630a442282e90d921dbc3788e5701320fa41284015802600540628ad6802b012c000848b01120dac4df401380062cec0098ba101ca011c56b8c2f00020054244848b185a309c010808501961bac0a18bc502f23802010c0031676011c56b80150916309c2448c2d0a3211f40098ba101ca00040328087028200840af8bc480cb000c59d8c2f09fe0114223804917de400436587151a260fe4082801f8396265200ac4af00062cec0098ba101ca011c56b8c2f000202cc6138015011a022c0a0801f1c4a060423a86e901221584723401580062cec0598c27008a12bc0098ba101ca01ac0238ad7185e000411b8065003e012423a8c9b17de1584306844b07362f1404d825b045230640d382230e5e1b3400a9001079230b40778c2880cb011c56b80011e5100860018b3b185e004c5d080e51c4a1bb40b38187185a00840c180648167011c56b8001137e0dac75a4013808e2b5c000856d02fe004c0a08b7f027a01fe00d835d010d004e03f8c2d185e011c56b84af0ada2bd4613844700062cec27f804502fe000403b80bb01662dbc0718e250dd21bbc6b2876f0eda3e946148cab1ed611f41fa801301ce09fc0a88bc50b1e1d8a073c60d04b60cfc1158227183102ce2b684af00ee0004078813f1c060ae41ca831680ff011c56b856d02b23e72023cc2f00062cec01f8047178a03040a48083094a01fc5d0856d194a309c27f80b316de038c63a8aff0b1a11f435c8689084d02ce2b680e71f3d01fe0238bc500062cec0a48083185e03940b38065030600843768e250166309c3868ca50dfe16e2010c70f0041011e617807700062cec05f80ed185211141b980f51742051c0c0807f0106011c61340f5985e03b4614844506e61b3c3b48003167615b407a8ca5184e13fc2a340f5985e03b46148445017e30b40418141020103b60bc8001185e01dc00180ed174215b407a80830282327c09d813d01ee0d6407d40f59ed605e403b85990d72190c152838481db0f6c05f80031676051c0c080f501da309a080cf9f16de126c000856d013609fc12d800d02e20d2c61240ef88ae3f8a06dc44b09fe246204bd01100bd020e0018b3b0106038c5b780970216000c59d808301ca2e84616803f022e036a041c10b185a000c59d803f010630bc089811901b60dcc3e5847d0d9608dc6898103020213f416280ef0b960782077c23700f200040778f130fc5046622080ed1851044e0418c2f185a000c59d803f1856120422680da810730b40018b3b007e044c61584810106036a089c0c5021730b45c18c2681eb01dc0018b3b007e0dcc06d847d19560cbc2b0807f174103be5f78c1b05461dea062c521018a30b424380cc818b03140778c2900062cec01f83d500be1b4c3c482511746330c24d807700062cec000820b060e40145e28ba1184a026c19785f504ea11f46188de1183503be25c87f881db10e40008521185e11341808c2c80ff000c59d814701ca1b2436586fd0dae01fc09940eb88c20aca03fc0031676051c000816f184a12bc30c860f00fd039e1af813e81a712ec5b740cd894a00042ca846109b902ce0018b3b028602cc617402180021aec252800316761c0409880211836185413a82708043000c59d80e502ce1c04099856100021aec0668c310082309413d80d3185e008461483db08aa)) (q (ReplayFast.packedGroup 6 0xc6c673800509d63b3c41680fd054e011c1f38510800b3ccc19b831b19ce072400285c50f5e1d441688c03202900162fc843f07e2112c4748bdb1272052c2d881c903b622fc60a830f0bbe0872001c00519ce1a0c00187e5013a114c62d40039e66339c0018b79019e0d6419b8365022a003400285ff0d063f240a581db01460ee46d08913025200b400d802f01c213dc0798f590ce6003c2dd80090c1a06a401a8703187a12fa01ac20d1611003e5858b370682022a001c0cf19ce3ccc19b8365022a003400285ff0d061a4c1d3814b000500261068b26800710e40ed8003166a2c5c58280c702d200e40048b330b1e152438987b08013115c02e8009165e00d4598849f001d00e658b8169018e2cd421c87b71abe00ec1738b3308ae2de4176400d800a17fc21c83651e660cdc18d8ce701fa00e476881a5202e0eec433800d017d00e600285ff08720d9479983370636339c1f38071034a405c1dd8867001a16842df80390f4a189402987530f423a5c156838905a625c2038c0fd0fc900161b2800502963ccc07e833719ce3b3c0d28fbf006e405403c83ba800b1a0c1b28f33066e0c6c67380bd193a081457d820716ae00740168031064e0d6405280b5017204a421b853909ce13cc0438071000a00dc04588830dca2302043c14b010d02f634183651e660cdc67380bd0182031406980c91be614e407980cc819301246738f33066e1a0c064867109d6032c1b1805d104a1ed2069cce71e661a0c19b80c9077e028a062cf33077e339c79983370d06032405180cf1e660cdc3418ce7019218142e5814b1d6e37cc2b580c4819f0f0479940c58f6a03140e340cd9be6391458340cb8b963c22060cf33066e339c341835901810316136844b03d5030614a839e817b1a0c1b28f33066e02f40628ca907a6032c0608b1e81972d145a1844d0f6903167998683066e339c0648b45168211143da40bd86ca3ccc19b80c5017a1ed2064c09d022903163da87e71d06312c59f844b168900360f482a90cfa16840e48b6b0f4a1ebc3a987a10e520bc417985d30baa086c0b8826f0c5e0a3c00640c181d210ac71e40bf9e660cdc01b40218a561aa401040bd8f8e112c2228c3681770d8401b40b3896a2252051c335042a084459240958aee025204cc59505f5025642a80990d3202f4059809506c2401c1b4819b03be02ec000821101462f3a05ec1ef200d02ce04a8361200e1acc05940bb81762152059c8b311ea0c8c48840a786c6231204ac09910aa19fc00b8333056202541b08367014e17e42ff829d06d23b340cd80b3062a0a8c2948eb1115240bc2e385b6812b215419982b1002e026433f8361017a17f42f680bf012a161c1d982fb033e12b42db87df06ce0da404dc09b205d02fe2a78854817b0ccc41040bb86b6075a059c8550cfe09e4676850b03e1029e42a83330bf20ac433f81d30b9209e411640a386ce0a7204ec4eb0525026e1d48289012d026642a8cb5066e267a04bc883117a062c4614095856206dc784829e81231a0c16a8333036e13ac4168604803300a400c81d8811b0fb43da408b811623f435989008117022c2bb890281171a9c480404391da17e44a6894900fa19f40f4808b006e0d844858323051a086c392875306e20d6c021408b91da17e44a4807d03d225340458079118602343a6872704360a341b1890a811b300c045c31f00f9022607f808583920b4405783790e9d020e359893280ff0a8c03ec81511661a9c2bb88b680f30c7c18e407195f606aa004c0d7001101be0cb892480db19c4483406b836a24ca032c38f1815004631e868716b6004202fc01703f604ba025c59b033d011e0e485c51e7e0b32022cb530d322d8a021c4ab1421010642a89fe807f3b2c03d403d81aa025201bc8df006e403a01cc2eb1dc63d9201bc6b30aee235a011c04d1fed00861a289d113ca07144fe40038576000a00ac017126e238419e88f6802318f41c886870021004e349826b00f5004647f85ef0a5a3faa003c0ff12f1000e46288d9038a22ba000c0010022000c2298c268007008461780010872000c59d80390022004c61584ff02fa115c61640018002309c0088003167614842968c2f0a2a036a000c0110a4200546168c2f089a000400883d3002630ac001852d122e144c01b4001802a30b40658013002207b461883d300062cec01c8007178a000423e8021185e113402f86d30f120e0c60d817909660e7c30a8ea7014d00862908011802230a40108445014500860118013185630a40038bc501920082011cc29002630ac0018b3b004630b43fc80390196025a011c007178a16640038bc5002205d400081988043057c56b401196de30a40098c2b00062cec01c802100223e82010c4390ff200560038cb3178900463ba877919861b4c2c883e8801f111402f80110d91001e0098c2b00062cec00a8007093e12846148c31001e00e45ba86c90de214d4069400f852230ba003c015185e003c6188291001e30c40038c2502d600546178013185601bc0018b3b000200e40638b7500421b2c367826104ce1b5c3888c1b08da00f4011817f15ae163c5d08249185a050c0c08e0d184d00f60b5800316760524023864b0082063411b8c1b074e0dea007c007184a05ac0098c2b00de000c59d826f001e2b5c01f80c10042000c59d800f15ae) (ReplayFast.packedGroup 6 0x25400c8365001a00142bb800f002e00444f5802e800b02542bf803900320d94006857700220014009401180aa008c0084005802a00641ac85770afe0d9421c8cf109aa133402986bd004a001200ac03900320d642bb857f001a0d9404a86890b0e019c27280150872014c1eb8005812a1a4c357871914a20014160402f8d26073200ac03900320d64006857f0d12161c03384e5012a15dc1b280568027025402b4011807e016420680b2801b004c01c80110d2616bc2bb800d0c11004e1ac8039002a00440094015807200542bf86890aee02542d5801103623e6c0d984e70c3611940e186930d4200940178f7b00a500be363805c802b006401c80110b5e1a4c0188015081a13c402680490c1214642308ae8802b00e42d5801906ca025434482f50062004410481c3025615fc13f85af0aee13dc0198049005e1a4c19d8015000217c440a8b55038d00be34980950a7600540174031807216ac34480951d7219ca00cc5770afe00641ac803900f60d0c04a8cf70e7a070c018805100d210e402985fb007a13a4357893280330d6401c807b012a070c34480310096025475b80190a7613ac0d980370ca61452018c03900f60d6404a80190386005c018800d0acd01a64f58030807b01ec0e1869305821f7480c880d007900e61b28363012a01bc1398dd50aee33c4356803900d229bc29f8a54807300e4463406992fe237c2048a5480cf0254150847a80af406435786ad05821c64190806b124500c604a865b0061014604a881080972044017c095005e379201dc04100f900de026809518b100c601b83d111a1002e0bd801a80131ed4018800b002e01a404982fb00760d841ad836906ce152c6fb85b700a2025c004806705f6335c5f4804b087e2c42028c0990125012e17d8be91e1a1f7c11d8c4e807700ec305800b002e01a404982fb06ce0da41b0829d00961f7c2db861f013500ee005801700d2024c2e685a9003b1494047400b8076002c00e82b10a5e27ba01dc00b0d1e007403482b106c2025401d80871d9a013c07481b70a1a19cc23885b28077014434782b11b6e032c2eb803b186a015c019400b8c0a18242e585c70d0a0da414f800b1dcd007604a801d0666249a02bc05100523d1a00ec2b106c2025400e868f17f60c4c0fe843300ae36dc16f8369009e1c5c39d80330b52068a02bc1fd0d1e0ac402b80cb072e00ea00ec2b1003a0c4c3428608803b182404782b10d0a0c5479a8cfb06d2007416f8ee70a1e1cea034c08b010201a41ad83d30d220ac41b08095051602e406184352055022e04585311e35022e03484b3079d0206034835b07a60ac41b08095010216d40dd843701860c5c199860881031a4415880810a6219ca040c08106b61a441588361012a030c018831281030f4c34882b1086e07f4018831480d301a4158808107b9021e199860a80d300c404380690bce3a0a034ce8305622fec2988068810f0ac41b08095010e022c21b80b9016e0d6c77383a10e61022e1588cbf0bce14c45fd4087802e0d841b3829d024a239414340818d0a178c304404180f200dc1b08041010101e6196807881030f5c01b807980f20c6c18f861f002e213203cc31f06d901c62bb894480db1564001405f99de153c001833880a7014c4a1402f8d5e1f3c3a4802e80bb1abc017405380a61ab402340538d6a246c48480030aba1acc4a0404395ba07d411e8bfe805f00dc502802e807b1abc46a4025812a005404a8245063632d40298095002e0d6403e80370116017418f85f90bfe1fcc47a88f10a4207cc1b183651176221c13f81c505121acc012804311e62da42cb82030b2a045401e83c480bb0d643ce801703ee014c04a807d006e022c18f88eb11de07241b1836503b6221c13f812d04262e62029c095002e15d401b807d063e2132023cd8d12c6257c3598577129d010604a8dfc80770d9c08e403984421abc70981fb0b7a08dc04a869300be00dc0e582470f9e00e435680950d26076c0408543203a065201cc0170d2e197432c8f40806b340c1e2401b80360442017c2c9006d006e0938691003600bc2298fb4805f117c00dc02f00361fa415781270d223ed408480d909ee0af465f401b803613dc09382bd005e1a4401a83df04320a5c30040358036049c348803109221afc7f7403186662152007c00f001a17fc358400f801a02b405580a9013e2aac2fd8380801b003c00680310bf60d8c2ff8b6706ca02540a6838f0d161b841ac8aab050212dc3c08625002e17342cf866f11f200d42f880d0806b0ef402085630f7a0c443ee4031806a17240068031003a0754026875d001e2aac2bf85ff0386005c2fd8e9500da2f8c15382b900720104164874719be257c46486b30ac6294453589cf061639f43ee84650c3500e61538095002e17c46f287cf0e920b2416040318bfe00e40188a2b012a0d8c0ec40399d221a2c31a80330ce606bc18c400d801e102c1fe8635006a15fc203868b0bf6171c0068672806b0e3c007c5ff1455003655584b71fce01b414086c30c9900260528d8a800b0dd447e400380fa02fc00180050bf2254c35986a7128e15dc4ab400580060d940e486810bf217f479983370636339c002892311ea205c154880312b600241dd893b10620212004c5b1072613ac767881d0e360c9c71e82bf058500162fe87b51e66))) (q (q (ReplayFast.packedGroup 6 0x17f4006800f001600ec00a803100222b3c1b18964802b001c006800f06c600141b0803b06ca002408a85f90176076c00f8b2a8023001405d80030a7600c403086a71359003e00280070bf2002c10b4007800a17e4005836506c200240078011033a1aa401780bb0012001c4994011800a0024007802f06b217f4005836501760d84353840f0022020a007c005001e01042fc836107e60d941b080090e89003e00285f9017607140e480a6801b00bc1b280bb00123ee4499400180020014001859b06ca1dca000c0050006165400580010f160d8c0114001800a136c0008c8d090e1234217800b06ca005c342836309520b8c1e2800f0bf2171c0df82b70ce6078c00680f90271003e1e283650012068c58a813919ba003a006c00b06ca0d84004800f0b96171c00682f5161a00a2007c00b06ca0d8400481a3162a40d47de8b0d001a00a2000c00106c620e2000c005000217e4005836106c60f140ed80150f16005c010800e802b00141b085f906c6076c01c40018002129c20f802a80030014012800b00021a140fc80dd006900060028025085e002c001860503f2029406e888906c60f141d28017005a006c000801d0b9900061e2836106ca0d8c005800905323adc67d80270272000455b8014805b16ac019814c802b0054014c02d12d9005658882e5002a17443628984804b035c658402390720f12007cc0900b2301a005c00b004a003c004893a801f001400580bb00460d64001853b01fe217c01486610cc60a9c15584670a062aac032878f0c4a079400787b30ba62872014c0050176008c07f80030a760b2c3a7879119c2011a012c041001622ca011c02300171acc005402386ca2262005c57706ca002c4484011806200fa005c00500260d8c0028577001224cc05d80ff000614ec012804106b223f47c4874f0f22140c27387470eaa01841f3836506ea00441558361004605342d5802919ee083c05887c90015008e0028577001224cc05d80030a760dd403083e700620234525802300a6014401540258aee00241ac88fd01760d94499896700760dd4023401186c600142bb800906b223f405d83651266000c29d801112d6010c4cb4011800a0d942bb800906b223f405d8011007a17e433f86a31266000c29d802512f6272c021c0ff00820f3402340258aee00241ac88fd01760d944998361043e00944be88b301fe01040e28b4905322fda012c21f055615dc02589c912ce189c2d280ff02ca0c441b78024807b02ec53789df14da012c4e3401181760aac0048577002201344cb821f0396018c12086470caa25f201bc05716a100b6353896e805728b426d40298b56014c0a6802d09260934727400b8016015402b8c78804f01745a7402380a6123a004c0050012017c01386830a9e000c00484eb012a0434014810f004600ac334814b03360a747158fad00fa21a4090402b8046009c302402398b6153c00486830052027421a84eb04ca04240878095004e06e4039807701523654011861e805302542a78003180228ba013c7e5004e17e42ff86830a9e0024275810f021202741928673056a1d040158ba6804f153c001844f0013001462d80050a9e00242ff85f9076213ac20984030b8e19940148ba7006e3cca00dc477037a08ca005cc7b00b231fa004c00b001215347738004801700142a780030016006c42d80270aee1aac43a40278006009a00dc0050036002c2a780031135006e033800518b6006c2a78003029600f417c835f05fa1904302403d800a153c62d861f00ce013c275869100d9002e033800518b6006c1f3854f000603f4348814b002e13ac005859f0cc2168c02181db00d2187c2bc857700d6012446e82cb0e9a1eac01e406b8d22010c1f38017013e02ac056829b074200dc03584530c6607b45678b8b108101a60028c5b0a9e019c001801b00d227c2036c673006e0f4c31a40698016198403380fd002e00142a7814b0d2213ac2cf804305961d343d585a318b60f9c677803d009200dc03a807703da188a01ec1c10b89002e00580050a9e000c01e89f08093041c027814b085a04ac1fd82ee807b019c0028c5b01fa00f41f38048807b316c1f3854f0006052c00b88b3159e1b72005c067000a316c2a786910c3e002c01e825f02ba190201ec14b000a153c0ed80670016041c62d86910aee15e402783e7000603f400b84eb19e20d7c302829d00d202ac734803d00d720f4425884910b2213a01ec049007a209a034c3ff0c6a18aa033c7e50009005600a8982807b072c7a0803c80bb01645a8402f805e0d841b2857709b100be0368004805b014c13e802f005a3f5a02cc43f0f69015e22187b480ab11243da402f8ae200ba029c473005d01462c1802e809b0104050401b809e006a025c0410615012603c80ae808f15fc0174005800a011a021c2b90ce500fe0208428807b072c16840398bce01fa01bc69105ee19ca002c0051b8500ce66b87f680630fc43da400b8016316a017c943005e1a9c038402f92821acc4a140238d321c140488c0080330834000401581be2622008c03b002200542f6801907e2025446e802312d2225c0424023812a237404488b280330fc404a88dd0d6625ec04489ca802b00140238a29002715540014011976a24ca002c0051b75003e2f08aaa801b2b74021823915c500161b180390afe) (ReplayFast.packedGroup 2 0x14ec003804506b20002003c00506ca0d8400481150076000c003868300aa00dc5a7851d1cf20fdc05c8b2b0c020062006c0050016000c2a98bfc800f001400385f912a60014006836100120d9400383bb022a22cc02085f90bfa02ec0e48031165638e45a7400d801224ec003c6b3000a0d9405d800706b2)) (q (ReplayFast.packedGroup 1 0x1adc00240018002197a002c0011221000e6fe8001800a000c34c80050026001400683610012002c1b280030aa6016c002800306c200ec1b28009022a) (ReplayFast.packedGroup 0 0xc2bb8001129a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27895 : (runProg 6 (evenMask 217) (s27895,get4 s27895 0) p27895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h94 h107 h111 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s27895 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4010 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5416 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1744,Z7513,Z1744,Z1744⟩,(R (R u116 Z2713 116) u120 120)⟩,⟨⟨Z270,(R (R (R Z4733 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5866 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,Z7750,Z1928,Z1928⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1378,Z7030,Z1378,Z1378⟩,(R (R Z2157 u46 46) u58 58),Z3445⟩,⟨⟨(R u71 Z748 71),Z5046,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1577,Z7265,Z1577,Z1577⟩,(R u111 (R u107 Z2440 107) 111),Z3665⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4112 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z5585 u120 120),Z1044,Z1044⟩,⟨Z1765,Z7584,Z1765,Z1765⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),Z6895,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u7 Z1993 7),(R u111 Z3257 111)⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),(R (R Z4845 u12 12) u76 76),(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨Z1398,Z7077,Z1398,Z1398⟩,(R u111 (R u107 Z2220 107) 111),Z3505⟩,⟨⟨(R Z810 u76 76),(R Z5081 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1603,Z7322,Z1603,Z1603⟩,(R u57 Z2509 57),Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5698,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1823,Z7614,Z1823,Z1823⟩,Z2864⟩,⟨⟨(R u7 Z336 7),(R (R Z4776 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z6928,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2044,Z3322⟩,⟨⟨Z652,(R (R Z4876 u12 12) u76 76),Z652,Z652⟩,⟨Z1461,Z7100,Z1461,Z1461⟩,Z2256,Z3547⟩,⟨⟨Z859,(R Z5142 u84 84),Z859,Z859⟩,⟨(R u94 Z1644 94),Z7404,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3824⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4548,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1137 7),Z5785,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1861 116),Z7690,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u57 Z2946 57)⟩,⟨⟨Z387,(R (R Z4797 u12 12) u76 76),Z387,Z387⟩,⟨Z1341,Z6978,Z1341,Z1341⟩,(R Z2080 u120 120),Z3385⟩,⟨⟨(R u94 Z695 94),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z7158,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2295,Z3611⟩,⟨⟨Z915,(R Z5295 u120 120),Z915,Z915⟩,⟨(R u65 Z1703 65),Z7463,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2646 116),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4022 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5436,Z969,Z969⟩,⟨Z1752,Z7524,Z1752,Z1752⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨⟨Z295,(R (R Z4737 u12 12) u76 76),Z295,Z295⟩,⟨Z1195,(R Z5872 u120 120),Z1195,Z1195⟩,⟨Z1954,Z7769,Z1954,Z1954⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z476,(R (R Z4830 u12 12) u76 76),Z476,Z476⟩,⟨Z1385,Z7054,Z1385,Z1385⟩,Z2164,Z3456⟩,⟨⟨Z761,(R Z5051 u120 120),Z761,Z761⟩,⟨Z1583,Z7283,Z1583,Z1583⟩,(R u111 (R u107 Z2446 107) 111),Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4131 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,Z5634,Z1053,Z1053⟩,⟨(R (R Z1789 u3 3) u43 43),Z7590,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,Z2827⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),Z6901,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u111 (R u71 Z2012 71) 111),(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R Z540 u76 76),(R (R Z4849 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1405,Z7084,Z1405,Z1405⟩,(R u107 Z2224 107),Z3515⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1611,Z7336,Z1611,Z1611⟩,(R u121 Z2535 121),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4260,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5714 u120 120),Z1105,Z1105⟩,⟨(R u4 Z1831 4),Z7634,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2872 u120 120)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4782 u12 12) u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6938,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2055,Z3351⟩,⟨⟨Z663,(R (R Z4884 u12 12) u76 76),Z663,Z663⟩,⟨(R u94 Z1475 94),Z7108,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R Z2267 u12 12) u43 43),Z3564⟩,⟨⟨Z879,(R Z5173 u84 84),Z879,Z879⟩,⟨(R u1 Z1663 1),Z7418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2590 116),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4644,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5820 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1893,Z7696,Z1893,Z1893⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4803 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,Z6988,Z1352,Z1352⟩,(R u57 Z2089 57),Z3412⟩,⟨⟨(R u7 Z710 7),(R Z4917 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7195,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u111 Z2332 111),Z3633⟩,⟨⟨Z926,(R Z5311 u120 120),Z926,Z926⟩,⟨Z1713,Z7470,Z1713,Z1713⟩,Z2651,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4030 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z5514,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1757,Z7541,Z1757,Z1757⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z304 7),(R (R Z4744 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,Z6887,Z1203,Z1203⟩,⟨(R (R Z1974 u110 110) u118 118),Z7799,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4835 u12 12) u76 76) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1389,Z7061,Z1389,Z1389⟩,(R (R Z2183 u110 110) u122 122),Z3472⟩,⟨⟨(R Z783 u12 12),(R Z5060 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1588,Z7299,Z1588,Z1588⟩,(R u64 Z2473 64),Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4144 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1073,(R Z5640 u120 120),Z1073,Z1073⟩,⟨(R u107 Z1799 107),Z7596,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2836⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),Z6918,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u71 Z2019 71),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z620,(R (R Z4860 u12 12) u76 76),Z620,Z620⟩,⟨Z1421,Z7089,Z1421,Z1421⟩,(R u107 Z2230 107),Z3522⟩,⟨⟨(R u65 Z843 65),(R Z5120 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1623,Z7358,Z1623,Z1623⟩,(R u121 Z2544 121),Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4360 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1113 94),Z5772,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1845,Z7645,Z1845,Z1845⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z4786 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6949,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2061,Z3357⟩,⟨⟨Z680,(R (R Z4888 u12 12) u76 76),Z680,Z680⟩,⟨Z1485,Z7130,Z1485,Z1485⟩,(R u107 Z2273 107),Z3570⟩,⟨⟨Z897,(R Z5182 u84 84),Z897,Z897⟩,⟨(R u1 Z1675 1),Z7437,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2632,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4668,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5842,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1903,Z7713,Z1903,Z1903⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4808 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,Z6997,Z1363,Z1363⟩,(R u121 Z2119 121),Z3422⟩,⟨⟨(R u7 Z722 7),Z4938,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z7220,Z1554,Z1554⟩,(R (R Z2346 u110 110) u125 125),Z3644⟩,⟨⟨(R Z940 u3 3),(R Z5349 u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1726,Z7494,Z1726,Z1726⟩,Z2657,(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4042 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5569 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,Z7568,Z1761,Z1761⟩,Z2764⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z6891,Z1222,Z1222⟩,⟨(R u7 Z1981 7),Z7826,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u116 Z3117 116)⟩,⟨⟨Z491,(R (R Z4839 u12 12) u76 76),Z491,Z491⟩,⟨Z1393,Z7069,Z1393,Z1393⟩,(R (R Z2188 u110 110) u122 122),Z3498⟩,⟨⟨(R Z806 u76 76),(R Z5069 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1592,Z7307,Z1592,Z1592⟩,(R u111 Z2489 111),Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4178 u84 84) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,Z5652,Z1077,Z1077⟩,⟨Z1818,Z7607,Z1818,Z1818⟩,Z2850⟩,⟨⟨(R u71 Z332 71),(R (R Z4768 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z6923,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2030,Z3317⟩,⟨⟨Z646,(R (R Z4864 u12 12) u76 76),Z646,Z646⟩,⟨(R (R Z1441 u76 76) u84 84),Z7096,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u107 Z2239 107),Z3531⟩,⟨⟨(R u65 Z851 65),(R Z5132 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z7379,Z1637,Z1637⟩,(R u121 Z2551 121),Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4444,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u118 118),Z5779,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u116 Z1852 116),Z7660,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4793 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1326 94),Z6964,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2074,Z3375⟩,⟨⟨(R u94 Z686 94),(R (R Z4896 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7147,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2280,Z3594⟩,⟨⟨(R Z911 u84 84),Z5207,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1695 65),Z7448,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2642 116),Z3875⟩⟩,⟨⟨⟨Z247,Z4716,Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5851 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1921,Z7741,Z1921,Z1921⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4813 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z7009,Z1372,Z1372⟩,(R u121 Z2126 121),Z3428⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5036,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1565,Z7250,Z1565,Z1565⟩,(R u111 (R u107 Z2434 107) 111),Z3651⟩,⟨⟨Z954,Z5401,Z954,Z954⟩,⟨Z1738,Z7503,Z1738,Z1738⟩,(R u116 Z2694 116),(R (R Z4000 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4012 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z5417,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1746,Z7515,Z1746,Z1746⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨⟨Z289,(R (R Z4734 u12 12) u76 76),Z289,Z289⟩,⟨(R u71 Z1175 71),Z5868,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,Z7754,Z1931,Z1931⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z462 u12 12),(R (R Z4825 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1379,Z7037,Z1379,Z1379⟩,(R (R Z2159 u46 46) u58 58),Z3446⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5047,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1578,Z7268,Z1578,Z1578⟩,(R u111 Z2441 111),Z3689⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5610,Z1046,Z1046⟩,⟨Z1771,Z7587,Z1771,Z1771⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6896,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u7 Z1996 7),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z4846 u12 12) u76 76) u120 120),(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨Z1399,Z7078,Z1399,Z1399⟩,(R u111 (R u107 Z2221 107) 111),Z3506⟩,⟨⟨Z811,(R Z5087 u84 84),Z811,Z811⟩,⟨Z1604,Z7325,Z1604,Z1604⟩,(R u57 Z2512 57),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4242 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5701,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u4 Z1825 4),Z7623,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2865⟩,⟨⟨(R u7 Z337 7),(R (R Z4777 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1282,Z6932,Z1282,Z1282⟩,Z2047,Z3326⟩,⟨⟨Z653,(R (R (R Z4880 u12 12) u76 76) u120 120),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z7102,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2259,Z3550⟩,⟨⟨Z864,(R Z5151 u84 84),Z864,Z864⟩,⟨Z1649,Z7412,Z1649,Z1649⟩,(R (R Z2584 u52 52) u58 58),Z3825⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z4552,(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨(R u7 Z1139 7),(R Z5786 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1866 u68 68),Z7691,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4798 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,Z6982,Z1346,Z1346⟩,(R Z2081 u120 120),Z3386⟩,⟨⟨(R Z700 u110 110),(R (R Z4903 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7163,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2313,Z3613⟩,⟨⟨(R Z916 u84 84),Z5296,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1704 65),Z7464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2647 116),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4024 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z5491 u120 120),Z971,Z971⟩,⟨Z1754,Z7526,Z1754,Z1754⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨⟨Z296,(R (R Z4738 u12 12) u76 76),Z296,Z296⟩,⟨Z1197,Z6884,Z1197,Z1197⟩,⟨Z1957,Z7772,Z1957,Z1957⟩,(R u121 Z3057 121)⟩,⟨⟨Z484,(R (R Z4831 u12 12) u76 76),Z484,Z484⟩,⟨Z1386,Z7055,Z1386,Z1386⟩,Z2166,Z3469⟩,⟨⟨Z774,Z5053,Z774,Z774⟩,⟨Z1584,Z7293,Z1584,Z1584⟩,(R u111 Z2451 111),Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4136 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,(R Z5635 u120 120),Z1064,Z1064⟩,⟨(R (R Z1790 u3 3) u43 43),Z7591,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2828⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z6905,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u71 Z2013 71),(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z599,(R (R Z4852 u12 12) u76 76),Z599,Z599⟩,⟨Z1407,Z7085,Z1407,Z1407⟩,(R u107 Z2225 107),Z3517⟩,⟨⟨(R u1 Z825 1),(R Z5111 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1612,Z7346,Z1612,Z1612⟩,(R u121 Z2538 121),Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4264,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1107 94),Z5732,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u4 Z1833 4),Z7636,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2873 u120 120)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4783 u12 12) u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6939,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2056,Z3352⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4885 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),Z7114,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u107 Z2269 107),Z3566⟩,⟨⟨Z882,(R Z5174 u84 84),Z882,Z882⟩,⟨(R u1 Z1666 1),Z7419,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2602 116),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4648,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5821,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1894,Z7698,Z1894,Z1894⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4805 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z6993,Z1355,Z1355⟩,(R u121 (R u107 Z2112 107) 121),Z3413⟩,⟨⟨(R u7 Z713 7),Z4930,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7208,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u111 Z2334 111),Z3635⟩,⟨⟨Z928,Z5320,Z928,Z928⟩,⟨Z1714,Z7482,Z1714,Z1714⟩,Z2652,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4036 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R Z5518 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1758,Z7547,Z1758,Z1758⟩,Z2757⟩,⟨⟨(R u7 Z306 7),(R (R Z4745 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1205,Z6888,Z1205,Z1205⟩,⟨(R (R Z1975 u110 110) u118 118),Z7814,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3071⟩,⟨⟨(R Z488 u76 76),(R (R Z4836 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1390,Z7063,Z1390,Z1390⟩,(R (R Z2185 u110 110) u122 122),Z3475⟩,⟨⟨Z798,(R Z5061 u84 84),Z798,Z798⟩,⟨Z1589,Z7300,Z1589,Z1589⟩,(R u64 Z2474 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4162 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,(R Z5647 u120 120),Z1074,Z1074⟩,⟨(R u107 Z1805 107),Z7598,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2842⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),Z6919,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u111 (R u71 Z2021 71) 111),(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z621,(R (R Z4861 u12 12) u76 76),Z621,Z621⟩,⟨Z1424,Z7090,Z1424,Z1424⟩,(R u111 (R u107 Z2232 107) 111),Z3524⟩,⟨⟨(R u65 Z845 65),(R Z5125 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 Z1633 94),Z7370,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u121 Z2547 121),Z3789⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4408,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1114,Z5773,Z1114,Z1114⟩,⟨(R u116 Z1847 116),Z7647,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2877⟩,⟨⟨(R u71 Z362 71),(R (R Z4787 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1316,Z6950,Z1316,Z1316⟩,Z2067,Z3359⟩,⟨⟨(R u94 Z681 94),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1487,Z7132,Z1487,Z1487⟩,(R u107 Z2274 107),Z3572⟩,⟨⟨Z899,(R (R Z5190 u84 84) u120 120),Z899,Z899⟩,⟨(R u65 Z1689 65),Z7440,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2635 u52 52),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4688,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5844 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1905,Z7714,Z1905,Z1905⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z427 65),(R (R Z4809 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1365,Z7000,Z1365,Z1365⟩,(R u121 (R u107 Z2121 107) 121),Z3424⟩,⟨⟨(R u71 Z733 71),Z4978,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,Z7223,Z1556,Z1556⟩,(R u111 (R u107 Z2428 107) 111),Z3645⟩,⟨⟨(R Z941 u3 3),(R Z5379 u120 120),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1729,Z7496,Z1729,Z1729⟩,Z2658,(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4044 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z992 u52 52),Z5570,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1762,Z7578,Z1762,Z1762⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4749 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),Z6892,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1984 7),Z7829,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R Z492 u76 76),(R (R Z4841 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1394,Z7072,Z1394,Z1394⟩,(R u111 (R u107 Z2216 107) 111),Z3500⟩,⟨⟨(R Z807 u76 76),(R (R Z5070 u84 84) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1600,Z7310,Z1600,Z1600⟩,Z2498,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4180 u84 84) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R Z5690 u120 120),Z1079,Z1079⟩,⟨Z1819,Z7608,Z1819,Z1819⟩,Z2851⟩,⟨⟨(R u71 Z333 71),(R (R Z4769 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z6924,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2031,Z3318⟩,⟨⟨Z647,(R (R (R Z4865 u12 12) u76 76) u120 120),Z647,Z647⟩,⟨(R (R Z1444 u76 76) u84 84),Z7097,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2242,Z3534⟩,⟨⟨(R u65 Z853 65),(R Z5134 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,Z7391,Z1638,Z1638⟩,Z2556,Z3818⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4448,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1129,(R Z5780 u120 120),Z1129,Z1129⟩,⟨Z1855,Z7663,Z1855,Z1855⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4794 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,Z6967,Z1328,Z1328⟩,(R Z2077 u120 120),Z3378⟩,⟨⟨Z689,(R (R (R Z4898 u12 12) u76 76) u120 120),Z689,Z689⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7148,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2282,Z3606⟩,⟨⟨(R Z912 u84 84),Z5245,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1698 65),Z7449,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2643 116),Z3881⟩⟩,⟨⟨⟨Z267,(R Z4724 u120 120),Z267,Z267⟩,⟨(R u71 Z1169 71),Z5852,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1923,Z7743,Z1923,Z1923⟩,(R u57 Z3029 57)⟩,⟨⟨Z436,(R (R Z4816 u12 12) u76 76),Z436,Z436⟩,⟨Z1373,Z7017,Z1373,Z1373⟩,(R u121 Z2128 121),Z3430⟩,⟨⟨(R u71 Z742 71),Z5038,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,Z7252,Z1566,Z1566⟩,(R u111 Z2435 111),Z3653⟩,⟨⟨Z956,Z5402,Z956,Z956⟩,⟨Z1740,Z7505,Z1740,Z1740⟩,(R u116 Z2695 116),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4018 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5424,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1749,Z7518,Z1749,Z1749⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨⟨Z293,(R (R Z4735 u12 12) u76 76),Z293,Z293⟩,⟨Z1182,(R Z5869 u120 120),Z1182,Z1182⟩,⟨Z1937,Z7755,Z1937,Z1937⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z464 u12 12),(R (R Z4826 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1381,Z7039,Z1381,Z1381⟩,(R (R Z2161 u46 46) u58 58),Z3447⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5048 u120 120),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1579,Z7273,Z1579,Z1579⟩,(R u111 Z2443 111),Z3690⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4122 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R Z5614 u120 120),Z1047,Z1047⟩,⟨(R (R Z1787 u3 3) u43 43),Z7588,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2825⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6897,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u71 Z2007 71),(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z4847 u12 12) u76 76),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1401,Z7082,Z1401,Z1401⟩,(R u111 (R u107 Z2222 107) 111),Z3508⟩,⟨⟨(R u1 Z814 1),(R Z5096 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1605,Z7328,Z1605,Z1605⟩,(R u57 Z2518 57),Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4244 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5704,Z1103,Z1103⟩,⟨(R u4 Z1827 4),Z7626,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2866⟩,⟨⟨(R u7 Z338 7),(R (R Z4778 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,Z6933,Z1288,Z1288⟩,Z2052,Z3328⟩,⟨⟨Z654,(R (R Z4882 u12 12) u76 76),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),Z7103,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2264 u12 12) u43 43),Z3551⟩,⟨⟨Z875,(R (R Z5154 u84 84) u120 120),Z875,Z875⟩,⟨(R Z1657 u128 128),Z7413,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3830⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z4584,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R u7 Z1141 7),(R Z5787 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1871,Z7692,Z1871,Z1871⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z392 1),(R (R Z4800 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,Z6983,Z1347,Z1347⟩,(R Z2082 u120 120),Z3388⟩,⟨⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨(R u126 (R u94 Z1542 94) 126),Z7176,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3620⟩,⟨⟨Z917,Z5302,Z917,Z917⟩,⟨Z1706,Z7468,Z1706,Z1706⟩,(R u116 Z2648 116),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4026 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z5492,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1755,Z7527,Z1755,Z1755⟩,Z2719⟩,⟨⟨Z297,(R (R Z4739 u12 12) u76 76),Z297,Z297⟩,⟨Z1200,Z6885,Z1200,Z1200⟩,⟨Z1963,Z7778,Z1963,Z1963⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z485,(R (R Z4832 u12 12) u76 76),Z485,Z485⟩,⟨Z1387,Z7058,Z1387,Z1387⟩,Z2171,Z3470⟩,⟨⟨(R Z779 u12 12),(R Z5055 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1585,Z7294,Z1585,Z1585⟩,Z2454,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4138 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,Z5636,Z1070,Z1070⟩,⟨(R (R Z1791 u3 3) u43 43),Z7592,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2830⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z6910,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u71 Z2016 71),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z609,(R (R (R Z4856 u12 12) u76 76) u120 120),Z609,Z609⟩,⟨Z1409,Z7086,Z1409,Z1409⟩,(R u111 (R u107 Z2226 107) 111),Z3519⟩,⟨⟨(R u1 Z827 1),(R Z5114 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1614,Z7349,Z1614,Z1614⟩,(R u121 Z2541 121),Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4304 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5735 u120 120),Z1108,Z1108⟩,⟨(R u4 Z1836 4),Z7639,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z342 7),(R (R Z4784 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1312 u58 58),Z6941,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2057,Z3353⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4886 u12 12) u76 76) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1481 94),Z7124,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u107 Z2270 107),Z3568⟩,⟨⟨Z887,(R (R Z5175 u84 84) u120 120),Z887,Z887⟩,⟨(R u1 Z1672 1),Z7427,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2611 u118 118) u122 122),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4652,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5839,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1895,Z7705,Z1895,Z1895⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4806 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z6994,Z1358,Z1358⟩,(R u121 Z2115 121),Z3415⟩,⟨⟨(R u7 Z716 7),(R Z4934 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1547 94),Z7211,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u111 Z2336 111),Z3641⟩,⟨⟨Z935,Z5339,Z935,Z935⟩,⟨Z1723,Z7490,Z1723,Z1723⟩,Z2655,(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z4038 u12 12) u76 76) u120 120),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z982 4),(R Z5548 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1759,Z7548,Z1759,Z1759⟩,Z2758⟩,⟨⟨(R u7 Z308 7),(R (R Z4746 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1207,Z6889,Z1207,Z1207⟩,⟨(R (R Z1976 u110 110) u118 118),Z7819,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u64 Z3090 64)⟩,⟨⟨(R Z489 u76 76),(R (R Z4837 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1391,Z7064,Z1391,Z1391⟩,(R Z2186 u122 122),Z3489⟩,⟨⟨Z804,(R Z5063 u84 84),Z804,Z804⟩,⟨Z1590,Z7302,Z1590,Z1590⟩,(R u111 Z2485 111),Z3725⟩⟩,⟨⟨⟨Z35,(R Z4172 u84 84),Z35,Z35⟩,⟨Z1075,(R Z5650 u120 120),Z1075,Z1075⟩,⟨(R u107 Z1808 107),Z7601,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2848⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),Z6920,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u71 Z2022 71),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z625,(R (R Z4862 u12 12) u76 76),Z625,Z625⟩,⟨Z1427,Z7091,Z1427,Z1427⟩,(R u111 (R u107 Z2233 107) 111),Z3527⟩,⟨⟨(R u65 Z847 65),(R Z5127 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u94 Z1634 94),Z7373,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2548 121),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1116 94),(R Z5776 u120 120),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1849,Z7651,Z1849,Z1849⟩,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4791 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,Z6955,Z1317,Z1317⟩,Z2069,Z3372⟩,⟨⟨Z683,(R (R Z4892 u12 12) u76 76),Z683,Z683⟩,⟨Z1490,Z7133,Z1490,Z1490⟩,(R u107 Z2276 107),Z3589⟩,⟨⟨Z909,(R (R Z5191 u84 84) u120 120),Z909,Z909⟩,⟨(R u65 Z1692 65),Z7445,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2637 u52 52),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4692,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5847 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1919,Z7723,Z1919,Z1919⟩,Z3018⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z7001,Z1369,Z1369⟩,(R u121 (R u107 Z2123 107) 121),Z3425⟩,⟨⟨(R u71 Z736 71),(R Z4988 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1557,Z7241,Z1557,Z1557⟩,(R u111 Z2430 111),Z3647⟩,⟨⟨(R Z942 u3 3),Z5397,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1734,Z7497,Z1734,Z1734⟩,Z2659,(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4046 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5578 u120 120),Z1023,Z1023⟩,⟨Z1763,Z7581,Z1763,Z1763⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4750 u12 12) u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6893,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u7 Z1987 7),Z3211⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4842 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1395,Z7074,Z1395,Z1395⟩,(R u107 Z2217 107),Z3501⟩,⟨⟨Z808,(R Z5071 u84 84),Z808,Z808⟩,⟨Z1601,Z7313,Z1601,Z1601⟩,(R (R Z2506 u110 110) u128 128),Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4192,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z5691,Z1082,Z1082⟩,⟨Z1820,Z7612,Z1820,Z1820⟩,Z2862⟩,⟨⟨Z334,(R (R Z4771 u12 12) u76 76),Z334,Z334⟩,⟨(R u121 Z1277 121),Z6925,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2041,Z3319⟩,⟨⟨Z649,(R (R Z4866 u12 12) u76 76),Z649,Z649⟩,⟨(R (R Z1445 u76 76) u84 84),Z7098,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2253,Z3545⟩,⟨⟨(R u65 Z854 65),(R (R Z5135 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z7398,Z1640,Z1640⟩,Z2560,Z3821⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z4464,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R u7 Z1132 7),Z5782,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1856 116),Z7681,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4795 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1331 94),Z6972,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2078,Z3382⟩,⟨⟨(R u94 Z690 94),(R (R Z4899 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7153,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2285,Z3609⟩,⟨⟨(R Z913 u84 84),(R Z5274 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1700 65),Z7454,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2644 116),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4728 u120 120),Z268,Z268⟩,⟨(R u71 Z1171 71),(R Z5861 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1924,Z7744,Z1924,Z1924⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,(R (R Z4819 u12 12) u76 76),Z440,Z440⟩,⟨Z1375,Z7018,Z1375,Z1375⟩,Z2136,Z3441⟩,⟨⟨(R u71 Z745 71),(R Z5039 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,Z7253,Z1574,Z1574⟩,(R u111 Z2437 111),Z3661⟩,⟨⟨Z958,Z5407,Z958,Z958⟩,⟨Z1741,Z7508,Z1741,Z1741⟩,(R u116 Z2700 116),(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4020 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5428 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1750,Z7523,Z1750,Z1750⟩,(R u116 (R Z2716 u84 84) 116)⟩,⟨⟨Z294,(R (R Z4736 u12 12) u76 76),Z294,Z294⟩,⟨Z1193,Z5871,Z1193,Z1193⟩,⟨Z1951,Z7759,Z1951,Z1951⟩,(R u121 Z3055 121)⟩,⟨⟨Z473,(R (R Z4828 u12 12) u76 76),Z473,Z473⟩,⟨Z1384,Z7048,Z1384,Z1384⟩,(R (R Z2162 u46 46) u58 58),Z3454⟩,⟨⟨Z758,Z5050,Z758,Z758⟩,⟨Z1580,Z7274,Z1580,Z1580⟩,(R u111 (R u107 Z2444 107) 111),Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,Z5632,Z1049,Z1049⟩,⟨(R Z1788 u3 3),Z7589,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2826⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z6900,Z1235,Z1235⟩,(R u71 Z2010 71),(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u107 Z535 107),(R (R Z4848 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1403,Z7083,Z1403,Z1403⟩,(R u107 Z2223 107),Z3512⟩,⟨⟨(R u1 Z817 1),(R Z5098 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z7333,Z1606,Z1606⟩,(R u57 Z2522 57),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1104 94),Z5707,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1829,Z7633,Z1829,Z1829⟩,Z2869⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1302,Z6936,Z1302,Z1302⟩,Z2053,Z3341⟩,⟨⟨Z657,(R (R Z4883 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),Z7107,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2266 u12 12) u43 43),Z3563⟩,⟨⟨Z877,(R Z5172 u84 84),Z877,Z877⟩,⟨Z1659,Z7416,Z1659,Z1659⟩,(R u116 Z2589 116),Z3833⟩⟩,⟨⟨⟨Z194,(R Z4640 u120 120),Z194,Z194⟩,⟨(R u7 Z1143 7),Z5788,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1879,Z7693,Z1879,Z1879⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4801 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z6985,Z1349,Z1349⟩,Z2083,Z3390⟩,⟨⟨(R u7 Z707 7),(R Z4914 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7181,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3632⟩,⟨⟨Z924,(R Z5310 u120 120),Z924,Z924⟩,⟨Z1712,Z7469,Z1712,Z1712⟩,(R u116 Z2649 116),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4028 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z975,(R Z5507 u120 120),Z975,Z975⟩,⟨Z1756,Z7532,Z1756,Z1756⟩,Z2735⟩,⟨⟨Z298,(R (R Z4743 u12 12) u76 76),Z298,Z298⟩,⟨Z1201,Z6886,Z1201,Z1201⟩,⟨(R (R Z1971 u110 110) u118 118),Z7798,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨Z486,(R (R Z4833 u12 12) u76 76),Z486,Z486⟩,⟨Z1388,Z7060,Z1388,Z1388⟩,Z2177,Z3471⟩,⟨⟨(R Z780 u12 12),(R Z5059 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1586,Z7297,Z1586,Z1586⟩,Z2472,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,Z5637,Z1072,Z1072⟩,⟨(R u107 Z1796 107),Z7593,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2831⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1253 57),Z6913,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u111 (R u71 Z2018 71) 111),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z615,(R (R Z4857 u12 12) u76 76),Z615,Z615⟩,⟨Z1412,Z7088,Z1412,Z1412⟩,(R u111 (R u107 Z2228 107) 111),Z3521⟩,⟨⟨(R u65 Z840 65),(R Z5115 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1616 64),Z7357,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u121 Z2542 121),Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4312,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1110 94),(R Z5771 u120 120),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z1839 u52 52),Z7644,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2875 u120 120)⟩,⟨⟨(R u7 Z343 7),(R (R Z4785 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6942,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2058,Z3355⟩,⟨⟨Z679,(R (R Z4887 u12 12) u76 76),Z679,Z679⟩,⟨Z1484,Z7129,Z1484,Z1484⟩,(R u107 Z2271 107),Z3569⟩,⟨⟨Z888,(R Z5176 u84 84),Z888,Z888⟩,⟨(R u1 Z1674 1),Z7434,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2613,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4664 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5840 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1897,Z7708,Z1897,Z1897⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4807 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z6996,Z1359,Z1359⟩,(R u121 Z2117 121),Z3420⟩,⟨⟨(R u7 Z719 7),Z4936,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z7217,Z1553,Z1553⟩,Z2339,Z3642⟩,⟨⟨(R Z938 u3 3),Z5345,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1724,Z7491,Z1724,Z1724⟩,Z2656,(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z984 4),Z5550,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1760,Z7567,Z1760,Z1760⟩,Z2761⟩,⟨⟨(R u7 Z314 7),(R (R Z4747 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,Z6890,Z1210,Z1210⟩,⟨Z1977,Z7823,Z1977,Z1977⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R Z490 u76 76),(R (R Z4838 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1392,Z7068,Z1392,Z1392⟩,(R (R Z2187 u110 110) u122 122),Z3495⟩,⟨⟨(R Z805 u76 76),(R Z5066 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1591,Z7303,Z1591,Z1591⟩,(R u111 Z2487 111),Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4176 u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R Z5651 u120 120),Z1076,Z1076⟩,⟨Z1814,Z7605,Z1814,Z1814⟩,Z2849⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),Z6922,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u111 (R u71 Z2023 71) 111),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z644,(R (R Z4863 u12 12) u76 76),Z644,Z644⟩,⟨Z1433,Z7095,Z1433,Z1433⟩,(R u111 (R u107 Z2234 107) 111),Z3530⟩,⟨⟨(R u65 Z849 65),(R Z5128 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u94 Z1635 94),Z7377,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u121 Z2550 121),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4423,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1119 94),Z5778,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u116 Z1850 116),Z7659,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2888⟩,⟨⟨(R u71 Z364 71),(R (R Z4792 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1325 94),Z6961,(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z2071,Z3373⟩,⟨⟨(R u94 Z684 94),(R (R Z4893 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1499 u125 125),Z7145,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2279,Z3593⟩,⟨⟨Z910,Z5201,Z910,Z910⟩,⟨(R u65 Z1694 65),Z7446,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2640 116),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4712 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5850 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1920,Z7726,Z1920,Z1920⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4811 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z7002,Z1370,Z1370⟩,(R u121 (R u107 Z2125 107) 121),Z3427⟩,⟨⟨(R u71 Z739 71),(R Z5018 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,Z7244,Z1558,Z1558⟩,(R u111 (R u107 Z2433 107) 111),Z3649⟩,⟨⟨(R Z943 u3 3),(R Z5400 u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1735,Z7502,Z1735,Z1735⟩,Z2665,(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4048 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5584 u120 120),Z1032,Z1032⟩,⟨Z1764,Z7582,Z1764,Z1764⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6894,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u7 Z1990 7),(R u111 Z3254 111)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R (R Z4843 u12 12) u76 76),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1396,Z7075,Z1396,Z1396⟩,(R u107 Z2219 107),Z3503⟩,⟨⟨(R Z809 u76 76),(R Z5072 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1602,Z7320,Z1602,Z1602⟩,Z2507,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4202,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5692,Z1088,Z1088⟩,⟨(R u4 Z1822 4),Z7613,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2863⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1279 121),Z6927,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2042,Z3321⟩,⟨⟨Z651,(R (R Z4867 u12 12) u76 76),Z651,Z651⟩,⟨Z1447,Z7099,Z1447,Z1447⟩,Z2254,Z3546⟩,⟨⟨(R u65 Z856 65),(R Z5138 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u94 Z1643 94),Z7400,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3823⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z4544 u120 120),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u7 Z1135 7),(R Z5783 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u116 Z1858 116),Z7689,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4796 u12 12) u76 76) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1338 u122 122),Z6973,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2079 u120 120),Z3384⟩,⟨⟨(R u94 Z692 94),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7154,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R Z2294 u76 76),Z3610⟩,⟨⟨(R Z914 u84 84),Z5292,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1701 65),Z7461,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2645 116),(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z269,Z4732,Z269,Z269⟩,⟨(R u71 Z1172 71),Z5864,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1925,Z7749,Z1925,Z1925⟩,(R u121 Z3045 121)⟩,⟨⟨Z459,(R (R Z4821 u12 12) u76 76),Z459,Z459⟩,⟨Z1376,Z7023,Z1376,Z1376⟩,Z2151,Z3443⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5044 u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1576,Z7258,Z1576,Z1576⟩,(R u111 (R u107 Z2439 107) 111),Z3663⟩,⟨⟨Z961,(R Z5415 u120 120),Z961,Z961⟩,⟨Z1743,Z7512,Z1743,Z1743⟩,(R u116 Z2706 116),(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27895 ok27895)
