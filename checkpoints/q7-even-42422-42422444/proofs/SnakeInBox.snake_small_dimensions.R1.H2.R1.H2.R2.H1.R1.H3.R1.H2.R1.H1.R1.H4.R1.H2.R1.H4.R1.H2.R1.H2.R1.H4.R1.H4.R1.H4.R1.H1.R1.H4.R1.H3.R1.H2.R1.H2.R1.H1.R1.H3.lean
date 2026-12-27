import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s24644 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 125354795368476) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040468655) (lf 8265123246295321624660) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 7674755343157132083220) (lf 14295916691) (lf 14295916691)) (lf 8121147497)) (node (node (lf 106505) (lf 128657088397396) (lf 106505) (lf 106505)) (node (lf 1515703) (lf 6493884492663606050824) (lf 1515703) (lf 1515703)) (node (lf 14832804045) (lf 1071967769371164704) (lf 14832804045) (lf 14832804045)) (lf 3506477)) (node (node (lf 8043618171440365453450) (lf 8265096202707324796972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 7453277314084833198088) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 8191291226307494019142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457383)) (node (node (lf 15503646887) (lf 963872580610621498) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 936825693675978764) (lf 129207314768067) (lf 129207314768067)) (lf 15906726117) (lf 1008900883859898412))) (node (node (node (lf 7158066364012550996100) (lf 100067638165556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 1035945569556414550) (lf 12282405043) (lf 12282405043)) (node (lf 14832803989) (lf 738675003700281370) (lf 14832803989) (lf 14832803989)) (lf 16577716415)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 7305577260705321746440) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099727) (lf 7674728331454972461094) (lf 122610245099727) (lf 122610245099727)) (lf 3244351)) (node (node (lf 990895282651873420) (lf 819754095744565300) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377247941) (lf 8560172030501967134728) (lf 125908377247941) (lf 125908377247941)) (lf 131407277777063) (lf 3408249)) (node (node (lf 15637717129) (lf 954875276826345544) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323595) (lf 7453340366678639755276) (lf 130306155323595) (lf 130306155323595)) (lf 7584211049) (lf 119856096297032))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 1053967664647323748) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 7453250302382673575962) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 117110136283269) (lf 8264961085922410414108) (lf 117110136283269) (lf 117110136283269)) (node (lf 21341134902) (lf 7674539163777948139528) (lf 21341134902) (lf 21341134902)) (node (lf 1859683) (lf 7453367408067613327408) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 12013838499) (lf 9150566944242804670516) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 6124985642184786214924) (lf 127007486173379) (lf 127007486173379)) (lf 66527500755045) (lf 1105992)) (node (node (lf 8633859947400709554314) (lf 981902372551442504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 7305604288900155785236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007267) (lf 1026937272601968724))) (node (node (node (lf 112711552966797) (lf 15033172040) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091735) (lf 1103492969715548186) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 891809487940616224) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473693)) (node (node (lf 1269787) (lf 1008892085954936860) (lf 1269787) (lf 1269787)) (node (lf 12819341497) (lf 7674584199774221926408) (lf 12819341497) (lf 12819341497)) (node (lf 57731139264581) (lf 8560226100085774745656) (lf 57731139264581) (lf 57731139264581)) (lf 3473755)) (node (node (lf 11611185285) (lf 918834387058524214) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 693631310576697356) (lf 57729796874249) (lf 57729796874249)) (lf 1630363545429098570) (lf 1138800)) (node (node (lf 130303739125901) (lf 1117018059967332424) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 7453250299084138692628) (lf 62128917192777) (lf 62128917192777)) (lf 8121147479) (lf 123154631360608)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 9150593983432754987092) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8191048005539336503318) (lf 14698569923) (lf 14698569923)) (lf 16712130745)) (node (node (lf 401417) (lf 123159664394326) (lf 401417) (lf 401417)) (node (lf 16711622837) (lf 7453115184498247565320) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 8560081973902582349860) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 18143888236557) (lf 981879284283686956) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 7231952413996934955016) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3506539)) (node (node (lf 11208532105) (lf 1035930175722291258) (lf 11208532105) (lf 11208532105)) (node (lf 8634058123378647646346) (lf 7231871351402665394188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906676909) (lf 1116987274916986924))) (node (node (node (lf 1409392645) (lf 117659824472116) (lf 1409392645) (lf 1409392645)) (node (lf 12550856883) (lf 1026940569324912730) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 828746997589868570) (lf 1761367) (lf 1761367)) (lf 16510599358)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (node (lf 1548475) (lf 8559955857719852957704) (lf 1548475) (lf 1548475)) (node (lf 14967070879) (lf 8560081977201117233194) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 12819095707) (lf 954862082686779444) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839618) (lf 8560181037701221892104) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 135805726941383) (lf 3539321)) (node (node (lf 828759099600830600) (lf 1035940071326974024) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871693) (lf 7674737324360576057356) (lf 130305886871693) (lf 130305886871693)) (lf 7584210993) (lf 9329049672))) (node (node (node (lf 1630343) (lf 12482838586) (lf 1630343) (lf 1630343)) (node (lf 101716973625493) (lf 1117021358502314090) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 8191183115727181119514) (lf 16711868629) (lf 16711868629)) (lf 3195157)) (node (node (lf 954862087049461892) (lf 918820090991411228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 792708304429383688) (lf 12819325087) (lf 12819325087)) (node (lf 6913024067) (lf 8560181059691454447664) (lf 6913024067) (lf 6913024067)) (lf 3490125)) (node (node (lf 15235080355) (lf 1035926877858742324) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 7010429357724455305228) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66527500755017) (lf 14362402902)) (node (node (lf 1417261) (lf 1035947767908483144) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 765693303332274196) (lf 16040730831) (lf 16040730831)) (lf 2023635) (lf 1008923973604081750))) (node (node (node (lf 918828892453707914) (lf 917576) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010591510958326464662) (lf 134705744511008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867210) (lf 909828284765110304) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227941)) (node (node (lf 1270064576834265106) (lf 1053928082228723740) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 104466222612656) (lf 7231871349203642138632) (lf 104466222612656) (lf 104466222612656)) (node (lf 1603338648727339044) (lf 7674737351848366751806) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3318163)) (node (node (lf 15369281669) (lf 8265105215404137693238) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 6789095450437302304780) (lf 58829979623499) (lf 58829979623499)) (lf 131407546245323) (lf 963856091493089308)) (node (node (lf 130304007577741) (lf 128650377510984) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751244) (lf 7674638249566820237332) (lf 123159329751244) (lf 123159329751244)) (lf 7986667575) (lf 1117018061242564708)))) (node (node (node (node (lf 1335431) (lf 112161729380396) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 1117009263874408532) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 7453250300183650320406) (lf 186922681647172) (lf 186922681647172)) (lf 2007261)) (node (node (lf 663601) (lf 14362214486) (lf 663601) (lf 663601)) (node (lf 34638576050203) (lf 5682263782215928414216) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 7674728330355460833316) (lf 123710025195735) (lf 123710025195735)) (lf 3277113)) (node (node (lf 1279038238836817932) (lf 8486529189186280128556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 8191183105831576469512) (lf 46734412161093) (lf 46734412161093)) (lf 65428391780423) (lf 3482023)) (node (node (lf 15637815463) (lf 918836586081779770) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921869) (lf 7674611223571009454092) (lf 44535388921869) (lf 44535388921869)) (lf 62129856929895) (lf 100064618741814))) (node (node (node (lf 10000343173) (lf 128654940913716) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 9150612004428334268512) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 1044919782924877850) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 991329)) (node (node (lf 46732801187861) (lf 15435956326) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548469) (lf 6789077433839769534472) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 8560118005998136262698) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 14966841503) (lf 1116991671688036404) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 8191291192222633558024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266394310) (lf 3383707)) (node (node (lf 1044936280432230536) (lf 963886874261880904) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 130306155323533) (lf 6789077440436839301140) (lf 130306155323533) (lf 130306155323533)) (lf 974947) (lf 963882479772155980))) (node (node (node (lf 1269899) (lf 125356808634426) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424645268) (lf 1103490769484300296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034138836) (lf 7674737332057157451802) (lf 15034138836) (lf 15034138836)) (lf 3277079)) (node (node (lf 152835740327954) (lf 1026906483658915868) (lf 152835740327954) (lf 152835740327954)) (node (lf 1564847) (lf 909801896485847048) (lf 1564847) (lf 1564847)) (node (lf 15369789603) (lf 7305793459875714990136) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 55528894341157) (lf 8264979114614571089974) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 7674512144379207122956) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642313) (lf 15033491552)) (node (node (lf 26941055082509) (lf 1026943867054456904) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 909808493555613716) (lf 14966972615) (lf 14966972615)) (lf 1728691) (lf 1117010364392734806))) (node (node (node (lf 1695883) (lf 125358016593996) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 1103509465611436106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 909834881834975264) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711)) (node (node (lf 102814874558611) (lf 954857684640268332) (lf 102814874558611) (lf 102814874558611)) (node (lf 12617973936) (lf 8560036922513145774088) (lf 12617973936) (lf 12617973936)) (node (lf 128108474425541) (lf 7674755369545411149892) (lf 128108474425541) (lf 128108474425541)) (lf 3391845)) (node (node (lf 161631833481250) (lf 1008906379606097974) (lf 161631833481250) (lf 161631833481250)) (node (lf 120410416455883) (lf 8559982881516640485388) (lf 120410416455883) (lf 120410416455883)) (lf 131407411962027) (lf 1116978478823964700)) (node (node (lf 8707709976289488486564) (lf 963882477960216652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 7674674278363839266836) (lf 5839167571) (lf 5839167571)) (lf 16712130743) (lf 1117021359777448042)))) (node (node (node (node (lf 1597579) (lf 125355869110316) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 1008923971792142422) (lf 3691421747) (lf 3691421747)) (node (lf 186922681532436) (lf 7674728322658879438870) (lf 186922681532436) (lf 186922681532436)) (lf 1810621)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 6493920521460625080328) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 8560226089090658467876) (lf 123710025162959) (lf 123710025162959)) (lf 3440955)) (node (node (lf 121506572181645) (lf 1053936878321745964) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021381) (lf 7305793433487435923464) (lf 55531042021381) (lf 55531042021381)) (lf 108203214755541699262988326) (lf 3506547)) (node (node (lf 11879620745) (lf 1008908578629353530) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104460) (lf 7231952416195958210572) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16040943791) (lf 1116994971498381370))) (node (node (node (lf 11074117765) (lf 112162400469046) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869924) (lf 9150639026026098540640) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967038103) (lf 8191102050933888303130) (lf 14967038103) (lf 14967038103)) (lf 3227907)) (node (node (lf 117110136283283) (lf 16643981424) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058205) (lf 7674521149379438624776) (lf 12685058205) (lf 12685058205)) (node (lf 15101321437) (lf 8560181056392919564330) (lf 15101321437) (lf 15101321437)) (lf 3490121)) (node (node (lf 2885984291) (lf 8265105214304626065460) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 5534689831825006821388) (lf 56630687899719) (lf 56630687899719)) (lf 9076870068535266164902) (lf 12080701492)) (node (node (lf 1342130966025822242) (lf 1035944469373550664) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8117504253868195217548) (lf 6125012668180596998164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 811059) (lf 1117004867103031372))) (node (node (node (lf 5167620109) (lf 13690830920) (lf 5167620109) (lf 5167620109)) (node (lf 34638441930775) (lf 1103466581033435156) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 909818389160312864) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 819742003734659206) (lf 918820093407363100) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325103) (lf 6272631650169745866760) (lf 12819325103) (lf 12819325103)) (node (lf 15772442819) (lf 8191246182614638837816) (lf 15772442819) (lf 15772442819)) (lf 3408215)) (node (node (lf 15369281699) (lf 954863182198407222) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 5682272791614206427148) (lf 57729259986953) (lf 57729259986953)) (lf 16712016101) (lf 15436144742)) (node (node (lf 97318390292645) (lf 1117015860944044104) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 6493992585651732906004) (lf 1712209) (lf 1712209)) (lf 2007253) (lf 1117012563684425818))) (node (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (node (lf 1405189058262908980) (lf 5534653800828964536328) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14832853149) (lf 909835981346619424) (lf 14832853149) (lf 14832853149)) (lf 3244331)) (node (node (lf 120409073868947) (lf 94565516771372) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 7674611221371986198536) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 8560289157077627813956) (lf 130307766132901) (lf 130307766132901)) (lf 3539301)) (node (node (lf 12282290339) (lf 1053942375879884854) (lf 12282290339) (lf 12282290339)) (node (lf 129207314784459) (lf 855760899175350284) (lf 129207314784459) (lf 129207314784459)) (lf 1071986469458690218) (lf 954857688062918700)) (node (node (lf 8707709976289488437388) (lf 1035940071998275660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 7674728321559367811092) (lf 6107586627) (lf 6107586627)) (lf 16577781975) (lf 10469572636))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 981901274516242516) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 8560226080294565445652) (lf 14698602707) (lf 14698602707)) (lf 8121032761)) (node (node (lf 270349) (lf 14227996756) (lf 270349) (lf 270349)) (node (lf 16711622839) (lf 6789032397843495747592) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 1044949469739221024) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 8043618172539877081226) (lf 954857686519414828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 7674638242969750470664) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 8560226107782356140102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391851)) (node (node (lf 8486322024707295297670) (lf 981886979388538938) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1044912086343483404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906726093) (lf 1026915282100977708))) (node (node (node (lf 1089541) (lf 12080185396) (lf 1089541) (lf 1089541)) (node (lf 12550840499) (lf 1117010363386036310) (lf 12550840499) (lf 12550840499)) (node (lf 14295802005) (lf 747682203089240090) (lf 14295802005) (lf 14295802005)) (lf 16040845503)) (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 7453151213295266594824) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070935) (lf 8560172046994641551398) (lf 14967070935) (lf 14967070935)) (lf 3277119)) (node (node (lf 8117414155484147122316) (lf 9150404814656219037748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111747289221) (lf 7453376393276635529224) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 3449251)) (node (node (lf 12416589961) (lf 981896874993221704) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082829) (lf 7305793435686459179020) (lf 114912724082829) (lf 114912724082829)) (lf 62129856913489) (lf 123154631229512))) (node (node (node (lf 1122439) (lf 128655075131446) (lf 1122439) (lf 1122439)) (node (lf 99517816152213) (lf 9150639028225121796196) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 8560054946807259938842) (lf 122609976533143) (lf 122609976533143)) (lf 3383707)) (node (node (lf 810733704834072708) (lf 8486322014807327686684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 174826577150006) (lf 8559982879317617229832) (lf 174826577150006) (lf 174826577150006)) (node (lf 6913040483) (lf 7674728336952530599984) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 15235063971) (lf 1008905280094470196) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 6272559594774731063308) (lf 127008023044291) (lf 127008023044291)) (lf 57731273498697) (lf 13691314252)) (node (node (lf 8633913991695816810634) (lf 117655261069384) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 7453178241490100633620) (lf 14027448523) (lf 14027448523)) (lf 2007251) (lf 1053958870366240852))) (node (node (node (lf 774704907278172292) (lf 15301640264) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015642742935) (lf 1103509462390210586) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 909823886718533664) (lf 122610245066955) (lf 122610245066955)) (lf 3490077)) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819341489) (lf 8560027915313891016712) (lf 12819341489) (lf 12819341489)) (node (lf 55531981545509) (lf 7453367415764194721854) (lf 55531981545509) (lf 55531981545509)) (lf 3490139)) (node (node (lf 15369347237) (lf 8265096208204882935862) (lf 15369347237) (lf 15369347237)) (node (lf 12101532530700077023300) (lf 6051225687487578062860) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1630363545429098538) (lf 16644104312)) (node (node (lf 97318390243469) (lf 1053968763756265544) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 7674611227969055965204) (lf 123709085573325) (lf 123709085573325)) (lf 8121147447) (lf 1117015862219309152)))) (node (node (node (node (lf 1597573) (lf 98967589650476) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 1026937270790029396) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 882787994900365334) (lf 14698569875) (lf 14698569875)) (lf 16712016057)) (node (node (lf 663561) (lf 125358687682646) (lf 663561) (lf 663561)) (node (lf 2039993) (lf 7674476113383164837896) (lf 2039993) (lf 2039993)) (node (lf 53332690034775) (lf 7453313358275015016484) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 15944730714125) (lf 8486511174787770613804) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 7305739390291907379208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616135) (lf 3285391)) (node (node (lf 15637733541) (lf 1053944574500208698) (lf 15637733541) (lf 15637733541)) (node (lf 8634058124478159274122) (lf 7453232280287582666764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15906480301) (lf 963869285364187188))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 1053962167089184858) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 891797393312579610) (lf 52232641372183) (lf 52232641372183)) (lf 15973728446)) (node (node (lf 14161240211) (lf 15301738596) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 5682272789415183171592) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 7305739408983605051434) (lf 14967038159) (lf 14967038159)) (lf 3227975)) (node (node (lf 14966579355) (lf 1008905279020531764) (lf 14966579355) (lf 14966579355)) (node (lf 954875284410613892) (lf 7674755336560062316552) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805726941351) (lf 3187075)) (node (node (lf 1044936280432230564) (lf 1053954470104891464) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 130306155323589) (lf 8560181039900245147660) (lf 130306155323589) (lf 130306155323589)) (lf 7584161873) (lf 136348770959432))) (node (node (node (lf 145140366778372) (lf 116560715481146) (lf 145140366778372) (lf 145140366778372)) (node (lf 9002857885867424759972) (lf 1103463281693196296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950551) (lf 8560117997202043240474) (lf 16711950551) (lf 16711950551)) (lf 3277077)) (node (node (lf 7822230220957683957892) (lf 954848888547246108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564859) (lf 828737101985218568) (lf 1564859) (lf 1564859)) (node (lf 15504023779) (lf 8560226095687728234544) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 12013887651) (lf 1053941276368257076) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442438) (lf 7231790286609372577804) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 66528037642341) (lf 14362435670)) (node (node (lf 26941055131685) (lf 1053962166686400584) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 828743699054985236) (lf 13893198023) (lf 13893198023)) (lf 2023603) (lf 1026938371845161046))) (node (node (node (lf 7527046286980775231620) (lf 16643981384) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 1103492970789290026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867162) (lf 936849882931986464) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407)) (node (node (lf 87421711769747) (lf 810742498443296812) (lf 87421711769747) (lf 87421711769747)) (node (lf 12752224440) (lf 7305658325498614562824) (lf 12752224440) (lf 12752224440)) (node (lf 1603336999258325028) (lf 7674755366246876266558) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342687)) (node (node (lf 125906229436549) (lf 8486466144289054965814) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486237360156401730) (lf 7305604284502109274124) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 131407546245291) (lf 1008892087766876188)) (node (node (lf 103915460010125) (lf 1117021358502264904) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097870) (lf 8560081965106489327636) (lf 15034097870) (lf 15034097870)) (lf 2040055) (lf 1117019160485757030)))) (node (node (node (node (lf 1597575) (lf 116559775957036) (lf 1597575) (lf 1597575)) (node (lf 1450159) (lf 8265123247394833252438) (lf 1450159) (lf 1450159)) (node (lf 186922681647124) (lf 7674611229068567592982) (lf 186922681647124) (lf 186922681647124)) (lf 2007229)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 666607513789169672) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195727) (lf 8560172045895129923620) (lf 123710025195727) (lf 123710025195727)) (lf 3309881)) (node (node (lf 1279039888305586188) (lf 8634103141776224976940) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530505183301) (lf 8560117987306438590472) (lf 55530505183301) (lf 55530505183301)) (lf 61029808136231) (lf 3359091)) (node (node (lf 12416508041) (lf 954865383100809274) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 8560054939110678544396) (lf 42336231399437) (lf 42336231399437)) (lf 201218077835366) (lf 100064887177270))) (node (node (node (lf 11074084997) (lf 12080513076) (lf 11074084997) (lf 11074084997)) (node (lf 6863008549520194945170) (lf 1035951067114553440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967038163) (lf 7453223280784909303834) (lf 14967038163) (lf 14967038163)) (lf 925793)) (node (node (lf 10182836931262867980292) (lf 136354877866086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548461) (lf 7231799291609604079624) (lf 1548461) (lf 1548461)) (node (lf 6510338129) (lf 7674728333653995716650) (lf 6510338129) (lf 6510338129)) (lf 3408201)) (node (node (lf 6509830173) (lf 918833287546896436) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276964839556) (lf 8560226073697495678984) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266394278) (lf 10470121500)) (node (node (lf 1044936280432214152) (lf 981901273039798344) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 121509793800333) (lf 7674521155976508391444) (lf 121509793800333) (lf 121509793800333)) (lf 974931) (lf 981896878281670732))) (node (node (node (lf 1400971) (lf 126456320278586) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 1103492968507588616) (lf 1499191) (lf 1499191)) (node (lf 16644751572) (lf 7674755346455666966554) (lf 16644751572) (lf 16644751572)) (lf 3293463)) (node (node (lf 152837887811602) (lf 1035913683047874588) (lf 152837887811602) (lf 152837887811602)) (node (lf 1564831) (lf 936823494652723208) (lf 1564831) (lf 1564831)) (node (lf 15772475619) (lf 7453367412465659838520) (lf 15772475619) (lf 15772475619)) (lf 3490133)) (node (node (lf 10773132750418740527108) (lf 8412553067204515938358) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 8191020978444014092300) (lf 40136939708425) (lf 40136939708425)) (lf 136904835916005) (lf 15033524320)) (node (node (lf 1351106279510458404) (lf 1035951066443415624) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 936830091722489876) (lf 16040714439) (lf 16040714439)) (lf 1108019663920054450) (lf 1008926172627337306))) (node (node (node (lf 1302663) (lf 13691125836) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 1103509466014089296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 936856480001851424) (lf 15101305051) (lf 15101305051)) (lf 3309863)) (node (node (lf 120407060603027) (lf 981879282807144492) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 6494019600652427411464) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 8560199085085080240196) (lf 128108474425509) (lf 128108474425509)) (lf 3424613)) (node (node (lf 161635054706722) (lf 9150593966940080570422) (lf 161635054706722) (lf 161635054706722)) (node (lf 129206509478091) (lf 738667307118886924) (lf 129206509478091) (lf 129206509478091)) (lf 131407411765419) (lf 837764098019508268)) (node (node (lf 8707655931444491223180) (lf 981896876469731404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 7453340371076686266388) (lf 6107603027) (lf 6107603027)) (lf 2023655) (lf 136348770959472)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 9150593984532266614870) (lf 3959857203) (lf 3959857203)) (node (lf 14295916741) (lf 8560172038198548529174) (lf 14295916741) (lf 14295916741)) (lf 134156258083004)) (node (node (lf 10134659219) (lf 14630649946) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 6789068426640514777096) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321431) (lf 7453250308979743342630) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 846763051944411276) (lf 1116987273641852972) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289283) (lf 7453367386077380771848) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777123) (lf 3539315)) (node (node (lf 15637815461) (lf 8634103149472806371386) (lf 15637815461) (lf 15637815461)) (node (lf 1495237412451287052) (lf 7305739392490930634764) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040911055) (lf 112159514787912))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (node (lf 1387139475112869908) (lf 8634112179761805312100) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577650887) (lf 6494019610548032061466) (lf 16577650887) (lf 16577650887)) (lf 3260675)) (node (node (lf 99516339626117) (lf 8264916049926136627228) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 8191029983444245594120) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 7674755355251759988778) (lf 15101321425) (lf 15101321425)) (lf 3195211)) (node (node (lf 2886000675) (lf 963869283820683316) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558448218178) (lf 5682263784414951669772) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 9076870067985174806694) (lf 12080734260)) (node (node (lf 1342130966965346338) (lf 1053958868151468104) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707800064226900869260) (lf 6272586620770541846548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 679987) (lf 963886877550231636))) (node (node (node (lf 5167751181) (lf 14227767368) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 1103478675661520916) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 909820588183601184) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 963857191810515078) (lf 954848890426392604) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819325087) (lf 6493992579054663139336) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 8560181064089500958776) (lf 15772442787) (lf 15772442787)) (lf 3359067)) (node (node (lf 125905692565667) (lf 981884780365283382) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 675616912067182604) (lf 57729796874309) (lf 57729796874309)) (lf 136355080093924) (lf 15704580202)) (node (node (lf 97318390292621) (lf 1035953265466703944) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 6789140490831622602772) (lf 53331750395977) (lf 53331750395977)) (lf 2007221) (lf 1026943869671735392))) (node (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (node (lf 171531867463732) (lf 630578716770140168) (lf 171531867463732) (lf 171531867463732)) (node (lf 15101305045) (lf 936857579513495584) (lf 15101305045) (lf 15101305045)) (lf 3260715)) (node (node (lf 6862900449933387776138) (lf 7822338316140471222316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 8560054936911655288840) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 8781695121958818873412) (lf 128108474179749) (lf 128108474179749)) (lf 3359079)) (node (node (lf 15503515811) (lf 1116992771199991862) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 882782497342226444) (lf 120410416439491) (lf 120410416439491)) (lf 1071986469458493610) (lf 963864887317676076)) (node (node (lf 11879702699) (lf 1053954470507790412) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 8560172037099036901396) (lf 14430150867) (lf 14430150867)) (lf 16577781943) (lf 112160655638556))))) (node (node (node (node (node (lf 1138821) (lf 128653330300956) (lf 1138821) (lf 1138821)) (node (lf 12819226795) (lf 8634085149367948017748) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 693636808134836246) (lf 14430134467) (lf 14430134467)) (lf 1693419988264484920)) (node (node (lf 401421) (lf 136353669906516) (lf 401421) (lf 401421)) (node (lf 1515701) (lf 7231754255613330292744) (lf 1515701) (lf 1515701)) (node (lf 14832738461) (lf 7453250307880231714852) (lf 14832738461) (lf 14832738461)) (lf 3375413)) (node (node (lf 1286173) (lf 8265105209906579554348) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 8191147077034557440008) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 8781695123058330501190) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441003)) (node (node (lf 11879637157) (lf 1008908577555415098) (lf 11879637157) (lf 11879637157)) (node (lf 8634004080183119200394) (lf 7453223273088327909388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726061) (lf 1053936880133685292))) (node (node (node (lf 1409359877) (lf 112162266251316) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 1008926170815397978) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 765696601867157530) (lf 121510330671253) (lf 121510330671253)) (lf 16510730462)) (node (node (lf 12013723795) (lf 15033303136) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 7674512142180183867400) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245099679) (lf 7674737338654227218470) (lf 122610245099679) (lf 122610245099679)) (lf 3350935)) (node (node (lf 990895282651824268) (lf 837768494254080052) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125907840311429) (lf 7674737322161552801800) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526567) (lf 3473785)) (node (node (lf 15637881009) (lf 1008918473160097864) (lf 15637881009) (lf 15637881009)) (node (lf 121509793849541) (lf 7674728317161321299980) (lf 121509793849541) (lf 121509793849541)) (lf 62129856913457) (lf 125353654517832))) (node (node (node (lf 1237127) (lf 12214730806) (lf 1237127) (lf 1237127)) (node (lf 103916265447589) (lf 1117018059967430756) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 8781415875692177211418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 819740901605031964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325111) (lf 738665108095631368) (lf 12819325111) (lf 12819325111)) (node (lf 7181475939) (lf 8560172052492199690288) (lf 7181475939) (lf 7181475939)) (lf 3440973)) (node (node (lf 11476983971) (lf 9150593965840568942644) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 6493920523659648335884) (lf 963883583311200390) (lf 963883583311200390)) (lf 66528037642343) (lf 14228185172)) (node (node (lf 8633913990596238000266) (lf 1008926169741606984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 7674539170375017906196) (lf 14027448519) (lf 14027448519)) (lf 2007219) (lf 116557561593940))) (node (node (node (lf 918820095354028164) (lf 15435874376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802505322663) (lf 134703462531104) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 882806686598234144) (lf 122610245066907) (lf 122610245066907)) (lf 3211553)) (node (node (lf 1270046982634954770) (lf 1026906484464451612) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12819308721) (lf 6494001586253917896712) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 8560172060188781084734) (lf 57731139018789) (lf 57731139018789)) (lf 3539291)) (node (node (lf 12148056197) (lf 8486457137089800208438) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 6125012663782550487052) (lf 1663051) (lf 1663051)) (lf 1630361895557480490) (lf 16644137080)) (node (node (lf 130304007577765) (lf 126451354222664) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329751244) (lf 8560054943508725055508) (lf 123159329751244) (lf 123159329751244)) (lf 7986798679) (lf 1035953267681312868)))) (node (node (node (node (lf 1138823) (lf 100067101294636) (lf 1138823) (lf 1138823)) (node (lf 16040583343) (lf 1035944470044786772) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 909809593067241494) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1121531563521933496)) (node (node (lf 401441) (lf 126458199326806) (lf 401441) (lf 401441)) (node (lf 1531963) (lf 8559919828922833928200) (lf 1531963) (lf 1531963)) (node (lf 1576312652513886294) (lf 7453340379872779288612) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3506485)) (node (node (lf 18143888187405) (lf 1008900882047959084) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 7453313342881852227592) (lf 1613893) (lf 1613893)) (lf 61029942616103) (lf 3309935)) (node (node (lf 12416589991) (lf 102262098165818) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 7231889365801174908940) (lf 1679437) (lf 1679437)) (lf 1067481769849749676) (lf 98965375549492))) (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 1117012562409291866) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 909811792090497050) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 135255903944894)) (node (node (lf 7748434236364146507923) (lf 136354743648356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107373) (lf 675614713043927048) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 7453313361573549899818) (lf 14967038111) (lf 14967038111)) (lf 3260743)) (node (node (lf 12819095703) (lf 1026919677798449204) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 8560199052099731406856) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407143297191) (lf 3219847)) (node (node (lf 1044931881714614408) (lf 112157702848584) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724033677) (lf 8560226075896518934540) (lf 114912724033677) (lf 114912724033677)) (lf 7584161841) (lf 954875280517398604))) (node (node (node (lf 9195012228) (lf 117660227125306) (lf 9195012228) (lf 9195012228)) (node (lf 9002857885867424759956) (lf 1103464381204840456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950549) (lf 7453340374375221149722) (lf 16711950549) (lf 16711950549)) (lf 3293461)) (node (node (lf 954862087519248516) (lf 981870486714122268) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292319) (lf 882780298318970888) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 7453340390867895566392) (lf 15772459235) (lf 15772459235)) (lf 3391829)) (node (node (lf 15235113123) (lf 9150639001836842729524) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 7305577262904345001996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129454227529) (lf 14630838362)) (node (node (lf 26941055131661) (lf 119854284357704) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 855765297221861396) (lf 14966972619) (lf 14966972619)) (lf 1859795) (lf 117656804786262))) (node (node (node (lf 1302667) (lf 116561923440716) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 1103509465208782916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253801626) (lf 909831583300042784) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 102815008792731) (lf 819749697698054188) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752224432) (lf 7453232278088559411208) (lf 12752224432) (lf 12752224432)) (node (lf 1603338648727093284) (lf 7674737355146901635140) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 963870383332311094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486246157188948034) (lf 7453178237092054122508) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 130307900137643) (lf 1053928084040663068)) (node (node (lf 130303739076749) (lf 136347495825480) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097868) (lf 7305739396888977145876) (lf 15034097868) (lf 15034097868)) (lf 16712130791) (lf 1117019160754192486)))) (node (node (node (node (lf 1204363) (lf 117659287601196) (lf 1204363) (lf 1204363)) (node (lf 1450157) (lf 981902374027870294) (lf 1450157) (lf 1450157)) (node (lf 1531270608053633044) (lf 7231952421693516349462) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941725)) (node (node (lf 1543675923) (lf 123159932829786) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 6124985639985762959368) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321435) (lf 7674737337554715590692) (lf 15101321435) (lf 15101321435)) (lf 3359035)) (node (node (lf 103914386186381) (lf 1026915280557473836) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 7453340364479616499720) (lf 55531042054213) (lf 55531042054213)) (lf 108203214782563847118798918) (lf 3391859)) (node (node (lf 15637880999) (lf 963872582355566650) (lf 15637880999) (lf 15637880999)) (node (lf 44535388872717) (lf 7453277316283856453644) (lf 44535388872717) (lf 44535388872717)) (lf 16040943847) (lf 102263910105146))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 9150621011627589025888) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 8560027925209495666714) (lf 14430134471) (lf 14430134471)) (lf 3162371)) (node (node (lf 99516339626131) (lf 15704391786) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548445) (lf 7305586267904576503816) (lf 1548445) (lf 1548445)) (node (lf 53332689952801) (lf 8560172049193664806954) (lf 53332689952801) (lf 53332689952801)) (lf 3424585)) (node (node (lf 158336117121052) (lf 8265096207105371308084) (lf 158336117121052) (lf 158336117121052)) (node (lf 1630279) (lf 8560289124092278980616) (lf 1630279) (lf 1630279)) (lf 8781695141208057757862) (lf 11543830572)) (node (node (lf 1400875) (lf 1008922871206674504) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 8559964871516177481748) (lf 130305886822541) (lf 130305886822541)) (lf 974899) (lf 1008918476045942860))) (node (node (node (lf 1663115) (lf 12483166266) (lf 1663115) (lf 1663115)) (node (lf 31339772796967) (lf 1103509461182251016) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644833494) (lf 909817289648668704) (lf 16644833494) (lf 16644833494)) (lf 3326231)) (node (node (lf 1252047979033059346) (lf 85769423749148) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015911309471) (lf 999873890375434248) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 7674728341350577111096) (lf 15504007363) (lf 15504007363)) (lf 3539285)) (node (node (lf 10773348923200854310916) (lf 837769593765707830) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 8559955859918876213260) (lf 57729796874311) (lf 57729796874311)) (lf 15638257893) (lf 15301927012)) (node (node (lf 1351104630041640972) (lf 1053965465221333064) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 999880487445200916) (lf 16040845519) (lf 16040845519)) (lf 2040053) (lf 1053962168901124186))) (node (node (node (lf 1433735) (lf 136353133035596) (lf 1433735) (lf 1433735)) (node (lf 1515577) (lf 1103509466953613406) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 999906875724562464) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 120409073885339) (lf 1008900880974020652) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 6789167505832317108232) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 8781560013969997512772) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 1324114369164140578) (lf 8486529194683838267446) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 120410282221763) (lf 765688905285763084) (lf 120410282221763) (lf 120410282221763)) (lf 129207851638955) (lf 94567328710700)) (node (node (lf 8707709976289488486540) (lf 1008918474234003532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 7305793440084505690132) (lf 5704933395) (lf 5704933395)) (lf 2023639) (lf 94568469331996)))) (node (node (node (node (lf 1597587) (lf 11543642156) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 8634103164865969160278) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 7674737329858134196246) (lf 14295916693) (lf 14295916693)) (lf 16577847519)) (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 7010429355525432049672) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321423) (lf 7674611237864660615206) (lf 15101321423) (lf 15101321423)) (lf 3506491)) (node (node (lf 990878240020267148) (lf 7896026217641687826484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 7674728314962298044424) (lf 125907840311491) (lf 125907840311491)) (lf 135805726957799) (lf 3252619)) (node (node (lf 12416491657) (lf 1026922977138868282) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920055308) (lf 7453313345080875483148) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16040911023) (lf 116557561364552))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (node (lf 1387137825643986964) (lf 1035953266137808996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430036119) (lf 6789167515727921758234) (lf 14430036119) (lf 14430036119)) (lf 3318163)) (node (node (lf 117108525670533) (lf 774704905331245084) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 8559964864919107715080) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 8560118009296671146032) (lf 15101305041) (lf 15101305041)) (lf 3244363)) (node (node (lf 11208532131) (lf 9150548929844295155764) (lf 11208532131) (lf 11208532131)) (node (lf 1468229559387742274) (lf 666609712812425228) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1908841) (lf 12214951990)) (node (node (lf 129205167038635) (lf 116555749425224) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 6493947549655459119124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1666396739890462770) (lf 963886877818667092))) (node (node (node (lf 42334217805837) (lf 14362001480) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 1103509461987557396) (lf 65424767508519) (lf 65424767508519)) (node (lf 1558297154224275530) (lf 936842186350477344) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277083)) (node (node (lf 963870385950048390) (lf 963856089681149980) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 7231862342004387381256) (lf 12819292335) (lf 12819292335)) (node (lf 8634112179769926238370) (lf 7674755362948341383224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391835)) (node (node (lf 125906229436579) (lf 1008906378532159542) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 7231799293808627335180) (lf 44535120437257) (lf 44535120437257)) (lf 1925227) (lf 15704612970)) (node (node (lf 103915460059301) (lf 1053967664244621384) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843418185) (lf 7231862348601457147924) (lf 62127843418185) (lf 62127843418185)) (lf 2023543) (lf 1053965467436007520))) (node (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (node (lf 12416639157) (lf 6051162634893771505672) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1044943972181000224) (lf 15101305037) (lf 15101305037)) (lf 3440941)) (node (node (lf 8043492070650799079562) (lf 918828889500385324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 7231916385199915925512) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 7674755370644922777670) (lf 130307497435301) (lf 130307497435301)) (lf 3408231)) (node (node (lf 12282355879) (lf 918836583665827898) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 891789696731185164) (lf 129206509461699) (lf 129206509461699)) (lf 1062978719843958954) (lf 963864887586111532)) (node (node (lf 11879702695) (lf 8265105231896812109908) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 7674737328758622568468) (lf 14698586323) (lf 14698586323)) (lf 16577650871) (lf 117658213859356))))) (node (node (node (node (node (lf 1204357) (lf 10469900316) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 1008922872280514644) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 6272586621870053474326) (lf 14430134419) (lf 14430134419)) (lf 16712130793)) (node (node (lf 270345) (lf 119861129461846) (lf 270345) (lf 270345)) (node (lf 16711622837) (lf 7305541231908302716936) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 8560054952304818077732) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391797)) (node (node (lf 18143888236565) (lf 963864885774172204) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 8560081958509419560968) (lf 14161633475) (lf 14161633475)) (lf 9003074085041038983332) (lf 3457387)) (node (node (lf 12416508069) (lf 1026922976333332538) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478226456714) (lf 8560027917512914272268) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15906676941) (lf 94567329038380))) (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 9150593986731289870426) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 792718200034033690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16510730430)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 8191020976244990836744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 7674755353052736733222) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 10671579287) (lf 918833285130944564) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 8191246156226359771144) (lf 125908377182341) (lf 125908377182341)) (lf 127008828350631) (lf 3506553)) (node (node (lf 15637815433) (lf 1026932871938015304) (lf 15637815433) (lf 15637815433)) (node (lf 112713566560397) (lf 8560172032700990390284) (lf 112713566560397) (lf 112713566560397)) (lf 7584211025) (lf 9060614216))) (node (node (node (lf 1368199) (lf 136351656640566) (lf 1368199) (lf 1368199)) (node (lf 103916265447573) (lf 1117019159479058534) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255893) (lf 7453313352777456877594) (lf 15101255893) (lf 15101255893)) (lf 3178773)) (node (node (lf 954862087519248530) (lf 837755300114546716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325103) (lf 747672307484590088) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 7674737344151785357360) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 12013854883) (lf 1026919678603984948) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 6789068428839538032652) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454243913) (lf 14228217940)) (node (node (lf 8633913991695749628042) (lf 1026940568519524424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 738671705165398036) (lf 14966989007) (lf 14966989007)) (lf 2023651) (lf 981902375839809622))) (node (node (node (lf 918828891447050372) (lf 15704342600) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 134703730999328) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 891813885987192864) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 1270064574820999186) (lf 1035913683719208988) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 12685090993) (lf 6789149491433807593480) (lf 12685090993) (lf 12685090993)) (node (lf 1603338648727339076) (lf 7453376422963449479230) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3277151)) (node (node (lf 15369412773) (lf 954863184077553718) (lf 15369412773) (lf 15369412773)) (node (lf 50032947060803) (lf 6272586616372495335436) (lf 50032947060803) (lf 50032947060803)) (lf 131407546245347) (lf 954848892238331932)) (node (node (lf 103915728511117) (lf 1117019159478976584) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027440332) (lf 8781415872393642328084) (lf 14027440332) (lf 14027440332)) (lf 7986798647) (lf 125353654616164)))) (node (node (node (node (lf 1204359) (lf 11543314476) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 1053958868554301524) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 936831191234117654) (lf 46734814781461) (lf 46734814781461)) (lf 2007277)) (node (node (lf 663585) (lf 128657222615126) (lf 663585) (lf 663585)) (node (lf 34638576115739) (lf 5534689829625983565832) (lf 34638576115739) (lf 34638576115739)) (node (lf 192420978090070) (lf 7305793448880598712356) (lf 192420978090070) (lf 192420978090070)) (lf 3522869)) (node (node (lf 1279039888305635348) (lf 9150593961442522431532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042021443) (lf 7674674271766769500168) (lf 55531042021443) (lf 55531042021443)) (lf 57731273252903) (lf 3342703)) (node (node (lf 11879637129) (lf 1116994970222919738) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 7453250294686092181516) (lf 44535388921925) (lf 44535388921925)) (lf 1957999) (lf 1116991672963498036))) (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 1026943867859796064) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 936833390257373210) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 991345)) (node (node (lf 1220629) (lf 128658296356966) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 6493929528659879837704) (lf 12685107357) (lf 12685107357)) (node (lf 8265145767599913156766) (lf 7674674290458467172394) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293511)) (node (node (lf 14966579351) (lf 98963563282484) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 8781559980984648679432) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 135805189808295) (lf 3416479)) (node (node (lf 1044936279761125512) (lf 1117004865827602504) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510062301325) (lf 5682272796012252938260) (lf 121510062301325) (lf 121510062301325)) (lf 7583965233) (lf 963882479503720524))) (node (node (node (lf 1155211) (lf 123157785346106) (lf 1155211) (lf 1155211)) (node (lf 9002857884217955877012) (lf 1103483072902791176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354475983060) (lf 8560172040397571784730) (lf 136354475983060) (lf 136354475983060)) (lf 3227927)) (node (node (lf 47832446984211) (lf 1008892084880998428) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564855) (lf 891787497707929608) (lf 1564855) (lf 1564855)) (node (lf 15369789635) (lf 8560145035292481929272) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 1351717) (lf 1116991671688364084) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 7453151215494289850380) (lf 44535120453701) (lf 44535120453701)) (lf 66527500738633) (lf 14630871130)) (node (node (lf 24741897609229) (lf 1117012562409111624) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 891794094777696276) (lf 16040714443) (lf 16040714443)) (lf 1859763) (lf 117657073221718))) (node (node (node (lf 1433739) (lf 123158993305676) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 1103503967784779846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 891820483057057824) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 120407194837147) (lf 918828887084433452) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752191664) (lf 7674593206973476683784) (lf 12752191664) (lf 12752191664)) (node (lf 130307766132963) (lf 8560181070686570725444) (lf 130307766132963) (lf 130307766132963)) (lf 3375461)) (node (node (lf 1368103) (lf 981884781841825846) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 7674539165976971395084) (lf 113813212455107) (lf 113813212455107)) (lf 131407411962059) (lf 85771236016156)) (node (node (lf 6936768500368374268044) (lf 954875278705459276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 7453313349478921994260) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 128652189499498)))) (node (node (node (node (lf 1335435) (lf 123156845821996) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 8634085150467459645526) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 7305793441184017317910) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941693)) (node (node (lf 1812111379) (lf 125358956118106) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629402) (lf 6272559592575707807752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195679) (lf 8560181053094384680996) (lf 123710025195679) (lf 123710025195679)) (lf 3391803)) (node (node (lf 103914386137229) (lf 8634112148975479734316) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042086981) (lf 8560145008904202862600) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118798886) (lf 3424627)) (node (node (lf 12416589989) (lf 981886980865081402) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104516) (lf 8560081960708442816524) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040943823) (lf 102263910432826))) (node (node (node (lf 10000375941) (lf 12214403126) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 1053965465624068192) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 6272640667264605274138) (lf 14967038151) (lf 14967038151)) (lf 3195139)) (node (node (lf 117108525670547) (lf 136355146301546) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058221) (lf 7453160220494521352200) (lf 12685058221) (lf 12685058221)) (node (lf 6510338081) (lf 7674737340853250474026) (lf 6510338081) (lf 6510338081)) (lf 3457353)) (node (node (lf 2617548835) (lf 954862084565925940) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 8781695088973470040072) (lf 56629748359235) (lf 56629748359235)) (lf 9076843046387410583718) (lf 11543863340)) (node (node (lf 58827831877675) (lf 1026937269984591944) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 6051225691885624573972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091) (lf 112159515082828))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 1103463281961631756) (lf 34638441930791) (lf 34638441930791)) (node (lf 16644833492) (lf 1044925280483049504) (lf 16644833492) (lf 16644833492)) (lf 3162395)) (node (node (lf 118209782145171) (lf 1116978477548503068) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 1044909887320227848) (lf 12819325111) (lf 12819325111)) (node (lf 15504007331) (lf 7674737348549831868472) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 12148056227) (lf 918834384642572342) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 8781316788803793485836) (lf 44535120453641) (lf 44535120453641)) (lf 16712016103) (lf 15301959780)) (node (node (lf 1351106279510409228) (lf 123152819290184) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8781650092566125297862) (lf 6272631656766815633428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007269) (lf 119856096477274))) (node (node (node (lf 1695879) (lf 117661971955796) (lf 1695879) (lf 1695879)) (node (lf 66524279136309) (lf 5460866824533992112136) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 1044942872669356064) (lf 14832853197) (lf 14832853197)) (lf 3195179)) (node (node (lf 120409073901723) (lf 1026915279751938092) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 7453250292487068925960) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 8560226106682844512324) (lf 130307766132933) (lf 130307766132933)) (lf 3506533)) (node (node (lf 1324114369164140578) (lf 1035927977370370102) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129206375243971) (lf 828739301008474124) (lf 129206375243971) (lf 129206375243971)) (lf 1071986469458690250) (lf 918828891312324652)) (node (node (lf 8707709974640019669132) (lf 8634103159368411021388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 7453367392674450538516) (lf 6107619411) (lf 6107619411)) (lf 2023607) (lf 100066027552796)))) (node (node (node (node (lf 1597603) (lf 136350985551916) (lf 1597603) (lf 1597603)) (node (lf 3691405347) (lf 1026938370301657174) (lf 3691405347) (lf 3691405347)) (node (lf 14832804037) (lf 7674755344256643710998) (lf 14832804037) (lf 14832804037)) (lf 16577847487)) (node (node (lf 12013707411) (lf 125359358771296) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 7231790284410349322248) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321375) (lf 7305793449980110340134) (lf 15101321375) (lf 15101321375)) (lf 3522875)) (node (node (lf 990895282651873428) (lf 8486322028001467220020) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377182403) (lf 8191237149027105013768) (lf 125908377182403) (lf 125908377182403)) (lf 131407277777095) (lf 3375481)) (node (node (lf 15637880997) (lf 1035930176393625658) (lf 15637880997) (lf 15637880997)) (node (lf 114912724082885) (lf 8560117989505461846028) (lf 114912724082885) (lf 114912724082885)) (lf 1076488969238724782) (lf 117657073008712))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (node (lf 1387139475112755220) (lf 9150621013826612281444) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631495) (lf 7010528444612839030810) (lf 122609976631495) (lf 122609976631495)) (lf 3416479)) (node (node (lf 117110136348821) (lf 810733702350274588) (lf 117110136348821) (lf 117110136348821)) (node (lf 174826577150006) (lf 7453178234893030866952) (lf 174826577150006) (lf 174826577150006)) (node (lf 123709958095056) (lf 7305793455477668479024) (lf 123709958095056) (lf 123709958095056)) (lf 3260747)) (node (node (lf 11476967587) (lf 981883682330198068) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 6051198665889813790732) (lf 118211393151171) (lf 118211393151171)) (lf 62129454243941) (lf 12483387450)) (node (node (lf 6862972516324592599178) (lf 1117009263874179144) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 6789095454835348815892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023669) (lf 1008922874092453972))) (node (node (node (lf 95118293049477) (lf 14630469704) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307581975) (lf 1103475377529241626) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 882802288551657504) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440925)) (node (node (lf 963870386419851398) (lf 981870488190664732) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292319) (lf 7305649318299359805448) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 8560199078488010473528) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 12148121765) (lf 100063074910262) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 7674521151578461880332) (lf 57729259970569) (lf 57729259970569)) (lf 61030076604459) (lf 1106032)) (node (node (lf 130303739125925) (lf 125351842578504) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 6494019607249497178132) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495) (lf 123154362925152))) (node (node (node (lf 927837191354269830) (lf 126458065109076) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12416639157) (lf 6272523563778688778248) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 936859778536783904) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 8043618172539944263818) (lf 9150503889449974857772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235326147) (lf 7305703361494888349704) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 8560199086184591867974) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424615)) (node (node (lf 15503581351) (lf 954865381221662778) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 909804095509102604) (lf 129207314800843) (lf 129207314800843)) (lf 1071985919098699946) (lf 981879286095626284)) (node (node (lf 12819243183) (lf 963886876006727764) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8191246162823429537812) (lf 14295916739) (lf 14295916739)) (lf 2039929) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p24644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186a08cc119075e01926fcc01f065937de2ea861a9beb10ac06a4df38d3e16f26f8c01b02d937be25d83ea9ba702346e94ded8c1606b232dc0370099192e069865b01cd000632580009ba702246e94deb8902186a6f4c14102d9379e1e98d229bc718ec3424dd39ba61a845684dcb8762019a398c5f50c4907ce0968c6283df07cc30b81ee8e5f31a4606872d84b6362c32880d08e570eb40334723806e018a38ec58503e90bfe17f82fd0ba51c6e0f68de28e3317d424d86248e2304e411b81b902a61c3e33486788e1b0ad4090403380660132138c0970cb909a613485cb04e11c2e018804c8dff01246e546f387be0e5a36dc7230db51bb639186fe8d6b1c8c35a46c38e461bca353c72f0d8518e638e86388cd31c7433446358e5618d234fc6a70d3d1a3e353868e8d071a9c34146e38dda1b8a369c6ed0da51b2637686c88d731bb435c46638dda198a383c7110e0d1c0638887008d8f1c4436346b78e221ada37ac7110de918ee398863a8df71cc437d46a58d4a1c3a375c6a50dd51ba6374870c8d271ba434946e78e161b9a348c70b0d2118de39686368ccf1cb433345bd8e3616f2389c7190b7918ee38985bc800318ec00046398c72000231bc637000118d631a80009bcb0a4415f4d5d80a635726abc0531aad35660298d589a8f00f46a341dd80a607721c1c055070501ae027806a80cf013c03345018bae1402127c5db049d0e1602a8384871301541c44183808e060a0e3c053038d06fe02981be8383014c0e041c380a6070a68cc0531a31071602981c4868f01241a340d9808a036206fc04501bd0196027806480c7013c0314069809e01a206ec04501b9036e02280da89ff175c27f45078bae141a281c5d70a0514162eb8504884f1764213424d8bb60932128c5db04a1092e2ed824a8c1b17543064d1180a2344207ec05101f903ee02880fa82030144080434980920d221a5c04906950d1602483449a6f176c69b4d35860234d2686c0471a19378e0f5861a9b1f08346d34c63808a363a580cb01010e318a072c097020e03926f0c4d90041377e1d683e69bbb160c30d4ddb8d1619fe388867e9bb310f45914dd7899a15f25cac5870c3504765ca808318c5046e08e8619023537566ea8109020e2d3a6eacb7f02162f426e9c08516fd3746634810717dd1976148865d01c936ce2c583b695ef097c06846a1805e01321a6c049069919be3378af68cbb19740dd466f810e316a32ecdb30cb90b0e1488d8b058619bc38e86a09b9f172431446578e56195a68dc0531a35373601a804c9b970f1403f4dc9878e01fa6e3c21300fd192e385864a9b8b145438a86fc9b7b0bdc6de46bb8e5a1aea6e1c05303f601fa1c3c055070d37060718732871701541c54dbf808e07f403f4dbd8abe0db238ac72f0e2a16f2351c70b0d45196e327865a9b770114097843901b536e604d8da48d631a943584db79b0a36a2068c09901a136d61fb848b08bd1a5e39786969b671c2c33d4d9d809e078c6ce48059062220405888048dbb1cbc36e4db18c9e19e2366c72f0d9936be10d823a9b5b086c14b4dab830a09aa6d4c21b0471369e1e4807e9b3f038c6cf4da5808a04b413080d89b3f086c6cf4da38276144c0bb4da18e3a19ba322c71d0c89367e11c8149052d1a5639886949b1b16f46c686ee9b3b00e40314d9b827636540dc866d0cef1cb433b4d99809e00bc0314d97805e00c409146ab8e3a1aaa6cac13b02e5364e17b842b0679364602a83c300fd193e38e864e8cd71cac33546598e5a196235fc65d0e161afa07fc05101fd363e04d80d88ca3194438586708c931cb43244d8d8e621c4a699c0531b1919ce02a8d328c7b18f433947038e5e1c0a6c6c2050385040e02881029b1704ec0b841038146040a6c4c19b05e1361e0b38d429afb014408141499afa1a520a3c1470292174a6c2c7210d0f1cbc3434d818bb636026c1c5e5067210b26c0c221049935fe0a080209afb1cc4342471787e6104a36dc7170b791b3e39186ce8c7f17ac313442f88be1b7431f86d9085d190e32186db08b935ee22f82971af31b8c376869c9aef1b2c6bac7310db535ce14582ea9ae311fc0904d6f88be35b62de86df0e461c5a6b5c42d1ad31b2c36bc7310dad359e15082a3045e07026b2c23b0c831a3432086d30825358e6af85d28d131c8c3444d6187ee117a6afc01b003a13726aec14d040e070268fc5c11a3d356e15a861a9ab308140df4d57840607026aac4810b0e0c841db4d538b0611dc1bc83b69aa30fc42084d4f800e00741954d4d85420a94029813f040a07020eec13f03ba06fa6a5c2cb05413526221843f0159351e121809f018534961808d249a8b01541e583010715350e2ed82850562092a6a0c2ad054934fe1e8812f088612ba69ec2b30c3534ee3568d398e16194269bc2ab0446092a0a1c07100ee00820a0c1410286174a69ac04907960d12699c3cd071534c630584569a5f11f41de4d2d81360312695c47d078134a61e383ea9a4f17ac2f9855a9a4b01541e583829a47012417c83469a43010c1e28346809b010c026415d82d605740104d1f856a3476242861a9a37081c0e14d19828a06fa378c72f0de1345e2e1858b1a2b11f430d4d1386d21182688c0ab01f9343e1ff8401004134360a282030305342e1fb845c9a130f6c683c33906c5) (q (ReplayFast.packedGroup 6 0x1a3c36a465d809e005400280510cba046a6ecc3fd08dd375e1fb8d12984701b4703451b8a36174a5dcc04f00a2308c5dc810d16c93756159804f00a608540fa4dd3836e0a642b18dd18e0e1a6a3f1ce050fc536c637a84e6984b06dc0718c429777013c029805116ce30940868bba9b43038c3ea4d9b80aa014420184a308e1344631887dc98e318c431787e0979b0c446384b799a222f340858b789b1f013c0288c2916d204345df4b0d8bb62c326c5c3eb07792dbe086810716dd34ee30c82f08f2f18bc3cb4d11820e04245a445b18b6216dc2164ceb829605342e94ce780ce0aec032433d85ee144c19e4a7b810a023453d4ce383b6019a66ec3d3069533360fd81d9197704fc0df4c8d8a9e152c4f24c858a8a15242a089de9903100c5354c7f898a13aa63cc391071e2d2a638c36919e131b61e986248a4710dc18286250a460d1a634c03d0191316e029820500fd31562c1857898a702a46be4c4d80820082623c50b0675310621b8c3387a20d2a5d0c3cb1741198602e839d0cc20442616c4470655307e0f48066981b0b14114829e97e71214030812497c3130c2744bd187e2104a5e1c40308d5033604e80fa818f033400380c683bb081c0ee4ba186020d1a199c4e70d861c12194c32900160cca5cec5c70a012e3e3478238970b1b84363839a96ff088c1524b6d8d9a1bc427385b708212cbe1fe842696470c842134b158562059c1284b0d8562186a57bc2b104992bb6190850495a313342bb4abf88ee0de42344a6b81ea11aa533c4d10041298626884cf0041294e1fe84688e5f0ab430d472b841a167a388c0b102211b9e0de85788d4b06f414f46938d8e1b8233dc21b053119e610a82e88cdf0f7c1cc466b898a1592334c28b0c1919961f984608cc31b1c33046578bea18b2327c485056a01fc02781208c9b185c30c83b68c930be41a24647870e0e2c17d8d2a8c8b10ac6c98d3b01a918e626985768c6f11fc0924635805e0192264c2010792167a250c4a10923100c23443f9824e028c07d43af88ca344219bc5f50c4d0bce054822301f509ee09380d884e3100c239849108d1097666e825b183d054e2c08dd6827303ec07f80ab08d1047626d8de08233148c29485d281cb13742e9402d8906186a015c3050606174a014c2b904950096012866f004a2bb408e8c5b0052023c65d8083171e09ec535802f027100a662d8c4117c2066404b8107190a04dc01581a3195a382432386570cd618d407280e707f204dc0b881730992087412b825d1be60a52012c029010e30b40148081010e00945bf40278dce123a012c0290116021c576811d009e009401b802703fe299c63f8119026a0b94397812d1b1e1bfc640864918f1009e01280370052022c0438aed027604746368a6718fe0a4408c8135037619e4327866915ee303404d83af006e367403180c318aa072411a802702a500960148aed023a00b40ff804f0116021c09d8bd118fe025c01282e50e5e04b46c786ff190231e42898d951b3619b40e4863705ea31c4025c03b0e5500b6014808b010e2bb409d8c6d17a231fc1488097004a06ec33c86451b4218e4179804b1b2a0cdc2848c79078a0d1a014caed023a00a455f802d16da020c616402d94c200bc016827b185a023c6298139823204e2016c02d189a06646198bc30056068c6238711039209c2016c6a116da06646e68c33039e00b209cc1350c3500a6576811d027200a4326867a8cbb032432dc48302411936014865b05ca2c345298037009e07fc3968ab7025a2b440478b2b023204d46c786ff165e2c8c324c5131b3607241d7806284f7079c08b8d98826b07a46e540298d4a19740d18dd51c1e06640148083173a2e1411b8e090c9a1924349866504f604d2014cb7f18d200a462a46a583fe013c58a8ad1011e2cac1728b0d0e5a2adc0968d8f0dfe2cbc3528b22962b0854138c02f1c0504e609c82710cf71c2c32eca8901062b42138c13915da04ec08e865b162a0a440dd867b0d4609c45d08b0c84e304ec58a8291037619e46d08db10136362c6ca825301ba09c40d28b2c84e3143c6ec413995da04ec08e8dd104e219740d1813917e631b46668097011e33ac0cc8c8d005e04ec01587111ba6072432380670cd618d41d68d9505e6338c2848d2105ea339a5d0c2571bc9197670780970cba2e840418c6c9c1f2f440418b4e84e32c541388aa29b6304ec58a8ab705222bdc6d881ba9ba3384409d8e0f052206ec33c8da11b16095c6e84e1183462a8c0838ad09c1f2fcc0838c6c9c1b0f4c1a34e0b8442092a6edcddb03a5382604b8dd284f718c413d4e07802a0362702c6330fe50b9e173861a99bf17d424d862899a7160c2be4c8b8b2e189262cc4cd09fd06e6002804c827304ec148865d0376025c33c8bef1b42095c6c5402d827606e433c8da10346069c6c582571916337c66984e5005a04e25c5c25705852bb65c58aed010e31625c5c6a117150b26164807e971731640418b8a9c073664033848505c6047a387c1ff0262372209cc13903721c3c0aa4e01818a033404f824a9bff134c2be4029805237fa352c5131b2a19d435285929b1f04b40228d8e9bff073c3884dd3805608dc05940d184b60342580c3d106891a463488670823b2c046e9811c9bfb086c14a4dfb865e161c6974b018d42374c58043af822e) (ReplayFast.packedGroup 6 0x1dfe18a877d898a139a3bbc5b30b6a35923bac47f097d1dc62fb876f859e18a23b6c40308d22e84222476b8c2e0bb23b4c121023e00dc03341dd899a054c0ee85768ecf0e5c3a9c6c90ded0cce26283330ac11d3e11380b9049d1d2e2c884c70ac11cf615d858b00c207d239bc03b00d51cce02a80531bfd196e26284e9096f2e3c37c43e9809e014c10a815f03dd016e6588b9f039a32f2006c73f0e7a003402d873b0e6604cc3a9873b18460fa40718015000a113406284b68b5301540278019000a37ec1dc43e987d211cc3a743e997761d3a02dc00d0e761cf45de813318461e243b8805b08fa0fa45dd87d887d31e243f9847d0e761dc410e806f00a6005c02880e307d21fc40db8c3d180e096c12c8c37187e060c32d8c430a42064462285a91875196e0298051036e297c2d685a11876374c17184c50c36161c3f443e988fa1e2402a800500a6005c02881530b061f9c3f4857d0bb2134c30d87ab0fda156c15885430f1e05b40a88c3480b7308c0378055009e014c00b80510f72017402d81b70fe21e343ec80e316b2060c12ec4d30b2a15fa02dc04f00a601445b380e30f1a1f62006cbbd001a1f8a012c2b10495003639e8133184601c40278019000a1d4c01283e90966016c6cd87c107ca0cac00687bf0f461f4c3da83f30622104412e86cb1aea11741c887671942096c66a400d87d212cc31987c50266016c6cd8c230e7a0fa425982b5043a01c4037806d001a01540278019000a014c028811b0242193c17580af0c2a0cac1f282bd0e6e196c3bf87850eea1ddc1ed8bcc8e6f17bc2bd857d0c46309a32dc6330cb60fcc20986cb0d2a0a540db87ee8cb7014c3d087b30faa0f6c18881b71965016e02d8bca89670ad402780510cb50fa6012805b02661d4c39e8c2307d2376422484b30ed10fa61f4876b0c661dba1f4c05b02661d4c39e8c23002a00141f480c50eda12da259c07100da01443e384af0fb50fa609987531846013c00c80051b361df43de879f07d21ec402e8311065609721f4c477171909765ae8b9904b62e22012c05b00e201540278019000a014424480251bb2366c2368b5f0efa1f243b487bd08ee0cac1f287b10f3e017418883db1749009602d873d0266308c12e83e90e9e1d4c02a805100a6009400a800508b612cc0628733096f01440278b591772363c12d8c05175d0fa61f484b388921d2a1f4c737036e00540028053018a2dd43b587ad096612dc62e425d82661d4c39e8c2300e2014c604848518720fa43ee825d0efe1f4c3eb87b3036e0f7c6098c9d04b632ba12ec07107d201543db87810f0e1ddc1ef836904ba329a3dbc05500a606dc3db8c11195a096c64d47b786d21ed431987b68fbb1f7431987ee9873302430a805b18460154029857d0bd612240388bcb184f1734291844498130ad4027805102412f2e3e486330f9d2d7e02a805108f211b23b3c76716be0e3c5ae476787220e4c60c44ef84b62baa02dc05b056a10a4099807100da17ac3068767095e18942778b9188521142277c5d500aa013c00a801700a2120c091861b0f5a107421180bf077208cc2e9856709de16323e0c48517191d9e6ec84508ea701bc00b81830ece17b4306405b8bd610a4038806d00b612bc39e8133184618343b387c10e9e122c3a947c180a21f046e0874e8fb7038c3e0cc491812096c61c47ad80e20faa3b3c06f002e155c0c1405b9bb21f6c02d87810c661e1a02dcb8d00e201540278019000a014c1f2832b00b61d9c3df87ad0f3a01741ed8b91174a06dc18987c080b72e343a9863300b52e360388055009e00640028b8d00e2015402785871b152e361f5832f07711f6e6ec873d0bd208740278019000a014c30a847706562f2c3d187810ed61efc3da831100ba0fc43ed8b8d036e1f725e5c4771bb218cc3c387c500b71edc038804f003200141f2832b0f520c441ed805b17492ef631787608fcf01540298153009e006400285830fcd2d962c7862a96b32da45ac825b16c91f6e02a805302a615f43ed84c1062e1c4e38987c38da610423e0c7c302a61f023cbcbcb177e04245a3478d88e62eea099c28b0eca04cc3cb878d0e6d1f9e19783be8f1b08541598275009e014c0fa81ef0b0a16240a7862f0fce1fbc26282850f1a36a434586f509d2153c3d44b798dea1a2a3cbc28b0f2e1d923aec219047504ce099873e8e770ad402780511ae104ce1428133056a1972099c28b0eca380c00a8005050a030c0e48055009e014c00b805116ea06dc0998bbd184e1d7439d815302da1d5c5b0c15116c504ce1458765050a04cc00a800501862dd40db804f05222de417282e10eda381c3ae476d81c61d3a3a3cbc702122cfa099c015000a030c5ba81b700aa013c02980510c2a04cc148876d01c62de42bd857d0c4617342388e088267005400280c316ea013c0288bbd0e8e11ec6138b6102661d4a613c1cd039e0434613819718412ef60278051167607340e78bbd032e2eda602c10d18091db63b684731a21382631787d69c0f0154029805108de11b42e6857f0c460bb2702c6871b512f2626284e897770154028849508d92dd60298bbb16ea04240858bc896eb2eec02780531686041c5ba4e038c5e1dba6d0c62f0fcd1db66d0876c9bcb0da422e4dd980aa014423a8dd88e8f1ccc39d80b10e8d35a66b484129bc3))) (q (ReplayFast.packedGroup 6 0xd4c2ad819f0e6a1412013c42d00ee011400980030e9a2e6c013832b08461ab4161835706b22ed4601842b07ca30b43a442c38086004c001832b0846107c2da8b75154a0eac161861a8d5b1d3430580130006009c1958423085a2e6c03b80450d5a1ce41ab83e7176610ac3e8862f0f991ce635680030026009c021832b08462e6c2168045151e10ac3d7807700860f9c3e683dd15491ab60018013004e0cac20d842d0912012402285398bea1112013c739085a2e6c3a685b517aa14e423e8bed17d2009c1ac8c03075602241738bea804f10ac258804700862a9454a8aa9073e143c5518d93004e1ab25f4cbd500862fa455283ad14ee020c5494be98e9a2f540d2808117de0eb45f44bef81122d125f6c04517660eb459c804500860204547453997aa2e6c3a68bed06b214e43e481a517d302245f4453980ee14e25f6c0430f922a925eacb9b0e9a010c1ab83551552010c0488c088fbf1f7c22387cc82e304dc0b84bb1809201142e685c708892e6e5cd842318252e6e0248bcf008601240438aa08e9b0124009800317aa2fb419583ad0e9a2ec45cd4bbf8daa1a3c11f4bb1808601240408b0a8e9b1d345f68c128e9b2f54009800317da0cac1cf842d00ee01145d88bef08560fac3a4827118221d3422d8bbe97db2f542168049008a108c5f68bb1085601dc3a4844707d52f56024804317aa108c54d8bed06ae2fc25eacbd518262fc25eacbff00860d5c5ea448f8dd6123a5ffc04917fd308e2ee860497ff304c5f64bd598262a6a5e6c5cb08892e7e0078003056e0aec0614b3196f213b21d5c07707560f9a595c47d06552c9e15680fa960b000c5cf4ad58b2a189a553c1cf15e516d600980030bb2175c197442d8faa2a9c02480430026000c2da842d09762c445938ad5160a2cd41a88b2a960b010c04681a516091ce62118bcc885b16d455380430026000c216873916620d3c595cbff163d1ce655387d50b6a10b425c8739069e010c009800316562ffc5844bcd97aa2f32595c04316562f540478acc97ab108c61b4743801e000c2ed874296572cac2ed8bd49657003c00180c9018617646ad47438bb2032239cc42d0b6a010c5538b0f0e722ccc56981a50e8529be595839315151d0e0468b028e73010c009800306aa0d445ff8b1c885b16d455380490086004c0018b25085a0d6c5ff8b18885b1d0c39c85b5008601245858b290c161d8c2f086050e3e1b5c21683f70e9916c62d885148e8716d402180490faa2c9c24d87488e7316d402180490faa125459345b58faa2a9c024874306ba0d7c1a98a6f0bb2111c226847b083a16d468087630e921784302871f0dae10b41fb84950e9916d602484bb19b21d8c3a485e10c0a1c8438f86870dae16d421683f70e9a11a4611861b048e08ec39c4c2380ee0e841f34a6f86a60d7403b8049184612ec25e8a6f0fda1d1430d831507ce161c3aa4c238092021c63d4743954e1f5461184bb010e30d239ac075000600442c385890b021d0c3af80670e6a07041ee8ba51966073c6484c378026000c1978587065530d6024801300062ffc6134c2b98d60d5c6334c2798de0d5c6394c238026000c0438c7517ff108c5ff4c138026000c5ffc32f0656161c5e64bd5848e186a553caa70092010c5508bd501162ff25eacaa700922ffc03b8dee954f301c3a88aa706ae2f52608c07700e6003c6be80fd055e377c31b4c0d80ee0f9a5eacc0d010e2f52606c4bb010e2f4a553c043154e1f540218a930976023c5524c09834a2a623f5c6050c761c7a3f2c7e50fd5301e25887d4980b0d4458e4bf3899614023f2c5490a9e1f925e6c00f0006032406287dd8bb61f725e5c6bb0cd914e61f58c028a6b14e42e385349777162c69e4bb999ae2ebe1a98cd4973f045c0314b99883e186a5b5cb6b1856042c5be4b6b821a041c5b545b58b7616d42164b2389022c8a5c7c5d108892e360a884ec97132d745854b758092010c554835515412d9e024804500862af41aa8ab48fc30abc3f04b5f8986139a5aec35706ba33425acc47716192a5e0248a97153b0d5c1ae8bf4952f01240218a9195420d3c54f4a5f8b1234f2519c5f105061832510c287143317ac30647f38b12186a3f8c5eb0cd11fbe6f18238896f12dc5f047ed801e000c06282b901910b0e0228043151e011c54a807500e6003c00882b305520ad417081bf01f62a7454b8a9104be0b0a3f4c28901911f8e15d8bf28fc311e407a811e8fa71f4c19747dd857234723edc2cb05520bb23ecc4790c351f5e3ac874106721d223eac75f0c661d423e9c049008e1f3e26585368f9301dc1f547c78152027c08f47c5855a0a823e0c13702e50e9e1d387bf85f60e0a3dec5f70c4d1ee62328d7c8f6f0abc68e47b588b603a204cc09901a91ece18485d2894311dc1b884a08c970264083864a8f630c9c01e85048f5b0aec09086370f4702746be47a1879e15bc18483848f231c1c37045dd8bbe17842f185dd0c6218bc3c887e10fbe28cc4b88a190ee20b3c25684ab0f411e463c8896d0f9a1f3c5108771059e127c24e87a18c4e167403f4793855230323c8ccdf0e32126c106877105a625dc3c987910b3601fa270c6850d1e18ec39484e10c091e7e4168801016221f23c7c04501b6005403f4789901a01743fb47878552186a3c2c5f30c491e061fd85fd0ba5) (q (ReplayFast.packedGroup 6 0x15342a38551147d14e61ab8414896b21ac2a2886486d724b44db80b111a10bd629f854d0a96279a122c9e1190a276a0f5c0ab0f71076e1fe846a827b135c01041158a3e3832073c1451aad025e0518da4812b160c26c83770aed01de09e818280e706f40f8404583b6009e01d80628027144c0b940038faa004c08a809500060d4c0228087181601dc0408b5a8007025425d80450086004c08a8027149a2ab455d81eb0586000c1228a7880070114021800300ee339c0398ab3071a0e8c55582f5156e025c083845b06d61afc0734245808a010c0098083155907ae0228043155a09140f54095802612d40228043157202545b381a501222aba25ac115002601141ab8087181d045e24084268027045c08a835906a6004c04a808718ee06940448c5e822f1f540098095022a010c39a87630c16112c08b8749097610ac58f83511669004e04a874d0025123e1f984108027301c04a81150026000c3a887390c12112c22687d30fad10b624a84be87cb12ec1d6c459095d079e0d281e68757119c07e42c3897a186a03bc5b500ed034e22d864a812b10b40218095161e023c5654095808610b404a86550f9212c425d848f16210256021842d004e0114558809501a610a43ea8043008a10b455881150e9210ac25d8b1080ef0eac03b8003075a0f9467382c30c3510b60438081022a0d4c03b842d07ce2ddc1d68c64885b01240438c2a882b10541ae835f1a051056676836119dd079e0cb8500822b1054024811518ce14e463087270ef2079c25a87430092299403b836118f610b41f244b5809212d23bcc0490006019c25ac4b50e87069463e4727809202045be45398112105225ac36106be31ec1d68c6e822b021c20a407380e6003c0018115164e018a216c4bd0a711056024804314a22c2c56787d5011e2c9425e8083011a2a1c57f824505cd0b0e009800308f62caa124c4ff048f1734213407588ae115424083fb084d009e03b807507d60b0c01380490086091c5858b09069e2c3a123c02705861054123860b085a1224024804500ea12d2123c0490086045c58c8b2506b62ca208bc6ad16420d3c59940758586009c024804300ea09245678043159a010c1a88ad7022e0694564411780861c9c5498743048e1de430d811714f51de6021824514f51c9e1a7804315a5092603a82c300862b2a03ac2c3004e01240218075149e2a6c5858b09069e2c3c25e808304922a0a247c04300922c2c0228ab10856123a03ac2c3004e10b40248043048e1d0c03a8aa10092010c3938083150d1c9e2448117097e14e6122861a8493091430d8117973e2c1203ac02705861d0c21684b109121c9c25f8117089a111c122807503d610ac3e885510fbd01d616180270e8610b43938489097e01d4122c07707620f9a03ac0750586010c0418a8c80eb045c223842d0912009c16187430e4e12fc03b8075008600440cf81a507ce162c2c183b1038207ac041842b150229fc53e81cb0ef5045e2168489004e0b0c3a18727097e010c08b8c0d0762020c53b41178a72009c2168489001e000c0648249022e14f4287828908a62ec428187e50483012402385f90a6d045e161842d008a010c08b84290856114c3058abc822f009c161842d022e0914229800f0006032412080c509121d0c39384bf00ea01cc0088c0d0b16160c1d883a1038204841388d7d053e0b940218a7b01062a023a1c00f000612f423d847f018a1052393c42d004e0b0c08b82470c351bae1a78ab88d5b0d54602441580862a5c55242478086003c00185db0bb2032452542458086003c00185d50c16112c2268aa916421eec0628315062211fc3e58b950f5d07ae0228043010629e208bc0450086091408b81eb151d09160218351153e07ae12382b50829045e21580750086004408b824503d6067c5548a8d082a1fb40cb8b9f055e111c58381bf0ef6073457d41eb808607ac582819f1551045e21584890d5a1bac0d28727048e045c20a47278086023454c46ad8c2e010c5548b2115c6141c12387ed173e111c356878b02a21f2a375c08d034a185c03a804300222a6457e8adb1502091c20a8b9f055e1ab40df8aa68d5b1dec5d884470a0a1de418a87828a730b0c0138049008e010c5758ae715d20d445788ac70086011c0d2808d15c91056007800301850b0e20a82c30092021c6334415882a0d7c16180490a72021c63e4539858601240d28089010e318225ac4570a72115220ac2c3004e10b4024841519da0d8425a804919a233bc3058bf509121ab42148453084212fa356c489001e000c3a484470eea031225ac04919da309c25a8750882b1f240248027058633445fa800f000610543568763089a1fa2356c5510ebd123626584fe882b009c161804907b2334467783630c161adc3b183f58e4a308a161c35906ae0d4c216802700ee01243e682c317720fac21583f4858710b4013835306ae0d643e6842b00ee0fd41f58bf9004e0d4c1ab835900ee10b43e6842b07ea0fac67b84890e922ec435682c287eb1d24258844b088e1d8c3a28c230e421b3420a83f507e6034c24686eb0ca91ab63a18bb10092011c02285f9088a14dc20e860b0d5a1d8c369872718451f360228c1518361d3630587398ec61cd6317875e8d5b003c00180c908a61d141208bb10bf210541f785d28a73107429c42c38c16) (ReplayFast.packedGroup 6 0x45e84d89855e30fc07680f50596088c613c7391c0604fc6a142039a96080c44f86331155080e718820296fb378420b42039c5e228c7178c271b120abc2628a3f112a17bc61f82cb1872038431f84890b1e389c43d83f308be1b7c37086c30e0e38740da829f042e2df40a8890d040623d2713ce27128538be7178e318892309a717c2af187e309c2f78c390912038451f86331136220c680831510d1309e1578c3f01ea309a716c6f70da6123a557caaf18fd38ae34983968c87190c3774e298b1a186a713c93512560fcc712c54d17d13046157801b1821388e31d86ef1791388610c85e90db5387e070811e9b1317bc1578223050e092c6c4860c9c3b13142b14e1b82a2196a70cc2070c7d385e31f83d514a13856253837108d9384e00f840c9b1f105c557877c9a03363c6804a8f86d20e5a335c15117690a961b48317091e2a3c36880e10e0e19ac1524e11862e2fb26a5c7831a95383e1ee83969c13047c0908e07806e0322701c2cb0e7237bc0e04dff8b1e12245d94def80fa081c6f74dfb81da0f542574def866e12bc31547a789162242001c0030f4d378e1e683869bbf059c2814dd387860e1a6e0cd7501c2339a6d2c60d0bde11426c7c6df1b171b3c2474d71898e0c443894d658b96183261fc2cb187d35761e68384990b0c446a8421f8c623212059c58f0c49000610f80010165355e3198a2c9a97310c6a2cc5d114d310e3188c42988b04fc6224d1d8996140a640c45d1902118268cc7210c09344636386d09a030fcc22f4ce787e6344a66cc009003e0caa51fc4a3147d25962f185df12c932f626881590a0932ce51383f3141132be027805500e2362a656c0030e8108be117829e994f0d1429a4c9d80a2005c6074c278bd60b2c61c863f07aa12bc0368c2699370e1c646c3cd079e2eca642c62f128532060708afe98eb131c2c88562923b178c2f0891c832f0bac0cb82ec98cf18cc4f64aff89122bfa632c05100a60a8a630c3fb15cd30460788c0e964f0abc59380f1055e2c9c60880ed01b508be11782310041317e028804f024530fe15182a100a630fa565cd45070e2b2c2224aff95fe30e262ec63311712b8e57183be987f172c61f4c4985960baa622c1fb0381309e0958c26988718bc4524c3f8596359c1518c3d840e189a61dc5e10bc625a2608c22905ae17dc60882728fcb0a7c3f285d298730b2c3144c3785f60e1241fc277107d30d62eb822f09a2174a563c3ef0b762b1c2134c2d8a6e14cc615c3d30689309e03c81311acd306e2eb85870f6d1dee16287930bfa0a043bd4c1585f60e225dccbb90a9615444ee4bb99482153c4f446bf85521afc5dc4c1381b21112608c0e7053d303e15282a1040a0702606c2771081302e2e7829e981302bc3ae4c0789a205642804c058bf2174a376c2570e0a1bb428b4bff88ea0ff45fac041007a109a5f7c229054d2fb63e1877c97d30c543bf87c38f861bda5eac53d14312efe2f38d6c8dd30c5c54746af8dd21aba4d5c317062a26aa3e8c31716d91f3600d81c08f7b18543de87d1079e1f32335c1b50cd52ee616587ae960f02c45838c7e960b2c1437b42838be20a0c13540f781ee0b6c6e7846a94cf08642f3863a923f177c48f43258a0e14041928a66976b086411c4b2b855e03d4595477b81ce1dea5d9c5eb0c492ec60a88238973f0e6c3a984ea97370e6c3a9877c96fb1a24361823909d209d429e860c8f670c1c3d94b758a7a19a25b3c23b160a1a325adc05d07352cae23585c30c352c9e11482c505412c7e2e4846a962b00e40324b078dee1be434786d3160e08f2588c16303e12c1e2dd8416960b1b4c20c4aff8b961fb257ec3c307090f2e18b8d5086030c041e583848f5f1ebc3144ae78bea174a572c5ed0a75254e6d7823b0432254a55dc2b315752b8e1c583c307812b4e2a5854d13d52b461408268959f0acc6fb4acd813a030a508cd790531281e50386330c5e2822503ca070c622842565c07b01b12b2600e800b01912b1e057823a957708540fc4ab7880a00820a4c1491bf92ac620b8aaf8da61bda551c3cf040e2a8a556c5f30a752aae18482fb09fd2a9e103862a9547071c00f838a95431c8434386cd04762a6e2dd84128d7f0b2c35f4a998aa6123254bc60b15952a560108231080e174a547c3f30cca35dc2084a8d8b7e186a543c3390a2929ee18a8d5094f30d1429d4a6b8c5e28da532cbbf0831080e2a6877e828b051410181c68d7f18ac31485f30d7d29462f58628949f14fc25b47ad88fe1eb2291c43b0a4514e61ec853880e7161403946ad86b21ab22d4c47d0b51077630b81dc8f0317643c04a4d8a8232323e4c4790f910eae09583aa8fcf11f43f34a4b8a7e2f8251fc479190109ee051827a93b70a1458a47ed8552352a39cc2230e711fa62c08ad083d704ac0f543af82560eba3f2c5711ab91f7e1018d188faf00e40b647d3870e0e141fe82fb084d1f461c38385003e0c1c53581c48f9b1854312862b0b920a7423547cb85960bb23e4c0f508d91ef630b861501ea1eee23585d105491ee61ea820700fd1ebe2e5829e8f1705440ea47838ab21fc23bdc22904d51de62ab87518bda19a23a6c2cb0c4d1d0e16787bc8e730aac14f4727899a160428046bf879e081c2b9859e8cab04ec0bb464b89462f0a304c8ab0b6b21cc18b88828a8b)))) (q (q (ReplayFast.packedGroup 6 0x31271fc5eb0c4a08345284e3d856e057c1254e3b8be616743134e39899218aa71bc0b11b5d38d601f832a9c67127c25f4e318c4e081c3de82a3015203f2717c2eb1c4f0b4c168807e8ed70b4431382010ed531261548c489c4707e40fb8211038d38762bc87df0a7538560278055077d380e136818704e537ee2e485cb0159376e2fd8181185936d6267831f09fd36260db8dfc9ae709a40c285011adf173c2e3826c8a5714ac2e94d57856a18da6a5c3f3082d34061fe84011af931a60928121013a31a2671c03f019105ae202830a82bb05ac0ae41d3836e074a394c68f0e521812653c31f07fe109a60dc055183527f607989fc802300446534cb383f606fa64ec1b7052930f609f81c49877088c1264c27825235f260dc2fb004130461e98444981f08140e34307860e0e0a0aec2b902b930361e8834681d703ac08f4b039606330c1a98cc6828711e420580f3028628066ae846e828711e4500846b070a03cc0a14bb181de11aa0aec15d150e02d41264b3185f22a1a595c26f164f029c2e94acb86aa0d845854aaf816a0082553c21b0e252a1e1128227004116ce11585b294d7100c50045b3845a0082208c5b30821291e05f8250947f17f4203822d0ba528e611985d29457188c0978268944f11fc6fb4a25813e02842e94a158b0a186a502c5530bda14da501c22d04d5280623c846892a3086c10c895093ff182c66a49fd881611aa3e3c7c70ba51eee15d84cd0b0a06f42bc89fd01ea11e43dd8623054527f660d84cd0b0a06f42bc857d079e0e0c17d81630a09252e23f861a85930fdc23042c7858e0b22491c4090709191e697864706de19ca3c8c015140100462fc85328007000423f82af0022176430d80030b1903de598823880071e4400082af05960bac13a8003124603da3c8c00108fe00442ec82af0c361e442c6493d98322acc1ab8c168f23000422687630f22248e2e580010e760abc61f82cb1872189c07682ed093a080403f4791800211343b180f78e760abc165893d01ee0bb414f849d1b85000e3178002885f0be41a4430f898a1582152c1b1006606aa07bc93d055e248c2708774819f150c523401193fa00445128a05055e30fc16580e101ea0bac13a80f7042e172c61c8489019e0fcc22f86df0d1218bc4a58bb11231033e3178a2a802327f431784c500020abc4b18c3f0bba2c9c07080f50022085c2e58223187212240678a151ade289a067c90312ce24dc50189ff02a2033a008c001055e0b2c1768c3f01ea03b44b18b2713fa18bc39d829f03f607040088a25061e285451382a5106610bc3c88960944f24fc217896e861f240c4b38937043205441874a25855e0b2c511c28505d528561f983f11429285e14082ea885f13142174a138632092a502c62f141d24e618b893893fb03dc4fe85c5000211fc1578e290b96000439d82af059630e424f82ed0c4e08043b18790940300140648c5e93fb0abc1658d7292f7164454349698b1a2c3207bc96901ed25ce557848e92d300044b1c2cb19bd253e0c5826e8f930a1c175440d898a054410c8e2281ef24f407b800118220abc64e847f05960bb414f81fb03820024008801f081a1e4467181250f9216fc714494d893a1dd24a0cd8d149524f615782db01da0a8249cc315135d24d618b89348f930b2c3e485db019124d618a89a292470b64553829e8f931f9431347bd85b230f414f479189c21dd424e807e89c30f8c03f40f780020abc64e847f01ea12541508c0f01ee1f2459582d900221ef470a807e84831e446894203981a20b2000c0010b96080c27085cf0b960abc1658c3f1872189c02880ed09560bb417582010b3e0694120807e920b378c5654203947e080a270c2af059630fc61c8dfb0c4d000600085d9055e138410140cf87ee033a101c20308a91fbe2fc85d3027b135409e442f8bc610ba3bdc4d702f614da39cc31b084d02ce24480b289c30fec16585f50fca0cda18cc15702ca0082187c1b5053a0bac1768275041e376c11c40019a96000418783190c5e28ba18cc631061f00041018d4b146218cc5224001855e00042fa8a3f0e720c3c18c8c3f1872038424484e10ef629ac262862f144a17744a1897107e608646b7430f800228fc39c85f504060abc51c890f144e32cc1658c3f18720c3c0708489128a1dec22f815112e61b7c10c8689047209d417547398c62080c40f831900020b2c39c83f3040613842fa82af187e30e43bd80e10912117c36f86890c66253c0a882eb04ea08e410c897a8e73080c51f8d5689c328fc1578223187e0b2c0768c26891712ac31243198406281a187c2230bb630fc1658c3901c2189c39c84890b1e1f940da83ef1c3a1e4422f4001855e30fc07a8b2700020c3c18c8c3b1b12122c50b8905127225a450984c502a2086413b83f30fdd122e00083190c5e28dc000830f063218bc6c4894307e22c9c61d84c512e210be10c82770c761c4c270871f0472139430243198002080c453430f855e30fc07a8001164e080c5028a09120227f45008963098a30ec1fb8d89126a0544067c21904ee1fba000cb27055e30fc07a80e1040604143188633019e36240008a23055e30fc07a80e1116e0fc42628a2d1b6a1b7c710897a819f18c44424001927a25044a6892307e2122c6da84c50bd2340421786df061e0c6406786cf0db6) (q (ReplayFast.packedGroup 6 0x15c42e940998856144c04c41c983222d520bac513067505ce1008da682ab069c0c78534826f18f432a4011802203465a88023811e2cf2008c02300222d147908b551e2629dc78c8b41034606645a38b3f1c8a04dc5a4812d1672096c0ba850f00160132011c011168a3c4c53b8f19168219c469c86a300462ce40d18b4701a2096c59d812905822d22011cf19168204b45a4812716763c4c53b8011168a066459f81370ce21a8c33686671e422d5403c81a3168e37340268257171613940048023057e2d0c7528154802301ec1f58e8b08fa3c645a08f2116aa3c4c53b80791b9a013401984e51d5a00240058023167e04dc28781730cda199c0aa81c903962d0c0e08583077e15cc2ba8b570022169451e450f8a12143c6908b4c9e433c4c53b8f1f967a069c78ec08d16893c6e67581c69e333c545a2818f188d3c5e03d83ea9e2b023459e4f13810e2cf2788c5ff08a93c3e0958628988f311c59e4f0d88f6109a626c52d19b9311e0438a7684b309640c68b46986f06445a2417783fa07fc5a08b490276097c04cc1770ca20262593c0a5164d2ec61728b4696d315740e34b4b808601fa405c2ff18991af609780da8d570bdc6de86bd0d56311c1a883591696373453b451d834e14d21cfc39f186d004e0098b4c8a37147428d47978496360401e80c4886b2da43cb43a5887610d42e9407780ee06ca173c3a505cd1fd640987f50162202a23cc479176131e663c8bf898033c34600839316a13c361ca838f169d3c2e01f80ca9e130c1c1c18ef30ba53c1e05480fa9af7038c6bd4f0586ae0d3c5904f0387f6301277fc0bf1dfd1906320823c9e0306040d84eff8572120c62f4e158b0e38525dbcbbd176d385624083211c293bf624487708e3b013c029871c9def0d841af8bf897b3073c0e68bd88e6716143994dd98b96173c29843e985560fa40064d898b3e1d0a6a0c05d0739308634a8d8897df0acc154800c976f2f543b244158a7a0d6420a47478e8e2eda5e3cb731842042c5e34bc180e201b46ec844d089212ba5b5c05300a208a46a04adb97de3bda540cb6b178129fe53f8adb14fa072c5404adb839a073c56d4ef796fe3bda5f7c2cb042a0032272cb3f09ca2d2a16bc05300a20b5c5f74efb8a7a28ca77cc423065d3bd62fd8ef49def2bcc737800c95e7014c0288af29deb060429b85cf04d52dfe029805102662bce15482a295b312ec69442ab80a601441558b7e94ff29fc56c81d115e53af62f984d31d790c962c383249de7007c00e82329de3161c27f474f85621d3a123c4810642091c5764edf85763b7a777c371092611a2108c58b0422390c27083711a5d3bb6029805502a501960de82ad00ca07da0adc4d102b62bb2775c4a30e613ba6318862f12e13b9e31988a69043208441d80b10fed3b961b98576982330443124ee3873a1d4c2764ee18b7208e276fce4305d93b760de87929db7130c6c6cd8d09cd3b6631788329daf26f431789be9dab18cc4ec4ed38a9a21aa768c83502a222b2767c8290ffa02c443b4ecd843606dc14c4ecb89021a42764c28718913b1e2698ec58b2a15e2016c5d9057600b2761c4371a6919e615982cf0cf13b0616582e89d7f0af414a4ebd8b2a14c26fcc0091bf13aee2ca87428a03058c2c485009d7316545d94eb78bea12b43144eb587aa0f3431c4eb38be61654299497b8a8e25ea758c6150c2e0482757c5d908ea186a753cbb30e1e18fa6f2c47308fe03f26b5c6150c3207d2017c02f00cd351e01c80668c870fcc262831709ce0da43214c299aa20fc46b543ab87ee3792150c585037a0a8c14f85cf01520eac2be40f9807a351c06180f905412da67538b69021630a2756c5870a0d3aae24a8c389d53120c2134ea7821a2da2752c1c9051a06fa3bdc5f90ef639840104ea38b3e0f543144ea1840e071a74fc3c506952f3e713862897832d345e7810917812da65bb810716d130c6086810b18613a7600d8d589d37006c0614e9980320cb274bcceb037d0a76094829d02713a561e687be9d2733ac6ac4e9185ee0cea747ce8d10d53a267448e8d8c5e21a2745c07b07cd3a26226886a986f0f0c61b4e8780ba207a742c0fb1cef001c73b4e83843a0a5a740c275189139fe13b88329cfb04bc06f4e7b850239e616782ee9cef00741964e73803e00747394e75901218bc4034e7384660bfa738c0310191357617d8d5c9c9b16047264e5589963952737c2b30cf139b635081a89cd711cc24a846a9cd3026c06e4e67825a037a732c0b10eb9398e23a864a91ff2f5447f862f11f93596020816c97ab0a2c5ea4b9d8512059c6b2824b0c2e2e72730c4d5068614da72fc27b088939762fa86250946396e1e683828d23160c6fb42798d2209e272cc3eb06e60efa72bc2cd05dd2e765ce860c9ca30ac47284e558aaa14020d5c779051615645198d0d0355394e13e8d809ca309f47054e4f8082306a535c4a314d535e66bc845e8883110421f8cea829b070c0df814d0aed3936266857883b711d40ed46b38d9a1aca725c4d30dcd39261a98cf69c8f120c6ad46a5855a1a92502c4cb0092011c5024c3b8b12091c2824c0b8dce06f460546e78b0a1b9a551c57315452bb62c38aec80e70ab403949fd88f227f21ddc2ab18750ee61dd86150771391612b81709c87084403f442d88e610b2720c03f1a9e) (ReplayFast.packedGroup 6 0x145626185430a291f1624a8bb28f83162415982151621106605884188f6b13a45bc867684c704b41318c628daf1aec03f84a9179d1aee2538c8a88f3129423c46b18b2a18e42bf85850fbd1aae01f8ef88d533bcc01546a385163122064c03f0846353c0644677843608f233acdbb14a119c62ac8a328cdb06a4104c209030509061b482410ac10a9e16782a68ccf160c3db40938b02024a32cc2a91d81195e10e87148cab128c2018abe8ca7054437886871dc213a2328cc5701062e1a322c4391cf916f626185e50b7903de10d80f68c7b0ac43e4462d8be612742d8c59b0c4912de2a084b68b4b179436b86fb0b61099e1e682668ae30124598456381f60404095846887232c741c88b1a8a8b0ae4513453180560d12295c00900360312293c0bb016a04f2292c55714651476401887f016220ba287c0b114c914362f986288a17048401b811e8a1300f401c812289db06dc63a40a181422ada272c5631ba20a52238c585159d0e9e1448e3c83ef00ac1a440cf8afa07dc1e783a6802300442a280cf0a9e152451e40cf8a8a033c522442b892e11e21f2c5bf1775033e26f8545019d025600f81bf038a081c04a43a394c2140a1b6c585037a0ab40fb434d850209b219ec5030a0e173c30b824e86770c5c27343238646045a19ac2bb023d0b9626a83430a610b066678cb10522312a153c2b10442394413e8dab05d1099e17d838a84bf0b3c66f4259803a002c06141cb87860e8c1c340a5814a2e5c5c381cb1725095e30b82e884a70aa4175424583220bba0fec5d70fe507ee15a82ea839b134c266855a8393162c1f341bb86d238ac1d541778436054476681b70f16042c11e41558b12141209dc54f09d904de2c281bd0af903a61bc8cd281ab173c2e3826a81a316240b18e54814f0ad417640a5814a32a40e78c88814b07440e68c86814704a408d40438746019c0058afc80470ac47294011848a293417a89ec801f311c78f8b55176e010c0088f15168a06640d1818f167e2d1c5a0802316a205cc5ab850d0f8219c4351800f01461bfa007cf15168a066459f818f1682004478f8b55176e010c0118b5102e62d5c28687c10ce21a8c0d18b47001e2d2c051c1ff1692095c160400f969a3c545a28199167e063c5a080111e3e2d545db804300462d440b98b570a1a1f0433a86b1001e0f0c1e38b4f16a60cf46c9842901b62ce204cc3c907d5024e26685048027147c69181150b3e156c18285810a09003e0518b53001e01f404c80a51682028c5a980a7169a004c59c809300463c545a88b4502aa08040fd80d516ae2d0c3298513026d02660528b4101462d4c0538b4d002210a40118f15001e2d445a2807d0976055410081fb095e2d5c5a185130caa2f2c04c40a5814a07f4272409981322cec0538b4d08b2119c6de8b4e814b028c5a9800f801e0054008802300fe0f1c5a840a381322cec24480a301a2094c00d80a5168208240c18a57015602a4153878481a302945a080a30412029c5a68f1504ce06ec5a280d116ad028e0528b41014e2d34007801500222d2405180231e2a2d445a2817303fa2d5c0dd80d18a160722051c0a51682028c27240a59e2a2d140538b4d01a22d5c28980e9014e2d340098b39012607ec0ff8b431692097c0528df481d3004c59c82590375034678a80d116890266272809916ae0346100826681331394172807d014e2d340688b410a26004c59c8093002207ec0ff8b43169204ec0bb829104be02642148da316a619b4011865916a20f9407442e5814e2d340688b410a26004c59c8f1503762d1412cc25f04b62ec45a441bb814e2d340098b390126003c00a8011004601fc5a883c707862d4c3228b4e81a3029c5a680131672024c00780150036004406880231e2a2d445a281fd1b7e05cc6e4818307862d5c5a9825303222d3c5aa850b0c8903460688b551e2a30da068c0e1014e004c29e80d10416099a068cdfb1bb214c42e680ac814f03440538b4102fe003c00a8011004601fc1e28b50814f004c59c80a704be2d2412d8b471e2a0b945a2415580262ce4007801500220552068c01d01a20d1a0aac70f169236fc12f8b40814f029c068c3c501a1029e27280131672024c00e842b03fa07ec5a08b43068a0d1c214850901aa029632886548147004c12c8b388027029c0098b5704021392009c0a71e2a2d140fd81fd16862d040aa866d002614246ca401382aa19b40538f15168a07f45a081fb168604ec00980a71e2a2d1405181ff014a163c03e801d069a352432b415581462cec0538f15168a07fc5a481fb16860a440fe8b41027601f4049801d0cee19640dd80e90aba157c22c838b169d029e00a800f002201fc0aa80a3014e008c1338b51078e0f0c2388c471676008c5a883c3169e0f1c5a9845b078a2d5c59e808d168a14745a0802316a20f145a685131131099e00780150022008c03f83c916a105560aa826304ce003c00a8011004601fc5a883c9078e18b20aac0a7014a006c52b818302aa2d3417bc5270a5e174a0aaca57014e029400d8183054e2d5c28480a3167610ac0aa8a770126006c011808916a22d141e183c703222d3c5a98b5505ee116c1ac833b0d561aa45a186590d761ed41b6828d16d1055619a815509cb3c7459e442b801e0054008807e854f149429540e78f8a039c15342bf8c3e))) (q (q (ReplayFast.packedGroup 6 0x4419483f30a2226344f689e513be16d42ef84c3189e32d41498d8c8a230fcc0ba855b00220ca415f8317189e33bc65a85750526038c288892d8c5e279a288ca6d098636346d385110c3615a467d4575862e15b64c485139c5a1a0a0bac5730aea15b476b855b00220ca41f9817513da27944ef85b50f92130c2ef8a6d1386363410b8ae682eb156c0088329057e0c5c5368c4f19de33ec0ba87df1946144c4c480e31b4e186a0bac31714da34f2082c10502ea2164148c25d08e20a444e389b3139a272449a88658d061bdc31986d3138a112c6a889c085230974148885b0f4b17ac18b87a513ca123c36886f516ea2d7a3d2c48f0da21bd434188648d5f38b45af42918f4a23dc4ef82910c66274414586ae8e23277c3d282870c662744357c593093a197e2cb8bb28b27011c30b8e2e852326dc4c385d50c362c3415a892d06d6234402e80e30e2230fc32f4175820a35ec12e832919f200442ad82bf1dae15741f98317196a116c6278cf302960a441498ce50c4615fc67d84c109b236346068cef0a22164c748414b862e263c4c486310f92261424d8980820b052c08285d50bd618fc675859908e206fa082cd7b0296278467c83670ab600441948175057e0414357897f11e2038c02e806916e11abe1f9831719ca313c0718a73051d0d9e2f98ad482eb0ca4008855b057e3b5c3ef855d07e60c5c6728c4f19e6116c6518367051e369c538856b0c4e33ec2fa8c3319de144c0ba85938d5e164a147c98d13da279414785df1db5369e31782b511ad29ce317898e94e329b430d49e19af60acc2c28329142a17042bb85950b2e00442ad8a7114da0e3c1f38a72829708140a5860f0b0a3a5c2f985eb1a4e18844f08d7b935e18bc4d649e193c233e64e68a758c5e273a4f0c0110652116c49c89e114c718bc4de49e1862e0afa22dccf919e6116c62742bf93c218bc4ef414b840a0ca453a81bf029a052c3118595057e17545314a7588e20ca469e85c10aee188c2ca8a638022156c5388a6314ea29b422d89c7126a26ca3d8c3270f62109a681c06b0e6e00e404949bf82a2293a14ec47706f203a414e846c927326fc49c89e08adf11cc24a85cd0b8e11a42b78bc2995b208c0a888628de7279437989a8823b011c08e4c358b2a392a5e1c4950c49284e0238a12964f12746454ae58b32189a557cc390b9211cc35fc6bf08d11db622985f5178609ec3b64a058b2a1e124bdc5871a551f5602380bb155d1d8e59380da8ebf134c2c2857f0fbe2b921c8c39115091d6e1a98ca08eb3131c4bd4755983e04923a4c5830e8b11f45864741856a0bc239ac5d908f6186a023c7d50e6a1d8c2258749089a1d043af874507e21d6450280470eaa38943ad4759995a09d42268745143214f43a0875914ee15643aa4a77862a130c53b4bd380ba075a597c475165d2f1e15d80610b1607e25dcc6d10a7e130c6d84b81817e0ae47548b638ba20932024c0af0e2d011e024804709a616545564683898614fc27341778dde1be434a86830d1e05da5a2c5f3039a16543c28b010a752cce31889d696530c4c7714ad387ee35ea29cc539166639246814a958aee15f41038e968a7314e45a28b28949318bc4cc46458c8a399c52842498b0e0c8424082488e8f175c61a8a9482132d8c3a34107820e042c0848bd2820f003c0838b8094872ee45218ad314912d8e5e3810d020e2d8a6d1c68303a5365602e800e86570cbc1958d938b0e2fca498c93116ab18bc4974419883202c45aa4cfd975233f41c98cec88c7118c1e68306945f18c451743f58dea0fd26bfcd0f084d35e631789909acf0acc17646e785660bc209bc137079e1b9a6b1c3131c1d1ee602987b89a9304a414d8f0694f336ec53c86449a7336dc30245418a822fb2691c5d91bd50a7e16582a9053d348667d8cb50abe33ca667c807016220ca5eccbd9001d32c6239849308d932a609680d8856f0adc0af825099130b2c053427d859e09f41754c878b96173c2994c75877a009c1db46b39aa21acc1b14c6d87b210b2635c5f7092a18a262cc30d158d315e298853a9897378438b4c47825603fa61fc6cf0e2d30de3948dae9797165431c44db8b66008426d87809763001474c4b9d809e07ba5cbc63503dd2e4e00a80c2815b035c0564b899af23a0a5c3cd4f1e152de64428809016220d25b4cf071ac603ea5abc993118e02c44924145832205140f747a18f4211a25aacde104792d4e20184a30c9617d43148ae702523c1a5a8c76d07f310e41fc8bc2969f100c2518eeb1cc617d452983f9088a1db42ca8300969b172c2e285d11e352d262558c6c968f158c23747b798ca359a358c4d30d61199e33387b6968b0d547824b438bb23c0a150c2ad0541050e00d81428007137c0014b3980f22ce21f2c47d07c90b962fc82e48e73120439c4b4188e63bba33cc2810cf12cfe2698eb2967b17e47304a5388ea294a093c58118b1040e0938102967715645ce4b2b85b238c253cc22d165517b62f68a788287001c0a14b3985a237ba598c2a9187d0c0e17c8303084d2c6e01e8d7e96230b8c30d4ab79712335a3e4c4c30a821f223dbc0010b161eda232c5d10b9230e423287ec8f931f246a84a7b9906182c6354a778f9229ea52bc17d0302167a526c0af1c3d29162658aec947b060456847f38b161cba3e4cdb10da1) (ReplayFast.packedGroup 6 0x121434883d708a210cc10e863311ea27540db8bed052a0c3434c83d10d9e0122219c63312b90f5e14382b105d60906120883687a3011c3ee848505620bac1698af704a2173c112822718a6142401081231c4e0ea45a4816a875718cc4e843a79d1e02ac2ea858b056634541b54387859e0baa1b5c63310c10c1e3198984820b04145e44291859e285a13ec285056215d2120c04705a20b4c270804705a20b4c15e8775091212745c480e10c9d052e3028d390e42138c5b641059b461be2081c2b104f9032e1b48332815702ac42c40b3808e0bac1698e4305e102ae05580b310c6032c4d989cd126a272c31989c50ef227344e4844b0a7e27041f88bec8197218c05580b30196040c262814b0f3a26f431989b50522041446580e304820fdc22589b084830904689858f0dca18fc3a1869f057a3a0c4ac4291937a0da44dc874b08961c1438489b10dc60fdc2f283ab0db6122410e877112b1052e1b4831707e6123c36886cb0e0e35d41878dff08b9040e43180ab016626ec4d5877902050416023862d0bd6175415a8a270b1a1dac0a58104820727a428989e281971de418340b39af63b5c05580cb0be6040c15f8317052227344f489ed07e61314059860112e61c4c0a782170436350c49740b386d20c5c059429194ea011c055832901960afc18b8291176e290c2a583690c66276431683870b5616b42d08cf1198233d4745817285230c5c14883690efa0ccc2d38766852318bc4f540b38c8602cc199414b80fe04ac5e74105808e18b423f8d3d0a163ac47138c1f05d9040e4c58987130626344c783f30a963842065c2bf062e04144e689e913da27941f985408157032c0a585d505220dac05589ad1342269c4d4853f09861fc408183a70de611c447741038c2e0a444d680510c160bac3198c2702522694003801d013a03fc225859306921d046ab8597191a127409a83d68157216c065814b0522218c18b80ab139a272434186f70da60f2c3da40ab90c60c5c065814b052217ac2ea810301c20fcc24786cb1aea117c2448bb314a2165c6138129003a02a405580ff068e174c15a84450ace289c228436b8196052c148830712f90a462f585d51d72134c0f5812b18a6174a0a5c0cb0296165426985f30c4a189c09881eb184e314c00e85d31cb6183c2bb414b9af63b5c00882bf020a0c5c4e686af13c9041649683170d0638b453a40cb820a170c2e485cd0ba2052c0ba80cb1d7216545e586b106ce09743af85851ab200ac22083d10bd9032e42c81050b9a052c0ba80cb0c2a15f402985770b2e0daa065c14b060e04140ba85c30522032c4d989b708e210cc47885990ad632ec0df861b161a002415a892900d6144446540cb829604141f780cb062e116c3d289c90f861a0a22dc0cb02961e944e640cb820a052c0ba82910b8611c406584338c7e2ecc6ac84330613006c70940cb8b3215ac0df80090036032a183c9870ada25fa0a5c1050ba217342e485c30296165414483070d6214ec502802b087e2d12183c5c908c61892147ca7313190a2675e8b3f1a4a1ac20a5cd7b1dae0414008855b0b9a0fbc194814b0c2a0afc18b8c4f02ea0c242bb89cd051e116c3118ce482eb172418384631915052e08280110ab6052c1f78329057e0c5c627817513da279414785df098633946c682cf043a257a0bac92d189e1a0c31786f7139e1b4c07184171b4e235c057811e82970ca44c3897f1306263c4c483170f92052c318898108b6261418385970e3104160ba877902ea041414483a7935a1e6c31989a506d612e432f428982ea041414489b713721e744bf89b30bd6184430a836b0b2e385c646857b17661d0c15e8e93095625641d389b1043a1a7c1fb85bc874f15ec2bb81b50b9e37f41d38928851305d443183170dce27344f283f30986123c36886cb0dea2d7c29e8a1914660a244af8a67125d1b9e0ba8863062e1b9c43289c88f6b270422587118c662712373c1750f4a218a2bac21505e115b618b89830ada26321b5c0470c320a2c7174175820a184430a81750be6134c2ca8bcb0ba6189c2bc8d251bb23a4c556819503221b9a0bacd7b020a3b5c2ad801106520afc18b8c4f19f20dac0ba857486d726344f680e311aa18c423f89d6861329d418b8c4f08b6052c0bac0e30c6618bc4ec847f11ad0416082836502ea17542f58c8d07060c242e982170ef20dac4d1897d135a26844d389a907e614fc261847111de1bcc2b48bb30e8612244ab8bbf08b91bce30d8b0d056a249c46485b582a202c43da436b991a0e0c184800b003e17ac2ea805506d626cc4bf84710b6a15a43a18f09050e164a374c633136916d647889b70c360ad458688cb00d624a40b6851180ba038c5b0436b86ca0dac4e389cd139224d434186f70d920e6c02b847111e6017438688cc86d70d941f9851106d60c5c2da89e509861c4c24785e70da2257c37a8efb16bd16d618b83f30dd2123c07186d10d961bd43638d750d061bcc1cb845d11a6274c1ec84890ee90dae64683830612002c00e85eb0baa11c406585690e221d0c78440cb91ee186c58682b511a20dac065806b1b2914464c38575131905d66bd81051a4a05d428884d31a4a16545568ebd032a01545028579079a164a288c4d30b2a2ab475e8191032a1b9c3ef42939b161b120bac1051a4a33e476b81750ab6)) (q (ReplayFast.packedGroup 6 0x8543a042fd926620c41b4893e845317f42eb8bb70a7a13342c08727024e24d42808c0712ae1b2c36d82fd04522a524abc16902b200824a0c3e3097d0cf65db853d0a060cf449cc4cf09a2233224bc497097d24d62eb84cd147d07d658a81f4925b357c51247b98bee0b7c3dc492b900221c402e8818925311cc30d4927800e019a491c3fb08890f360ed83cd04dd11e62018478829b05342bd48f7965e3a140ed426f87fa11d45a3809d08dd0986130826e91eb17641fe85d291e700c421348f185ba01fa130c22104c2036c04d824c919b030446648ef826201fa46bc8cf11a7153c02440d5850206042fd82cf0ee228f406a8a7887ab1dc41ea874291a318c447048cf8c5e22aa466c0b90041094e16282528927124c2348b410eea0dec1bf8afc90cf18bc517464187e202c43204527855a302a050c2850776088c6a1815702ca21942ed80a1119a1b9c29384d30172219a466c0a11809232e2c183e691931014373486784460aa46a1828502ca35341dd809d0189217e107885e90cb088c1428e3c90bf0af4053469b87e62df46d7410f821e020c088456581c60fdc5c444eb842a39b455d42b7850a0ada15fc2bf0c71039e114812f0256039c1394393898a1a6434d86c30cfe1c1c275878b0726159242ec475169e1152424c5d91c8d0dae1b483f701c62844230404990d20dac7448048906f316438a480f82e60bba405cea30c4d1fe61fd86e68ec71d8c134428f89460a3a3f7c03b183d1eae3888626872b12ac03f439183d61eaa1c7c39114de0e3c1ca8a888f571eac31447e5859e003430847dd893e167c31547c3984e35f43dcc49f0c5116c62fa84ab0b611ed615a82908f57294c61347a99afa1c323d2c2d100fd1e761b783ea865b39cc196479b8b2a346a3b3cdcd035d14de29b8c2d0d7f3bcc29846a38b9a174462b452b8d4207a40d645138252118c3ba83b11d611106094811e80930124351844089c7144c3fc424f8a56093a232c4650d7d11063b3844109c51e56579869e8ef718bc4eb43af875e03f411887e48ecf01243afc96308a51d1e24a8aae8e270a146244047808e35fa388c0470f711c3e0238e2e8de7011c3a344db808e136a374c04716351b5e02386d68747011c1d140a1808e028209ec04702791b9e02387ee8a4f011c29346e5808e364236dc04710151b2e0238e4e82e7011c0b94211808e084235dc0471dbd1abe0238a608d3f011c6e34691808e2f3a32ac0471d4d193e023877a845f011c1174643808e390a308c0471c4d18060238c1a82bb011c0ae42c7808e0b1a2f6c047150d138602384e08b67011c2d94319808e0c62192c047064916f60238dc28b6b011c62d456d808e1c3a03fc04700fd008602380208ad7011c68745418e061bf2289c0b11045117e18b88588797125455f43ab892a39ac491846c857f34d429d428f8bea2d42024c049057e0f2c14789bd08b61ba2147c049079611dc15f85eb051e117c22d856d0756277c46a88f90a2627a4262828b143214f42a085b5125d150650c847708be23e44f481b70562040c175895f057a0b4410e856b052a16f44e1451386f219542c186bb1796270c5ac85ed13ca0fc4497830d0986179455343ab80920afc1e5845b0ada0a3c2898a190a7a0eac31985408bdb0fac6a9454188ee117c47a88cf0bda27542a084c5056216d449545ed86f2160c5e58b5913a624ac26185b487570afc02483cb08b60eaa2b6c049057e0f2c22d82b5048215b41458a1905d60b44167856b1722270a2dec3f10bd237ca2b6c2bf00920f2c23b845f04820ad422d828f075618cc2a0456b88ee17ac2b5454191ea275426281b705160bac15e82cf12ba087427285910a8115ae20184a309423bac325859f0a3e397a22dc78d08b5159e26185e51281152e0db84e48a831de44e943cb8796218431988688a270a2c15f43cb857e01241e5885a8a2304e423643cb90c62164225885d062e17ac24a862905a61e3423987c507961b44363851108da04e414585088a230d9463683968a13011c3ba81730e81118e7458774857f012415f850913da118c24a8ed488c727b476a87ab08c51426024862f0a12125459945098c5e0afc0248b330f52118e23b8307092a1dc43b642bf9dae0afc23184e39daa27b2231c2bf088318bc59942bf857e21a2199c7d11a310afe02484950f1a0afc31789af12720ccc1838010866711cc24a84410f0a28142c789eb066638441b283ef08d1110624a877108e61db2183c0470be618b45e7428f851e25fc4c3879500922634220897d08b60c1a22fc58b159d116e02384770bd6125471f8a5105a62f3c2708c8d19621dd409c4441860e0c5c22589811aa21b4437a86830ef22622219c68f0b790f5e15e8dac87a309dc41b43a7838e3a841028626854f134c70e404990b601244344241856a121434840498092217a055c5831d89012605583a710920124153836b0482203c41187f9195a02c4625867684830fcc39d81fb059e0902153c28b1d1d01260558e8f074e21244318287056217ac15382eb057a175402488f312b608741e889cb0b06345438843d1898a06dc27285910ef22722024c287056217ac15382eb057a01241b583f308fa112c3488837043a21743fc88670bd2038c26286db0d323a0a024c3f3050e0ac42f582a7001a0bac15e8a190a7a) (ReplayFast.packedGroup 6 0xc8459749cd864609324e5c3fd1402076a4e4c589129505765c08eff063e057249cc0bd016e1aba075c0d102c6162407547e59abe2b9a256cccf11050e56256839483e328ec19c89dc81d707c40fc8d0d1cd9037606e80eb01bd148e5768e151272091a24bc5790a450c8e2e8832285ab11cc24b40e785aa039a050c2ab01411ce616587e488b71d1c22d4325863a0c920bdc5cb02f515e62fa8b48828700740a1431d899e0c721ffc3ff0e71033e067857880270f4c009479784421e5a4e3c079165501962c28064845f319411747598bca1d620aec15d0f8d271614285550996059c6ef89db138700fc70049c19cd203741138af69377155468e432b8aaa0caa351c5c90d45051601b8031028a06a24d9c5f90b9e26cc2f6426f84de0e1403d80cd079905ee2e8817b1cd50cc601f833093730c54189886c91ef01ec47b450f8b361c3a13fc27f0a1d26de27084be84ff08842fd827f03020b3c135450f87d20ac431789a10a1d26d61f8821d0fd50ae615c8a4693670d0c29d49b1919a0c641284323844a233419185ec935f0a1415885d108020ffc50949ab842a06ca19bc337135312ac30849a78596202a4d2c47f1aae027438642af855e049216cc2d91c7516762f9859c934713d40f1c1e300cd2686142898f8c5a1c3a4bac3c707921e122cec59d0a651436165850c91a318bc46849719c720bb24b5c58b123f120469e48f98c62250a470c3c707921892395ccdf0e561c6246bc21912a923062f185df12e901de03b81b0907312a452947f98bc6247a2f0c5df0bc11f5609882ea8f431f1c0b281570f4111e623c840313fa304a3e3c2b90052094405d85ec8f430ae43ea85ed04991e263c48838849f089412747678c622302296c52d0359180e10e854a8bc317842f1896a8aa334441cd454988f634f229bc4730a9107d60fa81f0896b02c45b3406b8a6e01ac2ff84b48a93171c3d045378a921544458806b9d1a01ac06882a486d7162c691433d8ece34720bdc49511c101ae301817b11ae01ac2ec860310be05ee3fc860300d611ec2ec836b056a38a419e806b0bb2180c23d87f906d60ad471484cb01aa2edc29e85f30c5a111c30d85370b2605ec0c38d1d064e0c7c2b587c700410dae03582a5067a01ac2a886030ff20a9426580d510662114403881d10e6086423d88b510aa06dc2f9862d088e22441b5889b092a0eac47a88e19a9218a246bc62d05962cc464480ed0f29217e15485f305962cc43a38c390c4e0ebe09583ae8ff314f403582a50ebf132c4bf433d976e0cf44ed8d870d5b0c7c11288cc8c071544287c631114910562ec87f886b310543568b1906b62c92138cacb161e0d6466b406b91ae03440358a6300d6154444141898bae161c68a406b91ae01ac287897d02ce17fc29e8d1d17e6161c6a7818900160bec14281fb0e8234dc60f84531d6209c4613450f91ae01ac0b382850a7a2fcc2c38d1d1a9e0ac4128803f01890cae0b38d9280d701ac5aa862f0a1e01ac46b80d50bfe14f44f4895f11f209dc31889d7065611fc0a78bb50d161a1433f86950c061d7c4c64603836e3b340ea80e100ae1c32287c06b11ae03542ff853d126217cc265862f0bae257c46a8277043202c4732863116ce1a344eb830d0da613fc38b8bd10c2a27344c789c280d715442f988d70bae03542ff853d00d60ad42878631128611fc3af861b0b0e180c6a38c688c07175c68e8e730311143e03582b50aa2235c2eb80d50bfe14f431886030656053c287847f0c36161c42f831114ca02bc6a38d5690bf053c15a855101aa17fc4b088ff13f62ed43af81970d0a264415e8c208a1f00044b8890d146e26645da81b70d161a1433f869503a6217c6fe432b8be6175c68e8bf30b0e22940c4875f1ce506261958e350076355a035c55111ae18c4301850f117e23ac4a188e102d20624499806b00ba333c4c5c0c7001d06260ac862d11d620c42f984cb0bae2edc29e85871de20c7468a82a9124a07140db8989068a08a40c3818915ea0d6465549898c22337a470c8eb117e14f468e8bf30b0e24cc5c3873700ba333c007450f8a7a035446b85510c0618c42f984cb1312053c4c58219176a1a3436989a111c2268c2878806934718b40a784cb176e14f4186835f06b60c4427f88d90c2a164c0588641030e067438b89f1018e2cf455289f315fa1242470c8e113ea0c4428749a18bae3bc4186850f091e354447088df11ba11f44c7ceab16a5262e462850f061a0c447788960931314f468e8bf3061a161c5c38737131208646678b66931323b4462896100ba02c4007454f88e62d1a152c5510a9e22aa06bc17f054903565db853d11ae175c2fb80d701aa13342c081271b6a0c9c2d985d3180e15aa06ac2cf01aa17dc29e880b0c4e05f410082810549035646b85d701a91e862e684950f422f0a25ac4b510d1261e24e807e863b0c7477840d781ae26162ff8452930739340a985970705260651280c48a0f190c6b344f5807200f4092422989961f3c17c8c2c81af235c5db853d0452260406b8327063e16cc3c084f50a0d260612f897d8bfe115a283c28107aa0b3c19b8a570ecd035e4be88d70a7a141c27f85cf099e2edc4ab85f701ae0b3c701497f86423bc24bec6170521257624d84be8923128c248433d82ce0cf24adc40112ad256623f8d5a8a03))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0406b83e9135e152c1308d351d79098626985db06160bdc2978c4d04463a5c2bf4171802605c4158809b02ae059402a854b06fa022c0938d3506ee0f9c1664171842606146ce815702ca022c13c82610026026c158831b02060fa44d7854b09b20c2c1a081710e2632ca1a0c4d906160ac429a834100fe109430a84550faa12fa212c5db0c7215f4294822319650c6e2c1898084f3057c4d542619432022e009809b01160984158845508461d244ed8bb110c90986045809b0562076c11ac42304a1073650088a507ba21ba045c0130136022c0e682350126156c1588025044a09440608e5107d2152c2e585d11a6e1084586858504c206a465989e9061615a429d426183220bc211ac08b02ce09842ad82b107d2268422a408b8026026c15882350bfe1de459d8ecb03b639440128d3704a227042e782250182108422683ed13d611c46fb8191183e32cc0b8808b009105c669a89e681172234375875b0116096c4ee827902e1076e0cd89e48027026c158827d084a11ec2af8e51004a0944155822501822c342a5801306361ab42c640138abe09f472882ab0562004c0ed83cf0e1d076e212827d0abe394415582b1013609440608025044a152c4b481a90426076c00989cd1a6a06bc22685cf0b9614ec2ad85230e9d273616a837b00fd1d3e6f186248027076c4b4855f0352084c212809b08f6009458681af056209f412880c10ba2113472882ab044a152c2e785cb06161d3c0098555186618920edc9690abe109404d847b161a06bc13e8e5105560ac40ed898f1d3d25a6212855f004a09f41128e5105560ac4175898f041124f612d86eb927a2734375455f8136157c13e8425008211ec15884230046093415585ed10fe2c3418f858c85570aac006455f856209f4212809b08f627dc06089690abe059c586874f1a6a0b322afc1030562109413e85db05e20bac0ff816707d20b4c2af4a11917215344564969813610940b3844d056225a42ad83e9131d25a60b382618ab6062c13044258562026c5088025044a0944060827d1ca234dc006854b14261ab4212831b12d1284e158809b142200941128251018209f47288d37001a152c2e785d10bb61154210861b14262cec031858d07720dbc38746eb8dd62ad2509c3ed07d60e841e2830a94231154508819b143128464f284548a9717b42a54a0187b60f8443948cd884a0c6c65788cc93ef2d8c213498189020efa04dc2b10bb60a1404d89f7004a09442e585cf006226024fbc09b050a27b6158819905e1026e04d82850f2f0ac4178424f84b61e2204dc28501360ac410a821313da39441278797004a024c2e589f7030606bc2ad84510c7a27f6593873893ef1de422949ed88a6066c51046b182fe01fc1be86b093d71de44e149e99a6a147c2bf46ff812618040a9453587ce3a2c37f83c90a69279e66e857e8a5314a466e4207840e06fa4f2c2b1050e0bc24f1c03f1301275e63b8087164114a66158529005507c6040808716ed026e229809b03e11d6e3ad89d693c318bc3188a3693bf12ec2648624923718bc4b0455f858613842c644d78abe34841a984d6859b0d6402441d983b23112130c2b1044217ec13582cd044217ec130490f923618cc48749dd95be2b841a78adc93af2bbc574834f15d51d6e3ad835d06ae327a3adc75b194914e60d8820905d10d661ac853893ab11f41dc84bf092a19ca045c08101162ea41a98ba4939b0d741a98c1c938719b41744361807e0104128435f86be0d741b08ba686bf2eb41af8ba48abf2cb457d855f166d1d3e2c680630771135e6828cff0abe32e2019c033009a0304128427184e2135a0edc2b1138612ec17882eb03361d3c0128e0b0ba2173c1128d4907d226c40ed830b0742374a4e1c2b1084613dc1dd8d810b1a003443f488d956e270c5d78b0e90ff108c41ec31b139920ee19083ec8c07161c69144d7962633841ab8cda89ab173c26a84d70a9723341264541986633745d943759cce39f4314409b88a2026c22941458a8e22a204dc9d7050e286476489d501360ac43bc814505d60af41ba888d102a20f442684c70b22180a1bac2871d9228640a28b3b0ef2152c4ea83f11c4a0dd440c88a90a8221422a5c54b13a915062a084ec8a970a1c50c8ec901360ac441d884b05d6087415e82870ef2051443f8813098e16442a5477f862a2c143bf49d593aa275e59d804893ab220c44882871432026c76482b107e214f442a8845043a17a45f488ab0aa606244588d7110e525d64ba83ea93872d741a78b089147092c126803d1a59223e100859e910313ec35680248d571aac00e80c490cb263c2ad41f183e222d23c0cc41061507c60f887808f2f270c12847818c66228a15bcb050d0505161588215056e21940af81451c0107c645a844d11022cec3cb8779089607c4024854d0f02223a3cbc47d089a026c1f482870562176c68a859307c6127425f478194ee22ba0f8ca3b13ee28744ee81f10d67151c1ee83110d65026e14382b11ca2008c11085f10f2e28cc04d894e8d5f2a5c56b464b8d5e16cc3c04391864e02f45974047808e091a0adc4010721011e70a83210902161c6538ae30072011c0ad80628923007407d437591561d6445440f38922192c1ba80f30041082e10586268fb316242eb87d88863146412d843093a717cc0bd85d293a3) (q (ReplayFast.packedGroup 6 0x120c05f8b8103660d0408f827b124604ac5358d7c805300a404482850026066c045c4570bde1832044c025050a0ac424180bf17020d8404581e3024901d6189831511f500a614280250562004c15587c7049600a2015cca11832096c4ff4029850a009401485cb0562004c15582b904a2115c2e8863d03e626a42224025804a004c12f802a804b00940af828505620bc4155807500260a1401582b1049a084c01282270632026c6a4844b02ce066c0c28b3d0022367421480a10ada02243a284e1074204b418d80d28143112c024844701420ca423e895c814300442148359086e10f45d080d313ae39d41af835d1862300a04dc2b105d501d6012803d0056059c05086ab0056004c155802500ea028401e80c5003a090c0cd81671b3a026c3a489d507c6184204dc5db0112098c24b83a481130f9c1e4871880eb0ac45114025850a1e5c10a82850056022405082130562094401285cf0b96004c2ed809b13c601d44e285050c2a277c4ae40758056004c15883e90896268414280748143111c009409b804a172c4fe40898056337c009402b850a004c158802b0bde112430680891ca2088409e4089850a004c015863d05a20b4c4f283e90bde1834158819b00fe094401284ab0af2318c5c7402b820600aa03ac55b035d00ae22b8089022a004c1fd82850562176c1f4887f087601d405c809b01421ba4121802a81430a1415880250a4608942ad8539042606ba04dc34305c9022608a828500260ac41f4887f00ea02e4044809b02ce055c18c855b0a72084c1668f171a52036437289230b8e05aa04dc2b1050a0fa443f801307f6009429185cf064601242ad830b0f3a0d62044c115050a0fa4158887f00ea02e4060801307f6176c19580a10dce0b9426a8049044a090c185837706de09f413f81c5013602241f5819106b10226024897500c60224487409b87d20ac404d413d9146253a08ac103027a059408a8013050a076a08ac013050a10dc2f7860d08920ac41288e0100160454312416582ca0a1409e801303b717bc0ed860c82cb0a1409e801308920ac41288e01000a00942e885ef0c7a1c3c16984ab18c6111209ec45707d204f400982b1050a0a1c0ab81650496152a143c013027a0fa414282b104a2009406085ed04970cfc387413d88ae04f4125821307da0a1415882f9035e059c143824d00920bdc1ac428785620a141258213027a0be40d7815707d205942a5801d02ce00440c2801307f608541f685db0b96173c1118e9700920d6413886cb083e158c179857f0b1a2c441bd8087050d0dee57d8af115862e2c58b41af804a06bc112818285f3004c1fd821307d20ac40cd855b1a6e094401288810182172c2e78421012617b40b582f906f60fe403f84a5124504f61f4828500260ac409e834308ae0b9626a8b43044e08944d8413d827a115a131c329059904f61f4824b050a004c15884d51686089c11289b1001604f40c2819b0c9d04f615883e900260a1426a8b43044e08944d8800b04960fb41288423137601241ac81910a1e04f2125c457050a004c158824b04a2276c0ab837d056209440b283e9049a17b41a182270b96098c0c582e505e70bac3118ca91245098e158824d01370bac2f682271952026a125c013050a092c1128243035210541798262879b161469e42f38b9e03041f485ed06860fec2e5842302d6088c03d86b105e60f3417c441584120bba131c24b050a090c0d480c107d217b42e58013068605fc177826311de248a1ddc3531929092e05c80c107d20a1400982b10496361c20a815706fb156c29c413d8bf204f429d434186c215c218dc081010e2e0a127c24f17510be6482801d07110bde2118e40850f320c1ab8c7c81a72cd455480d315ad09e638c83c90e55099654e8bf906a62ff2130ca91154908d66008c7917ed034e5618b2d01a62af2044ca7f046a0d741ab8089197d08d653f8089160505c60718856826b0edc5d0835881af0074197409b8b9626cc1a186231245004e00982b101360a1c06b848502e211440fd81350776093411a811e836304c428941358026026c06b82b1050e05c422880bb03620a1c0fd87410e7612143e38d37005217442e78545046a1c3409a83b507521de43c084be846b04a422d8c5282e33bfc43f8b8081af004c04d828701ae05c43a0847f056209444d18d5682e3004c05d809b01ae0a1c0b881b19432066c3a04171850e07ec3a0873b1a6e00a42a28c1f1d6204a462987c5092a142206bc0130136114424182b1050e02fc5868b8106c21d544f2409b80260ac42ed828508aa1cec23f874108a602fc5c0812506c2256443f8c1e81173bfc05f883c80270a1400940338c2225c2011c86910b20f7c430401381360ac4019809b0562035c11a80d70026026c0b3815701160fa45d880230e92160c466408b81160ac404d80d702ae06cc0b881b106c2004c2a582f904c23af429c4261803a0ac42ed822104ca1b6a0d9c36100aa0bec2a541718e26026c00980d702e20fa4158815706c2152c26c8ccd0afa15fc2cb859282e3035c04d84230045035e04582790026026c158812701ae39440128251036606bc1f485d1044a012406082130a96060c1308d3506fa0ddc1f3835881af022c158815702e2035c081853884cb099417440d7811605c40d8815702ca004c13c809b0562) (ReplayFast.packedGroup 6 0x175c049841f1a7906ce2c485d70a9104b60d98013067604b40bdc62f11f23ba413b8c230e42234434382770bfe3994503412d8c5e06cc09680130676175c2ff81e7045208940bd8222844b27bc4b0822511b108a64af89bd11aa089613b8e651b0a308a111c22312f2259c46288ed12de0c441b4848f1a222d6a111c27718461c8434384ad0eb9079e49b88bf126624bc188817b126624fc14981e682f705ec29b826308a506ce621862f025a004c19d822303660892111c4470c5e04b419d85d70aaa39542f989bb10be18b411182290e6e00342c9818d014a2072112c4470bba0bfc11289fb13e227cc49989f912c20fdc13b84c714ce092a17fc8c511be237447388bf11d208641fb84c704ee1faa125c71f1845089622385dd044a0c3418d8c2304960d0c36c86fd05fe252449f893b125e248426383f7067210c21a1c24b088e177412a82fd10890c6e22385dd0e421b7445a825505fa25bc4b6836907ee344c64080e312a90bf6343847b04ee08645638715098e22c212ac6dd129224fc49d892105fa131c1fb8c810cae2492112c4470bba089437e87211846092c12a82ff84ee211212ac949127e24ec497892103ce131c1fb83390d82146412a863a849720c413b8842844b1a9c45a881d16b60da444d41e791d60bf45ad41b384fa0ff43a384951cd603ec529801d15fa10b2096c0130bae1334049812d0366079c66c8d4f044a17d42518263187208ca112c4870b02175c3c381f283cf04b40f38475169e128c23241e7825a024c18f832707f6133477685d70bea318437982fe8367004c09684470126353c66c84cd0bae258c0f9823304c504b64c2812d0e4e15542ff84550b023abc15483fd099a3bb42eb85ff02f612542e981b30c3e079c21682751d16203a0d9c4751c9a18ac74e81b283cf160475782a9012608941b2842d07b2178419d86050e421a9c186862f072e21ca096c12d03e60b2c1548581099a31240f382ec825b024c2eb85811732024c393855504963434009812d04ea0c6c0dfc6310c5e3ba413b8942825b0aa404987270aaa092c6868d0300260cec096831b167206fc00d810111a2108c21a431b8c32024c193831f0b02175c04d8b11009a06a204dc24b01361fa42cb82ef0b7a0f9c719412d8aaa0aa430c8327063e092c2c084cd025a0c3468182e101361fa42cc81bf0036030c0808f11068638cc18d43438bc2181439286b70e421a9c1ec862f103a0d7c5408d4106850d7e46e88e71a0e23521a1c9f913e20ce44d640cf855a06f406743418c3207e2032c06500760db2112c47507fa133441c822508de3c1c47a42ff8bae17442e584cd0b022a544c1838300fa3a5a0f9c5810126133466c8d4f05fe16640f981bf0dfd089611287e8853319ec14c821d12410cfe4c88999132a267c684898c867714f4393806a85ff39343f481bf00fa1efa08cc51b02320b32072c2ff01c90cae1848146844308840e242df8bee01e416f880a86471654726431b9dda0b9218cc2df11e10c2e44e836910e90c065d08e0d0af50bee1e483c70c550be63908c2285ef18bc4fa42f38c6222ea072c14101c90b962cc859700fd089e2fa8a6b0946089a16ec63112190afe67583a685730b4471d42b181c62272155c2990cca054e0da836502a50a961fe853713a50a763178966851f1814317872113261f444c8404793a2011a143c47b194d07761bc81dc850b0b4c07d427f8c220bb213ec07900f60b4c3ee427b967232ea0d8ccdf0362252a0cac585032a0a22135c4e11a5d098e2018ae684a338fc2cf40c5818a39dc2a7424d8afa15dc2cc8cba8497260c17d815284870e546084227860211e2105c4070fc9060e0c182090415089630e8a528447346c6998626844306fc6ac8ae483e7002c00485990b2e06fc1c1857c839b03fc0948f0e832b2f2c26985f30b2a065415f8aad06863972011c1cd0045078e3918ae283b717d422941b387fa11545a384951cd615cc07d81290c55068e5ec8bd6823b187472d857681370e0c74a809a804b0fdc0d14021823a009401041af8bee0b740be826a81e7366c07941a381c611820c2c475051d05ae745842c82cf12542b783cb053a373a09ec5f3027905962ef85e30c5e25da0afc31715620cea0aec1a3172d055e215807e827b134c62a87df0a6504b65d08de70aed045645683151109040e42d845f10c503663be8b5f115d034e30c86171cb20f02062cc151aba23dc3e940c180ce049204ac4d9004b025401240bf911a24f43ad40bb8aae0d6205cc58319a6081c2bb40b5854a2842050c01d08ea0e045a3409b8b2e18aa045c62f0c12224445888830f9222aa044c5f50b2e122a014c21305dd00961bb8cd280270a1400989ed00260ac438582508027040c0128029050a07ec2ed89590362009414280290e8207ec0ff80130e761e84044801d080a01fc6c380d909320cfc5e64089804a0a14014874103f607fc00984470e761e8400e840500fe036424c833f0eea111427086e50b8e0ca40b5402987d200a4012828505621e840af8215003e0ae404d402980522cec01282850052057422b4029804a0ac41428089049a02fc009808b004a0ac41428089049a02ec05a80290556004c4f285db0ab623243d04089811200a44f28456813727ac22b4089844a088c11385cb0556009414280130562))) (q (q (ReplayFast.packedGroup 6 0x111c48e8c230e421a5c36e862f05ba2494490893b127e0fdc071865708c20a6426082c487230e441cb85ff074323441118a06872f0e4410f4045855211f46ee85bf0b8a160c16587ed053e1ef461c8627025615cc270826b076e0114176439187220e4e12a862f1206088c45e4391827620c41c1c167070318bc6118937127e1c841f986cd095a104a09bc6a5026e0b1a17bc0c7095a156c52e413b89be004c09d424b803a03f209dc24b027618c417b424b91a6092c09d83810706022c0a7891b043218bc32d89fa8703092c09d83810706022c0a7862f11b216542f9836717860af416589f31b3e26421c0c24b02760e041c1c27712350e06045814f1236086425b862f13f105de0bb8bc88497092c09dc8d301da04ea1bec03d1be2030a1bcc21b11ad0dde6fc8d6482770124045814f06260fd409d42fd8c5e231216ec62f117d0b161b281b50af90a3e18b841684ab194c17c40d98c5e26642ee81bf1a71022e62180d900861dc42fb82cf04be08941ea87b9011617640788bbd00fd094e438887d0622218a081c9b9020505f60c882c081e30b3c2fb8771044a1d0c140859902fa03c43b142258502060451e8a030d79036602188cf01b2010c46940d98086233c02180d90c5e004c112831b06f6177430287210de222d43be82c510e508961bd85dd106634640b2c37b0ca6207206cc01301da18bc0098043095a20cc12a80d9056608542ee82ed059630dc14740d9844a010c009883304aa12b406380d902ca2f6c0a8804912061dfc48c4165802612b406381650552217c1658a5d034a0bb2112c0430026036411282530e660acc4c742559416088c47242538086004c06c8225042a01cc2f9859517860652112c22505960d9a112c83302cb12b42ee872906f1036600980ed0086233c1bb82250636004c31781650c0a1c843788253108a036445a830d05f9094e22386f1129220c45af8255061a1d1c12942258026010c61187210d0e1b3416e879f0c5e08944a342dd8026308c39086870d9a18bc2568225126e0b74499437b9cfe21121bcc81d047e05444a943778086004c2ff855b00d20db4328862f10660544455421384262b6c03f436f893e261a1b6c62f10390da626f82c481430ff4050436188ea272a055c4d3015502ce15980b286bf07b42954343802637a219fc15107250cf62a68a7684e7124457e418d831a09ca0f4c12d03d22562199cb1f0c49039e1ea87710bee0acc76e8b6b01ce190c3e542a1837a0a843d7432787e21faa18fc0571aad055e39d847f0926055a062c47b07fa079c0628252863717642c2854885bb0c5c2088332858b0c4c0244295841a0bb2136cef30f65026e7768093126a026a0d7c5cd12723aa204dc327063e192a021c09b008606bc16785f70e8608041368ea284f3249c096426f88fe0ad43b4426d850215540c0833c84a7079c59741af808606bc73c41f3858a303a0d8ca030d7a09a20d7c281008500a6167874300523a8a0adc4a30ee104b623f89a50f5103c614085c70b9e0b3c0d7880a813703c4021809b01260c7c77683270b660a0416785f70e861dc44c1826d025e1c42078c0431dda024c266809b064e0c7c2d9812c813717fc22b84cd01263bb402180f1063e0c9c2d9809b025b17dc47a409b81260c7c23d8281059e026a078c0430cf2010c1408253059e31ac0f940438026010c076c0ed0c5e2112076c62f1cfd010e0d8804304de06cc774404384de3ba43178042819317240ad404383620cec009812d04de0a542ff80c9088e210c49085dd12aa308c61b8721015e010c16e40c9825a0a540d88013166203c406480ec836309bc774812d0bae11fc52f826f063604b414a80130676175c13c862f108624842ee8955186e308c057872103620b7213cc27901d90c6e096829504de0ad4009833b0bfe1f640218c23015e1c8434386cd0c5e0894490429584de0c6c774426f988604b42eb826f05762722137c62f04dd032605e873b189232240d280c9074509e65988c49059632240788213034a338c68e85030b8e202a0d8c73b056a11fc66f895d04f216c40d887a484df0a54096831b0676178c30287210dba1b3434b8687002620cc1378447116a302416ec2b50dba1a5c23f811f01c203b416e8ecd132e26446eb899485bb23f44848dd7120d09be15a847f04de1d74057811f01c222d476680ed132e0b744c88993081e344a076c2b508fe047c1658c8901da1e5424e82fb0ee90a56096831b0676178c302872108fe004c2ff842d0e8e010c057862f0d2e1a1c3ae82948087355c021839100cd010e2168d57008629ac229429591d620c4492821d036e0a5414c82bd01c20bec1d5431b825a0bfe2eb858112b105562418155127230ea16ec997091e264a149c62f05b909be48c88fd12062424131cce7149a1c5a125c62f126508a63178936844702c43bb8aa10c09079e12c826e825b17fc0f3845703ce04b42c48abb0c6a085406887c11a1a06a413a82b300260cec2eb89290c5e12b42ee86050e421a1c3668223044b1d7411d8a9b12cd088e49b8717127d079e0968589157618d410a80d10f8234340d48013067606cc31781e711f209d4611821505661f2c3e085d70b1234f423a8b390e4a1adc3908697036a085406882b3169a071c2688cbd18c20c3419f82ed057a37f20f3c12d0b12) (ReplayFast.packedGroup 6 0xa0416782691dda06c421c87708137026c22b4015859e005205cc2b30e39005614081fb1cde097c140801307a200a40d88051002e014c002801500aa01b45db8eed02da036c5688d6f017215f4045825704ca05f43cc43d185520a42128c2b504a105260a483d700520f4443543d78292004c498414981d2156402440e984ea2862067c1491b5d01962c484cd0f7606f404980cf01d201921e5c5eb00920ef62ac8668831b171c2e7818d1add0eae0928121013a39c21d3c04f00aa0ef21d2c2b304ea085407543a38d7e0d121d0c81f036e215a031c3b90c9a36cc08f8062872f0c240a043878c66205a1c0ca510c7e127c17240d7800e035a1a5c1ff0c7d0b7616e8348867f026432a42c798663374312424787922eca112c247008506c6140818f058e19c422a41919da2207a0c7c281005217dc1638743059e1dc41ea8049036208941a58e7b0322063c04c82708303006c003816c81e301346e688f280530cfc2fd802901e206042aa87cf0702097c167877102b634fc51e438180e201bc036878f059e28f219fc02901e23bb4038806f1b1103c607887570053004c01442518bae0e020f9c2511765041e0838c2f020e2dbc5e241ab8b12024c71141798b12058c2758179042a1f040d584570f8208540b1809b03e60bba17cc5890bae34f2116c339175502b611680ac848b0ce435940a18142207a014c275058e00a2050c875018e2de40348d95101100a612280a100521dea122c63101430be4050802913b1028601482f918cd00a605080291149028631882f9117200a6317863305f2251413a8029059e0f5475b869f05dd00a60788a3104ea286c0148a0907e21dc43da833f0912238c51a8d83016235a2014c2450bee31243da833f014200a2122c387059e1dc417e82450c2e04bc6b98e5687271554265831d1bb50cfe3b882cf0bee155419f4145828a218a050c3fd08ea160426688f501421ec42d942f98ef20be21c0c48517290be63b887430be209d40148599072a28cc13a82f904890db630083bc860703841eb42f3801e2f640e88bde85bb096418140f185e603c43b280f10ef201c40378d8901e2015400a805304ea099651982cf0cea35bc13483930af903c616e827501e209941c0877908ad0cfe51e8ef508860892132c2cf06da3adc19f426184ca09821c8c2b30ae90be63a182f905c90db622880f1859e0e441b684490be21de42ec80f08727064412b439184ea0db42f8844914661d0c2cc86d7048b1dc41ea82cf0e860914257438984b20ffa1c1c7b307110e062fb802886e710e4112436d85e6351219fc2e50e850c9e30b82f085fb0f54257877085f312a43b840f190160b7c0784245848a28aa14ec315053905de0a88176853b0ce42f28d5118521b442448701053a189201cc03900c50bde6478c9106ae2772179c2f300de001400b867909be004c0b682f70e76022c17c87e70bee097c1678771044a202a17cc2f705e6137c33c8005002e004c0b6873b011601bc0368055002a014c13a844701b617dc3a182cf0ee208946b78cd31d450bde63882f398860b7613a82c7870e184c162c25f07aa1ee4078807e829b0dcc0a6429d8b1e1452149c1b7067e3b32056c407015909ae2ff855a827b014c5ce40d9802604f406c424380c2160c55d8485056a31a206cc0ed01b108162e48492829717d41fd8242826f31240068583056a0bac68f820481b3036414e8485026e17645dd814a8423129c2cd8784840b0b4c1498738826f25f406c829d090a09ac030858b07ca1c3410884bb025608143238137025909ae06c82c504d61cec15a8775060e0f8c01942c5890a0ad46ee85bf042209ae24e849f04261ce405342118e761dd41f18690840b1214030870d0256162c39d821108ce1cf4053820504d50a7676c862f10e61774318862f18461c8432986970d0e1bc406c85ff0fa2207410a829d140e3ba424188490432161451b84c5106e1df214ec2b508fe029c64482bd10aa36bc5268dac812f36e404b811e853304ac231427984de09e46be40d980260362149c58305ca3b9206cc0ed01b108a610982ee843f0aa45a082c705d5036606c813d89be234a09dc5950279036600980d9029604ec0b2c5d912d5052e76c862f02ca0be206cc5ff01b20e8410f80d981b20aa409d82cb18ca052c1c980d90e8e0e020a5c3e51872127c24e850681b317fc06c83a1043e036606c814b0452178c111862f058908a6111829c8297036409d829905fa178c10c847d0b1637545dd85ff09be18bc0a589890c5a0bda06cc2990276162c06c84c505ba375414982290bc618bc49289b512750b7631789208533036414c82dd05e60c9c318822312010c9e70d863112a10bce3b382191c360bca16ec21f05330e4c09d847d001a0364262855d18460e0439084950e060c1c13e851106ca0dc42b0861116c90a4e4c484a10701036609d80d90b160a4c2ec891e8527036414982990c5e283c11188e885330acc14c85ff074204ec3f382550c5e17741bc814b04460b164c984ad186d052e46d88c711ba052c19341378b1611f43f38d3d0b8a170409b4293852620c214cc2cb05410a4e10f838302750956044898881b30e4412a829913c204ec24085d90b061e1c14981510c62036214cc21f04ab0a6412a836c85330e4441885d9027612042c1878702ce)) (q (ReplayFast.packedGroup 6 0x3ce251801317fe03cc144405b976e013c02980510582016c3b942dd859e0a0477a4089811217d434883370b320e52067c273019e084216ac359034a2232163c53f0a8621a2153c06b050b308c3908687047e3b620f1c38903c50a0e100834a84e33544247888684cb2f24009815104e50846108826510ad084613888510ef20844429884b040a150c18a8b5f0dee1b4c6a8884d0896213c319885484230844428827184ca1e0c42b42658c5e2152108c5d90e7e084442b8631109e0b1406c421190aa1134319884e841b1de42f5844b058d08160248e8d0f0621aa0fec1030f3d07e6009827282fb17642a4417980f21f0a0b5c3af188d04762e3811c82bb06740ae40f388ee03ca0b3c5531a39055e0b181f9008504e61678282822316542f9874d054d01660718daf0d1a198c02c8110822f05440db8da90d1619fc3c5808503a503be10a87da819b300c1ae8bfa814b02940bc879f0a9a12b203dc0490ab609c203cc07b01de125403c87390c5501e60ab842d00f603bc24a87710e8e1e3423983070e721a4452885c908d239ac0b380790b32033409c839f022e1db20b3c49500f61e34183815702ce1e3403d816b00fd059e0b3859e82af12540be80a70c5218ac100815682fb01ec077873880f703bc24a874708e601f403d842d07860f8c1e483f90a2103be24a87710e8e1e3423982b303fa0b74077828502fa11a4102821106fe323400980c50ed9081623980ef0f1a05f415982d5142a16fc10686d681df0b7424a878d0eea03bc13282d100fe11cc10288e082fb11cc0be8bba85ab11cc24a874705ba0a1423482b3070a007407d82d5060e00ca142c5c908160a1431442dd856612542398e6b08da0ccc2e184091a2e0f3c1e68384847b08fc11e80290432211a152caed00850a76014801306f509ce139882d0f060fd2139ced904e620d2122c8330c5e20d4412829d105e0914191429d8c5e1de441a4245889a112c4138823048a20a2144c3fd08d62cbc5ff8acc84e7208c1398779105d09ce419832308961134414829d104d09be23e87f283b717ac0ed413984e604e2124c3b30a3a0ce4767422d861622da10ec8751d0e20220a9c0e302a5080e0db821d0bce131c2c884ed0dda139206ece6901b9071631980e882e300a41d240e9809603a4075c029114e20fc009882a80bb00a406c8202809700a413a80ed00962864423404b8096017413a80ed1432202202ec2751432004c02e80ed10ea012c13a80eb02770acc2c583e508fa1d945dd8c490e6a05f442b81cd16f2031c44e80e314b103ae07680eb115a017443a88b9106a08640258275103e06440b884471126071444e83f70ace22cc624813b10ae22dc7698176838b207c3b28747092a059c42b88b7060e0bd40bb417181da22e441a804b04ea2de411e868b0dea19fc52588b3103e312409d8857116e074c2d6817681d703b402e8875117220d410c847d0eca012c2eb8587064a07e43c38c0701d622145bc80c702e209543938893029e19020b8c857103e1d9445b81c5036e2f942d585a10b5a2f8c5f38bdf02e6132424f830681d7001c18e858708fa09244bf83210ad602742668e6b03c50176074805d01da09d445c82b30eca0e34025802910d6004c10a80eb115a02d41898171063622dc3be86ef088e263c37d88930eb222ca0b8cb79018e0ca45fd405d81da09d402e8a19103d017607680e91172012c009805d01da0e3403480e9029211ec41a826f029e08dc0c88727001e21ac12c83dd02e20c3422389bb045a22ca0b8c38d0cc203841b0889d166205c2137c01301da20d410c804b00ba0524137805d01da21ac1ee8289115a02d4594428984ea03b4009883510d60f7416e80af0eca01741438289041e2f4c34086c9073a0c34786895b13750a26076886b07ba132c2ec80ed071a012c13a82f1064e0bbc15484ff057a215c186839d0d821a541528289193a22da16ec05d047a1a2c33f86c717a60e74107830d062622b4193848c84df012c02e80ed1166004c0a4847b088e08b6449814910d60b742a3822c82932de44c540ed802600a4076407186b62a7a025c27503f61d0439d82b500e211fc280869f088204c409487750e1a09bc385804b076205245468d1f09fe183430d80b514d2021c52a407184ea07ec03e807100f62534270850107920f1c16583f98c4a09e40abc5c902ad0eae35083aa85571b7c34c82aa854f175c2ca82b9140a17cc153406582c601921faced910690c8e319882a853b17ac14e42a78b020c8c1538eb50fbe3a5c21f86a287d3007c005816c841b12545e1820d0c510cde19b873087b70aec50a43d787b60f5a1efc3b91b6636621ecc013018d0f5e1ef886885d3086c0a88bc9036e041432d86ef041e09d434a8ebf05d10c9618e895706490ece271885a83f316242eb816307663ab4159821503f10ece2ac82b30312180c22b42f38b6a1eaa0fcc61b076607e20a9ce370d0a35d434a866502a619ea134c4471125099617d86ba84af0ad40c441a3842a029a0c5c79f01b22de20bec49508fa170c2df846b178618a4094820d09c210b2080c42319c50306060810082f30bcc0d140db80123a6a04dceed0362026c00a828102f1026e3388581099a3bb42eb801507a206c42fe89350136255c2028a951dda160433880150362026c4ab8aab0316) (ReplayFast.packedGroup 6 0x22e405a84e90dde1bec3ac885f116500b60558115015e00b401e80611aad00f600980ab056600b42c581150e6a2de2016c115015600f40a78025002609cc08586ef0df21a54347802d042236a413a8e6f0a020af44048b791b5a0314158402d82161be434781150156053c0098273005a2de40be81df03ca1e4c4238bb504ea1962016c10b0dde35d443a8115015e02ac01288b708fe355c19a87e103da038444e802d19ce221208ac14f002609cc08a810b0df21a3c11e411581560acc01288b7007a22b40a7801304e60dac442811710122c1c08a886a822f11f415981190fc5042e01e88ad004a22dc0a78c7f029621d2055c03d115a009445b814f002609cc40f80ab01eb08f434586f5016a0992055c013007a207c45684b1004a22dc139876501ea20245bc85d9088e224c0598211015606c42c68847043217a405a8e1b081a09d41f783f7043e2272059c0b302ed03d625882b50007000c10882e90167045c044c53d01d100f60a785d7117200f405780b30d161a14344867f0d8e1a5407a8211055201940558189103e13f4085831f0111042e43a881f015e00940098809043a2de45e98b2f0b5e08b41cc40f58bae004c07a82b30b121cd44a58b7881eb004c139821b051a009445b881f0742074c7668c9d03aa083c15e810b014e2022059c025116e22e40a784b1002609cc0b1881f016608446d4802901d2211c29e8555040622ca059c01304e600f42eb814f096202ac27c80e9176a0f4442340ab80261e1c4ac847b16f100f60a7801304e600f4344823c807b058c01e40658566175c2c48929113a1b7c012818902fa08b444283f3190100f636f85d7029e009445b8013103e00f410882a9031221d4032895908fe022402b8eb118d2038407a8447113a375c44940898cfa02cc0eb406590ea207c33e8137101100f60098273103e1c1434c867d004a22dc45c814f051a086c0e984ed193a06dc61e820f11660af40ea80a70aaa08743af80c70b5a2f92012c01304e600f44568065042202240ca814f004a2de433b86851aea317445380ab02a605240d581dd113900960ca814f002609cc0328211043600f445688b90eca0094344823d047202bc0b481590ad63b9c02584fb1e19009601e88ad0b0222e40ca80891012019410884cd0dbe18cc45380ab00f2111c126889d11260d9401241ab81122024032821101c6065401e88ad0b02133445c87650c66229c126825506ca0b24449419598ba229c055881f007a22b4393853d01260c34044880911720654190820510ea0f746a086c50d6a0444223836311660ce4449419598ba229c01e88ad01260c340448809002609cc0328211043622145bc819502bb038c6a586cf05550526044803d115a004c10e8d030291054e0558089007a22b42c085d70026062430d821d1a0611ec0a440ab811220240328211007a22b42c085d7002609cc1598171063624a444281531139022601e88ad011222e2032c03d115a22e4032808985fe3b9a032c03d115a22e400980650bae16043c38089043a340c0a4847b1dcd022645c82a9007a22b40c48ee6807b22e400982730eca137c01e8089108e02ac10882a905960a840c881ab0cfa05740228ee682bb004c26f8191103e202443a813797a602ce10787da81570224423803d101222e40558595140a17cc31382bd091218cc4538079093622742b288928157137c45c80ab0ab60712055c089108e22cc0098273043200f440488b90eca26fc40f82b30b0a06d40098273043202ac4428e6507e210ca055c7351dcd022645c801304e600a475d83d11166084410d89bf0cf2207a01ec2b5052205743b280ab016604dc044803d08a902ce05587650b0a06f45028eb5016506f62c2802d110a211c0ae821109be22e400988b30022179c0de824310e906f6261801304e6086c18b8d8d0c660fcc453819580f22272055c847002609cc0ae88b90eca02ac40f8585005a22141218875062e0654459868309861bbc53383f1036b02244494195857217cc36b8194815709d4423801304e60574108821b117219ac4df868b0d0a22cc36386950b2a28142f98627057a36b46fe80e1036a02ac763825d10ea183c758836504da015c72d866f00f2229a0aec4df1172004c139876505960f44423821902ba06440de8275149e0d9c45941bd859607ea0d5c6891d022ed20aec2cb056a06f43d78527054604ac172414b862621aa099c003042104661b580c700c231a204ec617076a3ac4092809d020103be2c48a98813f01e464d4097800a2e4a01fc275072100f60fd807905a609e201bc2731b5e0842018c5d90062161469e804f011100c601b8031042a120c15980a705e2025c053861100fa052a01bc03100260acc32e4031888e0acc1b583ed0cf20fec2fa80ef013e002400980070466176415f803105660dac1fd80370076109c30a821503e900de1fd821503de35ac5fa403195ce002c0028009056600fc01e8037006206ac08c84dc813f08543ed809e818708bc12582a2813f0854159836b0bea0fec2ec82bf03ea176433c80130bea0acc1b5839107f60afc3e0832d088e05740998615084e0fb4061809f063a046608c8336863b030c04f820a8617036443342f785ee27741ae83ba85eb08e4419404f809e014c10a8d6a858308e4139428988460f6205ac0b50409)))) (q (q (ReplayFast.packedGroup 6 0x16c6cc803501a60a4202dc07b05ce0b32029c771059e0f542fb80170d3d00863a18201011202640028771059e0f542fb800701ea00040e682071016160c04a8021060216cc00b82fd169602b414482cc802f04bc1a6400581121d0c3b882cf07aa001c07a80010026005c029800500aa01b416b816d05fa022c21c805b031a334c447405b80520a0402d4089859e17dc003808900de005600a880a800f03e400380e70c260b1400380f904be18b407a8019068a0b72073c291000f039c07c82b9000204042ca810b05520b2c28687b7093e001a085c00101b204042ca806b01ce17cc07a81cd0f3618bc4728a29133a290461289148203036407c85f30002004c3c286270e32122415e82cb0c5e20cc1bc88e5145226745698a1e81cf19e406c8da1056603e431685f301ce09fa01bc01318461c843178687006d039e073864281f30c2c07a80010ee20b3c51e8d3f05b903d613585f301e60b3c3b887430a420dcc56840f381b2233a073c49f0d210316009826d0715000603c8c71018a128c0008079031e0c2a06ac2b5014e0bac5bf869e819f004c02e40c58ee20364000807910cd00f60a7803c806f00dc419403d802600f2000c0010bfe01e422b400180f217fc000804304a2180c52282a9030a1152000c47505f2175c03c8013018a0aa4165878709fa1604597800101f103162ff80cf165e13f442480c4819f17fc06780790846049c06a825108aa056c11340d58bfe033c211812708ea01e400980db03ce03cc22a40cf88ea175c03c84f909e621245a984548193066c177403d837e004c01e8c22818b01e4190885c80af0f441c98057018a1c8434380290192010c0a78da91af1032602b8029018a1c843438043029e36a406486cd0c5e264c4ca8c8510d1032602b84cb054a03143908687029e00a46d48210818b03540148c22800f03f43e6800681870b0c38d8dca8183127417940bd825204ac52840b58c162232059cf1b0612071a032c60b199101662f58059077a225a02cc89b00b221e40328633112a112c3bc8887067a226202cc89b089a0162032c06510d100f631887210d0e00f2050c2a90596065a046c02904ee25ba044c25f0361019631783cb139d0166319889480af004c76c403d84e62544160403786f20bd2018c62b02e612fa016c7750e760ad418382fb1092232c0194025859618ac0b987da800f03fc07e80070185000e6a28013000600b401880a1005a000c018821d004a01e4116889d10ea202445b88b9006e16dc10283dd07321b046ba8d1301c2038c5988210806f22e40168003006208740128079045a227443a801304e6111c44983f7040a0f741cc86c50d8238846ba88471dfa1172018c025000601e41168875116e00c40d988ad098a22e410280b50626358c3a984e6806301e444e800310ea00b4404801304e622145bc8037115a05c402c821100ca1a24018403780f2227444283f3005a004c5bc800310ea20242588025116e09cc2628317051e057c04486d50a7a084434780e90063039c7328846805b01e401888b9000621d40168025116e22741168037110a00f402b89bb1165015e23f82b50e961c1438486cf0dc6098a01ec89d006e22140128003045a22e423f82b510ea22dc009830d040a353c7078e091b821b0201bc025000608b445c847f056a21d40098037061a081470786c11aea02cc070811f016e040201bc0310bae000c0168025116e004c3b28155035e141428180371e1a02bc05e803d0742015c60f80a70e820af413a80ce80af11fc3868299025900f662481a50fb500de23f82b50b9217443b58383006e002428581c1053e032201bc40108fe0ad420e8d57023e030460f87da8063000c43a88ad029601e4046803d015e009445b88ad098a11fc15a800310ea12c4009889d045a0314090805717362e7c1cd853d03221b1436080e900621a246ba803711262bfc68540c5804a000c116889d011a22b443a88b701c202cc36f86e10d861b1c383877d151e0c3c2d188b881670094001889d10ea22dc68983f704d1023601e80af115a11fc0018875004a22dc4428317011a015c38680e100f222746a58d7719cd023601e800300262b2419888ad10ea221418b80af004a02340a18e071ce22dec0438a84811b21d4012889d045a15446a5403d804a22dc456847f056a000c43a8d57023e015c070803d0166221403c889d045a0232059c2b508fe047c0708d5700ae000c43a80310296224c03c8025116e21d444e822d07ee0e6c3498d12811b0c5c5c28ce6807b0ad423f811f01c2009445b88ad000621d40098273103e0a4c0994003805a12c401288b7002609cc01e82b5011a207c0598003115902ce12b803c811b08545e3403d88fa00b40098273101200f40598211055203142c587f306d6031c10a8abb01ce296c02b88470432023411d8275027502363468663011a044a062c025116e02cc10882a9031222b401e801304e6207c0c880f4816701e4009803d0166207c1398809004a22dc44e80e31d9a1a74331810e816700f423e80130b160594063807905660a34404889d01c634f452c80ff025202ae10a82ec81130fcc6c780890d3500f640484b1004a22dc0098273015e2de402388ad007a08440598165103d00f601288b7015e004c5bc8047115a13142238893040a176423e87f30322) (q (ReplayFast.packedGroup 6 0x28415d8541008a155c316803106bd00fe02c844d08961a840398329040a01e404a803f014218b42a0407380f217ac2ac867101a200540d6403f8026031c10286a1065202842a08d350136155c039803f035a078462680ab00e302b477b8071154902b60668aa881571e7c25681fd100a153469040a18bd600341ac82750052155c00a81a8813717ac00985410a4a019a04cc2370489025625d824707cd024630a8340811b22ac0a8881c81171ff41fb87f70ffa200440182190bd23b6a010c02101890056010801481130084059407b804224b203bc021065901be01080e480db0084354406b80420e5a033c02107450186010820a80bf00840fb405d8042377202dc02112b101660108bba80af00845b44053804214c2027c0211ce5012e0108e92809300840a3404780421c6a022c0210c35010e0108666807f0084397403d88ee000201bc02117ea0d0a01ac021013a2562001c02104dd000602c80030c5e01640008a2c80670d5c102403182fe01fa016c3530409009618a8204804300042ea80028037160c2cb814c802f2ee46a840158656060a006c0b506b1001e51985210e8500160018001800a055c00b802100020f5416787710e86295c21c8ad08003008400d8015001a000423e898909362502000c025000a0054010801b001a000400b8251002601ac00385d7066e00b46aa817a805b0f3c06240258042006c0068099066d008600d8017000a0054128800100420094035803d002600b40184025800a008401984cb099e006c0068017002a161c1288001031211f413e802505a20b8c17084e1097e191c3398d990c9a13c403b4025800a00840198017002a11f42678001000e09442c386290ce612ec63a4021802e001c00285d7059e015c0128021101500ce00a800504a2005c00d8007130a175c00982a5008e0564512841d147100c6035801302f5009600b8001004900b62c38481044a0c840f1402585be0bf200dc017000a005412880070bae000415482cb18722cc40b58626802f001404d80051dda005412880070bae000400b82a9059631240228c390c06189c0b587ed046234c419240178036001400b8093061a1334152801504a2004c0008ed904ee18bc016808d06f2259c4aa80b102b9006e0098005002a0944088801706761334152801b0c5e20cc1bc8005002620cc00a82510c0a1c8434384ad0475006e2f185df12ca1fe411188c2802f00140ac8015012a0014776801712b626140028015002e0254776840712ad005e00a80051dda133400385d70bfe004c2e98233144a2c8c00b825508ad005e0028015000e175c26680130ba608cc5128b231309005600380050bae00040098043002e005400d8581099a09340ba826d028208844c1401b800a005c03580150086053c0768036802b001400d825f00ae0b3c00385d7002a008603782c48037006c00080050086005c13d80070bae004c2c084cd049a260c04d826c8037005c0028043029e17fc00d829d0c6603aa00dc06b0026308c318872104e638145244017800a02840214007800e00140108043003617cc00082b505fe11fc05084f504fa019c00b4007800a006c0098025000a0084021814f003617dc2f985f50b92000400981db08f60284003898304fa00c427d8427015e03b4153403181fe037c035800d0086053c0258285015e37ec4ab4007800a00840218001197630f409f820705a21604003402584b20a1c0ed40218bee006c002818917de161c2e38021004a13fc282819f019100b6419827711890096002832103b5008623e82d105a618844db401b8bea3c4200bc1210f460492003c11d0c55001600280070615001600282b50e76005c00d80210eea127432187a505d90086002873b0976008447086908043001c06c80050e76005c25d85ff00360004012830711821eb402f8061007e11fc15a80130b9216fc2fa8a8d07b607a406181e100d600cc0e582ed07920f14350804908a6349c0d682091bf23aa426b80af106230dc4cd401b85a6068a00bc0050bfe005c1698eb7093e00b42294017800a005c000801b059609e200dc47f0e76029c06a849d0061005e002801b002e18ac24e80d4802f1cec168801680370ad4010873b002f13844c38774800f1ed4002c0010bfe001c00282b3002e0b2c150801b0bea00d41b583e5089d00d600b8001000e001415982cb0542006c2e5829f01160764176401b938e269a00bc01300ba004c002801705660dac00d874301b2001c2ff80110c5e239441982231415006e00385ff0022001415980f50026008400d80350b3e0f5400b836b042a062c0638c0301222faa00bc017000900d60028035002f085400385ff0022001415982f105da09d41678016806b165c0028585006a006c159802100fe013c1d34035800a0acc16980aa8037001415980210792006c1f5849f05a63a2c1f286288043080414a401b87920014003859f0cf2006c56d80b8803700141f58679000e17fc00884e1019e005e045814f006d00160798e7b01121d0c1ea8029000e01240098099000a022c1f4837703320d1c16a40058e86080404480050ee20b3c2fb8007000217fc01080090036007c115880b002e0bf426d845680431d0c0448005000e03d42ff83d1040e008402985c50b9e0f5400583470e86080404c82cf0bee00a4405858319a6) (ReplayFast.packedGroup 6 0x130c01f404b800a181c312858f002609cc3058c490422086c2ab853d01121d8445888ab1122211434885e70986019c1e78dc507ee011a00ac0050c16312424182b50092005421381eb023d005600285570052181c20e80310c160ad45e0870f009e312417582d3016e016c2268d2900260844044854104e6120c06e83bd0a7a012417883910ed2083c025801500ab01bc02a803380e6096c04780710066305a047c005005600b460e4073800a01cc015802d194901ce0388033193d015603b805500e613bc55a406f80de210203bcaf915de2ae43968ac080df210c406808f020901260028483056a37dc002828b000a286400285570112181c3058483056a108c62f841b002606c46e6806f00ee0122047c80d02a2210203bc125013a1fba037c0050112120c15a842318be06c427b85570c0e182c20d8013006e05840f6847106d639bc03b8123053601ba024c04913850156559825b15d101460288054808f00740234021805209d4114400180420004181862880b301640478b0900663342047c07300e22c2a044c4490009021666b8ce9194a2e2c65b4049809206a202cccd5161e00b466b405580aa016203cc0030009010602082528023001429e87510021011e023800c80232f5403c883b002101e6226800480eb0f1c1d64001808a00840004073869e0812038c35d040901ae1f0820480cf0ce410240658a9a081202ec45901fd016e22c8d7c800311ac000405988de0002029c3710001013e2538000808f11d400040458806000200dc07d0035010626f8102806b004c01a403f8bca371201ac04f065d00c602481828043128c000401f8146029a00ec3fd000100666d48b57047d005e5978000802b0ad4242805c801b11a4000400b87ee35842f28d6c800701e4226844b040a01140108003001608341ac80bb0c161d0400a400b801600fc24e849f0052084a005c5eb0cd2112c0108003008a0814020800c800700fc24e849f0372000c1418b4a8007006400b81a10c1614f4350844d002615642ab801d0026000c0058021007e1224225844d00f2355c1398205003e003c49589b902a22f7200fc1fd00cd005e00c800b040a112c22680030ab2155c00b401d8e82031a00bc8191026205440e881b00ea005a00cc031143206743508021001600fc022820508961134001801318823b0c58081670326007c00e830515922cfc00c859d0236070405287f5046a003c47f8046806328640ce86a1004201141028031006a014c02c8ccb010a2eb202cc00b089a000c10280750042011447f835119fa0c4404f809310f9014e01a8205008a00843508a19033a00c4005803f0912112c0018079000233dc67688ff00a6205419c81bb00b23af40b3891280b32444093891680a7153440e4035840a011401084b101d2023c01a403180a600c41ad834f1756325c0e88064806301640188355174e0744649405380a6016c1a88cc3192207445d2405b999632640e88bac80a72ea466381d1192900d601a8c7b14f60d446394035806a31dc1aa8c6e806b0d6c1a78c7c8043002c22687830651002e01f849d008a113400185a900e20a0c01a800b004e0084697861704fd00860058071089a01142d4803f00f2099c1688380801700d40388283089a011401f84b9093a0814225800300f217ac0098053001634ac1db8d9900d634d4050400b850608142f586170b06271c0e6805b1a6a0e2c010800b00520134006405b8026031c10285eb07be0ee4031806b00160d14050403580e20a0c2268045007e12e424e82050896000c03c85eb002600d402d86170b0e0eac03983b900d6028462082d9013501ae03587d680e7004c30b83ab040a34d41d48c69014100d601f8013097200d2038c44d008a16a41b7803e80cf09cc102879f0fea14742568249171a1bbc37b86b90da60d8c13885a70b4a21da00ac013018e17ac0068261005219144108015017d014e2c3803f09720114102800312f62a646cc8559026900fe3c18045089a00fc194847d097d00fe2268013008a1dd406385eb08962ecc0298c3900ce0a2c334820500e211f469d819b034e00fa038c045097d019e1e9806680a717ac3b74047810a2faa022c4bb0bd62ecc001862907921ce2020c5570a8100c664781d11745006603c85eb017a37940bc82af01f9000e0188003033a068450c4003800612ec25e877917660f240224003889601042a0862d0c9203bc018844b0082150431680470bd6014c2e7844d00260d1456480190c9208140a7809b0aae000c61a8a1900e2061c643859d0b1e01cc30a8e3300fd01ce102844d00f200040098a270f3e07f425688050a9a032c4b9886c808f0ab404d4041806211341028041008e11f40398329011101060188079089617ac226806b040a01cc020808986b2182c1c840418652010406b847d0b160db2039c16300630854018403f84c20b5404c82f6806301e42f5803103de112c0398e3f089a00fc32f8c39011100fe09e8031012217ac0f7844b00e6113471f8bb30c5201e401f83191c660b6c0e4808915463ae41f38015077e37346f681a880e7127c0604059998a0d5465f404588e207ca01fc07f0b6a3862018c205006212e45d984bd089611fc23e863508f601e403983290142150428f852c806304f403c844b089a1a84102805900e60ca404a803f1c66))) (q (q (ReplayFast.packedGroup 5 0x14044844d002a0024009827306420074303801f085e107c20d8c49006e005c40088030ffa1ffc0a8806700d6325200bc00504220024190801304e602242178423089a006c44f888b115201ac03380168037001410d80090836107c190803708460c3400a8151171a03dc08486ef01c202f434a8057052e006c15e8020803f007c45582c71161007e0328144803b2864002400b8016001400480150bd6312405e83bd1d09005e5fe8ba9021a31ea005c00500260024005878306ed002e002801304e602240048779085e108c00a844d143200142ac8023020e200440187fd02a2019c64a4009800a007c3058009034e34ec005801d01e1002e00b802b0552002a015c7830009005e002801f0012069c30582f08017001400982730422086c00a801f0c1600240d3844d1a761a840dc85570c0e14f404481b1001600fc2c786250c4e2b640988391064e01741e0870b004600b2004c005003e155c303860b0a7a0054009844d011200ac00b855900123c5c03a827318921894108858f043600fc0054009800a007c2ac802b002e155c303860b0a7a0054009844d0112312413982110436002c01f858f0c4a189c098805d00120eb2005c8ab100e2244458803101c6130c00540318f4e2292004c005003e182c3038c49002602242ab854100b20844139802906ea1564015853d002a113403e8e17191a0e4401880230902006c0318c75038600241938209041e0152018c005003e004c30580890aae150402c8559002a0e446468e1700fa181c624821104e600a41ba802b002e14f401684810036018c63a81c300120c9c104820f00ee00cc037402d80d2041c3fd880106d2022a015c0050112007c2ab8013002a09641a4809701b6182c2268559072206c41be8047005a00ac02c402d867e0012015c0050026007c30583910c0e312400a80db0aae022404b81b10ab20df40238cb30e4639a420e803104b20d24210844d009a008c015802d191a012c024402d800a0e4434f8739017a00b2026c00507820ee430b8c8d0e1d00b603b802d010a3142025c02d00963072015c00500561e245d2404b849e3292024c3b915160e3c57c8ae1039e2042023c66d05dd007e3f88004802b00141458005143200143058483056a005435080f1034e0134385801f1b2e31246804015800a181c226801511c20faa00ac005008e022422680490c16155c303801509060ad400980590692017c036804305d60e4414d8768808f022425981b0802b001430383bd0c16155c29e848300261134044802904e63124108821b002a18942c7804b007e00740238051191a1a4201fc6331142222403383f7113e) (ReplayFast.packedGroup 4 0x312450c84b504760094342868d0d2a1b4c38b8bd1007a156400285eb03f226740008a1e802f00141c8800f0022002462485eb03f200a41bc83bd103a22ac441802502a2106200ac00f10e500460058807001f18cc006c00503f2000c0048c49109e086c005887b0bd60ef40078391001a009444f400d83f2002443d8419113e07e40a8800c801f001400187fe801b0014004887b03f222ec48680b10ef2242c01282b680170ad41788215000a002c15a82f100120034017870b0c6e069c6d2400d800a002c03c80091b4a1564004832900f20fb40118041163a021c639400b800a09443bc800900f211442f7804300260ad4242879104820bac17881ff001a0e54005400d800a090424282b50026002408f807b1c11002e17582f103fe04a403f800b00b60114029800c801702a40304009800a0a2c004800b002a0e44013400b87220014004841f08361134005883b001e00dc303801c801f004c00880091b9a09cc2118017010e004c13980090846006c041800e803708dc0418a7c802f005c56282371525005e00b8081001d005e11b808116e5004600280090016373400880170d5e02045bb401783e2020c541400b801620740058005089a0e1a005c0050012002c1908015002609cc3bc801f003a181c00b88ab100e312400d8210802f)) (q (ReplayFast.packedGroup 3 0xfac00285eb11c10006002800d0bd6001c1de8009189200a400080110016003c06b80350076041c05e80fa801f001400685eb001e0ef4000800b0026002425688ab110600945fc400d8012004c00580c6800f00143bc80051432156400280010722003c0fc8011143214f40048c490006002c009800700321a2c37a800d018e2fc45ed8f17030200e407d8434801b07e400480b1141a2f8443e4007801e0e4404681f88003003c00683d7002a005c000800911050006002800f03f2004450c853d189202c43bb80010b7216ec10b821b06f2104c3a181390da2163c0b780070e02145c4cf4001800a07e400880b1001e) (ReplayFast.packedGroup 0 0xa0a2c00280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24644 : (runProg 6 (evenMask 217) (s24644,get4 s24644 0) p24644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h64 h76 h80 h84 h96 h100 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24644 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4745 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1165 71),Z5761,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z7158,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3076 64)⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z4864 u12 12) u76 76),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6720,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 Z2391 126),(R Z7478 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3533⟩,⟨⟨Z650,Z5270,Z650,Z650⟩,⟨(R u65 Z1698 65),Z6833,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z7824,Z2608,Z2608⟩,Z3789⟩,⟨⟨(R u84 Z952 84),(R Z5523 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,(R Z6941 u80 80),Z1914,Z1914⟩,(R u126 Z2803 126),Z4228⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4784 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1265 121),(R Z5808 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2175 108),(R Z7293 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z422 65),(R (R Z4884 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),Z6741,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2438,Z7607,Z2438,Z2438⟩,Z3609⟩,⟨⟨(R Z702 u80 80),(R Z5324 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1755,Z6861,Z1755,Z1755⟩,Z2646,Z3859⟩,⟨⟨(R u84 Z1012 84),(R Z5653 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1953,Z7003,Z1953,Z1953⟩,(R u64 Z2883 64),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4807 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1317,(R Z5857 u120 120),Z1317,Z1317⟩,⟨Z2232,Z7337,Z2232,Z2232⟩,Z3337⟩,⟨⟨Z486,Z4959,Z486,Z486⟩,⟨(R (R (R (R Z1578 u15 15) u23 23) u32 32) u63 63),Z6774,(R (R (R (R Z1578 u15 15) u23 23) u32 32) u63 63),(R (R (R (R Z1578 u15 15) u23 23) u32 32) u63 63)⟩,⟨Z2507,Z7706,Z2507,Z2507⟩,Z3671⟩,⟨⟨(R u65 Z845 65),Z5395,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z6888,Z1803,Z1803⟩,Z2668,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨Z1072,(R Z5672 u100 100),Z1072,Z1072⟩,⟨Z1976,Z7061,Z1976,Z1976⟩,(R u121 Z2951 121),Z4568⟩⟩,⟨⟨⟨Z293,(R (R (R Z4842 u12 12) u76 76) u100 100),Z293,Z293⟩,⟨Z1373,Z6270,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7437 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3455⟩,⟨⟨Z599,(R Z5039 u120 120),Z599,Z599⟩,⟨(R u96 Z1633 96),Z6801,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2563,Z7761,Z2563,Z2563⟩,Z3738⟩,⟨⟨(R u84 Z902 84),(R Z5461 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R Z6917 u80 80),Z1837,Z1837⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4040 u12 12) u76 76) u120 120)⟩,⟨⟨Z1112,(R Z5696 u100 100),Z1112,Z1112⟩,⟨Z2047,Z7112,Z2047,Z2047⟩,(R u57 Z3021 57),(R Z4664 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4749 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),Z5772,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z7185,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z4869 u12 12) u76 76),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u84 Z1435 84),Z6725,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,Z7520,Z2401,Z2401⟩,Z3566⟩,⟨⟨Z654,(R Z5289 u120 120),Z654,Z654⟩,⟨(R u65 Z1704 65),Z6840,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3808⟩,⟨⟨(R u84 Z999 84),(R Z5527 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1922,Z6963,Z1922,Z1922⟩,(R u126 Z2816 126),Z4248⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4790 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1274 121),(R Z5825 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z7297 u80 80),Z2189,Z2189⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4889 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6746,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u127 Z2443 127),Z7641,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R Z5353 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u100 100),Z6867,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2656,Z3864⟩,⟨⟨(R u84 Z1017 84),(R Z5658 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,Z7017,Z1960,Z1960⟩,(R u64 Z2887 64),(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1328,(R Z5869 u120 120),Z1328,Z1328⟩,⟨(R u108 Z2271 108),Z7359,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3413⟩,⟨⟨(R Z490 u76 76),(R Z4991 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u96 Z1582 96),(R Z6782 u80 80),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2521 57),Z7716,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3677⟩,⟨⟨(R u65 Z853 65),(R Z5409 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u100 100),Z6892,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2674,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z5682 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R Z7070 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121),Z4596⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1388,(R Z6342 u80 80),Z1388,Z1388⟩,⟨(R Z2342 u125 125),(R Z7447 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3491⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5051 u120 120),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6810,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7777,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u84 Z906 84),Z5474,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,Z6922,Z1879,Z1879⟩,Z2748,Z4088⟩,⟨⟨Z1118,(R (R Z5702 u100 100) u120 120),Z1118,Z1118⟩,⟨(R (R Z2080 u72 72) u120 120),Z7123,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u57 Z3034 57),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4773 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1210 96),(R Z5786 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7232,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1461,Z6732,Z1461,Z1461⟩,⟨Z2428,Z7541,Z2428,Z2428⟩,Z3585⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5298,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z6845,Z1723,Z1723⟩,Z2630,Z3830⟩,⟨⟨(R u84 Z1003 84),(R Z5539 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1928,Z6977,Z1928,Z1928⟩,Z2826,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4795 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),Z5841,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u44 44),(R Z7305 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z459,(R (R (R Z4895 u12 12) u76 76) u120 120),Z459,Z459⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6754,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2454,Z7650,Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u71 Z751 71),(R Z5361 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z6875,Z1763,Z1763⟩,Z2660,Z3881⟩,⟨⟨(R u84 Z1021 84),(R Z5663 u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1966,Z7043,Z1966,Z1966⟩,(R u57 Z2939 57),Z4520⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4820 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1340,Z6002,Z1340,Z1340⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7378,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3427⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z4996 u100 100),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z6787 u80 80),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u121 Z2542 121),Z7741,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨Z882,Z5424,Z882,Z882⟩,⟨Z1821,Z6896,Z1821,Z1821⟩,Z2683,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z5687 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z7076 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121),Z4614⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z4853 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,Z6666,Z1392,Z1392⟩,⟨(R Z2347 u125 125),(R Z7462 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩,⟨⟨Z631,(R Z5248 u100 100),Z631,Z631⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6816,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2589,Z7803,Z2589,Z2589⟩,Z3776⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5491 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1899,Z6930,Z1899,Z1899⟩,Z2758,Z4116⟩,⟨⟨Z1124,(R Z5722 u120 120),Z1124,Z1124⟩,⟨(R u57 Z2086 57),Z7132,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4778 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1239 57),(R Z5799 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7267,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4878 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6737,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,Z7559,Z2432,Z2432⟩,Z3593⟩,⟨⟨Z696,(R Z5307 u120 120),Z696,Z696⟩,⟨Z1732,Z6856,Z1732,Z1732⟩,Z2637,Z3840⟩,⟨⟨(R u84 Z1008 84),(R Z5569 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6993,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 Z2866 127),Z4416⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4802 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5848,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z7329,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3321⟩,⟨⟨Z476,(R (R (R Z4901 u12 12) u76 76) u120 120),Z476,Z476⟩,⟨(R u126 Z1545 126),Z6759,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2481 108),Z7671,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3658⟩,⟨⟨(R u1 Z817 1),Z5383,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z6884,Z1773,Z1773⟩,Z2664,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5667 u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1972,Z7055,Z1972,Z1972⟩,(R u57 Z2946 57),Z4548⟩⟩,⟨⟨⟨(R u8 Z262 8),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1347,Z6106,Z1347,Z1347⟩,⟨Z2295,(R Z7417 u80 80),Z2295,Z2295⟩,Z3443⟩,⟨⟨(R Z540 u76 76),(R Z5009 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 Z1594 127),Z6794,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2550 121),Z7751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩,⟨⟨(R u84 Z894 84),(R Z5444 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,Z6901,Z1828,Z1828⟩,(R u84 Z2707 84),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z5691 u100 100),Z1103,Z1103⟩,⟨Z2030,Z7084,Z2030,Z2030⟩,(R u126 (R u121 Z2997 121) 126),Z4644⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4860 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6714,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u126 Z2384 126),(R Z7468 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3521⟩,⟨⟨Z644,(R (R Z5255 u100 100) u120 120),Z644,Z644⟩,⟨(R u65 Z1689 65),Z6824,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z7815,Z2599,Z2599⟩,Z3783⟩,⟨⟨(R u84 Z945 84),(R Z5503 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1905,(R Z6937 u80 80),Z1905,Z1905⟩,(R Z2767 u125 125),Z4214⟩,⟨⟨Z1128,(R Z5744 u120 120),Z1128,Z1128⟩,⟨(R u57 Z2100 57),Z7147,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3058 121),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4746 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1167 71),(R Z5765 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z7165,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u8 (R u7 Z336 7) 8),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u96 Z1427 96),Z6721,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2393 126),(R Z7481 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨Z651,(R Z5274 u120 120),Z651,Z651⟩,⟨(R u65 Z1700 65),Z6834,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z7825,Z2610,Z2610⟩,Z3803⟩,⟨⟨Z969,(R Z5524 u100 100),Z969,Z969⟩,⟨Z1919,(R Z6944 u80 80),Z1919,Z1919⟩,(R u126 Z2806 126),Z4230⟩⟩,⟨⟨⟨Z35,(R (R (R Z4787 u12 12) u76 76) u100 100),Z35,Z35⟩,⟨(R u121 Z1268 121),(R Z5814 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2177 108),(R Z7294 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z4885 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u125 125),Z6742,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2439 127),Z7610,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3610⟩,⟨⟨Z703,Z5325,Z703,Z703⟩,⟨Z1756,Z6863,Z1756,Z1756⟩,Z2651,Z3861⟩,⟨⟨(R u84 Z1013 84),(R Z5655 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z7009,Z1954,Z1954⟩,Z2884,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4809 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1322,Z5858,Z1322,Z1322⟩,⟨Z2233,Z7341,Z2233,Z2233⟩,Z3341⟩,⟨⟨(R Z487 u76 76),Z4961,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),Z6777,(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,⟨(R u57 Z2509 57),Z7707,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨(R u65 Z847 65),(R Z5400 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z6889,Z1805,Z1805⟩,Z2669,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z1073,(R (R Z5677 u100 100) u120 120),Z1073,Z1073⟩,⟨(R u71 Z2007 71),Z7062,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2952 121),Z4576⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1384,Z6286,Z1384,Z1384⟩,⟨Z2332,(R Z7438 u80 80),Z2332,Z2332⟩,Z3456⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨(R u96 Z1634 96),Z6804,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2570,Z7770,Z2570,Z2570⟩,Z3739⟩,⟨⟨(R u84 Z903 84),Z5466,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1839 u44 44),Z6918,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z5698 u100 100),Z1114,Z1114⟩,⟨Z2058,Z7113,Z2058,Z2058⟩,(R u57 Z3022 57),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4768 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R Z5776 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z7194 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R (R Z4870 u12 12) u76 76),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6726,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2402,Z7525,Z2402,Z2402⟩,Z3568⟩,⟨⟨Z657,Z5293,Z657,Z657⟩,⟨Z1706,Z6841,Z1706,Z1706⟩,Z2619,Z3823⟩,⟨⟨(R u84 Z1000 84),(R Z5528 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1923,Z6965,Z1923,Z1923⟩,(R u126 Z2818 126),Z4278⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4792 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),(R Z5832 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z7300 u80 80),Z2207,Z2207⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1533 126),Z6748,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2444 127),Z7645,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R Z5356 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),Z6869,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2657,Z3866⟩,⟨⟨(R u84 Z1018 84),(R Z5659 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1962,Z7020,Z1962,Z1962⟩,(R u64 Z2895 64),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z4816 u12 12) u76 76),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1336,Z5958,Z1336,Z1336⟩,⟨(R u108 Z2274 108),Z7360,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3417⟩,⟨⟨Z491,(R Z4992 u100 100),Z491,Z491⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z6783 u80 80),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u121 Z2535 121),Z7725,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u65 Z854 65),(R Z5412 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u100 100),Z6893,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2677,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z5683 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z7072 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121),Z4598⟩⟩,⟨⟨⟨Z298,(R (R (R Z4847 u12 12) u76 76) u100 100),Z298,Z298⟩,⟨Z1389,Z6470,Z1389,Z1389⟩,⟨(R Z2344 u125 125),(R Z7448 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩,⟨⟨Z626,(R Z5205 u120 120),Z626,Z626⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6811,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7782,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3757⟩,⟨⟨Z910,Z5476,Z910,Z910⟩,⟨(R (R Z1893 u5 5) u39 39),Z6925,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,Z2749,Z4096⟩,⟨⟨Z1119,(R Z5703 u100 100),Z1119,Z1119⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z7126,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,(R u127 (R u121 Z3045 121) 127),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4774 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5789,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7233,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨Z387,(R (R Z4874 u12 12) u76 76),Z387,Z387⟩,⟨Z1464,(R Z6733 u80 80),Z1464,Z1464⟩,⟨Z2429,Z7544,Z2429,Z2429⟩,Z3586⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5299,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1724,Z6846,Z1724,Z1724⟩,Z2632,Z3833⟩,⟨⟨(R u84 Z1004 84),(R Z5548 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,Z6980,Z1931,Z1931⟩,(R (R (R Z2851 u23 23) u39 39) u63 63),(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1282,(R Z5844 u120 120),Z1282,Z1282⟩,⟨(R u108 Z2216 108),Z7314,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R Z461 u12 12),(R (R Z4896 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6756,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u64 Z2462 64),Z7662,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3653⟩,⟨⟨(R u8 Z773 8),(R Z5370 u120 120),(R u8 Z773 8),(R u8 Z773 8)⟩,⟨(R Z1764 u100 100),Z6876,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2661,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u84 Z1022 84),(R Z5664 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1968,Z7048,Z1968,Z1968⟩,(R u57 Z2940 57),Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4821 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z6006,Z1341,Z1341⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7383,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3428⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z4997 u100 100),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z6788 u80 80),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u121 Z2544 121),Z7742,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩,⟨⟨(R Z885 u20 20),Z5425,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,Z6898,Z1822,Z1822⟩,Z2694,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5688 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z7077 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u121 Z2964 121) u125 125),Z4624⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,Z6682,Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R Z7463 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3505⟩,⟨⟨Z632,(R Z5250 u100 100),Z632,Z632⟩,⟨Z1659,Z6818,Z1659,Z1659⟩,⟨Z2590,Z7806,Z2590,Z2590⟩,Z3778⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5492,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1900,(R Z6932 u80 80),Z1900,Z1900⟩,Z2761,Z4200⟩,⟨⟨Z1125,(R Z5729 u120 120),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z7139,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4724 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4779 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z5800,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2164 108),Z7270,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,Z6738,Z1485,Z1485⟩,⟨(R u127 Z2433 127),Z7572,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3594⟩,⟨⟨(R Z699 u80 80),(R Z5310 u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1743,Z6857,Z1743,Z1743⟩,Z2640,Z3841⟩,⟨⟨(R u84 Z1009 84),Z5573,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6994,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2868 127),(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4803 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5853,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z7332,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3323⟩,⟨⟨Z483,Z4930,Z483,Z483⟩,⟨(R u126 Z1546 126),Z6761,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2485 108),Z7673,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),(R Z5387 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6885,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,Z2665,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5668 u100 100),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1973,Z7056,Z1973,Z1973⟩,(R u57 Z2947 57),Z4554⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1349,Z6126,Z1349,Z1349⟩,⟨Z2310,(R Z7428 u80 80),Z2310,Z2310⟩,Z3445⟩,⟨⟨(R Z541 u76 76),(R Z5018 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u127 Z1595 127),Z6795,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2551 121),Z7752,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩,⟨⟨Z897,(R Z5446 u100 100),Z897,Z897⟩,⟨Z1830,(R Z6902 u80 80),Z1830,Z1830⟩,(R (R Z2713 u100 100) u120 120),(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z5693 u100 100),Z1105,Z1105⟩,⟨Z2041,Z7085,Z2041,Z2041⟩,(R u126 (R u121 Z2998 121) 126),Z4652⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4861 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z6716 u80 80),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2386 126),(R Z7469 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522⟩,⟨⟨Z646,Z5258,Z646,Z646⟩,⟨(R u65 Z1692 65),Z6827,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z7817,Z2602,Z2602⟩,Z3784⟩,⟨⟨(R u84 Z947 84),(R Z5506 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,(R Z6938 u80 80),Z1908,Z1908⟩,(R Z2769 u125 125),Z4218⟩,⟨⟨(R u71 Z1158 71),(R Z5747 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z7150,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3059 121),(R (R Z4740 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4747 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1169 71),Z5770,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z7173 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R (R Z4866 u12 12) u76 76),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6723,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2394 126),Z7506,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3563⟩,⟨⟨Z652,Z5278,Z652,Z652⟩,⟨(R u65 Z1701 65),Z6836,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z7832,Z2611,Z2611⟩,Z3805⟩,⟨⟨(R u84 Z997 84),(R Z5525 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1920,Z6953,Z1920,Z1920⟩,(R u126 Z2807 126),Z4240⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),(R Z5820 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,(R Z7295 u80 80),Z2180,Z2180⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u125 125),Z6743,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2440,Z7613,Z2440,Z2440⟩,Z3613⟩,⟨⟨(R Z704 u80 80),(R Z5337 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1757,Z6864,Z1757,Z1757⟩,Z2652,Z3862⟩,⟨⟨(R u84 Z1014 84),(R Z5656 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1955,Z7011,Z1955,Z1955⟩,Z2885,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1325,(R Z5860 u120 120),Z1325,Z1325⟩,⟨Z2241,Z7342,Z2241,Z2241⟩,Z3353⟩,⟨⟨(R Z488 u76 76),(R Z4963 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1580 96),(R Z6779 u80 80),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2512 57),Z7710,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3674⟩,⟨⟨(R u65 Z849 65),Z5401,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u100 100),Z6890,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2671,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z1074,(R Z5680 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2010 71),Z7063,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2953 121),(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1385,(R Z6322 u80 80),Z1385,Z1385⟩,⟨Z2334,(R Z7445 u80 80),Z2334,Z2334⟩,Z3470⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5044 u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u96 Z1637 96),Z6807,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,Z7774,Z2576,Z2576⟩,Z3741⟩,⟨⟨(R u84 Z904 84),Z5468,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6919,Z1871,Z1871⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z1115,(R (R Z5699 u100 100) u120 120),Z1115,Z1115⟩,⟨(R (R Z2078 u72 72) u100 100),Z7116,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,(R u57 Z3032 57),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4769 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1175 71),(R Z5780 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,(R Z7196 u80 80),Z2131,Z2131⟩,(R Z3119 u128 128)⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z4871 u12 12) u76 76),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1447,Z6729,Z1447,Z1447⟩,⟨(R (R Z2423 u15 15) u39 39),Z7533,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3569⟩,⟨⟨Z663,(R Z5295 u120 120),Z663,Z663⟩,⟨Z1712,Z6842,Z1712,Z1712⟩,Z2620,Z3824⟩,⟨⟨(R u84 Z1001 84),(R (R Z5529 u100 100) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6974,Z1924,Z1924⟩,(R Z2821 u120 120),(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4793 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1277 121),(R Z5835 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),(R Z7301 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z436,(R (R Z4892 u12 12) u76 76),Z436,Z436⟩,⟨(R u126 Z1535 126),(R Z6749 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2446 127),Z7646,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3647⟩,⟨⟨(R u71 Z748 71),(R Z5357 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),Z6872,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2658,Z3868⟩,⟨⟨(R u84 Z1019 84),(R (R Z5660 u100 100) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1963,Z7029,Z1963,Z1963⟩,(R u64 Z2896 64),Z4516⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4817 u12 12) u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1337,Z5962,Z1337,Z1337⟩,⟨(R u108 Z2280 108),Z7364,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3418⟩,⟨⟨(R Z492 u76 76),(R Z4994 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u96 Z1585 96),(R Z6785 u80 80),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2538 121),Z7735,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3708⟩,⟨⟨(R u65 Z856 65),Z5413,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z6894,Z1817,Z1817⟩,Z2678,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z1079,(R (R Z5684 u100 100) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z7073 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121),(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4849 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,Z6622,Z1390,Z1390⟩,⟨(R Z2345 u125 125),(R Z7455 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨Z628,(R Z5219 u120 120),Z628,Z628⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6812,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7798,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z915,(R Z5478 u120 120),Z915,Z915⟩,⟨(R (R Z1897 u5 5) u39 39),Z6926,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,Z2755,Z4108⟩,⟨⟨Z1121,(R (R Z5705 u100 100) u120 120),Z1121,Z1121⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z7130,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,(R u121 Z3046 121),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4775 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5793 u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7249,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4876 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6735,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),Z7547,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3589⟩,⟨⟨Z686,(R Z5300 u120 120),Z686,Z686⟩,⟨Z1726,Z6850,Z1726,Z1726⟩,Z2634,Z3835⟩,⟨⟨(R u84 Z1005 84),(R Z5556 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1937,Z6986,Z1937,Z1937⟩,(R u127 Z2862 127),(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4797 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1288,Z5845,Z1288,Z1288⟩,⟨(R u108 Z2217 108),Z7318,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3317⟩,⟨⟨Z472,(R (R (R Z4898 u12 12) u76 76) u120 120),Z472,Z472⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6757,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2463,Z7665,Z2463,Z2463⟩,Z3654⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),Z5375,(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨Z1765,Z6881,Z1765,Z1765⟩,Z2662,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z5665 u100 100),Z1023,Z1023⟩,⟨Z1969,Z7051,Z1969,Z1969⟩,(R u57 Z2941 57),Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1343,Z6022,Z1343,Z1343⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7405 u80 80),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3430⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4999 u100 100) u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1591,(R Z6790 u80 80),Z1591,Z1591⟩,⟨(R u121 Z2547 121),Z7743,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩,⟨⟨(R Z887 u20 20),(R Z5428 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,Z6899,Z1824,Z1824⟩,(R u84 Z2696 84),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5689 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z7079 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2992 121) 126),Z4636⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z4857 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1394,Z6702,Z1394,Z1394⟩,⟨(R u126 Z2380 126),(R Z7465 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩,⟨⟨Z635,(R Z5251 u100 100),Z635,Z635⟩,⟨(R u1 Z1663 1),Z6819,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z7807,Z2596,Z2596⟩,Z3780⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5494,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1902,(R Z6934 u80 80),Z1902,Z1902⟩,Z2764,(R Z4208 u100 100)⟩,⟨⟨Z1126,(R Z5735 u120 120),Z1126,Z1126⟩,⟨(R u57 Z2093 57),Z7145,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),Z5803,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),Z7273,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z418 65),(R (R Z4881 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z6739,Z1487,Z1487⟩,⟨(R u127 Z2435 127),Z7573,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3595⟩,⟨⟨(R Z700 u80 80),Z5318,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1744,Z6858,Z1744,Z1744⟩,Z2644,Z3854⟩,⟨⟨(R u84 Z1010 84),(R Z5574 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6995,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u127 Z2869 127),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4804 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5854 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z7333,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3326⟩,⟨⟨Z484,(R Z4934 u120 120),Z484,Z484⟩,⟨Z1553,Z6762,Z1553,Z1553⟩,⟨(R u108 Z2491 108),Z7695,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3665⟩,⟨⟨(R u65 Z840 65),Z5388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6886 u80 80),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,Z2666,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z1058,(R (R Z5669 u100 100) u120 120),Z1058,Z1058⟩,⟨Z1974,Z7057,Z1974,Z1974⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4556⟩⟩,⟨⟨⟨Z267,(R (R (R Z4840 u12 12) u76 76) u100 100),Z267,Z267⟩,⟨Z1350,Z6162,Z1350,Z1350⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7429 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3446⟩,⟨⟨(R Z543 u76 76),(R Z5026 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u127 Z1597 127),Z6798,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2556,Z7754,Z2556,Z2556⟩,Z3735⟩,⟨⟨Z899,(R Z5447 u100 100),Z899,Z899⟩,⟨Z1831,Z6909,Z1831,Z1831⟩,Z2719,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z1107,(R Z5694 u100 100),Z1107,Z1107⟩,⟨Z2042,Z7087,Z2042,Z2042⟩,Z3018,Z4660⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4862 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1421 96),Z6717,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2388 126),(R Z7472 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3530⟩,⟨⟨Z647,(R Z5265 u120 120),Z647,Z647⟩,⟨(R u65 Z1694 65),Z6831,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z7818,Z2605,Z2605⟩,Z3786⟩,⟨⟨(R u84 Z948 84),(R Z5521 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,(R Z6939 u80 80),Z1909,Z1909⟩,(R Z2770 u125 125),Z4220⟩,⟨⟨(R u71 Z1161 71),Z5754,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z7153,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3060 121),(R (R Z4742 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),(R Z5771 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z7176,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z4868 u12 12) u76 76),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u96 Z1433 96),Z6724,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2396,Z7510,Z2396,Z2396⟩,Z3564⟩,⟨⟨Z653,(R Z5282 u120 120),Z653,Z653⟩,⟨(R u65 Z1703 65),Z6837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2612,Z3806⟩,⟨⟨(R u84 Z998 84),(R Z5526 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1921,Z6957,Z1921,Z1921⟩,(R u126 Z2815 126),(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4789 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),Z5821,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,(R Z7296 u80 80),Z2187,Z2187⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4887 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),Z6745,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),Z7618,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3620⟩,⟨⟨(R u71 Z742 71),(R Z5352 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6866,Z1758,Z1758⟩,Z2655,Z3863⟩,⟨⟨(R u84 Z1015 84),(R Z5657 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1957,Z7014,Z1957,Z1957⟩,(R u64 Z2886 64),(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4811 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1326,(R Z5866 u120 120),Z1326,Z1326⟩,⟨(R u108 Z2269 108),Z7356,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3412⟩,⟨⟨(R Z489 u76 76),(R Z4976 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u96 Z1581 96),(R Z6780 u80 80),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2518 57),Z7713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R u65 Z851 65),(R Z5405 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),Z6891,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2672,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z1075,(R Z5681 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2012 71),(R Z7068 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121),Z4592⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z4845 u12 12) u76 76) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1387,(R Z6326 u80 80),Z1387,Z1387⟩,⟨Z2336,(R Z7446 u80 80),Z2336,Z2336⟩,Z3489⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5048 u120 120),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u96 Z1643 96),Z6808,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7776,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R u84 Z905 84),(R Z5470 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1876,Z6920,Z1876,Z1876⟩,Z2746,Z4084⟩,⟨⟨Z1116,(R Z5700 u100 100),Z1116,Z1116⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z7117,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,(R u57 Z3033 57),(R Z4684 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,(R Z5783 u120 120),Z1182,Z1182⟩,⟨Z2145,(R Z7197 u80 80),Z2145,Z2145⟩,(R u126 Z3204 126)⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z4872 u12 12) u76 76),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1459,Z6731,Z1459,Z1459⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z7539,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,Z3570⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5296,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1720,Z6843,Z1720,Z1720⟩,Z2623,Z3825⟩,⟨⟨(R u84 Z1002 84),(R Z5530 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,Z6976,Z1925,Z1925⟩,Z2825,Z4308⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4794 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R Z5840 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),(R Z7302 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z440,(R (R Z4894 u12 12) u76 76),Z440,Z440⟩,⟨(R u126 Z1536 126),Z6753,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2449,Z7647,Z2449,Z2449⟩,Z3649⟩,⟨⟨(R u71 Z749 71),(R (R Z5360 u100 100) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u100 100),Z6873,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2659,Z3875⟩,⟨⟨(R u84 Z1020 84),(R Z5661 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1965,Z7037,Z1965,Z1965⟩,(R u64 Z2898 64),Z4518⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4819 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1339,Z5990,Z1339,Z1339⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7375,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3425⟩,⟨⟨Z509,(R Z4995 u100 100),Z509,Z509⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z6786 u80 80),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u121 Z2541 121),Z7739,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨Z864,(R Z5415 u120 120),Z864,Z864⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,Z2680,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z5685 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z7075 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121),(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4852 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,Z6642,Z1391,Z1391⟩,⟨(R Z2346 u125 125),(R Z7461 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨Z629,(R Z5247 u100 100),Z629,Z629⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6813,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2587,Z7801,Z2587,Z2587⟩,Z3775⟩,⟨⟨Z917,(R Z5485 u120 120),Z917,Z917⟩,⟨Z1898,Z6927,Z1898,Z1898⟩,Z2757,(R Z4112 u120 120)⟩,⟨⟨Z1123,(R Z5714 u120 120),Z1123,Z1123⟩,⟨Z2083,Z7131,Z2083,Z2083⟩,(R u121 Z3047 121),(R Z4712 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4777 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z5798,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z7265,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4877 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6736,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2431,Z7550,Z2431,Z2431⟩,Z3591⟩,⟨⟨Z695,Z5303,Z695,Z695⟩,⟨Z1729,Z6854,Z1729,Z1729⟩,Z2635,Z3837⟩,⟨⟨(R u84 Z1007 84),(R Z5563 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6990,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2865 127),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1302,(R Z5847 u120 120),Z1302,Z1302⟩,⟨(R u108 Z2220 108),Z7320,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3319⟩,⟨⟨Z473,(R (R Z4899 u12 12) u76 76),Z473,Z473⟩,⟨(R u126 Z1544 126),Z6758,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 Z2464 64),Z7668,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3656⟩,⟨⟨(R u1 Z814 1),(R Z5379 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,Z6883,Z1768,Z1768⟩,Z2663,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5666 u100 100),Z1032,Z1032⟩,⟨Z1971,Z7054,Z1971,Z1971⟩,(R u57 Z2945 57),(R Z4544 u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4824 u12 12) u76 76),Z247,Z247⟩,⟨Z1346,Z6030,Z1346,Z1346⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7409 u80 80),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3441⟩,⟨⟨Z535,(R Z5000 u100 100),Z535,Z535⟩,⟨(R u127 Z1592 127),(R Z6791 u80 80),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2548 121),Z7749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u84 Z892 84),(R Z5443 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,Z6900,Z1825,Z1825⟩,(R u84 Z2701 84),(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5690 u100 100) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2024,Z7083,Z2024,Z2024⟩,(R u126 (R u121 Z2996 121) 126),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z4859 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1398,Z6713,Z1398,Z1398⟩,⟨(R u126 Z2382 126),(R Z7466 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩,⟨⟨Z641,(R Z5252 u100 100),Z641,Z641⟩,⟨(R u1 Z1672 1),Z6823,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z7810,Z2598,Z2598⟩,Z3782⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5500 u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1903,(R Z6936 u80 80),Z1903,Z1903⟩,(R Z2766 u125 125),Z4212⟩,⟨⟨Z1127,Z5739,Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z7146,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u121 Z3057 121) 127),(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4782 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1250 57),(R Z5804 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2173 108),Z7278,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z4883 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),Z6740,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2437 127),Z7605,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3596⟩,⟨⟨(R Z701 u80 80),Z5322,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1746,Z6860,Z1746,Z1746⟩,Z2645,Z3858⟩,⟨⟨(R u84 Z1011 84),(R Z5578 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1951,Z6999,Z1951,Z1951⟩,(R Z2874 u120 120),(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4806 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5855,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2226,Z7334,Z2226,Z2226⟩,Z3331⟩,⟨⟨Z485,(R Z4949 u120 120),Z485,Z485⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),Z6773,(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7705,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3666⟩,⟨⟨(R u65 Z843 65),(R Z5394 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z6887,Z1802,Z1802⟩,Z2667,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z1070,(R Z5670 u100 100),Z1070,Z1070⟩,⟨Z1975,Z7058,Z1975,Z1975⟩,(R u121 Z2949 121),Z4564⟩⟩,⟨⟨⟨Z290,(R (R (R Z4841 u12 12) u76 76) u100 100),Z290,Z290⟩,⟨Z1358,Z6246,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7436 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R Z544 u76 76),(R Z5033 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u127 Z1598 127),Z6799,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2560,Z7757,Z2560,Z2560⟩,Z3737⟩,⟨⟨(R u84 Z901 84),(R (R Z5451 u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z6912,Z1834,Z1834⟩,Z2735,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨Z1109,(R (R Z5695 u100 100) u120 120),Z1109,Z1109⟩,⟨Z2044,Z7107,Z2044,Z2044⟩,(R u57 Z3020 57),(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4863 u12 12) u76 76),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u84 Z1422 84),Z6719,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),(R Z7474 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨Z649,Z5266,Z649,Z649⟩,⟨(R u65 Z1695 65),Z6832,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,Z7821,Z2607,Z2607⟩,Z3787⟩,⟨⟨(R u84 Z950 84),(R Z5522 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1911,(R Z6940 u80 80),Z1911,Z1911⟩,(R Z2771 u125 125),Z4224⟩,⟨⟨(R u71 Z1163 71),(R Z5758 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z7155,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071,(R (R Z4744 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24644 ok24644)
